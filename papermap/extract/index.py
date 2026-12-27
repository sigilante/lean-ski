import re, os, sys, json, glob
W=sys.argv[1]; L=W+'/lean/Ski'
# ---- 1. declarations
decl={}   # fullname -> list of files
kind={}
nsset=set()
DECL=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*(theorem|lemma|def|abbrev|inductive|structure|instance|opaque|class|axiom)\s+([^\s:({\[]+)')
for f in sorted(glob.glob(L+'/*.lean')):
    stack=[]; incomment=0
    for line in open(f, encoding='utf-8'):
        s=line.rstrip('\n')
        if incomment:
            if '-/' in s: incomment=0
            continue
        st=s.strip()
        if st.startswith('/-') and '-/' not in st: incomment=1; continue
        m=re.match(r'^namespace\s+(\S+)',s)
        if m: stack.append(m.group(1)); nsset.add('.'.join(stack)); continue
        m=re.match(r'^section\b\s*(\S*)',s)
        if m: stack.append(None); continue
        if re.match(r'^\s*mutual\b',s): stack.append(None); continue
        m=re.match(r'^\s*end\b\s*(\S*)\s*$',s)
        if m and stack and (s.startswith('end') or (stack[-1] is None and m.group(1)=='')): stack.pop(); continue
        m=DECL.match(s)
        if m:
            k,n=m.group(1),m.group(2)
            if k=='instance' and not re.match(r'^[A-Za-z_]',n): continue
            full='.'.join([x for x in stack if x]+[n])
            decl.setdefault(full,[]).append(os.path.basename(f)); kind[full]=k
# ---- 2. gates
named={}  # ident -> gate file
modgated=set()
for f in sorted(glob.glob(L+'/*Audit.lean')):
    txt=open(f,encoding='utf-8').read()
    txt=re.sub(r'\n[ \t]+',' ',txt)
    for line in txt.split('\n'):
        m=re.match(r'^#([a-z0-9_]*audit_clean)\s+(.*)$',line)
        if m:
            for idn in m.group(2).split():
                named.setdefault(idn,os.path.basename(f))
        m=re.match(r'^#[a-z_]*audit_module\s+Ski\.(\S+)',line)
        if m: modgated.add(m.group(1)+'.lean')
modgated|={'Full.lean','GCertData.lean','GCert.lean','GCertSound.lean'}
# resolve each named gate ident to declarations (suffix match)
bysuffix={}
for full in decl:
    parts=full.split('.')
    for i in range(len(parts)):
        bysuffix.setdefault('.'.join(parts[i:]),set()).add(full)
gated=set()
unres=[]
for idn in named:
    c=bysuffix.get(idn,set())
    if c: gated|=c   # over-approximation when ambiguous; recorded below
    else: unres.append(idn)
amb=[i for i in named if len(bysuffix.get(i,()))>1]
for full,fs in decl.items():
    if any(x in modgated for x in fs) and kind[full] in('theorem','lemma'): gated.add(full)
json.dump({'decl':decl,'kind':kind,'gated':sorted(gated),'named':named,'ns':sorted(nsset),'modgated':sorted(modgated)},open(W+'/index.json','w'))
nthm=sum(1 for k in kind.values() if k in('theorem','lemma'))
gthm=sum(1 for g in gated if kind[g] in('theorem','lemma'))
print('files',len(glob.glob(L+'/*.lean')),'decls',len(decl),'theorems',nthm,'named gate idents',len(named),'unresolved idents',len(unres),'ambiguous idents',len(amb),'gated decls',len(gated),'gated theorems',gthm)
print('unresolved sample',unres[:25])
print('ambiguous sample',amb[:10])
ung=[d for d in decl if kind[d] in('theorem','lemma') and d not in gated]
print('ungated theorems',len(ung)); 
from collections import Counter
print(Counter(decl[d][0] for d in ung).most_common(25))
