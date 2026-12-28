import re, sys, json, glob, os
W=sys.argv[1]
ix=json.load(open(W+'/index.json'))
decl=ix['decl']; kind=ix['kind']; gated=set(ix['gated']); named=ix['named']; ns=set(ix['ns'])
bysuffix={}
for full in decl:
    parts=full.split('.')
    for i in range(len(parts)):
        bysuffix.setdefault('.'.join(parts[i:]),set()).add(full)
files={f[:-5] for fs in decl.values() for f in fs}
TOK=re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")
STOP={'lean','Lean','Ski','master','propext','Quot.sound','sorry','native_decide','decide','omega','simp','Classical.choice','sorryAx','theorem','lemma','def','by','fun','true','false','Nat','List','Bool','Prop','Type','Term','S','K','I'}

def expand_macros(t):
    macs={}
    for m in re.finditer(r'\\(?:newcommand|renewcommand|providecommand)\*?\{?\\([A-Za-z]+)\}?\{((?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*)\}',t):
        name,body=m.group(1),m.group(2)
        if name in('lean','texttt','leanname','code'): continue
        if '#1' in body: continue
        if '_' in body or 'lean{' in body or 'texttt{' in body: macs[name]=body
    for _ in range(3):
        for name,body in macs.items():
            t=re.sub(r'\\'+name+r'(?![A-Za-z])',lambda _m: body,t)
    return t
out={}
def num(d): 
    m=re.match(r's(\d+)',d); return int(m.group(1))
for f in sorted(glob.glob(W+'/papers/*.tex'), key=lambda x:(num(os.path.basename(x)),x)):
    d=os.path.basename(f)[:-4]; t=expand_macros(open(f,encoding='utf-8').read())
    toks=[]
    for m in re.finditer(r'\\(?:lean|texttt|leanname|code)\{((?:[^{}]|\{[^{}]*\})*)\}',t):
        toks.append(m.group(1))
    macro_toks=list(toks)
    for line in t.split('\n'):
        if line.startswith('%%'): toks.append(line)
    cand=set()
    for s in toks:
        s=s.replace('\\_','_').replace('\\allowbreak','').replace('\\-','').replace('{','').replace('}','').replace('\\#','#').replace('\\linebreak','')
        s=re.sub(r'Ski/([A-Za-z0-9_]+)\.lean',r'FILE:\1',s)
        for m in TOK.finditer(s): cand.add(m.group(0))
    nsmention={c for c in cand if c in ns or c in files}
    cand_macro=set()
    for s_ in macro_toks:
        s_=s_.replace('\\_','_').replace('{','').replace('}','')
        for m in TOK.finditer(s_): cand_macro.add(m.group(0).rstrip('.'))
    res={}; amb={}; unres=set(); weak={}
    unm=[]
    FILEEXT=('.py','.tex','.lean','.md','.pdf','.bib','.json','.csv','.out','.txt','.awk','.dvi','.sty','.cls')
    for c in cand:
        if c in STOP or len(c)<3: continue
        c2=c.rstrip('.')
        inmacro = c2 in cand_macro
        hits=bysuffix.get(c2,set())
        if not hits:
            if ('_' in c2 or '.' in c2) and not c2.startswith('FILE'):
                unres.add(c2)
                if inmacro and not c2.endswith(FILEEXT) and not c2.endswith('_') and not c2.startswith('_') and c2 not in ('audit_clean','guard_msgs','refs.bib','Quot.sound','lean-ski'):
                    unm.append({'token':c2,'reason':'not found in Ski/'})
            continue
        if c2 in ns and c2 not in decl: continue
        if len(hits)>1:
            # prefer namespaces / files the paper mentions
            pref={h for h in hits if any(h.startswith(n+'.') for n in nsmention) or any(x[:-5] in nsmention for x in decl[h])}
            if len(pref)==1: hits=pref
            elif '_' not in c2 and '.' not in c2:
                if inmacro: unm.append({'token':c2,'reason':'a bare word with several candidate declarations','candidates':sorted(hits)[:6]})
                continue
            else:
                amb[c2]=sorted(hits); unm.append({'token':c2,'reason':'several candidate declarations','candidates':sorted(hits)[:6]}); continue
        h=next(iter(hits))
        if '_' not in c2 and '.' not in c2 and kind[h] not in('theorem','lemma') and c2 not in decl: continue
        if '.' not in c2 and '_' not in c2 and c2 not in cand_macro: continue
        res[c2]=h
        if '.' not in c2 and not (any(h.startswith(n+'.') for n in nsmention) or any(x[:-5] in nsmention for x in decl[h])): weak[c2]=h
    thm=[h for h in res.values() if kind[h] in('theorem','lemma')]
    ung=[h for h in thm if h not in gated]
    out[d]={'unmapped':sorted(unm,key=lambda x:x['token']),'weak':weak,'resolved':res,'ambiguous':amb,'unresolved':sorted(unres),'ungated':ung}
    print(f"{d:32s} resolved={len(res):3d} (thm {len(thm):3d}, ungated {len(ung):2d}) weak={len(weak):3d} ambiguous={len(amb):2d} unresolved={len(unres):3d}")
json.dump(out,open(W+'/papers.json','w'),indent=1)
