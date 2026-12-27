import re, sys, json, glob, os
W=sys.argv[1]
ix=json.load(open(W+'/index.json')); decl=ix['decl']; kind=ix['kind']; gated=set(ix['gated'])
P=json.load(open(W+'/papers.json'))
TOK=re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")
ENVS='theorem|lemma|proposition|corollary|definition|conjecture|question|claim|fact|observation'
def clean(s):
    return s.replace('\\_','_').replace('\\allowbreak','').replace('\\-','').replace('\\#','#').replace('\\linebreak','')
def names_in(s,res):
    out=[]
    for m in re.finditer(r'\\(?:lean|texttt|leanname|code)\{((?:[^{}]|\{[^{}]*\})*)\}',s):
        for t in TOK.finditer(clean(m.group(1)).replace('{','').replace('}','')):
            c=t.group(0).rstrip('.')
            if c in res and res[c] not in out: out.append(res[c])
    return out
def num(d): return int(re.match(r's(\d+)',d).group(1))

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
for f in sorted(glob.glob(W+'/papers/*.tex'), key=lambda x:(num(os.path.basename(x)),x)):
    d=os.path.basename(f)[:-4]; raw=expand_macros(open(f,encoding='utf-8').read()); res=P[d]['resolved']
    # numbering
    nums={}
    ap=W+'/aux/'+d+'.aux'
    if os.path.exists(ap):
        for m in re.finditer(r'\\newlabel\{([^}]*)\}\{\{([^}]*)\}',open(ap,encoding='utf-8',errors='replace').read()):
            nums[m.group(1)]=m.group(2)
    hdr=[l for l in raw.split('\n') if l.startswith('%%')]
    body='\n'.join(re.sub(r'(?<!\\)%.*$','',l) for l in raw.split('\n') if not l.startswith('%%'))
    stm={}; order=[]
    envkind={}
    for m in re.finditer(r'\\newtheorem\*?\{([A-Za-z*]+)\}(?:\[[^\]]*\])?\{([^}]*)\}',raw):
        w0=m.group(2).strip().split(' ')[0].lower()
        if w0 in ENVS.split('|'): envkind[m.group(1)]=(w0,m.group(2).strip())
    for e in ENVS.split('|'): envkind.setdefault(e,(e,e.capitalize()))
    envre='|'.join(re.escape(e) for e in sorted(envkind,key=len,reverse=True))
    for m in re.finditer(r'\\begin\{('+envre+r')\}(\[[^\]]*\])?(.*?)\\end\{\1\}',body,re.S):
        env0,title,b=m.group(1),m.group(2) or '',m.group(3)
        env,printed=envkind[env0]
        lm=re.search(r'\\label\{([^}]*)\}',b)
        lab=lm.group(1) if lm else f'(unlabelled {env} {len(order)+1})'
        stm[lab]={'printed':printed,'env':env,'title':title.strip('[]'),'num':nums.get(lab,''),'headline':names_in(title+b,res),'support':[],'near':[]}
        tail=body[m.end():m.end()+20000]
        pm=re.match(r'\s*\\begin\{proof\}(.*?)\\end\{proof\}',tail,re.S)
        if pm:
            for x in names_in(pm.group(1),res):
                if x not in stm[lab]['headline']: stm[lab]['support'].append(x)
        order.append(lab)
    # header map
    cur=None
    KEY=re.compile(r'(\(?[A-Za-z][A-Za-z0-9:_\-]*\)?)\s*\.{2,}\s*')
    for l in hdr:
        txt=l[2:]
        ms=list(KEY.finditer(txt))
        segs=[]
        if ms and re.match(r'^\s{1,6}\S',txt) and ms[0].start()<=8:
            for k,m in enumerate(ms):
                segs.append((m.group(1), txt[m.end(): ms[k+1].start() if k+1<len(ms) else len(txt)]))
        elif cur and re.match(r'^\s{6,}\S',txt): segs.append((cur,txt))
        else: cur=None; continue
        for key,rest in segs:
            cur=key
            if key in stm:
                for t in TOK.finditer(clean(rest)):
                    c=t.group(0).rstrip('.')
                    if c in res and res[c] not in stm[key]['headline']: stm[key]['headline'].append(res[c])
    # ref sentences outside statements
    outside=re.sub(r'\\begin\{('+envre+r')\}.*?\\end\{\1\}','',body,flags=re.S)
    for sent in re.split(r'(?<=[.;])\s+(?=[A-Z\\])|\\\\|\\item\b',outside):
        refs=[(m.start(),m.group(1)) for m in re.finditer(r'\\(?:ref|cref|Cref|autoref)\{([^}]*)\}',sent) if m.group(1) in stm]
        if not refs: continue
        for m in re.finditer(r'\\(?:lean|texttt|leanname|code)\{((?:[^{}]|\{[^{}]*\})*)\}',sent):
            prev=[r for r in refs if r[0]<m.start()]
            lab=(prev[-1] if prev else refs[0])[1]
            for t in TOK.finditer(clean(m.group(1)).replace('{','').replace('}','')):
                c=t.group(0).rstrip('.')
                if c in res and res[c] not in stm[lab]['headline'] and res[c] not in stm[lab]['support'] and res[c] not in stm[lab]['near']:
                    stm[lab]['near'].append(res[c])
    used={x for s in stm.values() for x in s['headline']+s['support']+s['near']}
    other=sorted(set(res.values())-used)
    out[d]={'statements':[dict(label=l,**stm[l]) for l in order],'other':other}
    n=len(order); w=sum(1 for l in order if stm[l]['headline'] or stm[l]['support'] or stm[l]['near']); nn=sum(1 for l in order if stm[l]['num'])
    thmlike=[l for l in order if stm[l]['env'] in('theorem','lemma','proposition','corollary')]
    wt=sum(1 for l in thmlike if stm[l]['headline'] or stm[l]['support'] or stm[l]['near'])
    print(f"{d:30s} stmts={n:3d} numbered={nn:3d} thm-like={len(thmlike):3d} linked={wt:3d} other-cited={len(other):3d}")
json.dump(out,open(W+'/stmt.json','w'),indent=1)
