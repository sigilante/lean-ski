import json, sys, re, os, glob, textwrap
W, OUT, LEANSHA, PAPERSHA = sys.argv[1:5]
ix=json.load(open(W+'/index.json')); decl=ix['decl']; kind=ix['kind']; named=ix['named']; modg=set(ix['modgated'])
P=json.load(open(W+'/papers.json')); S=json.load(open(W+'/stmt.json'))
OV=json.load(open(W+'/overrides.json'))
def gate_of(n):
    parts=n.split('.')
    for i in range(len(parts)):
        g=named.get('.'.join(parts[i:]))
        if g: return g
    if any(f in modg for f in decl.get(n,[])): return 'module gate'
    return ''
def mod(n): return decl[n][0][:-5]
def title_of(d):
    t=open(W+'/papers/'+d+'.tex',encoding='utf-8').read()
    m=re.search(r'\\title(?:\[[^\]]*\])?\{',t)
    if not m: return d
    i=m.end(); depth=1; j=i
    while depth and j<len(t):
        if t[j]=='{': depth+=1
        elif t[j]=='}': depth-=1
        j+=1
    s=t[i:j-1]
    s=re.sub(r'\\texorpdfstring\{((?:[^{}]|\{[^{}]*\})*)\}\{((?:[^{}]|\{[^{}]*\})*)\}',r'\2',s)
    s=re.sub(r'\\(?:bm|textup|emph|mathrm|boldsymbol)\s*\{?','',s); s=s.replace('\\\\',' ').replace('~',' ').replace('\\,',' ')
    s=re.sub(r'[{}$]','',s); s=re.sub(r'\\[A-Za-z]+\s*','',s); s=re.sub(r'\s+',' ',s).strip()
    return s
def pins(d):
    t=open(W+'/papers/'+d+'.tex',encoding='utf-8').read()
    v=re.findall(r'newcommand\{\\leancommit[A-Za-z]*\}\{([^}]*)\}',t)+re.findall(r'newcommand\{\\leanrelease\}\{([^}]*)\}',t)
    if not v:
        v=re.findall(r'lean-ski[^.\n]{0,40}?(v?\d+\.\d+\.\d+)',t)[:1]
    return ', '.join(dict.fromkeys(x.replace('\\','').strip() for x in v))
def sid(d):
    n=re.match(r's(\d+)',d).group(1)
    return 'S'+n+OV['suffix'].get(d,'')
ENVN={'theorem':'Theorem','lemma':'Lemma','proposition':'Proposition','corollary':'Corollary','definition':'Definition','conjecture':'Conjecture','question':'Question','claim':'Claim','fact':'Fact','observation':'Observation'}
papers=[]
for d in S:
    res=dict(P[d]['resolved'])
    EX=OV['exclude'].get(d,[])+OV['exclude'].get('*',[])
    for k in EX: res.pop(k,None)
    excl={P[d]['resolved'][k] for k in EX if k in P[d]['resolved']}
    amb=OV['ambiguous'].get(d,{})
    A={}
    ap=W+'/assign/'+d+'.json'
    plevel=''
    if os.path.exists(ap):
        a=json.load(open(ap)); plevel=a.get('paper_level','')
        for s in a['statements']: A[s['label']]=s
    used=set(); stm=[]
    for s in S[d]['statements']:
        head=[x for x in s['headline'] if x not in excl]; sup=[x for x in s['support'] if x not in excl]
        st=''; ev=''; missing=[]; note=''
        if head or sup: st='linked'; how='in the statement or the paper\'s own map' if head else 'in its proof or the verification section'
        elif s['label'] in A:
            a=A[s['label']]; st=a['status']; ev=a.get('evidence',''); note=a.get('note','')
            ok=[x for x in a.get('decls',[]) if x in decl]; missing=[x for x in a.get('decls',[]) if x not in decl]+a.get('missing',[])
            sup=ok; how='by the paper\'s prose (read by hand)'
            if st in('linked','partial') and not ok: st='claimed-unnamed' if not missing else 'cited-missing'
        else:
            if s['env'] not in('theorem','lemma','proposition','corollary'): 
                continue
            st='silent'; how=''
        used|=set(head)|set(sup)
        stm.append({'label':s['label'],'number':s['num'],'kind':s['env'],'title':s['title'],'status':st,
                    'decls':[{'name':x,'module':mod(x),'role':'statement','gate':gate_of(x)} for x in head]+
                            [{'name':x,'module':mod(x),'role':'support','gate':gate_of(x)} for x in sup if x not in head],
                    'missing':missing,'evidence':ev,'note':note})
    allres=set(res.values())|{v for v in amb.values() if v in decl}
    other=sorted(allres-used)
    nf=OV['notfound'].get(d,[])
    papers.append({'id':sid(d),'dir':d,'title':title_of(d),'source':OV['source'].get(d,'master@'+PAPERSHA),'lean_pin_in_paper':pins(d),
                   'paper_says':plevel,'statements':stm,
                   'also_cited':[{'name':x,'module':mod(x),'gate':gate_of(x)} for x in other],'not_in_repo':nf})
data={'lean_ski_commit':LEANSHA,'paper_repo_commit':PAPERSHA,'generated':'2026-12-27','absorbed':OV['absorbed'],'papers':papers}
os.makedirs(OUT+'/papermap',exist_ok=True)
json.dump(data,open(OUT+'/papermap/theorem-map.json','w'),indent=1,ensure_ascii=False); open(OUT+'/papermap/theorem-map.json','a').write('\n')
print('wrote theorem-map.json:', len(papers), 'papers')
