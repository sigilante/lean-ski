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
    v=[re.sub(r'\\?texttt\{([^}]*)\}?',r'\1',x) for x in v]
    v=[re.sub(r'[{}\\~]',' ',x) for x in v]
    return ', '.join(dict.fromkeys(re.sub(r'\s+',' ',x).strip() for x in v))
def sid(d):
    n=re.match(r's(\d+)',d).group(1)
    return 'S'+n+OV['suffix'].get(d,'')
ENVN={'theorem':'Theorem','lemma':'Lemma','proposition':'Proposition','corollary':'Corollary','definition':'Definition','conjecture':'Conjecture','question':'Question','claim':'Claim','fact':'Fact','observation':'Observation'}
papers=[]
def D(name,role): return {'name':name,'module':mod(name),'kind':kind[name],'role':role,'gate':gate_of(name)}
for d in S:
    res=dict(P[d]['resolved'])
    EX=OV['exclude'].get(d,[])+OV['exclude'].get('*',[])
    for k in EX: res.pop(k,None)
    excl={P[d]['resolved'][k] for k in EX if k in P[d]['resolved']}
    amb=OV['ambiguous'].get(d,{})
    A={}; plevel=''
    ap=W+'/assign/'+d+'.json'
    if os.path.exists(ap):
        a=json.load(open(ap)); plevel=a.get('paper_level','')
        for s in a['statements']: A[s['label']]=s
    # hand verification of the names found near a reference to a statement
    labels={s['label'] for s in S[d]['statements']}
    hand={}; handev={}; handmiss={}; rejected=set()
    vp=W+'/verify/'+d+'.json'
    if os.path.exists(vp):
        v=json.load(open(vp))
        for c in v.get('checks',[]):
            if c['verdict']!='attached': rejected.add((c['label'],c['name']))
            tgt=c['label'] if c['verdict']=='attached' else (c.get('to','') if c['verdict']=='elsewhere' else '')
            if tgt in labels and c['name'] in decl and c['name'] not in excl:
                hand.setdefault(tgt,[]).append(c['name']); handev.setdefault(tgt,c.get('evidence',''))
        for e in v.get('extra',[]):
            if e['label'] in labels:
                for n in e.get('names',[]):
                    if n in decl and n not in excl: hand.setdefault(e['label'],[]).append(n); handev.setdefault(e['label'],e.get('evidence',''))
                for n in list(e.get('missing',[]))+[n for n in e.get('names',[]) if n not in decl]:
                    handmiss.setdefault(e['label'],[]).append(n)
        for n in v.get('new',[]): A.setdefault(n['label'],n)
    used=set(); stm=[]
    for s in S[d]['statements']:
        head=[x for x in s['headline'] if x not in excl]
        proof=[x for x in s['support'] if x not in excl and x not in head]
        hd=[x for x in dict.fromkeys(hand.get(s['label'],[])) if x not in head and x not in proof]
        st=''; ev=''; missing=[]; note=''
        if head or proof or hd:
            st='linked'; ev=handev.get(s['label'],'') if hd else ''
        elif s['label'] in A:
            a=A[s['label']]; st=a['status']; ev=a.get('evidence',''); note=a.get('note','')
            hd=[x for x in dict.fromkeys(a.get('decls',[])) if x in decl and (s['label'],x) not in rejected]
            missing=[x for x in a.get('decls',[]) if x not in decl]+a.get('missing',[])
            if st in('linked','partial') and not hd: st='claimed-unnamed' if not missing else 'cited-missing'
            if st not in('linked','partial'): hd=[] if st!='cited-missing' else hd
        else:
            if s['env'] not in('theorem','lemma','proposition','corollary'):
                continue
            st='silent'
        missing=list(dict.fromkeys(missing+handmiss.get(s['label'],[])))
        used|=set(head)|set(proof)|set(hd)
        stm.append({'label':s['label'],'printed':s['printed'],'number':s['num'],'kind':s['env'],'title':s['title'],'status':st,
                    'decls':[D(x,'statement') for x in head]+[D(x,'proof') for x in proof]+[D(x,'hand') for x in hd],
                    'missing':missing,'evidence':ev,'note':note})
    allres=set(res.values())|{v for v in amb.values() if v in decl}
    other=sorted(allres-used)
    nf=OV['notfound'].get(d,[])
    unm=[u for u in P[d].get('unmapped',[]) if u['token'] not in amb and u['token'] not in EX]
    papers.append({'id':sid(d),'dir':d,'title':title_of(d),'source':OV['source'].get(d,'master@'+PAPERSHA),'lean_pin_in_paper':pins(d),
                   'paper_says':plevel,'statements':stm,
                   'also_cited':[{'name':x,'module':mod(x),'kind':kind[x],'gate':gate_of(x)} for x in other],'not_in_repo':nf,'unmapped':unm})
data={'snapshot_lean_ski_commit':LEANSHA,'snapshot_paper_commit':PAPERSHA,'generated':'2026-12-27','absorbed':OV['absorbed'],'papers':papers}
os.makedirs(OUT+'/papermap',exist_ok=True)
json.dump(data,open(OUT+'/papermap/theorem-map.json','w'),indent=1,ensure_ascii=False); open(OUT+'/papermap/theorem-map.json','a').write('\n')
print('wrote theorem-map.json:', len(papers), 'papers')
