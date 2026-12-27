"""Stage 2 of the extraction: take status and roles from the status readings, and write theorem-map.json.

Usage: final.py SNAPSHOT_DIR REPO_ROOT.  Reads REPO_ROOT/papermap/theorem-map.json as produced by
generate.py (candidates), SNAPSHOT_DIR/status/<paper>.json (the readings), SNAPSHOT_DIR/index.json.
Status, roles, evidence and notes come from the readings alone; the list of statements, their numbers
and titles, and the names cited but attached to no statement come from generate.py's output.  A paper or a
statement without a reading is an error.  A name a reading marks wrong for a statement, and that no
statement uses, is dropped: the paper does not cite it.
"""
import json, sys, os, re
W, O = sys.argv[1:3]
ix = json.load(open(W + '/index.json')); decl = ix['decl']; kind = ix['kind']; named = ix['named']; modg = set(ix['modgated'])
D = json.load(open(O + '/papermap/theorem-map.json'))
def gate_of(n):
    parts = n.split('.')
    for i in range(len(parts)):
        g = named.get('.'.join(parts[i:]))
        if g: return g
    return 'module gate' if any(f in modg for f in decl.get(n, [])) else ''
def E(n, role): return {'name': n, 'module': decl[n][0][:-5], 'kind': kind[n], 'role': role, 'gate': gate_of(n)}
STAT = ('mechanized', 'partial', 'not-mechanized', 'external', 'unstated')
problems = []
for p in D['papers']:
    sp = W + '/status/' + p['dir'] + '.json'
    if not os.path.exists(sp): sys.exit('no status reading for ' + p['dir'])
    R = json.load(open(sp)); by = {s['label']: s for s in R['statements']}
    p['paper_says'] = R.get('scope', '')
    used = set(); out = []; wrong = set()
    for st in p['statements']:
        r = by.get(st['label'])
        if r is None:
            problems.append('%s %s: no reading' % (p['dir'], st['label'])); continue
        if r['status'] not in STAT: problems.append('%s %s: status %r' % (p['dir'], st['label'], r['status'])); continue
        ds = []; miss = list(r.get('missing', []))
        for x in list(r.get('names', [])) + list(r.get('add', [])):
            if x.get('role') == 'wrong': wrong.add(x['name'])
            if x.get('role') not in ('states', 'supports'): continue
            if x['name'] in decl:
                if x['name'] not in [d['name'] for d in ds]: ds.append(E(x['name'], x['role']))
            else: miss.append(x['name'])
        ds.sort(key=lambda d: 0 if d['role'] == 'states' else 1)
        if st['kind'] not in ('theorem', 'lemma', 'proposition', 'corollary') and not ds: continue
        used |= {d['name'] for d in ds}
        out.append({'label': st['label'], 'printed': st['printed'], 'number': st['number'] or str(r.get('number', '') or ''),
                    'kind': st['kind'], 'title': st['title'], 'status': r['status'], 'decls': ds,
                    'missing': list(dict.fromkeys(miss)), 'evidence': r.get('evidence', ''), 'note': r.get('note', '')})
    allnames = {x['name'] for st in p['statements'] for x in st['decls']} | {x['name'] for x in p['also_cited']}
    p['statements'] = out
    p['also_cited'] = [{'name': n, 'module': decl[n][0][:-5], 'kind': kind[n], 'gate': gate_of(n)} for n in sorted(allnames - used - wrong)]
if problems: sys.exit('\n'.join(problems))
json.dump(D, open(O + '/papermap/theorem-map.json', 'w'), indent=1, ensure_ascii=False); open(O + '/papermap/theorem-map.json', 'a').write('\n')
print('final: %d papers' % len(D['papers']))
