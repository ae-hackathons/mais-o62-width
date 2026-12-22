import json, glob, sys, numpy as np
d0 = sys.argv[1] if len(sys.argv) > 1 else __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'out')
for f in sorted(glob.glob(d0 + '/*.json'), key=lambda s: [int(t) if t.isdigit() else t for t in s.split('/')[-1].replace('.json','').split('_')]):
    try: d = json.load(open(f))
    except Exception: print(f, 'unreadable/empty'); continue
    A = d['all']; res = np.array([r['res'] for r in A])
    lt6 = sum(1 for r in A if r['res'] < 1e-6); lt9 = sum(1 for r in A if r['res'] < 1e-9)
    near = d['near'][0]
    print(d['cfg'], 'starts', d['starts'], 'genuine', d['genuine'], 'res<1e-6:', lt6, 'res<1e-9:', lt9,
          'best %.1e' % d['best_res'], '| best: cmax %.3g smin %.3g conn %s nA %d nB %d zy %d zv %d' %
          (near['cmax'], near['smin'], near['conn'], near['nA'], near['nB'], near['zy'], near['zv']),
          '| secs', d['secs'])
    for r in A:
        if r['res'] < 1e-9 and not r['genuine']:
            print('    small-res non-genuine:', {k: (round(v, 4) if isinstance(v, float) else v) for k, v in r.items()})
# per-init breakdown (seeded runs)
for f in sorted(glob.glob(d0 + '/*.json')):
    try: d = json.load(open(f))
    except Exception: continue
    A = d['all']
    if 'init' not in A[0]: continue
    by = {}
    for r in A:
        k = r['init']; by.setdefault(k, []).append(r)
    print(d['cfg'], {k: (len(v), sum(r['genuine'] for r in v), '%.1e' % min(r['res'] for r in v)) for k, v in by.items()})
