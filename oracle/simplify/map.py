"""Figure of map.md. Run in this folder: python3 map.py"""
G,A,R,N=('#dcefe2','#1f6b43'),('#fbeccb','#8a5a00'),('#f8d9d4','#a02c1e'),('#f1f1ee','#666')
W,x0,cw,y0,rh,g=1240,300,300,196,86,8
rows=[
('All cuts allowed','anything can be used',[(G,'0.22','the oracle'),(G,'0.22','no cost for not knowing f'),(R,'grows with log n','narrow bins that fit noise')]),
('A long list, fixed before the data','a fine grid; cuts may be dropped',[(G,'0.22 + a bit','the extra falls like 1/√length'),(G,'0.22 + the same bit','no cost for not knowing f'),(R,'grows with log n','once the list is very fine')]),
('Bins fixed before the data','any number, anywhere; all are used',[(A,'0.83','Kogure: best bins given f'),(A,'0.83','found from the pilot'),(A,'0.83','equal bins, number by AIC')]),
('Greedy splitting','towards f, or an estimate of f',[(G,'0.29','0.22 if many starts are pooled'),(G,'0.22','many starts pooled'),(N,'','')]),
('CART: grown by the fit','to the same data, small leaves',[(R,'grows with log log n','even with the best pruning'),(R,'no better','the truth is the best picker'),(R,'no better','whatever the price or test')]),
('Best fit for each number of bins','to the same data, narrow bins',[(R,'grows with log n','even with the best number of bins'),(R,'the same','as good as the truth’s pick'),(R,'the same','with a generalized AIC')]),
]
cols=[('The truth','“hindsight”, an oracle'),('A smooth estimate of f','the pilot'),('The fit to the same data','plus a penalty or AIC')]
H=y0+len(rows)*(rh+g)+136
o=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" fill="#222"><rect width="{W}" height="{H}" fill="#fff"/>']
def t(x,y,s,z=15,w=400,c='#222',a='start'):o.append(f'<text x="{x}" y="{y}" font-size="{z}" font-weight="{w}" fill="{c}" text-anchor="{a}">{s}</text>')
t(24,42,'Where does a histogram’s loss come from?',26,700)
t(24,70,'It goes bad when the fit to the data gets to choose among many cuts, whether it proposes them or picks them.',16,400,'#555')
t(24,152,'Who proposes the cuts?  ↓',16,700)
t(x0,112,'Who picks among them?  →',16,700)
for j,(a,b) in enumerate(cols):
    x=x0+j*(cw+g); t(x+cw/2,152,a,16,700,a='middle'); t(x+cw/2,173,b,14,400,'#555','middle')
for i,(a,b,cs) in enumerate(rows):
    y=y0+i*(rh+g)
    t(24,y+38,a,16,700); t(24,y+59,b,14,400,'#555')
    for j,(k,v,s) in enumerate(cs):
        x=x0+j*(cw+g); o.append(f'<rect x="{x}" y="{y}" width="{cw}" height="{rh}" rx="8" fill="{k[0]}"/>')
        if v: t(x+cw/2,y+40,v,21,700,k[1],'middle'); t(x+cw/2,y+63,s,14,400,'#444','middle')
        else: t(x+cw/2,y+48,'not studied',14,400,'#666','middle')
y=y0+len(rows)*(rh+g)+26
for i,(k,s) in enumerate([(G,'at or near the oracle'),(A,'a constant factor worse'),(R,'worse by a growing factor')]):
    x=x0+i*(cw+g); o.append(f'<rect x="{x}" y="{y-13}" width="16" height="16" rx="3" fill="{k[0]}" stroke="{k[1]}"/>'); t(x+24,y,s,14)
t(24,y+38,'Loss divided by n^(-2/3) ∫(f|f′|)^(2/3), for densities where equal bins are as good as Kogure’s. 0.22 and 0.29 are simulated, 0.83 is exact.',14,400,'#555')
t(24,y+60,'“Narrow” and “small”: a least width far below n^(-1/3). With a least width of that order, the red cells become a constant factor worse instead.',14,400,'#555')
t(24,y+82,'Outside the grid: the taut string has 0.66 with nothing to tune. It is one rule, not a proposal and a pick.',14,400,'#555')
o.append('</svg>');open('map.svg','w').write('\n'.join(o))
