from dp import W
from itertools import permutations
from pathlib import Path
def path(t):
 while any(t):
  for u,v,w in permutations(t):
   for x in range(v):
    y=u^x
    if y<w and W(t)==v-x+W(tuple(sorted((u,x,y)))):
     assert u<=v^y
     yield u,v,w,x,y
     t=tuple(sorted((u,x,y)))
     break
   else:continue
   break
  else:raise AssertionError(t)
def proof(t):
 if t==(0,0,0):return 'Run.done'
 u,v,w,x,y=next(path(t))
 e=f'(Run.turn (u:={u}) (v:={v}) (w:={w}) (x:={x}) (y:={y}) rfl rfl (by decide) (by decide) (by decide)\n    {proof((u,x,y))})'
 for ops in ('','s','f','sf','fs','sfs'):
  a,b,c=u,v,w
  p=e
  for op in ops:
   if op=='s':a,b=b,a;p='(Run.swap '+p+')'
   else:b,c=c,b;p='(Run.flip '+p+')'
  if (a,b,c)==t:return p
 raise ValueError
s='import Game\nnamespace Candy\n'
for t in [(31,32,63),(63,128,191)]:
 print(t, W(t))
 s+=f'theorem route{t[0]} : Run true {t[0]} {t[1]} {t[2]} {W(t)} :=\n  {proof(t)}\n'
 for u,v,w,x,y in path(t):print((u,v,w),'→',(u,x,y),v-x)
Path('Routes.lean').write_text(s+'end Candy\n')
