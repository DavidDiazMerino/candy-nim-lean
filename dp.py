from functools import cache
@cache
def W(t):
 if t[0]==0:return t[1]
 out=10**6
 for u,v,w in (t,t[1:]+t[:1],t[2:]+t[:2]):
  for x in range(v):
   y=u^x
   if y<w:
    out=min(out,min(v-x,w-y)+W(tuple(sorted((u,x,y)))))
 return out
if __name__=="__main__":
 for s in range(1,161):
  a=min((W((a,b,a^b)),a,b) for a in range(min(31,s)+1) for b in range(a,s+1) if b<=a^b and (a|b)==s)
  print(s,*a,32*a[0]-s)
