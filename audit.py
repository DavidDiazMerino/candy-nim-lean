"""Independent audit from single moves. Run with ordinary python3 (no -O)."""
from functools import cache
from pathlib import Path
import re
if not __debug__: raise RuntimeError("Enable assertions.")

def moves(t):
    for i,h in enumerate(t):
        for r in range(h):
            yield t[:i]+(r,)+t[i+1:], h-r

def winning(t):
    answers=[]
    for i,h in enumerate(t):
        r=t[(i+1)%3]^t[(i+2)%3]
        if r<h:
            answers.append((t[:i]+(r,)+t[i+1:],h-r))
    return answers

@cache
def solve(t):
    if not any(t):return 0
    best=sum(t)
    for a,_ in moves(t):
        replies=winning(a)
        assert len(replies)==1
        worst=max(take+solve(tuple(sorted(b))) for b,take in replies)
        best=min(best,worst)
    return best

rows=[int(x,16) for x in re.findall(r'=> 0x([a-f0-9]+)',Path('Table.lean').read_text())]
assert len(rows)==128
for u in range(128):
    for v in range(128):
        assert solve(tuple(sorted((u,v,u^v))))==((rows[u]>>(8*v))&255)
print('All 16384 entries equal the independent minimax scores.')
for t in [(31,32,63),(63,64,127),(63,128,191)]:
    w=solve(t)
    print(t,'Windsor',w,'Luca',sum(t)-w,'margin',sum(t)-2*w)
assert solve((63,64,127))==20 and solve((63,128,191))==19
for take in [127,126]:
    a=(63,128,191-take)
    [(b,d)]=winning(a)
    print('Luca takes',take,'forced reply',d,'new state',sorted(b),'optimal total for Windsor',d+solve(tuple(sorted(b))))
for line in Path('routes.txt').read_text().splitlines():
    nums=list(map(int,re.findall('[0-9]+',line)))
    if '→' not in line:
        start=tuple(nums[:3])
        assert solve(start)==nums[3]
        rem=nums[3]
    else:
        u,v,w,uu,x,y,take=nums
        assert tuple(sorted((u,v,w)))==start and uu==u and y<w
        assert winning((u,v,y))==[((u,x,y),take)]
        start=tuple(sorted((u,x,y)))
        rem-=take
        assert solve(start)==rem
assert rem==0 and start==(0,0,0)
print('Both complete move lists checked.')
