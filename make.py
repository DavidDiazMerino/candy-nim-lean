from dp import W
from pathlib import Path
N=128
def row(i):
 return sum(W(tuple(sorted((i,j,i^j)))) << (8*j) for j in range(N))
s="""import Std
namespace Candy
def row : Nat → Nat
""" + ''.join(f'  | {i} => 0x{row(i):x}\n' for i in range(N)) + """  | _ => 0
def p (u v : Nat) := (row u >>> (8*v)) % 256

def allN (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allN f n

theorem getN {f : Nat → Bool} {n : Nat} (h : allN f n = true)
    (i : Nat) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allN, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

def localCheck (u v : Nat) : Bool :=
  (p u v == p v u) && (p u v == p u (u ^^^ v)) &&
  allN (fun x => decide ((u ^^^ v) ≤ (u ^^^ x)) ||
                  decide (p u v + x ≤ p u x + v)) v

def test (u : Nat) := allN (localCheck u) 128
set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""
Path('Table.lean').write_text(s)
s+="""
def cross (u : Nat) := allN (fun i => allN (fun j =>
  decide (p u (32+i) + j ≤ p u (32+j) + 31+i)) 32) 32
theorem cross_ok : allN cross 32 = true := by decide +kernel
"""
for i in range(0,128,8):
 s+=f'theorem block{i} : allN (fun j => test ({i}+j)) 8 = true := by decide +kernel\n'
s+='theorem checked (u : Nat) (hu : u < 128) : test u = true := by\n'
for i in range(0,128,8):
 s+=f'  by_cases h{i} : u < {i+8}\n  · have hh := getN block{i} (u-{i}) (by omega)\n    change test ({i} + (u - {i})) = true at hh\n    rwa [show {i} + (u-{i}) = u by omega] at hh\n'
s+='  omega\nend Candy\n'
Path('Table.lean').write_text(s)
