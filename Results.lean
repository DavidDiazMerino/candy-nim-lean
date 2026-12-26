import Bounds
import Routes
namespace Candy

theorem lower {f u v w s} (r : Run f u v w s) (t : Thin u v w) : F u v ≤ s := by
  induction r with
  | done => exact Nat.le_refl 0
  | swap _ ih =>
    unfold F
    rw [(invariants (cb _) (cb _)).1, Nat.max_comm]
    exact ih (by unfold Thin at *; omega)
  | flip r ih =>
    obtain ⟨a,b,_⟩ := parts r.balanced (by unfold Thin at *; omega)
    unfold F
    rw [← a, ← (invariants (cb _) (cb _)).2.1, ← b]
    exact ih (by unfold Thin at *; omega)
  | turn h g e l _ _ ih =>
    have i := ih (by unfold Thin at *; omega)
    have z := charge h g e l t
    omega

theorem optimal31 (n : Nat) :
    Run true 31 (32*(n+1)) (32*(n+1)+31) (n+14) := by
  induction n with
  | zero => exact route31
  | succ n ih =>
    have z := extend (k:=5) (m:=n+1) ih
    rw [show 1+(n+14) = n.succ+14 by omega] at z
    exact z

theorem bound31 (n s : Nat) (r : Run false 31 (32*(n+1)) (32*(n+1)+31) s) :
    n+14 ≤ s := by
  have b := lower r (.inl (by decide))
  have c : clip (32*(n+1)) = 32 := by unfold clip; split <;> omega
  have d : extra (32*(n+1)) = n := by unfold extra; omega
  unfold F at b
  rw [c,d,show extra 31 = 0 by rfl, Nat.zero_max,show p (clip 31) 32 = 14 by decide] at b
  omega

-- V = total minus twice Windsor's share.
def Exact (a b c value : Nat) : Prop :=
  ∃ s, Run true a b c s ∧ (∀ t, Run false a b c t → s ≤ t) ∧ a+b+c = value + 2*s

theorem remark53 (m : Nat) (hm : 1 ≤ m) :
    Exact 31 (32*m) (32*m+31) (62*(m-1)+98) := by
  cases m with
  | zero => omega
  | succ n => exact ⟨n+14, optimal31 n, bound31 n, by omega⟩

theorem better63 (n : Nat) :
    Run true 63 (64*(n+2)) (64*(n+2)+63) (n+19) := by
  induction n with
  | zero => exact route63
  | succ n ih =>
    have z := extend (k:=6) (m:=n+2) ih
    rw [show 1+(n+19) = n.succ+19 by omega] at z
    exact z

-- With n+2 blocks, clause (1) of Definition 4.4 prescribes n+1
-- flip-flops. Here we permit *any* continuation from the resulting triple.
def AfterPrefix (n score : Nat) : Prop :=
  ∃ t, Run false 63 64 127 t ∧ score = n+1+t

theorem fractalCounterexamples (n : Nat) :
    ∃ s, Run true 63 (64*(n+2)) (64*(n+2)+63) s ∧
        ∀ z, AfterPrefix n z → s+2 ≤ z := by
  refine ⟨n+19, better63 n, ?_⟩
  rintro z ⟨t,r,eq⟩
  have b := finite_lower r (by decide) (by decide) (by decide)
  rw [show p 63 64 = 20 by decide] at b
  omega

#print axioms unique_reply
#print axioms remark53
#print axioms fractalCounterexamples
end Candy
