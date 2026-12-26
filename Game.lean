import Std
namespace Candy
-- A complete play from an xor-zero triple. The score counts Windsor's candies.
-- With forced=true, every recorded reply must also be the only winning reply.
inductive Run (forced : Bool) : Nat → Nat → Nat → Nat → Prop
| done : Run forced 0 0 0 0
| swap {u v w s} : Run forced u v w s → Run forced v u w s
| flip {u v w s} : Run forced u v w s → Run forced u w v s
| turn {u v w x y s} :
    u ^^^ v = w → u ^^^ x = y → x < v → y < w →
    (forced = true → u ≤ v ^^^ y) →
    Run forced u x y s → Run forced u v w (v - x + s)

theorem cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem unique_reply {u v w x y : Nat} (h : u ^^^ v = w) (g : u ^^^ x = y)
    (hx : x < v) (hy : y < w) (hu : u ≤ v ^^^ y) :
    (x < v ∧ u ^^^ x = y) ∧
    (∀ z < u, z ^^^ v ≠ y) ∧ (∀ z < v, u ^^^ z = y → z = x) ∧
    (∀ z < y, u ^^^ v ≠ z) := by
  refine ⟨⟨hx,g⟩, ?_, ?_, ?_⟩
  · intro z hz e
    rw [← e, Nat.xor_comm z, cancel] at hu
    omega
  · intro z _ e
    rw [← cancel u z, e, ← g, cancel]
  · intro z hz
    omega

theorem Run.balanced {f u v w s} (r : Run f u v w s) : u ^^^ v = w := by
  induction r with
  | done => rfl
  | swap _ ih => rw [Nat.xor_comm, ih]
  | flip _ ih => rw [← ih, cancel]
  | turn h _ _ _ _ _ _ => exact h

theorem Run.forget {u v w s} (r : Run true u v w s) : Run false u v w s := by
  induction r with
  | done => exact .done
  | swap _ ih => exact .swap ih
  | flip _ ih => exact .flip ih
  | turn h g e l _ _ ih => exact .turn h g e l (by simp) ih

theorem xorLow {a b k : Nat} (ha : a < 2^k) :
    a ^^^ (2^k * b) = 2^k * b + a := by
  have div : (a ^^^ (2^k * b)) / 2^k = b := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt ha, Nat.zero_xor,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
  have rem : (a ^^^ (2^k * b)) % 2^k = a := by
    rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt ha, Nat.mul_mod_right, Nat.xor_zero]
  have h := Nat.mod_add_div (a ^^^ (2^k * b)) (2^k)
  rw [div, rem, Nat.add_comm] at h
  exact h.symm

-- One flip-flop round. The extra pile is one below a power of two.
theorem extend {k m s : Nat}
    (r : Run true (2^k-1) (2^k*m) (2^k*m + (2^k-1)) s) :
    Run true (2^k-1) (2^k*(m+1)) (2^k*(m+1) + (2^k-1)) (1+s) := by
  have hp := Nat.two_pow_pos k
  have ha : 2^k-1 < 2^k := by omega
  have e := xorLow (b:=m) ha
  have h : 2^k-1 ≤ (2^k*(m+1)) ^^^ (2^k*m) := by
    have d : ((2^k*(m+1)) ^^^ (2^k*m)) / 2^k ≠ 0 := by
      rw [Nat.xor_div_two_pow, Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]
      intro t
      have z := cancel (m+1) m
      rw [t,Nat.xor_zero] at z
      omega
    by_cases q : ((2^k*(m+1)) ^^^ (2^k*m)) < 2^k
    · exact False.elim (d (Nat.div_eq_of_lt q))
    · omega
  have g : (2^k-1) ^^^ (2^k*m+(2^k-1)) = 2^k*m := by rw [← e, cancel]
  have hv : 2^k*m+(2^k-1) < 2^k*(m+1) := by rw [Nat.mul_succ]; omega
  have t := Run.turn (xorLow (b:=m+1) ha) g hv (by omega) (fun _ => h) r.flip
  rw [show 2^k*(m+1) - (2^k*m+(2^k-1)) = 1 by rw [Nat.mul_succ]; omega] at t
  exact t
end Candy
