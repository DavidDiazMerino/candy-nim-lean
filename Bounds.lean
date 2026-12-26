import Table
import Game
namespace Candy
theorem invariants {u v : Nat} (a : u < 128) (b : v < 128) :
    p u v = p v u ∧ p u v = p u (u ^^^ v) ∧
    ∀ x < v, u ^^^ x < u ^^^ v → p u v + x ≤ p u x + v := by
  have t := getN (checked u a) v b
  simp only [localCheck, Bool.and_eq_true, beq_iff_eq] at t
  refine ⟨t.1.1,t.1.2,?_⟩
  intro x hx h
  have hh := getN t.2 x hx
  simp [Nat.not_le.mpr h] at hh
  exact hh

theorem finite_lower {f u v w s} (r : Run f u v w s)
    (a : u < 128) (b : v < 128) (c : w < 128) : p u v ≤ s := by
  induction r with
  | done => exact Nat.le_refl 0
  | swap _ ih => rw [(invariants a b).1]; exact ih b a c
  | flip r ih => rw [← r.balanced, ← (invariants a c).2.1]; exact ih a c b
  | @turn u v w x y s h g e l _ _ ih =>
    have t := (invariants a b).2.2 x e (by rw [h,g]; exact l)
    have z := ih a (by omega) (by omega)
    omega

def clip (a : Nat) := (if a < 32 then 0 else 32) + a%32
def extra (a : Nat) := a/32 - 1
def F (a b : Nat) := p (clip a) (clip b) + max (extra a) (extra b)
def Thin (u v w : Nat) := u < 32 ∨ v < 32 ∨ w < 32
theorem cb (u : Nat) : clip u < 128 := by unfold clip; split <;> omega
theorem decom (u : Nat) : u = clip u + 32*extra u := by
  unfold clip extra; split <;> omega

theorem parts {u v w : Nat} (h : u ^^^ v = w) (t : Thin u v w) :
    clip u ^^^ clip v = clip w ∧ max (extra u) (extra v) = max (extra u) (extra w) ∧
    (32 ≤ u → extra v ≤ extra u) := by
  have d : u/32 ^^^ v/32 = w/32 := by rw [← h]; exact Nat.xor_div_two_pow (n:=5) |>.symm
  have m : u%32 ^^^ v%32 = w%32 := by rw [← h]; exact Nat.xor_mod_two_pow (n:=5) |>.symm
  have cases : (u < 32 ∧ v/32 = w/32) ∨ (v < 32 ∧ u/32 = w/32) ∨
      (w < 32 ∧ u/32 = v/32) := by
    rcases t with a|a|a
    · rw [Nat.div_eq_of_lt a, Nat.zero_xor] at d
      exact .inl ⟨a,d⟩
    · rw [Nat.div_eq_of_lt a, Nat.xor_zero] at d
      exact .inr (.inl ⟨a,d⟩)
    · rw [Nat.div_eq_of_lt a] at d
      have hh := cancel (u/32) (v/32)
      rw [d, Nat.xor_zero] at hh
      exact .inr (.inr ⟨a,hh⟩)
  have r (z : Nat) : clip z % 32 = z % 32 := by unfold clip; split <;> omega
  have q (z : Nat) : clip z / 32 = if z < 32 then 0 else 1 := by
    unfold clip; split <;> omega
  have dv : (clip u ^^^ clip v) / 32 = clip w / 32 := by
    rw [show (clip u ^^^ clip v) / 32 = clip u/32 ^^^ clip v/32 from
      Nat.xor_div_two_pow (n:=5), q, q, q]
    split <;> split <;> split <;> first | rfl | omega
  have md : (clip u ^^^ clip v) % 32 = clip w % 32 := by
    rw [show (clip u ^^^ clip v) % 32 = clip u%32 ^^^ clip v%32 from
      Nat.xor_mod_two_pow (n:=5), r, r, r, m]
  unfold extra
  omega

theorem charge {u v w x y : Nat} (h : u ^^^ v = w) (g : u ^^^ x = y)
    (e : x < v) (l : y < w) (t : Thin u v w) : F u v + x ≤ F u x + v := by
  have t' : Thin u x y := by unfold Thin at *; omega
  obtain ⟨h1,_,_⟩ := parts h t
  obtain ⟨h2,_,_⟩ := parts g t'
  have hvd := decom v
  have hxd := decom x
  have mono : extra x ≤ extra v := by unfold extra; omega
  unfold F
  have fixed : 32 ≤ u → extra v = extra x ∧ extra w = extra y := by
    intro hu
    have d : u/32 ^^^ v/32 = w/32 := by rw [← h]; exact Nat.xor_div_two_pow (n:=5) |>.symm
    have d' : u/32 ^^^ x/32 = y/32 := by rw [← g]; exact Nat.xor_div_two_pow (n:=5) |>.symm
    rcases t with a|a|a
    · omega
    · rw [Nat.div_eq_of_lt a, Nat.xor_zero] at d
      rw [Nat.div_eq_of_lt (show x < 32 by omega), Nat.xor_zero] at d'
      unfold extra; omega
    · rw [Nat.div_eq_of_lt a] at d
      rw [Nat.div_eq_of_lt (show y < 32 by omega)] at d'
      have z := cancel (u/32) (v/32)
      have z' := cancel (u/32) (x/32)
      rw [d, Nat.xor_zero] at z
      rw [d', Nat.xor_zero] at z'
      unfold extra; omega
  by_cases eq : extra v = extra x
  · have ew : extra w = extra y := by
      have p1 := (parts h t).2.1
      have p2 := (parts g t').2.1
      by_cases a : u < 32
      · have : extra u = 0 := by unfold extra; omega
        omega
      · exact (fixed (by omega)).2
    have hw := decom w
    have hy := decom y
    have k := (invariants (cb u) (cb v)).2.2 (clip x) (by omega) (by rw [h1,h2]; omega)
    omega
  · have small : u < 32 := by omega
    have cu : clip u = u := by unfold clip; split <;> omega
    have eu : extra u = 0 := by unfold extra; omega
    have cv : 32 ≤ clip v ∧ clip v < 64 := by
      unfold extra at *; unfold clip; split <;> omega
    by_cases xl : x < 32
    · have cx : clip x = x := by unfold clip; split <;> omega
      have ww : 32 ≤ clip w := by
        have z := (parts h t).2.1
        unfold extra at *; unfold clip; split <;> omega
      have yy : clip y < 32 := by
        have d : u/32 ^^^ x/32 = y/32 := by rw [← g]; exact Nat.xor_div_two_pow (n:=5) |>.symm
        rw [Nat.div_eq_of_lt xl, Nat.div_eq_of_lt small, Nat.xor_zero] at d
        unfold clip; split <;> omega
      have k := (invariants (cb u) (cb v)).2.2 (clip x) (by omega) (by rw [h1,h2]; omega)
      omega
    · have cx : 32 ≤ clip x ∧ clip x < 64 := by unfold clip; split <;> omega
      have k := getN (getN (getN cross_ok u small) (clip v-32) (by omega)) (clip x-32) (by omega)
      simp only [decide_eq_true_eq, show 32+(clip v-32) = clip v by omega,
        show 32+(clip x-32) = clip x by omega] at k
      rw [cu]
      omega
end Candy
