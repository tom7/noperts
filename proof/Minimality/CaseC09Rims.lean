module

public import Minimality.CaseC09Cross

@[expose] public section

/-!
# Type 09, acute case (c): Theorem 27.48 in the frame (`FEWER-FACES-PROOFS.md` §27, continued (4))

The pair `P09 = (T1, T2)`:

* `T1 = 0134/046-0`, the edge crossing at `v m1-`, apex `m1-`, view `u = m1- - v`; the rim is the
  5-cycle `(m1-, xa, m2+, xb, m2-)`, the tilt `+e₂` (frame coordinates), `σ = -1`.  Unimodal
  when `g h- k- > A12 t- (1 - s-)`.
* `T2 = 0256/046-6`, the edge crossing at `v m2-`, apex `v`, view `u = m2- - v`; the rim is the
  4-cycle `(v, m1-, xa, m2+)`, the tilt `-e₁`, `σ = -1`.  Unimodal when
  `g h- k- < A12 s- (1 - t-)`.

Under `t- < s-` the two conditions cover everything (`t48_contra`, i.e. the two failure
inequalities sum to `A12 (t- - s-) ≥ 0`), so one of the tests is unimodal:
`Frame09.rupert_of_27_48`.  Then `Frame09.isRupert_caseC` combines this with
`rupert_or_27_48'`.  The special positions (`CaseC09Special`, `isRupert_of_not_special`) and the
sector tests that remove most of them (§34.4.2) are in `Minimality/CaseC09Special.lean` and `CaseC09TS.lean`.
-/

namespace Minimality.CaseC09

open Finset Filter
open scoped RealInnerProductSpace Topology

/-! ### The rim cycles -/

section T48
variable {tp hp tm hm sp kp sm km : ℝ}

end T48

/-! ### The 5-cycle depth condition of `T1` -/

/-- The depth condition of `T1`'s rim: the valley `z 2` below both neighbours, and the chain
`z 3 < z 4 < z 0` (so the top is `z 0` or `z 1`). -/
def Q5t (z : ZMod 5 → ℝ) : Prop :=
  z 2 < z 1 ∧ z 2 < z 3 ∧ z 3 < z 4 ∧ z 4 < z 0

theorem Q5t_open : IsOpen {z : ZMod 5 → ℝ | Q5t z} := by
  have hlt : ∀ i j : ZMod 5, IsOpen {z : ZMod 5 → ℝ | z i < z j} := fun i j =>
    isOpen_lt (continuous_apply i) (continuous_apply j)
  simp only [Q5t, Set.ofPred_and]
  exact (hlt 2 1).inter ((hlt 2 3).inter ((hlt 3 4).inter (hlt 4 0)))

theorem Q5t_smul {z : ZMod 5 → ℝ} {a : ℝ} (ha : 0 < a) (h : Q5t z) : Q5t fun i => a * z i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨mul_lt_mul_of_pos_left h1 ha, mul_lt_mul_of_pos_left h2 ha,
    mul_lt_mul_of_pos_left h3 ha, mul_lt_mul_of_pos_left h4 ha⟩

theorem Q5t_shift {z : ZMod 5 → ℝ} (a : ℝ) (h : Q5t z) : Q5t fun i => z i + a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Q5t_unimodal {z : ZMod 5 → ℝ} (hinj : Function.Injective z) (h : Q5t z) :
    IsCyclicUnimodal z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨a0, a1, a2, a3, a4⟩ := zmod5_add_one
  obtain ⟨b0, b1, b2, b3, b4⟩ := zmod5_sub_one
  by_cases h5 : z 1 < z 0
  · refine isCyclicUnimodal_of_top (by norm_num) hinj 0 ?_
    intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · left; rw [b1]; exact h5
    · left; rw [b2]; exact h1
    · right; rw [a3]; exact h3
    · right; rw [a4]; exact h4
  · have h6 : z 0 < z 1 := lt_of_le_of_ne (not_lt.mp h5) (fun e => by
      have := hinj e; revert this; decide)
    refine isCyclicUnimodal_of_top (by norm_num) hinj 1 ?_
    intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · right; rw [a0]; exact h6
    · exact absurd rfl hi
    · left; rw [b2]; exact h1
    · right; rw [a3]; exact h3
    · right; rw [a4]; exact h4

namespace Frame09
variable {x : Fin 7 → ℝ³} (F : Frame09 x)

end Frame09

namespace Frame09
variable {x : Fin 7 → ℝ³} (F : Frame09 x)

end Frame09

end Minimality.CaseC09

end
