module

public import Minimality.EdgeTieBridge

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace Minimality.EdgeTieBridge
open Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt

variable {m : ℕ} {S : Fin m → Finset (Fin 7)}

/-- Reading of DESIGN284's "corner `c`, `B` below, `A` above" for an `EdgeInst`: the corner of
`DepthSepZ z I.a I.b` is `I.b`; the arc `b+1..a` lies in one of the sets, the arc `a+1..b-1` in the other
(DepthSepZ allows either orientation: first arc below or first arc above). -/
def InstShape (I : EdgeInst m 7 S) (c : Fin 7) (B A : Finset (Fin 7)) : Prop :=
  I.c I.b = c ∧
  (((∀ s : ℕ, 0 < s → s ≤ (I.a - I.b).val → I.c (I.b + s) ∈ B) ∧
      ∀ s : ℕ, (I.a - I.b).val < s → s < I.k → I.c (I.b + s) ∈ A) ∨
   ((∀ s : ℕ, 0 < s → s ≤ (I.a - I.b).val → I.c (I.b + s) ∈ A) ∧
      ∀ s : ℕ, (I.a - I.b).val < s → s < I.k → I.c (I.b + s) ∈ B))

theorem depthSepZ_of_shape (I : EdgeInst m 7 S) {c : Fin 7} {B A : Finset (Fin 7)}
    (h : InstShape I c B A) (z : Fin 7 → ℝ) (hB : ∀ i ∈ B, z i < z c) (hA : ∀ j ∈ A, z c < z j) :
    DepthSepZ (fun i => z (I.c i)) I.a I.b := by
  obtain ⟨hc, h | h⟩ := h
  · right
    refine ⟨fun s h0 h1 => ?_, fun s h0 h1 => ?_⟩
    · have := hB _ (h.1 s h0 h1); beta_reduce; rw [hc]; exact this
    · have := hA _ (h.2 s h0 h1); simpa [hc] using this
  · left
    refine ⟨fun s h0 h1 => ?_, fun s h0 h1 => ?_⟩
    · have := hA _ (h.1 s h0 h1); simpa [hc] using this
    · have := hB _ (h.2 s h0 h1); simpa [hc] using this

/-- L5.  Instances `I1` = "corner 5, {2} below, {0,4,6} above", `I2` = "corner 2, {5} below,
{0,4,6} above" in `T`; strict facts `{2,5} < {0,4,6}` at the view `u` (as `⟪x j - x i, u⟫ > 0`).
Conclusion = EdgeTieBridge's `hcov` argument.  Ties between z2 and z5 at `u` are allowed: hcov's `w`
is a strict refinement (`z2 ≠ z5`), and one of the two instances is separated. -/
theorem cover34_two {x : Fin 7 → ℝ³} (u : ℝ³) (T : Set (EdgeInst m 7 S))
    (I1 I2 : EdgeInst m 7 S) (h1 : I1 ∈ T) (h2 : I2 ∈ T)
    (s1 : InstShape I1 5 {2} {0, 4, 6}) (s2 : InstShape I2 2 {5} {0, 4, 6})
    (f20 : 0 < ⟪x 0 - x 2, u⟫) (f24 : 0 < ⟪x 4 - x 2, u⟫) (f26 : 0 < ⟪x 6 - x 2, u⟫)
    (f50 : 0 < ⟪x 0 - x 5, u⟫) (f54 : 0 < ⟪x 4 - x 5, u⟫) (f56 : 0 < ⟪x 6 - x 5, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  have n25 : ⟪x 5, w⟫ ≠ ⟪x 2, w⟫ := fun h => hne 2 5 (by decide) (by rw [inner_sub_left, h]; simp)
  rcases lt_or_gt_of_ne n25 with h | h
  · refine ⟨I2, h2, depthSepZ_of_shape I2 s2 (fun v => ⟪x v, w⟫) ?_ ?_⟩
    · intro i hi; simp at hi; subst hi; exact h
    · intro j hj; simp at hj
      rcases hj with rfl | rfl | rfl <;> [exact g _ _ f20; exact g _ _ f24; exact g _ _ f26]
  · refine ⟨I1, h1, depthSepZ_of_shape I1 s1 (fun v => ⟪x v, w⟫) ?_ ?_⟩
    · intro i hi; simp at hi; subst hi; exact h
    · intro j hj; simp at hj
      rcases hj with rfl | rfl | rfl <;> [exact g _ _ f50; exact g _ _ f54; exact g _ _ f56]

/-- L6.  Single instance "corner 6, {1,2} below, {3,4} above" with strict facts
`1 < 6, 2 < 6, 6 < 3, 6 < 4` at `u`. -/
theorem cover53_one {x : Fin 7 → ℝ³} (u : ℝ³) (T : Set (EdgeInst m 7 S))
    (I : EdgeInst m 7 S) (h1 : I ∈ T) (s1 : InstShape I 6 {1, 2} {3, 4})
    (f16 : 0 < ⟪x 6 - x 1, u⟫) (f26 : 0 < ⟪x 6 - x 2, u⟫)
    (f63 : 0 < ⟪x 3 - x 6, u⟫) (f64 : 0 < ⟪x 4 - x 6, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw _
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  refine ⟨I, h1, depthSepZ_of_shape I s1 (fun v => ⟪x v, w⟫) ?_ ?_⟩
  · intro i hi; simp at hi
    rcases hi with rfl | rfl <;> [exact g _ _ f16; exact g _ _ f26]
  · intro j hj; simp at hj
    rcases hj with rfl | rfl <;> [exact g _ _ f63; exact g _ _ f64]

/-! Satisfiability: explicit instances. Rim `![5,2,0,4,6]` (k=5), corner index 0, arc end a=1 gives
"corner 5, {2} below, {0,4,6} above" (first arc below). -/
def instA : EdgeInst 9 7 (fun _ => ∅) where
  k := 5
  hk := by norm_num
  c := ![5, 2, 0, 4, 6]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := ∅
  Dn := ∅
  a := 1
  b := 0

example : InstShape instA 5 {2} {0, 4, 6} := by
  have hv : (instA.a - instA.b).val = 1 := by decide
  refine ⟨rfl, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    obtain rfl : s = 1 := by omega
    decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

example : ∃ z : Fin 7 → ℝ, z 2 < z 0 ∧ z 2 < z 4 ∧ z 2 < z 6 ∧ z 5 < z 0 ∧ z 5 < z 4 ∧ z 5 < z 6 ∧
    z 2 = z 5 := ⟨fun i => if i = 2 ∨ i = 5 then 0 else 1, by norm_num⟩

end Minimality.EdgeTieBridge
