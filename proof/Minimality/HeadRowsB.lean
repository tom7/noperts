module

public import Minimality.HeadRowsC0234
public import Minimality.HeadOB1Leaf

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.HeadRowsB

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE Minimality.HeadRowsC0234 Minimality.HeadOB1Leaf

/-! ## Item (1): C0234c, rho = (p, W, 0), sigma = x3 - x2 -/

theorem sigma3c_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) :
    (Y 3 - Y 2) ∈ closure (convSet (y0234 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have ha2 : 0 < dA2 Y := H.a2
  refine sigma_helper H hq₀ _ ?_ ?_ ?_ ?_
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 3 - Y 2]).det = 0 := by chk
    exact h.ge
  · have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 3 - Y 2]).det = 0 := by chk
    exact h.ge
  · have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 3 - Y 2]).det = t * dA2 Y := by chk
    rw [h]; exact (mul_pos H.ht ha2).le
  · have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 3 - Y 2]).det = t * dA2 Y := by chk
    rw [h]; exact (mul_pos H.ht ha2).le

/-- Row (1): conv-pair on the cycle `(x0, x2, x3, x4)`, rho = (p, W, 0), sigma = x3 - x2.
Same hypotheses as `c0234a_of_not_rupert`. -/
theorem c0234c_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 2)) ⬝ᵥ ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] := by
  obtain ⟨hq₀, hρ⟩ := rho3_mem H hW hr hAW hLam h31 h35 h45
  have hσ := sigma3c_mem H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0234 Y)
    (y_inj H) (Finset.univ.image Y) y_mem hρ hσ hlt)

/-! ## Item (2): C2536, rho = (0, -e1, e1 - e2), sigma = x6 - x2 -/

def eD (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  (Matrix.of ![Y 6 - Y 4, Y k - Y 4, Y 6 - Y 3]).det
def cD6 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det

def y2536 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 2, Y 5, Y 3, Y 6]

lemma y2536_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y2536 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4 i
  have hj := zc4 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y2536] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y2536_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, y2536 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

set_option hygiene false in
macro "chk2" : tactic => `(tactic| (
  simp only [eD, cD6, dA2, dA6, dB2, dB5, dg, dH0, dH4, dH5, dE0, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2,
    H.hY6]
  try simp only [e30, e31, e32]
  ring))

lemma sigma_helper2536 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y2536 Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, σ]).det)
    (h1 : 0 ≤ (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, σ]).det)
    (h2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, σ]).det)
    (h3 : 0 ≤ (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, σ]).det) :
    σ ∈ closure (convSet (y2536 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y2536_inj H) y2536_mem hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · dsimp [omega]; exact h0
  · dsimp [omega]; exact h1
  · dsimp [omega]; exact h2
  · dsimp [omega]; exact h3

set_option maxHeartbeats 4000000 in
theorem rho2536_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hA : eD Y 1 < eD Y 2) (hB : Y 4 0 < Y 3 0)
    (hC : -cD6 Y * eD Y 1 < (Y 5 0 + Y 5 1 - 1) * eD Y 2)
    (hD : 0 < Y 3 0 * eD Y 5 + (Y 5 0 - Y 3 0) * eD Y 2)
    (hE : 0 < Y 4 0 * eD Y 5 + (Y 5 0 - Y 4 0) * eD Y 2) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y2536 Y)) ∧
      (![0, -eD Y 1, eD Y 1 - eD Y 2] : Fin 3 → ℝ) ∈
        closure (cellSet (Finset.univ.image Y) (y2536 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have he0 : 0 < eD Y 0 := H.e0
  have he1 : 0 < eD Y 1 := H.e1
  have he2 : 0 < eD Y 2 := H.e2
  have he5 : 0 < eD Y 5 := H.e5
  have ha6 : 0 < dA6 Y := H.a6
  have hF : 0 < Y 3 0 * eD Y 5 + (Y 5 0 - Y 3 0) * eD Y 1 := by
    rcases le_total (Y 3 0) (Y 5 0) with h | h
    · nlinarith [mul_pos H.p30 he5, mul_nonneg (sub_nonneg.2 h) he1.le]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_pos.2 hA).le]
  refine mem_closure_cellSet_dir (d := ![-1, 0, 1]) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- edge 25
    have h : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        (Y 5 0 + Y 5 1 - 1) * eD Y 2 - -cD6 Y * eD Y 1 := by chk2
    exact Or.inl (lt_of_lt_of_eq (by linarith) h.symm)
  · have h : (Matrix.of ![Y 5 - Y 2, Y 1 - Y 2, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 5 0 * (eD Y 2 - eD Y 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.p50 (sub_pos.2 hA)) h.symm)
  · have h : (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 3 0 * eD Y 5 + (Y 5 0 - Y 3 0) * eD Y 2 := by chk2
    exact Or.inl (lt_of_lt_of_eq hD h.symm)
  · have h : (Matrix.of ![Y 5 - Y 2, Y 4 - Y 2, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 4 0 * eD Y 5 + (Y 5 0 - Y 4 0) * eD Y 2 := by chk2
    exact Or.inl (lt_of_lt_of_eq hE h.symm)
  · have h : (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 5 0 * eD Y 2 := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.p50 he2) h.symm)
  · -- edge 53
    have h : (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        s * dA6 Y * (Y 3 0 - Y 4 0) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos H.hs ha6) (sub_pos.2 hB)) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 3 0 * eD Y 5 + (Y 5 0 - Y 3 0) * eD Y 1 := by chk2
    exact Or.inl (lt_of_lt_of_eq hF h.symm)
  · have h : (Matrix.of ![Y 3 - Y 5, Y 2 - Y 5, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 3 0 * eD Y 5 + (Y 5 0 - Y 3 0) * eD Y 2 := by chk2
    exact Or.inl (lt_of_lt_of_eq hD h.symm)
  · have h : (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        eD Y 5 * (Y 3 0 - Y 4 0) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos he5 (sub_pos.2 hB)) h.symm)
  · have h : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 3 0 * eD Y 5 := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.p30 he5) h.symm)
  · -- edge 36
    have h : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 3 0 * eD Y 0 := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.p30 he0) h.symm)
  · have h : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 3 0 * eD Y 1 := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.p30 he1) h.symm)
  · have h : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 3 0 * eD Y 2 := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.p30 he2) h.symm)
  · have h0 : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det = 0 := by chk2
    have h : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![-1, 0, 1]]).det = eD Y 0 := by chk2
    exact Or.inr ⟨h0, lt_of_lt_of_eq he0 h.symm⟩
  · have h : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 3 0 * eD Y 5 := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.p30 he5) h.symm)
  · -- edge 62
    have h : (Matrix.of ![Y 2 - Y 6, Y 0 - Y 6, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        eD Y 2 := by chk2
    exact Or.inl (lt_of_lt_of_eq he2 h.symm)
  · have h0 : (Matrix.of ![Y 2 - Y 6, Y 1 - Y 6, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det = 0 := by chk2
    have h : (Matrix.of ![Y 2 - Y 6, Y 1 - Y 6, ![-1, 0, 1]]).det = 1 := by chk2
    exact Or.inr ⟨h0, lt_of_lt_of_eq one_pos h.symm⟩
  · have h : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 3 0 * eD Y 2 := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.p30 he2) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 6, Y 4 - Y 6, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 4 0 * eD Y 2 := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.p40 he2) h.symm)
  · have h : (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, ![0, -eD Y 1, eD Y 1 - eD Y 2]]).det =
        Y 5 0 * eD Y 2 := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos H.p50 he2) h.symm)

theorem sigma2536_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y2536 Y)) :
    (Y 6 - Y 2) ∈ closure (convSet (y2536 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hf6 := H.f6
  refine sigma_helper2536 H hq₀ _ ?_ ?_ ?_ ?_
  · have h : (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 6 - Y 2]).det =
        (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det * (-1) := by chk2
    rw [h]; exact hf6.le
  · have h : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, Y 6 - Y 2]).det =
        (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det * (-1) := by chk2
    rw [h]; exact hf6.le
  · have h : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, Y 6 - Y 2]).det = 0 := by chk2
    exact h.ge
  · have h : (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, Y 6 - Y 2]).det = 0 := by chk2
    exact h.ge

/-- Row (2): conv-pair on the cycle `(x2, x5, x3, x6)`. -/
theorem c2536_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hA : eD Y 1 < eD Y 2) (hB : Y 4 0 < Y 3 0)
    (hC : -cD6 Y * eD Y 1 < (Y 5 0 + Y 5 1 - 1) * eD Y 2)
    (hD : 0 < Y 3 0 * eD Y 5 + (Y 5 0 - Y 3 0) * eD Y 2)
    (hE : 0 < Y 4 0 * eD Y 5 + (Y 5 0 - Y 4 0) * eD Y 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE' : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 2)) ⬝ᵥ ![0, -eD Y 1, eD Y 1 - eD Y 2] := by
  obtain ⟨hq₀, hρ⟩ := rho2536_mem H hA hB hC hD hE
  have hσ := sigma2536_mem H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE' (y2536 Y)
    (y2536_inj H) (Finset.univ.image Y) y2536_mem hρ hσ hlt)

/-! ## Satisfiability for (2) -/

noncomputable def Yb : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![573993913199/500000000000, 12871799343/20000000000, 1245905786223/1000000000000],
    ![176177/200000, 27873/1000000, 21627/25000],
    ![587533/500000, 181357/500000, 109851/1000000], ![0, 0, 1]]

lemma facts_b : Facts Yb (306719/250000) (1680093/1000000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [Yb] <;> norm_num)
  | (simp [Yb, Matrix.det_fin_three]; try norm_num)

lemma hyps2_b :
    eD Yb 1 < eD Yb 2 ∧ Yb 4 0 < Yb 3 0 ∧
    -cD6 Yb * eD Yb 1 < (Yb 5 0 + Yb 5 1 - 1) * eD Yb 2 ∧
    0 < Yb 3 0 * eD Yb 5 + (Yb 5 0 - Yb 3 0) * eD Yb 2 ∧
    0 < Yb 4 0 * eD Yb 5 + (Yb 5 0 - Yb 4 0) * eD Yb 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [Yb, eD, cD6, Matrix.det_fin_three] <;> norm_num

/-! ## Item (3): head leaf from rows (1) and c0234b + OB1 signs (row a not needed) -/

lemma coreE (a b c p q r g00 g11 g01 g02 g12 lam : ℝ)
    (hRb : 0 ≤ (a + c - 1) * (p - a) * g00 + ((a + c - 1) * (q - b) + b * (p - a)) * g01
      + b * (q - b) * g11 + (a + c - 1) * (r - c) * g02 + b * (r - c) * g12)
    (hRc : 0 ≤ p ^ 2 * g00 + p * ((q + r - 1) + (q - 1)) * g01 + (q + r - 1) * (q - 1) * g11
      + p * r * g02 + (q + r - 1) * r * g12)
    (hlam : 0 ≤ lam)
    (L1 : lam * p ^ 2 ≤ (a + c - 1) * (a - p))
    (L2 : b * (q - b) ≤ lam * (q + r - 1) * (1 - q))
    (L3a : (a + c - 1) * (c - r) ≤ lam * p * r)
    (L3b : b * (c - r) ≤ lam * (q + r - 1) * r)
    (L4 : 0 ≤ (a + c - 1) * (q - b) + b * (p - a) + lam * p * ((q + r - 1) + (q - 1)))
    (Ls : 0 < (a + c - 1) * (a - p) - lam * p ^ 2 ∨
          0 < lam * (q + r - 1) * (1 - q) - b * (q - b))
    (n01 : g01 ≤ 0) (n02 : g02 ≤ 0) (n12 : g12 ≤ 0) (hg00 : 0 < g00) (hg11 : 0 < g11) : False := by
  have t1 := mul_nonneg (sub_nonneg.2 L1) hg00.le
  have t2 := mul_nonneg (sub_nonneg.2 L2) hg11.le
  have t3 := mul_nonneg (sub_nonneg.2 L3a) (neg_nonneg.2 n02)
  have t4 := mul_nonneg (sub_nonneg.2 L3b) (neg_nonneg.2 n12)
  have t5 := mul_nonneg L4 (neg_nonneg.2 n01)
  have t6 := mul_nonneg hlam hRc
  have hs : 0 < ((a + c - 1) * (a - p) - lam * p ^ 2) * g00 +
      (lam * (q + r - 1) * (1 - q) - b * (q - b)) * g11 := by
    rcases Ls with h | h
    · nlinarith [mul_pos h hg00, mul_nonneg (sub_nonneg.2 L2) hg11.le]
    · nlinarith [mul_pos h hg11, mul_nonneg (sub_nonneg.2 L1) hg00.le]
  nlinarith

lemma rowc_eq {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, G i j = G j i) :
    (G *ᵥ (Y 3 - Y 2)) ⬝ᵥ ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] =
      Y 3 0 ^ 2 * G 0 0 + Y 3 0 * ((Y 3 1 + Y 3 2 - 1) + (Y 3 1 - 1)) * G 0 1
      + (Y 3 1 + Y 3 2 - 1) * (Y 3 1 - 1) * G 1 1 + Y 3 0 * Y 3 2 * G 0 2
      + (Y 3 1 + Y 3 2 - 1) * Y 3 2 * G 1 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, H.hY2, hs 1 0, hs 2 0, hs 2 1]
  ring

/-- Head leaf (3): rows c0234b and c0234c (no row a), OB1 signs, one multiplier `lam`. -/
theorem head_ob1_rupert_E {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1) (hc : 1 < Y 4 2)
    (h42 : Y 4 2 * dg Y < Y 3 2 * (-dB2 Y))
    (h52 : Y 5 2 * dg Y < Y 3 2 * ((-dB2 Y) - (-dB5 Y)))
    (h41 : 0 < Y 4 2 * dE0 Y + Y 4 1 * (Y 3 2 - Y 4 2))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (L1 : lam * Y 3 0 ^ 2 ≤ (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0))
    (L2 : Y 4 1 * (Y 3 1 - Y 4 1) ≤ lam * (Y 3 1 + Y 3 2 - 1) * (1 - Y 3 1))
    (L3a : (Y 4 0 + Y 4 2 - 1) * (Y 4 2 - Y 3 2) ≤ lam * Y 3 0 * Y 3 2)
    (L3b : Y 4 1 * (Y 4 2 - Y 3 2) ≤ lam * (Y 3 1 + Y 3 2 - 1) * Y 3 2)
    (L4 : 0 ≤ (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) + Y 4 1 * (Y 3 0 - Y 4 0)
      + lam * Y 3 0 * ((Y 3 1 + Y 3 2 - 1) + (Y 3 1 - 1)))
    (Ls : 0 < (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) - lam * Y 3 0 ^ 2 ∨
          0 < lam * (Y 3 1 + Y 3 2 - 1) * (1 - Y 3 1) - Y 4 1 * (Y 3 1 - Y 4 1))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  have rc := c0234c_of_not_rupert H hW hr hAW hLam h31 h35 h45 E hE hnot
  have rb := c0234b_of_not_rupert H hA4 hc hAW h42 h52 h41 E hE hnot
  have hs := gram_symm239 E
  rw [rowc_eq H _ hs] at rc
  rw [rowb_eq _ hs] at rb
  exact coreE _ _ _ _ _ _ _ _ _ _ _ lam rb rc hlam L1 L2 L3a L3b L4 Ls o01 o02 o12
    (gram_diag_pos E hE 0) (gram_diag_pos E hE 1)

/-! ## Satisfiability for (3) (and (1)): head shape s208headM16_004885, lam = 1/10 -/

noncomputable def Yc : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![1217986291929/1000000000000, 108206633563/125000000000, 663461143681/250000000000],
    ![1355281/1000000, 1257/125000, 1047411/1000000],
    ![29607/62500, 48443/62500, 297007/1000000], ![0, 0, 1]]

lemma facts_c : Facts Yc (2225209/1000000) (43519/40000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [Yc] <;> norm_num)
  | (simp [Yc, Matrix.det_fin_three]; try norm_num)

lemma hyps_c :
    0 < Yc 3 1 + Yc 3 2 - 1 ∧ 1 < Yc 3 2 ∧
    Yc 4 1 * Yc 3 0 < (Yc 4 0 + Yc 4 2 - 1) * (Yc 3 1 + Yc 3 2 - 1) ∧
    0 < (1 - Yc 3 2) * dA2 Yc + Yc 3 2 * dA6 Yc ∧
    0 < (Yc 4 2 - Yc 3 2) * Yc 3 0 + Yc 3 2 * dH4 Yc ∧
    0 < (Yc 4 2 - Yc 3 2) * dH5 Yc + dH4 Yc * (Yc 3 2 - Yc 5 2) ∧
    Yc 5 2 * (dH0 Yc - dH4 Yc) < Yc 4 2 * (dH0 Yc - dH5 Yc) ∧
    0 < Yc 4 0 + Yc 4 2 - 1 ∧ 1 < Yc 4 2 ∧
    Yc 4 2 * dg Yc < Yc 3 2 * (-dB2 Yc) ∧
    Yc 5 2 * dg Yc < Yc 3 2 * ((-dB2 Yc) - (-dB5 Yc)) ∧
    0 < Yc 4 2 * dE0 Yc + Yc 4 1 * (Yc 3 2 - Yc 4 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [Yc, dA2, dA6, dH0, dH4, dH5, dg, dB2, dB5, dE0, Matrix.det_fin_three] <;> norm_num

lemma lam_c (lam : ℝ) (hl : lam = 1/10) :
    0 ≤ lam ∧
    lam * Yc 3 0 ^ 2 ≤ (Yc 4 0 + Yc 4 2 - 1) * (Yc 4 0 - Yc 3 0) ∧
    Yc 4 1 * (Yc 3 1 - Yc 4 1) ≤ lam * (Yc 3 1 + Yc 3 2 - 1) * (1 - Yc 3 1) ∧
    (Yc 4 0 + Yc 4 2 - 1) * (Yc 4 2 - Yc 3 2) ≤ lam * Yc 3 0 * Yc 3 2 ∧
    Yc 4 1 * (Yc 4 2 - Yc 3 2) ≤ lam * (Yc 3 1 + Yc 3 2 - 1) * Yc 3 2 ∧
    0 ≤ (Yc 4 0 + Yc 4 2 - 1) * (Yc 3 1 - Yc 4 1) + Yc 4 1 * (Yc 3 0 - Yc 4 0)
      + lam * Yc 3 0 * ((Yc 3 1 + Yc 3 2 - 1) + (Yc 3 1 - 1)) ∧
    (0 < (Yc 4 0 + Yc 4 2 - 1) * (Yc 4 0 - Yc 3 0) - lam * Yc 3 0 ^ 2 ∨
     0 < lam * (Yc 3 1 + Yc 3 2 - 1) * (1 - Yc 3 1) - Yc 4 1 * (Yc 3 1 - Yc 4 1)) := by
  subst hl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> simp [Yc] <;> norm_num

end Minimality.HeadRowsB
