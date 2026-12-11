module

public import Minimality.TailLamPos
public import Minimality.Type24TailCerts
public import Minimality.ResidueRows

@[expose] public section

/-!
# Tail `Lam > 0`, Cell A: Certificates `S_A1` and `S_A3` (`TailLamPosCerts.lean`, HT159)

Formalizes `fable160_REPORT191.md` §3 and §6 for cell A, `Lam > 0`:
* **`sA1_of_not_rupert`** (`A35 --+`, `S_A1 = {1:0<6, 2:0<6 | R1}`):
  Uses the exact identity `(q - 1) * G1 + G2 + R1 = 0` from
  `ρ₁ = (Y 3 - Y 2) + (q - 1) • (Y 6 - Y 2)`, concluding `IsRupert ∨ TieS_A1`.
* **`sA3_of_not_rupert`** (`A34 +-+`, `S_A3 = {1:0<1, 1:2<3, 2:0<5, 2:0<6 | R1, R3}`):
  Uses the exact 6-term positive-weight identity
  `w_a * Ga + w_b * Gb + w_c * Gc + w_d * Gd + w_R1 * R1 + w_R3 * R3 = 0`
  (with common factor `p * (-c6) * d1` cancelled), concluding `IsRupert ∨ TieS_A3`.
* **`tail_cellA_sA1`** and **`tail_cellA_sA3`**:
  `x`-level wrappers from `F : S0xFac 9 s0x_S24 x` via `Y = frameY x 1 0 2 6` and
  `E = frameE x 1 0 2 6`.

## Translation of `REPORT191` notation
In `REPORT191` §1 & §6:
* Triple `35, 26, 23` has views `0 ↦ x 5 - x 3`, `1 ↦ x 6 - x 2`, `2 ↦ x 3 - x 2`.
* Triple `34, 26, 23` has views `0 ↦ x 4 - x 3`, `1 ↦ x 6 - x 2`, `2 ↦ x 3 - x 2`.
* Gap `j : a < b` means `0 < ⟪x b - x a, u_j⟫` (weakly `0 ≤ ⟪x b - x a, u_j⟫` under `¬ IsRupert`
  when `< 0` closes view `j` by the `e140` face data).
-/

namespace Minimality.TailLamPosCerts

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.EdgeTilt Minimality.RimCell
  Minimality.Frame Minimality.T24.ResidueRows Minimality.T24.TailCerts
  Minimality.PStarPivot Minimality.TailLamPos Minimality.T24.SAT

/-- Matrix-inner-product translation: `⟪x b - x a, x d - x c⟫ = ((Eᵀ * E) *ᵥ (Y b - Y a)) ⬝ᵥ (Y d - Y c)`
when `Y = frameY x 1 0 2 6` and `E = frameE x 1 0 2 6`. -/
private lemma inner_sub_eq_gram {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (a b c d : Fin 7) :
    ⟪x b - x a, x d - x c⟫ =
      (((frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 b - frameY x 1 0 2 6 a)) ⬝ᵥ
        (frameY x 1 0 2 6 d - frameY x 1 0 2 6 c) := by
  have hE := frameE_det_ne_of_fac F
  have hmul : ∀ v : Fin 7,
      WithLp.ofLp (x v - x 1) = (frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 v) := by
    intro v
    have hv := congrArg WithLp.ofLp (frame_eq (x := x) 1 0 2 6 hE v)
    simp only [WithLp.ofLp_add, emb] at hv
    rw [WithLp.ofLp_sub, hv]
    abel
  have hba : WithLp.ofLp (x b - x a) =
      (frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 b - frameY x 1 0 2 6 a) := by
    have h1 : x b - x a = (x b - x 1) - (x a - x 1) := by abel
    rw [h1, WithLp.ofLp_sub, hmul b, hmul a, Matrix.mulVec_sub]
  have hdc : WithLp.ofLp (x d - x c) =
      (frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 d - frameY x 1 0 2 6 c) := by
    have h1 : x d - x c = (x d - x 1) - (x c - x 1) := by abel
    rw [h1, WithLp.ofLp_sub, hmul d, hmul c, Matrix.mulVec_sub]
  rw [PiLp.inner_apply]
  have hdot : (∑ i : Fin 3, ⟪WithLp.ofLp (x b - x a) i, WithLp.ofLp (x d - x c) i⟫) =
      WithLp.ofLp (x b - x a) ⬝ᵥ WithLp.ofLp (x d - x c) := by
    simp only [dotProduct, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdot, hba, hdc, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]

/-- Equality stratum `TieS_A1` for `S_A1 = {1:0<6, 2:0<6 | R1}` in frame `(Y, E)`. -/
def TieS_A1 (Y : Fin 7 → Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  let G := Eᵀ * E
  let rho1 : Fin 3 → ℝ := ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]
  (G *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 6 - Y 2) = 0 ∧
  (G *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 3 - Y 2) = 0 ∧
  (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ rho1 = 0

/-- Equality stratum `TieS_A3` for `S_A3 = {1:0<1, 1:2<3, 2:0<5, 2:0<6 | R1, R3}` in frame `(Y, E)`. -/
def TieS_A3 (Y : Fin 7 → Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  let G := Eᵀ * E
  let p := Y 3 0
  let W := Y 3 1 + Y 3 2 - 1
  let a := Y 4 0
  let b := Y 4 1
  let c := Y 4 2
  let rho1 : Fin 3 → ℝ := ![p, 0, W]
  let rho4 : Fin 3 → ℝ := ![p * (a + b + c - 1), b * (p + W), W * (a + c - 1) - p * b]
  (G *ᵥ (Y 1 - Y 0)) ⬝ᵥ (Y 6 - Y 2) = 0 ∧
  (G *ᵥ (Y 3 - Y 2)) ⬝ᵥ (Y 6 - Y 2) = 0 ∧
  (G *ᵥ (Y 5 - Y 0)) ⬝ᵥ (Y 3 - Y 2) = 0 ∧
  (G *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 3 - Y 2) = 0 ∧
  (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ rho1 = 0 ∧
  (G *ᵥ (Y 0 - Y 5)) ⬝ᵥ rho4 = 0

/-- **HT159(a) (`sA1_of_not_rupert`)**:
On cell A, `Lam > 0`, pattern `35,26,23 --+`, under view non-closure (`1:0<6`, `2:0<6`),
either `IsRupert` or the equality stratum `TieS_A1 Y E` holds. -/
theorem sA1_of_not_rupert
    {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hb3 : 1 < Y 3 1)
    (hLam : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0,
      ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hTr024 : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 0, Y 4 - Y 0]).det < 0)
    {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : 0 < E.det)
    (h26_06 : ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 6 - Y 2) < 0 →
      IsRupert ((Finset.univ.image Y).image (emb E)))
    (h23_06 : ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 3 - Y 2) < 0 →
      IsRupert ((Finset.univ.image Y).image (emb E))) :
    IsRupert ((Finset.univ.image Y).image (emb E)) ∨ TieS_A1 Y E := by
  by_cases hR : IsRupert ((Finset.univ.image Y).image (emb E))
  · exact Or.inl hR
  right
  have hG1 : 0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 6 - Y 2) :=
    not_lt.mp (mt h26_06 hR)
  have hG2 : 0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 3 - Y 2) :=
    not_lt.mp (mt h23_06 hR)
  have hw : 0 < Y 3 1 + Y 3 2 - 1 := by linarith [hb3, H.p32]
  obtain ⟨hXi, hOm1⟩ := xi_om1_of_tr024 H hw hb3 hLam hTr024
  have hR1 : 0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] :=
    pstar_of_not_rupert H hw hb3 hXi hLam hOm1 E hE hR
  have hvec : (Y 3 1 - 1) • (Y 6 - Y 2) + (Y 3 - Y 2) = ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] := by
    rw [H.hY2, H.hY6]
    ext i
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;>
      (simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; norm_num; try ring)
  have hid : (Y 3 1 - 1) * (((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 6 - Y 2)) +
      ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 3 - Y 2) +
      ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] = 0 := by
    have h06 : Y 0 - Y 6 = -(Y 6 - Y 0) := by abel
    have hsub : ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] =
        -((Y 3 1 - 1) * (((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 6 - Y 2)) +
          ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 3 - Y 2)) := by
      rw [← hvec, h06, Matrix.mulVec_neg, neg_dotProduct, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    rw [hsub]
    ring
  have hq : 0 < Y 3 1 - 1 := sub_pos.mpr hb3
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

set_option maxHeartbeats 800000 in
/-- **HT159(b) (`sA3_of_not_rupert`)**:
On cell A, `Lam > 0`, pattern `34,26,23 +-+`, under view non-closure
(`1:0<1`, `1:2<3`, `2:0<5`, `2:0<6`), either `IsRupert` or the equality stratum `TieS_A3 Y E` holds. -/
theorem sA3_of_not_rupert
    {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hb3 : 1 < Y 3 1)
    (hw : 0 < Y 3 1 + Y 3 2 - 1)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hLam : 0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0,
      ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)
    (hTr024 : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 0, Y 4 - Y 0]).det < 0)
    {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : 0 < E.det)
    (h26_01 : ((Eᵀ * E) *ᵥ (Y 1 - Y 0)) ⬝ᵥ (Y 6 - Y 2) < 0 →
      IsRupert ((Finset.univ.image Y).image (emb E)))
    (h26_23 : ((Eᵀ * E) *ᵥ (Y 3 - Y 2)) ⬝ᵥ (Y 6 - Y 2) < 0 →
      IsRupert ((Finset.univ.image Y).image (emb E)))
    (h23_05 : ((Eᵀ * E) *ᵥ (Y 5 - Y 0)) ⬝ᵥ (Y 3 - Y 2) < 0 →
      IsRupert ((Finset.univ.image Y).image (emb E)))
    (h23_06 : ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 3 - Y 2) < 0 →
      IsRupert ((Finset.univ.image Y).image (emb E))) :
    IsRupert ((Finset.univ.image Y).image (emb E)) ∨ TieS_A3 Y E := by
  by_cases hR : IsRupert ((Finset.univ.image Y).image (emb E))
  · exact Or.inl hR
  right
  have hGa : 0 ≤ ((Eᵀ * E) *ᵥ (Y 1 - Y 0)) ⬝ᵥ (Y 6 - Y 2) := not_lt.mp (mt h26_01 hR)
  have hGb : 0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 2)) ⬝ᵥ (Y 6 - Y 2) := not_lt.mp (mt h26_23 hR)
  have hGc : 0 ≤ ((Eᵀ * E) *ᵥ (Y 5 - Y 0)) ⬝ᵥ (Y 3 - Y 2) := not_lt.mp (mt h23_05 hR)
  have hGd : 0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 3 - Y 2) := not_lt.mp (mt h23_06 hR)
  obtain ⟨hXi, hOm1⟩ := xi_om1_of_tr024 H hw hb3 hLam hTr024
  have hR1 : 0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1] :=
    pstar_of_not_rupert H hw hb3 hXi hLam hOm1 E hE hR
  have hR3 : 0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 5)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
        Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1] :=
    r3_of_not_rupert H hw hg hLam E hE hR
  let G := Eᵀ * E
  let q := Y 3 1
  let g := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det
  let a1 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  let a6 := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
  let b2 := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det
  let c6 := (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
  let wa := (q - 1) * (-g) * (s * a6 + (-c6))
  let wb := Y 5 1 * (q - 1) * (-g)
  let wc := (q - 1) ^ 2 * (-b2)
  let wd := (-g) * (Y 5 2 + s * a1)
  let wR1 := (-g) * (Y 5 2 + s * a1)
  let wR3 := (q - 1) ^ 2
  have hq : 0 < q - 1 := sub_pos.mpr hb3
  have hng : 0 < -g := neg_pos.mpr hg
  have hwa : 0 < wa :=
    mul_pos (mul_pos hq hng) (add_pos (mul_pos H.hs H.a6) (neg_pos.mpr H.c6))
  have hwb : 0 < wb := mul_pos (mul_pos H.p51 hq) hng
  have hwc : 0 < wc := mul_pos (sq_pos_of_pos hq) (neg_pos.mpr H.b2)
  have hwd : 0 < wd := mul_pos hng (add_pos H.p52 (mul_pos H.hs H.a1))
  have hwR1 : 0 < wR1 := hwd
  have hwR3 : 0 < wR3 := sq_pos_of_pos hq
  have hid :
      wa * ((G *ᵥ (Y 1 - Y 0)) ⬝ᵥ (Y 6 - Y 2)) +
      wb * ((G *ᵥ (Y 3 - Y 2)) ⬝ᵥ (Y 6 - Y 2)) +
      wc * ((G *ᵥ (Y 5 - Y 0)) ⬝ᵥ (Y 3 - Y 2)) +
      wd * ((G *ᵥ (Y 6 - Y 0)) ⬝ᵥ (Y 3 - Y 2)) +
      wR1 * ((G *ᵥ (Y 0 - Y 6)) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]) +
      wR3 * ((G *ᵥ (Y 0 - Y 5)) ⬝ᵥ
        ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
          Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
          (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1]) = 0 := by
    have h30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
      have := congrFun H.hx3 0
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0,
        Matrix.cons_val_zero] at this
      linarith
    have h31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
      have := congrFun H.hx3 1
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0,
        Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linarith
    have h32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
      have := congrFun H.hx3 2
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0,
        Matrix.cons_val] at this
      linarith
    have hG_sym : ∀ i j : Fin 3, G i j = G j i := by
      intro i j
      dsimp [G]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun k _ => by ring
    dsimp [wa, wb, wc, wd, wR1, wR3, q, g, a1, a6, b2, c6]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three, Fin.isValue]
    rw [hG_sym 1 0, hG_sym 2 0, hG_sym 2 1, h30, h31, h32]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- `x`-level wrapper for **`HT159(a)` (`tail_cellA_sA1`)**:
from `F : S0xFac 9 s0x_S24 x` and `hs, ht, hx3`, concludes `IsRupert (univ.image x) ∨ TieS_A1 Y E`. -/
theorem tail_cellA_sA1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb3 : 1 < frameY x 1 0 2 6 3 1)
    (hLam : 0 < (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      ![frameY x 1 0 2 6 3 0, 0, frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1]]).det)
    (hTr024 : (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det < 0)
    (hE : 0 < (frameE x 1 0 2 6).det)
    (h26_06 : ⟪x 6 - x 0, x 6 - x 2⟫ < 0 → IsRupert (univ.image x))
    (h23_06 : ⟪x 6 - x 0, x 3 - x 2⟫ < 0 → IsRupert (univ.image x)) :
    IsRupert (univ.image x) ∨ TieS_A1 (frameY x 1 0 2 6) (frameE x 1 0 2 6) := by
  have H := facts_of_fac F hs ht hx3
  have himg : (Finset.univ.image (frameY x 1 0 2 6)).image (emb (frameE x 1 0 2 6)) =
      (Finset.univ.image x).image (fun p => -x 1 + p) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨x w, ⟨w, rfl⟩, ?_⟩
      rw [frame_eq (x := x) 1 0 2 6 (frameE_det_ne_of_fac F) w]
      abel
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨frameY x 1 0 2 6 w, ⟨w, rfl⟩, ?_⟩
      rw [frame_eq (x := x) 1 0 2 6 (frameE_det_ne_of_fac F) w]
      abel
  have hiff : IsRupert ((Finset.univ.image (frameY x 1 0 2 6)).image (emb (frameE x 1 0 2 6))) ↔
      IsRupert (univ.image x) := by
    rw [himg]
    refine ⟨isRupert_of_isRupert_image_add (-x 1) (univ.image x), fun h => ?_⟩
    refine isRupert_of_isRupert_image_add (x 1) ((univ.image x).image (fun p => -x 1 + p)) ?_
    rw [Finset.image_image]
    convert h using 2
    ext p
    simp
  rcases sA1_of_not_rupert H hb3 hLam hTr024 hE
      (fun h => hiff.mpr (h26_06 ((inner_sub_eq_gram F 0 6 2 6).symm ▸ h)))
      (fun h => hiff.mpr (h23_06 ((inner_sub_eq_gram F 0 6 2 3).symm ▸ h))) with hR | hTie
  · exact Or.inl (hiff.mp hR)
  · exact Or.inr hTie

/-- `x`-level wrapper for **`HT159(b)` (`tail_cellA_sA3`)**:
from `F : S0xFac 9 s0x_S24 x` and `hs, ht, hx3`, concludes `IsRupert (univ.image x) ∨ TieS_A3 Y E`. -/
theorem tail_cellA_sA3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb3 : 1 < frameY x 1 0 2 6 3 1)
    (hw : 0 < frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1)
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det < 0)
    (hLam : 0 < (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      ![frameY x 1 0 2 6 3 0, 0, frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1]]).det)
    (hTr024 : (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det < 0)
    (hE : 0 < (frameE x 1 0 2 6).det)
    (h26_01 : ⟪x 1 - x 0, x 6 - x 2⟫ < 0 → IsRupert (univ.image x))
    (h26_23 : ⟪x 3 - x 2, x 6 - x 2⟫ < 0 → IsRupert (univ.image x))
    (h23_05 : ⟪x 5 - x 0, x 3 - x 2⟫ < 0 → IsRupert (univ.image x))
    (h23_06 : ⟪x 6 - x 0, x 3 - x 2⟫ < 0 → IsRupert (univ.image x)) :
    IsRupert (univ.image x) ∨ TieS_A3 (frameY x 1 0 2 6) (frameE x 1 0 2 6) := by
  have H := facts_of_fac F hs ht hx3
  have himg : (Finset.univ.image (frameY x 1 0 2 6)).image (emb (frameE x 1 0 2 6)) =
      (Finset.univ.image x).image (fun p => -x 1 + p) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨x w, ⟨w, rfl⟩, ?_⟩
      rw [frame_eq (x := x) 1 0 2 6 (frameE_det_ne_of_fac F) w]
      abel
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨frameY x 1 0 2 6 w, ⟨w, rfl⟩, ?_⟩
      rw [frame_eq (x := x) 1 0 2 6 (frameE_det_ne_of_fac F) w]
      abel
  have hiff : IsRupert ((Finset.univ.image (frameY x 1 0 2 6)).image (emb (frameE x 1 0 2 6))) ↔
      IsRupert (univ.image x) := by
    rw [himg]
    refine ⟨isRupert_of_isRupert_image_add (-x 1) (univ.image x), fun h => ?_⟩
    refine isRupert_of_isRupert_image_add (x 1) ((univ.image x).image (fun p => -x 1 + p)) ?_
    rw [Finset.image_image]
    convert h using 2
    ext p
    simp
  rcases sA3_of_not_rupert H hb3 hw hg hLam hTr024 hE
      (fun h => hiff.mpr (h26_01 ((inner_sub_eq_gram F 0 1 2 6).symm ▸ h)))
      (fun h => hiff.mpr (h26_23 ((inner_sub_eq_gram F 2 3 2 6).symm ▸ h)))
      (fun h => hiff.mpr (h23_05 ((inner_sub_eq_gram F 0 5 2 3).symm ▸ h)))
      (fun h => hiff.mpr (h23_06 ((inner_sub_eq_gram F 0 6 2 3).symm ▸ h))) with hR | hTie
  · exact Or.inl (hiff.mp hR)
  · exact Or.inr hTie

end Minimality.TailLamPosCerts

