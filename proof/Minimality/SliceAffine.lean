import Minimality.PlaneNormalSpin
import Minimality.PointwiseCorner
import Minimality.AdjMag
import Mathlib.Data.Fin.Basic

/-!
# Slice Affinity of Newell Functionals, PD Bonus, and Slice Forms (Carbon A196)

This file formalizes HT127 (Carbon A196):
1. **`(SLICE-AFFINE, 3-circuit label)`:**
   On each depth slice `{G : G *ᵥ c = l}`, for `Gt := (1 - t) • G + t • G'`,
   `Psi(Gt) = (1 - t) * Psi(G) + t * Psi(G')`.
2. **`(SLICE-AFFINE, m-gon)` & Finite Affine Combinations:**
   For any `m`-gon Newell normal `sigma = ∑ k : Fin m, w_k × w_{k+1}` (`[NeZero m]`),
   if `∑ i ∈ s, mu i = 1` and all `G i` are symmetric with `G i *ᵥ c = l`, then
   `Psi(∑ i ∈ s, mu i • G i) = ∑ i ∈ s, mu i * Psi(G i)`, with positivity corollary.
3. **`(BLENDS)`:**
   Same slice affinity for constant-weight blends `sigma(G) = ∑ j ∈ r, lam j • sigma_{L_j}(G)`.
4. **`(PD BONUS, A196 part B.1)`:**
   If `c i > 0` for all `i : Fin 3`, `G` symmetric, `G i j ≤ 0` for `i ≠ j`, and `(G *ᵥ c) i > 0`
   for all `i`, then `G.PosDef`.
5. **`(SLICE FORMS, A196 part B.2)`:**
   Exact linear-factor slice forms for `B52`, `B64` (`PointwiseCorner`), `absS3`, `S1`, `S56` (`AdjMag`),
   and `B52_64 := cross3 (e52) (e64) ⬝ᵥ (G.adjugate *ᵥ n52)` (all with exact constant `+1`,
   noting `-1` if `e64 × e52` is used for `B52_64`).
6. **Satisfiability examples** for items 1, 2, and 4.
-/

namespace Minimality.SliceAffine

open Matrix
open Minimality.Farkas3D
open Minimality.PlaneNormalSpin
open Minimality.PointwiseCorner
open Minimality.AdjMag

/-! ### 1. `(SLICE-AFFINE, 3-circuit label)` -/

private lemma alphaT_smul {k : ℕ} (a : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Fin k → ℝ) (y d : Fin k → Fin 3 → ℝ) :
    alphaT (a • G) lam y d = a * alphaT G lam y d := by
  simp only [alphaT, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

private lemma alphaT_add {k : ℕ} (G G' : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Fin k → ℝ) (y d : Fin k → Fin 3 → ℝ) :
    alphaT (G + G') lam y d = alphaT G lam y d + alphaT G' lam y d := by
  simp only [alphaT, Matrix.add_mulVec, dotProduct_add, mul_add, Finset.sum_add_distrib]

private lemma alphaT_sum {ι : Type*} (s : Finset ι) {k : ℕ}
    (mu : ι → ℝ) (G : ι → Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Fin k → ℝ) (y d : Fin k → Fin 3 → ℝ) :
    alphaT (∑ i ∈ s, mu i • G i) lam y d = ∑ i ∈ s, mu i * alphaT (G i) lam y d := by
  classical
  induction s using Finset.induction with
  | empty => simp [alphaT]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, alphaT_add, alphaT_smul, ih]

private lemma deltaT_eq_of_mulVec_eq {k : ℕ} {G : Matrix (Fin 3) (Fin 3) ℝ}
    {c l : Fin 3 → ℝ} (hGc : G *ᵥ c = l)
    (lam : Fin k → ℝ) (y d : Fin k → Fin 3 → ℝ) :
    deltaT G c lam y d = ∑ i : Fin k, (lam i * (y i ⬝ᵥ l)) • d i := by
  simp only [deltaT, hGc]

private lemma det3_torqueVec_eq (c d1 d2 d3 : Fin 3 → ℝ) (a1 a2 a3 : ℝ) :
    Farkas3D.det3 (a1 • c - d1) (a2 • c - d2) (a3 • c - d3) =
      a1 * Farkas3D.det3 c d2 d3 +
      a2 * Farkas3D.det3 d1 c d3 +
      a3 * Farkas3D.det3 d1 d2 c -
      Farkas3D.det3 d1 d2 d3 :=
  det3_torqueVec_four_term c d1 d2 d3 a1 a2 a3

/-- `(SLICE-AFFINE, 3-circuit label)`:
For symmetric `G, G'` with `G *ᵥ c = G' *ᵥ c`, and `Gt := (1 - t) • G + t • G'`,
`Psi(Gt) = (1 - t) * Psi(G) + t * Psi(G')` where `Psi(G) = sigmaL (w1 G) (w2 G) (w3 G) ⬝ᵥ (wT G)`. -/
theorem slice_affine_3circuit {k1 k2 k3 kT : ℕ}
    {G G' : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) (hG' : G'ᵀ = G')
    {c l : Fin 3 → ℝ} (hGc : G *ᵥ c = l) (hG'c : G' *ᵥ c = l)
    (lam1 : Fin k1 → ℝ) (y1 d1 : Fin k1 → Fin 3 → ℝ)
    (lam2 : Fin k2 → ℝ) (y2 d2 : Fin k2 → Fin 3 → ℝ)
    (lam3 : Fin k3 → ℝ) (y3 d3 : Fin k3 → Fin 3 → ℝ)
    (lamT : Fin kT → ℝ) (yT dT : Fin kT → Fin 3 → ℝ)
    (t : ℝ) :
    let Gt := (1 - t) • G + t • G'
    let w1 := fun M => torqueVec M c lam1 y1 d1
    let w2 := fun M => torqueVec M c lam2 y2 d2
    let w3 := fun M => torqueVec M c lam3 y3 d3
    let wT := fun M => torqueVec M c lamT yT dT
    let Psi := fun M => sigmaL (w1 M) (w2 M) (w3 M) ⬝ᵥ wT M
    Psi Gt = (1 - t) * Psi G + t * Psi G' := by
  intro Gt w1 w2 w3 wT Psi
  have hGt : Gtᵀ = Gt := by
    simp only [Gt, Matrix.transpose_add, Matrix.transpose_smul, hG, hG']
  have hGtc : Gt *ᵥ c = l := by
    simp only [Gt, Matrix.add_mulVec, Matrix.smul_mulVec, hGc, hG'c]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsigmaL : ∀ a b c d : Fin 3 → ℝ,
      sigmaL a b c ⬝ᵥ d = Farkas3D.det3 d b c + Farkas3D.det3 a d c + Farkas3D.det3 a b d := by
    intro a b c d
    simp only [sigmaL, Farkas3D.det3_eq, Pi.add_apply,
      cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]
    ring
  have hPsi : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), Mᵀ = M → M *ᵥ c = l →
      Psi M =
        Farkas3D.det3
          (alphaT M lamT yT dT • c - ∑ i, (lamT i * (yT i ⬝ᵥ l)) • dT i)
          (alphaT M lam2 y2 d2 • c - ∑ i, (lam2 i * (y2 i ⬝ᵥ l)) • d2 i)
          (alphaT M lam3 y3 d3 • c - ∑ i, (lam3 i * (y3 i ⬝ᵥ l)) • d3 i) +
        Farkas3D.det3
          (alphaT M lam1 y1 d1 • c - ∑ i, (lam1 i * (y1 i ⬝ᵥ l)) • d1 i)
          (alphaT M lamT yT dT • c - ∑ i, (lamT i * (yT i ⬝ᵥ l)) • dT i)
          (alphaT M lam3 y3 d3 • c - ∑ i, (lam3 i * (y3 i ⬝ᵥ l)) • d3 i) +
        Farkas3D.det3
          (alphaT M lam1 y1 d1 • c - ∑ i, (lam1 i * (y1 i ⬝ᵥ l)) • d1 i)
          (alphaT M lam2 y2 d2 • c - ∑ i, (lam2 i * (y2 i ⬝ᵥ l)) • d2 i)
          (alphaT M lamT yT dT • c - ∑ i, (lamT i * (yT i ⬝ᵥ l)) • dT i) := by
    intro M hM hMc
    dsimp only [Psi]
    rw [hsigmaL]
    simp only [w1, w2, w3, wT, torqueVec_decomp hM, deltaT_eq_of_mulVec_eq hMc]
  rw [hPsi Gt hGt hGtc, hPsi G hG hGc, hPsi G' hG' hG'c]
  simp only [det3_torqueVec_eq, Gt, alphaT_add, alphaT_smul]
  ring

/-! ### 2. `(SLICE-AFFINE, m-gon)` & Finite Affine Combinations -/

/-- Cyclic `m`-gon Newell normal `∑ k : Fin m, w_k × w_{k+1}`. -/
def mgonNewell (m : ℕ) [NeZero m] (w : Fin m → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∑ k : Fin m, cross3 (w k) (w (k + 1))

private lemma mgonNewell_dot_wT (m : ℕ) [NeZero m] (w : Fin m → Fin 3 → ℝ)
    (wT : Fin 3 → ℝ) :
    mgonNewell m w ⬝ᵥ wT = ∑ k : Fin m, Farkas3D.det3 (w k) (w (k + 1)) wT := by
  simp only [mgonNewell, sum_dotProduct]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Farkas3D.det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]
  ring

/-- `(SLICE-AFFINE, m-gon)` for finite affine combinations:
if `∑ i ∈ s, mu i = 1` and all `G i` are symmetric with `G i *ᵥ c = l`, then
`Psi(∑ i ∈ s, mu i • G i) = ∑ i ∈ s, mu i * Psi(G i)`. -/
theorem slice_affine_mgon {ι : Type*} (s : Finset ι) (m : ℕ) [NeZero m]
    (mu : ι → ℝ) (G : ι → Matrix (Fin 3) (Fin 3) ℝ)
    (hsum : ∑ i ∈ s, mu i = 1)
    (hsym : ∀ i ∈ s, (G i)ᵀ = G i)
    {c l : Fin 3 → ℝ} (hslice : ∀ i ∈ s, G i *ᵥ c = l)
    (k_sz : Fin m → ℕ)
    (lam : (j : Fin m) → Fin (k_sz j) → ℝ)
    (y d : (j : Fin m) → Fin (k_sz j) → Fin 3 → ℝ)
    {kT : ℕ} (lamT : Fin kT → ℝ) (yT dT : Fin kT → Fin 3 → ℝ) :
    let Gcomb := ∑ i ∈ s, mu i • G i
    let w := fun M (j : Fin m) => torqueVec M c (lam j) (y j) (d j)
    let wT := fun M => torqueVec M c lamT yT dT
    let Psi := fun M => mgonNewell m (w M) ⬝ᵥ wT M
    Psi Gcomb = ∑ i ∈ s, mu i * Psi (G i) := by
  intro Gcomb w wT Psi
  have hGcomb_sym : Gcombᵀ = Gcomb := by
    simp only [Gcomb, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl (fun i hi => by rw [hsym i hi])
  have hGcomb_c : Gcomb *ᵥ c = l := by
    simp only [Gcomb, Matrix.sum_mulVec, Matrix.smul_mulVec]
    calc ∑ i ∈ s, mu i • (G i *ᵥ c)
        = ∑ i ∈ s, mu i • l := Finset.sum_congr rfl (fun i hi => by rw [hslice i hi])
      _ = (∑ i ∈ s, mu i) • l := by rw [← Finset.sum_smul]
      _ = l := by rw [hsum, one_smul]
  have hPsi : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), Mᵀ = M → M *ᵥ c = l →
      Psi M = ∑ k : Fin m,
        (alphaT M (lam k) (y k) (d k) *
          Farkas3D.det3 c
            (∑ p, (lam (k + 1) p * (y (k + 1) p ⬝ᵥ l)) • d (k + 1) p)
            (∑ p, (lamT p * (yT p ⬝ᵥ l)) • dT p) +
         alphaT M (lam (k + 1)) (y (k + 1)) (d (k + 1)) *
          Farkas3D.det3
            (∑ p, (lam k p * (y k p ⬝ᵥ l)) • d k p)
            c
            (∑ p, (lamT p * (yT p ⬝ᵥ l)) • dT p) +
         alphaT M lamT yT dT *
          Farkas3D.det3
            (∑ p, (lam k p * (y k p ⬝ᵥ l)) • d k p)
            (∑ p, (lam (k + 1) p * (y (k + 1) p ⬝ᵥ l)) • d (k + 1) p)
            c -
         Farkas3D.det3
            (∑ p, (lam k p * (y k p ⬝ᵥ l)) • d k p)
            (∑ p, (lam (k + 1) p * (y (k + 1) p ⬝ᵥ l)) • d (k + 1) p)
            (∑ p, (lamT p * (yT p ⬝ᵥ l)) • dT p)) := by
    intro M hM hMc
    dsimp only [Psi]
    rw [mgonNewell_dot_wT]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [w, wT, torqueVec_decomp hM, deltaT_eq_of_mulVec_eq hMc]
    exact det3_torqueVec_eq c _ _ _ _ _ _
  rw [hPsi Gcomb hGcomb_sym hGcomb_c]
  simp_rw [Gcomb, alphaT_sum]
  have hcongr : ∑ i ∈ s, mu i * Psi (G i) =
      ∑ i ∈ s, mu i * (∑ k : Fin m,
        (alphaT (G i) (lam k) (y k) (d k) *
          Farkas3D.det3 c
            (∑ p, (lam (k + 1) p * (y (k + 1) p ⬝ᵥ l)) • d (k + 1) p)
            (∑ p, (lamT p * (yT p ⬝ᵥ l)) • dT p) +
         alphaT (G i) (lam (k + 1)) (y (k + 1)) (d (k + 1)) *
          Farkas3D.det3
            (∑ p, (lam k p * (y k p ⬝ᵥ l)) • d k p)
            c
            (∑ p, (lamT p * (yT p ⬝ᵥ l)) • dT p) +
         alphaT (G i) lamT yT dT *
          Farkas3D.det3
            (∑ p, (lam k p * (y k p ⬝ᵥ l)) • d k p)
            (∑ p, (lam (k + 1) p * (y (k + 1) p ⬝ᵥ l)) • d (k + 1) p)
            c -
         Farkas3D.det3
            (∑ p, (lam k p * (y k p ⬝ᵥ l)) • d k p)
            (∑ p, (lam (k + 1) p * (y (k + 1) p ⬝ᵥ l)) • d (k + 1) p)
            (∑ p, (lamT p * (yT p ⬝ᵥ l)) • dT p))) :=
    Finset.sum_congr rfl (fun i hi => by rw [hPsi (G i) (hsym i hi) (hslice i hi)])
  rw [hcongr]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  rw [hsum, one_mul]
  simp only [Finset.sum_mul, mul_assoc]

/-- Positivity corollary for convex combinations on a depth slice:
if `mu i ≥ 0`, `∑ i ∈ s, mu i = 1`, and `Psi (G i) > 0` for all `i ∈ s`, then `Psi (Gcomb) > 0`. -/
theorem slice_affine_mgon_pos {ι : Type*} (s : Finset ι) (m : ℕ) [NeZero m]
    (mu : ι → ℝ) (G : ι → Matrix (Fin 3) (Fin 3) ℝ)
    (hmu : ∀ i ∈ s, 0 ≤ mu i)
    (hsum : ∑ i ∈ s, mu i = 1)
    (hsym : ∀ i ∈ s, (G i)ᵀ = G i)
    {c l : Fin 3 → ℝ} (hslice : ∀ i ∈ s, G i *ᵥ c = l)
    (k_sz : Fin m → ℕ)
    (lam : (j : Fin m) → Fin (k_sz j) → ℝ)
    (y d : (j : Fin m) → Fin (k_sz j) → Fin 3 → ℝ)
    {kT : ℕ} (lamT : Fin kT → ℝ) (yT dT : Fin kT → Fin 3 → ℝ)
    (hpos : ∀ i ∈ s, 0 < mgonNewell m (fun j => torqueVec (G i) c (lam j) (y j) (d j)) ⬝ᵥ
      torqueVec (G i) c lamT yT dT) :
    0 < mgonNewell m (fun j => torqueVec (∑ i ∈ s, mu i • G i) c (lam j) (y j) (d j)) ⬝ᵥ
      torqueVec (∑ i ∈ s, mu i • G i) c lamT yT dT := by
  have heq := slice_affine_mgon s m mu G hsum hsym hslice k_sz lam y d lamT yT dT
  dsimp only at heq
  rw [heq]
  have hex : ∃ i₀ ∈ s, 0 < mu i₀ := by
    by_contra hne
    push Not at hne
    have hle : ∑ i ∈ s, mu i ≤ 0 := Finset.sum_nonpos (fun i hi => hne i hi)
    linarith
  rcases hex with ⟨i₀, hi₀, hmu0⟩
  exact sum_mul_pos_of_nonneg_pos s mu _ hmu hpos i₀ hi₀ hmu0

/-! ### 3. `(BLENDS)` -/

/-- `(BLENDS)`: any constant-weight blend `sigma(M) = ∑ b ∈ r, beta b • sigma_{L_b}(M)`
is affine on each depth slice `{M : M *ᵥ c = l}`. -/
theorem slice_affine_blend {ι β : Type*} (s : Finset ι) (r : Finset β)
    (mu : ι → ℝ) (G : ι → Matrix (Fin 3) (Fin 3) ℝ)
    (hsum : ∑ i ∈ s, mu i = 1)
    (hsym : ∀ i ∈ s, (G i)ᵀ = G i)
    {c l : Fin 3 → ℝ} (hslice : ∀ i ∈ s, G i *ᵥ c = l)
    (wt : β → ℝ)
    (m_b : β → ℕ) [∀ b, NeZero (m_b b)]
    (k_sz : (b : β) → Fin (m_b b) → ℕ)
    (lam : (b : β) → (j : Fin (m_b b)) → Fin (k_sz b j) → ℝ)
    (y d : (b : β) → (j : Fin (m_b b)) → Fin (k_sz b j) → Fin 3 → ℝ)
    {kT : ℕ} (lamT : Fin kT → ℝ) (yT dT : Fin kT → Fin 3 → ℝ) :
    let Gcomb := ∑ i ∈ s, mu i • G i
    let sigma := fun M => ∑ b ∈ r, wt b •
      mgonNewell (m_b b) (fun j => torqueVec M c (lam b j) (y b j) (d b j))
    let wT := fun M => torqueVec M c lamT yT dT
    sigma Gcomb ⬝ᵥ wT Gcomb = ∑ i ∈ s, mu i * (sigma (G i) ⬝ᵥ wT (G i)) := by
  intro Gcomb sigma wT
  have hsplit : ∀ M, sigma M ⬝ᵥ wT M = ∑ b ∈ r, wt b *
      (mgonNewell (m_b b) (fun j => torqueVec M c (lam b j) (y b j) (d b j)) ⬝ᵥ wT M) := by
    intro M
    simp only [sigma, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [hsplit Gcomb]
  simp_rw [hsplit]
  have hterm : ∀ b ∈ r,
      mgonNewell (m_b b) (fun j => torqueVec Gcomb c (lam b j) (y b j) (d b j)) ⬝ᵥ wT Gcomb =
        ∑ i ∈ s, mu i *
          (mgonNewell (m_b b) (fun j => torqueVec (G i) c (lam b j) (y b j) (d b j)) ⬝ᵥ wT (G i)) :=
    fun b _ => slice_affine_mgon s (m_b b) mu G hsum hsym hslice
      (k_sz b) (lam b) (y b) (d b) lamT yT dT
  calc ∑ b ∈ r, wt b *
        (mgonNewell (m_b b) (fun j => torqueVec Gcomb c (lam b j) (y b j) (d b j)) ⬝ᵥ wT Gcomb)
      = ∑ b ∈ r, wt b * (∑ i ∈ s, mu i *
          (mgonNewell (m_b b) (fun j => torqueVec (G i) c (lam b j) (y b j) (d b j)) ⬝ᵥ wT (G i))) :=
        Finset.sum_congr rfl (fun b hb => by rw [hterm b hb])
    _ = ∑ b ∈ r, ∑ i ∈ s, mu i * (wt b *
          (mgonNewell (m_b b) (fun j => torqueVec (G i) c (lam b j) (y b j) (d b j)) ⬝ᵥ wT (G i))) := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i ∈ s, mu i * ∑ b ∈ r, wt b *
          (mgonNewell (m_b b) (fun j => torqueVec (G i) c (lam b j) (y b j) (d b j)) ⬝ᵥ wT (G i)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])

/-! ### 4. `(PD BONUS, A196 part B.1)` -/

/-- `(PD BONUS)`: If `c i > 0` for all `i : Fin 3`, `G` is symmetric, `G i j ≤ 0` for `i ≠ j`,
and `(G *ᵥ c) i > 0` for all `i : Fin 3`, then `G.PosDef`. -/
theorem posDef_of_stieltjes_depth_pos {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    {c : Fin 3 → ℝ} (hc : ∀ i, 0 < c i)
    (hoff : ∀ i j, i ≠ j → G i j ≤ 0)
    (hGc : ∀ i, 0 < (G *ᵥ c) i) :
    G.PosDef := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  refine ⟨?_, ?_⟩
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hG
  · intro x hx
    set y0 := x 0 / c 0
    set y1 := x 1 / c 1
    set y2 := x 2 / c 2
    have hx0 : x 0 = c 0 * y0 := (mul_div_cancel₀ (x 0) (ne_of_gt (hc 0))).symm
    have hx1 : x 1 = c 1 * y1 := (mul_div_cancel₀ (x 1) (ne_of_gt (hc 1))).symm
    have hx2 : x 2 = c 2 * y2 := (mul_div_cancel₀ (x 2) (ne_of_gt (hc 2))).symm
    have hquad : (x.sum fun i xi => x.sum fun j xj => star xi * G i j * xj) =
        (c 0 * (G *ᵥ c) 0) * y0 ^ 2 +
        (c 1 * (G *ᵥ c) 1) * y1 ^ 2 +
        (c 2 * (G *ᵥ c) 2) * y2 ^ 2 +
        (-(c 0 * G 0 1 * c 1)) * (y0 - y1) ^ 2 +
        (-(c 0 * G 0 2 * c 2)) * (y0 - y2) ^ 2 +
        (-(c 1 * G 1 2 * c 2)) * (y1 - y2) ^ 2 := by
      have hs1 : (x.sum fun i xi => x.sum fun j xj => star xi * G i j * xj) =
          ∑ i : Fin 3, ∑ j : Fin 3, x i * G i j * x j := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp only [star_trivial]
      rw [hs1]
      simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct_fin3, hG10, hG20, hG21]
      rw [hx0, hx1, hx2]
      ring
    rw [hquad]
    have h01 : 0 ≤ -(c 0 * G 0 1 * c 1) := by
      have hg : 0 ≤ -G 0 1 := neg_nonneg.mpr (hoff 0 1 (by decide))
      have hc0 : 0 ≤ c 0 := le_of_lt (hc 0)
      have hc1 : 0 ≤ c 1 := le_of_lt (hc 1)
      calc 0 ≤ c 0 * (-G 0 1) * c 1 := by positivity
        _ = -(c 0 * G 0 1 * c 1) := by ring
    have h02 : 0 ≤ -(c 0 * G 0 2 * c 2) := by
      have hg : 0 ≤ -G 0 2 := neg_nonneg.mpr (hoff 0 2 (by decide))
      have hc0 : 0 ≤ c 0 := le_of_lt (hc 0)
      have hc2 : 0 ≤ c 2 := le_of_lt (hc 2)
      calc 0 ≤ c 0 * (-G 0 2) * c 2 := by positivity
        _ = -(c 0 * G 0 2 * c 2) := by ring
    have h12 : 0 ≤ -(c 1 * G 1 2 * c 2) := by
      have hg : 0 ≤ -G 1 2 := neg_nonneg.mpr (hoff 1 2 (by decide))
      have hc1 : 0 ≤ c 1 := le_of_lt (hc 1)
      have hc2 : 0 ≤ c 2 := le_of_lt (hc 2)
      calc 0 ≤ c 1 * (-G 1 2) * c 2 := by positivity
        _ = -(c 1 * G 1 2 * c 2) := by ring
    have hs01 : 0 ≤ (-(c 0 * G 0 1 * c 1)) * (y0 - y1) ^ 2 := mul_nonneg h01 (sq_nonneg _)
    have hs02 : 0 ≤ (-(c 0 * G 0 2 * c 2)) * (y0 - y2) ^ 2 := mul_nonneg h02 (sq_nonneg _)
    have hs12 : 0 ≤ (-(c 1 * G 1 2 * c 2)) * (y1 - y2) ^ 2 := mul_nonneg h12 (sq_nonneg _)
    have hd0 : 0 < c 0 * (G *ᵥ c) 0 := mul_pos (hc 0) (hGc 0)
    have hd1 : 0 < c 1 * (G *ᵥ c) 1 := mul_pos (hc 1) (hGc 1)
    have hd2 : 0 < c 2 * (G *ᵥ c) 2 := mul_pos (hc 2) (hGc 2)
    have hne : y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0 := by
      by_contra hzero
      push Not at hzero
      rcases hzero with ⟨hy0, hy1, hy2⟩
      apply hx
      ext i
      fin_cases i <;> simp [hx0, hx1, hx2, hy0, hy1, hy2]
    rcases hne with hy | hy | hy
    · have hstrict : 0 < (c 0 * (G *ᵥ c) 0) * y0 ^ 2 := mul_pos hd0 (sq_pos_of_ne_zero hy)
      nlinarith [mul_nonneg (le_of_lt hd1) (sq_nonneg y1),
        mul_nonneg (le_of_lt hd2) (sq_nonneg y2)]
    · have hstrict : 0 < (c 1 * (G *ᵥ c) 1) * y1 ^ 2 := mul_pos hd1 (sq_pos_of_ne_zero hy)
      nlinarith [mul_nonneg (le_of_lt hd0) (sq_nonneg y0),
        mul_nonneg (le_of_lt hd2) (sq_nonneg y2)]
    · have hstrict : 0 < (c 2 * (G *ᵥ c) 2) * y2 ^ 2 := mul_pos hd2 (sq_pos_of_ne_zero hy)
      nlinarith [mul_nonneg (le_of_lt hd0) (sq_nonneg y0),
        mul_nonneg (le_of_lt hd1) (sq_nonneg y1)]

/-! ### 5. `(SLICE FORMS, A196 part B.2)` -/

section SliceForms

variable (a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)

private def sx0 : Fin 3 → ℝ := ![1, 0, 0]
private def sx2 : Fin 3 → ℝ := ![0, 1, 0]
private def sx6 : Fin 3 → ℝ := ![0, 0, 1]
private def sc : Fin 3 → ℝ := ![a₃, b₃ - 1, c₃]
private def sx4 : Fin 3 → ℝ := ![a₄, b₄, c₄]
private def sx5 : Fin 3 → ℝ := ![a₅, b₅, c₅]

private def se52 : Fin 3 → ℝ := sx2 - sx5 a₅ b₅ c₅
private def se64 : Fin 3 → ℝ := sx4 a₄ b₄ c₄ - sx6
private def se40 : Fin 3 → ℝ := sx0 - sx4 a₄ b₄ c₄
private def sn52 : Fin 3 → ℝ := cross3 (se52 a₅ b₅ c₅) (sc a₃ b₃ c₃)

private def sz (G : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ sc a₃ b₃ c₃)

/-- `B₅₂(G)` (`PointwiseCorner.B52`) equals `(z₆ - z₂) q₅₂ + (z₅ - z₂) m₅₂` (constant `+1`). -/
theorem slice_form_B52 (G : Matrix (Fin 3) (Fin 3) ℝ) :
    B52 a₃ b₃ c₃ a₅ b₅ c₅ G =
      (sz a₃ b₃ c₃ G sx6 - sz a₃ b₃ c₃ G sx2) *
        (se52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ se52 a₅ b₅ c₅)) +
      (sz a₃ b₃ c₃ G (sx5 a₅ b₅ c₅) - sz a₃ b₃ c₃ G sx2) *
        ((sx6 - sx2) ⬝ᵥ (G *ᵥ se52 a₅ b₅ c₅)) := by
  have hB52 : B52 a₃ b₃ c₃ a₅ b₅ c₅ G =
      (se52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ se52 a₅ b₅ c₅)) *
        (sz a₃ b₃ c₃ G sx6 - sz a₃ b₃ c₃ G sx2) +
      ((sx6 - sx2) ⬝ᵥ (G *ᵥ se52 a₅ b₅ c₅)) *
        (sz a₃ b₃ c₃ G (sx5 a₅ b₅ c₅) - sz a₃ b₃ c₃ G sx2) := rfl
  rw [hB52]; ring

/-- `B₆₄(G)` (`PointwiseCorner.B64`) equals `(z₆ - z₂) q₆₄ + (z₄ - z₆) m₆₄` (constant `+1`). -/
theorem slice_form_B64 (G : Matrix (Fin 3) (Fin 3) ℝ) :
    B64 a₃ b₃ c₃ a₄ b₄ c₄ G =
      (sz a₃ b₃ c₃ G sx6 - sz a₃ b₃ c₃ G sx2) *
        (se64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ se64 a₄ b₄ c₄)) +
      (sz a₃ b₃ c₃ G (sx4 a₄ b₄ c₄) - sz a₃ b₃ c₃ G sx6) *
        ((sx2 - sx6) ⬝ᵥ (G *ᵥ se64 a₄ b₄ c₄)) := by
  have hB64 : B64 a₃ b₃ c₃ a₄ b₄ c₄ G =
      (se64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ se64 a₄ b₄ c₄)) *
        (sz a₃ b₃ c₃ G sx6 - sz a₃ b₃ c₃ G sx2) -
      ((sx6 - sx2) ⬝ᵥ (G *ᵥ se64 a₄ b₄ c₄)) *
        (sz a₃ b₃ c₃ G (sx4 a₄ b₄ c₄) - sz a₃ b₃ c₃ G sx6) := rfl
  have hneg : (sx2 - sx6) ⬝ᵥ (G *ᵥ se64 a₄ b₄ c₄) =
      -((sx6 - sx2) ⬝ᵥ (G *ᵥ se64 a₄ b₄ c₄)) := by
    simp only [dotProduct_fin3, Pi.sub_apply]; ring
  rw [hB64, hneg]; ring

/-- `absS3(G)` (`AdjMag.absS3`) equals `(z₀ - z₆) q₄₀ + (z₄ - z₀) m₄₀` (constant `+1`). -/
theorem slice_form_absS3 {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    absS3 a₃ b₃ c₃ a₄ b₄ c₄ G =
      (sz a₃ b₃ c₃ G sx0 - sz a₃ b₃ c₃ G sx6) *
        (se40 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄)) +
      (sz a₃ b₃ c₃ G (sx4 a₄ b₄ c₄) - sz a₃ b₃ c₃ G sx0) *
        ((sx0 - sx6) ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄)) := by
  have h := a193_s3_pos a₃ b₃ c₃ a₄ b₄ c₄ hG
  change absS3 a₃ b₃ c₃ a₄ b₄ c₄ G =
    (se40 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄)) *
      (sz a₃ b₃ c₃ G sx0 - sz a₃ b₃ c₃ G sx6) +
    ((sx0 - sx6) ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄)) *
      (sz a₃ b₃ c₃ G (sx4 a₄ b₄ c₄) - sz a₃ b₃ c₃ G sx0) at h
  rw [h]; ring

/-- `S1(G)` (`AdjMag.S1`) equals `(z₀ - z₂) m₄₀ + (z₀ - z₆) r₂₀` (constant `+1`). -/
theorem slice_form_S1 {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    S1 a₃ b₃ c₃ a₄ b₄ c₄ G =
      (sz a₃ b₃ c₃ G sx0 - sz a₃ b₃ c₃ G sx2) *
        ((sx0 - sx6) ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄)) +
      (sz a₃ b₃ c₃ G sx0 - sz a₃ b₃ c₃ G sx6) *
        ((sx2 - sx0) ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄)) := by
  have h := a193_s1_z0 a₃ b₃ c₃ a₄ b₄ c₄ hG
  change S1 a₃ b₃ c₃ a₄ b₄ c₄ G =
    ((sx0 - sx6) ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄)) *
      (sz a₃ b₃ c₃ G sx0 - sz a₃ b₃ c₃ G sx2) -
    ((sx0 - sx2) ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄)) *
      (sz a₃ b₃ c₃ G sx0 - sz a₃ b₃ c₃ G sx6) at h
  have hneg : (sx2 - sx0) ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄) =
      -((sx0 - sx2) ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄)) := by
    simp only [dotProduct_fin3, Pi.sub_apply]; ring
  rw [h, hneg]; ring

/-- `S56(G)` (`AdjMag.S56`) equals `(z₀ - z₆) r₆₅ + (z₅ - z₆) m₄₀` (constant `+1`). -/
theorem slice_form_S56 {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    S56 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G =
      (sz a₃ b₃ c₃ G sx0 - sz a₃ b₃ c₃ G sx6) *
        ((sx6 - sx5 a₅ b₅ c₅) ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄)) +
      (sz a₃ b₃ c₃ G (sx5 a₅ b₅ c₅) - sz a₃ b₃ c₃ G sx6) *
        ((sx0 - sx6) ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄)) := by
  have h := a193_s56_eq a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ hG
  change S56 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G =
    ((sx6 - sx5 a₅ b₅ c₅) ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄)) *
      (sz a₃ b₃ c₃ G sx0 - sz a₃ b₃ c₃ G sx6) +
    ((sx0 - sx6) ⬝ᵥ (G *ᵥ se40 a₄ b₄ c₄)) *
      (sz a₃ b₃ c₃ G (sx5 a₅ b₅ c₅) - sz a₃ b₃ c₃ G sx6) at h
  rw [h]; ring

/-- Cross form `B₅₂,₆₄ := (e₅₂ × e₆₄)ᵀ (adj G) n₅₂` equals
`(z₄ - z₆) q₅₂ + (z₅ - z₂) r₆₄` (constant `+1`; note `(e₆₄ × e₅₂)ᵀ (adj G) n₅₂` has constant `-1`). -/
theorem slice_form_B52_64 {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    cross3 (se52 a₅ b₅ c₅) (se64 a₄ b₄ c₄) ⬝ᵥ
        (G.adjugate *ᵥ sn52 a₃ b₃ c₃ a₅ b₅ c₅) =
      (sz a₃ b₃ c₃ G (sx4 a₄ b₄ c₄) - sz a₃ b₃ c₃ G sx6) *
        (se52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ se52 a₅ b₅ c₅)) +
      (sz a₃ b₃ c₃ G (sx5 a₅ b₅ c₅) - sz a₃ b₃ c₃ G sx2) *
        (se64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ se52 a₅ b₅ c₅)) := by
  have hcb := cauchy_binet_3d hG
    (se52 a₅ b₅ c₅) (se52 a₅ b₅ c₅) (se64 a₄ b₄ c₄) (sc a₃ b₃ c₃)
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  have hn52 : sn52 a₃ b₃ c₃ a₅ b₅ c₅ = cross3 (se52 a₅ b₅ c₅) (sc a₃ b₃ c₃) := rfl
  rw [hn52, hcb]
  simp only [sz, se52, se64, sc, sx2, sx4, sx5, sx6,
    dotProduct_fin3, Matrix.mulVec, Pi.sub_apply]
  rw [hG10, hG20, hG21]
  ring

end SliceForms

/-! ### 6. Satisfiability Examples -/

/-- Satisfiability example 1 (items 1 & 2): concrete rational slice `G *ᵥ c = G' *ᵥ c`
with `c = ![1, 1, 1]`, `G = 1`, `G' = !![2, -1/2, -1/2; -1/2, 2, -1/2; -1/2, -1/2, 2]`,
nonzero `Psi(G) = 1` and `Psi(G') = 1`, hence `Psi((1-t) G + t G') = 1` for `t = 1/3`. -/
example :
    let c : Fin 3 → ℝ := ![1, 1, 1]
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    let G' : Matrix (Fin 3) (Fin 3) ℝ := !![2, -1/2, -1/2; -1/2, 2, -1/2; -1/2, -1/2, 2]
    let lam1 : Fin 1 → ℝ := ![1]
    let y1 : Fin 1 → Fin 3 → ℝ := ![ ![1, 0, 0] ]
    let d1 : Fin 1 → Fin 3 → ℝ := ![ ![1, 0, 0] ]
    let lam2 : Fin 1 → ℝ := ![1]
    let y2 : Fin 1 → Fin 3 → ℝ := ![ ![0, 1, 0] ]
    let d2 : Fin 1 → Fin 3 → ℝ := ![ ![0, 1, 0] ]
    let lam3 : Fin 1 → ℝ := ![1]
    let y3 : Fin 1 → Fin 3 → ℝ := ![ ![0, 0, 1] ]
    let d3 : Fin 1 → Fin 3 → ℝ := ![ ![0, 0, 1] ]
    let Gt := (2/3 : ℝ) • G + (1/3 : ℝ) • G'
    G *ᵥ c = G' *ᵥ c ∧
    0 < sigmaL (torqueVec Gt c lam1 y1 d1) (torqueVec Gt c lam2 y2 d2)
          (torqueVec Gt c lam3 y3 d3) ⬝ᵥ torqueVec Gt c lam1 y1 d1 := by
  simp only [sigmaL, torqueVec, cross3, Matrix.mulVec, dotProduct_fin3,
    Fin.sum_univ_one, Fin.isValue,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · ext i; fin_cases i <;> norm_num
  · norm_num

/-- Satisfiability example 2 (item 4): `posDef_of_stieltjes_depth_pos` on
`G = !![2, -1/2, 0; -1/2, 2, -1/2; 0, -1/2, 2]` and `c = ![1, 1, 1]`. -/
example :
    (!![(2 : ℝ), -1/2, 0; -1/2, 2, -1/2; 0, -1/2, 2]).PosDef := by
  refine posDef_of_stieltjes_depth_pos (c := ![1, 1, 1]) ?_ ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  · intro i; fin_cases i <;>
      simp [Matrix.mulVec] <;> norm_num

end Minimality.SliceAffine

#print axioms Minimality.SliceAffine.slice_affine_3circuit
#print axioms Minimality.SliceAffine.slice_affine_mgon
#print axioms Minimality.SliceAffine.slice_affine_mgon_pos
#print axioms Minimality.SliceAffine.slice_affine_blend
#print axioms Minimality.SliceAffine.posDef_of_stieltjes_depth_pos
#print axioms Minimality.SliceAffine.slice_form_B52
#print axioms Minimality.SliceAffine.slice_form_B64
#print axioms Minimality.SliceAffine.slice_form_absS3
#print axioms Minimality.SliceAffine.slice_form_S1
#print axioms Minimality.SliceAffine.slice_form_S56
#print axioms Minimality.SliceAffine.slice_form_B52_64
