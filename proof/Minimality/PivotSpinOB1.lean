module

public import Mathlib
public import Minimality.Tilt
public import Minimality.RimCellConv
public import Minimality.CornerEQCert
public import Minimality.PivotOB1

/-!
# Lemma PIV-DC + Spin-DC: pivot triples plus linear-motion tilt items, uniform over the OB1 cone

`isRupert_of_pivot_spin_ob1` extends `isRupert_of_pivot_ob1`.  Besides the pivot triples there are
finitely many items `i`, each a view `v i`, a spin `sg i` and a linear map `A i : R^6 -> R^3` of the six
Gram entries; the motion at the frame `E` is `ω = E^{-T} σ`, `τ = E (A g) / det E`.  The frame identity
(`tilt_row`) gives: the `TiltCert` row of the vertex `y` equals exactly `det(p, u(y), v)` with
`u(y) = σ × (G y) + A g` (factor `1`), and `tr(G M) = det(p, u(y), v)` for the explicit symmetric `M`
of `spinM` (`tr_spinM`).  The certificate is, for every choice of one corner row per item, weights with
`S = ∑ α N_t + ∑ μ_i M_i` in the dual cone (`S_aa ≥ 0`, some `S_aa > 0`, `S_ab ≤ √(S_aa S_bb)`).
-/

set_option autoImplicit false

namespace Minimality.CornerEQ

@[expose] public section

open Finset Matrix
open Minimality.RimCell

/-- cross product on coordinate vectors -/
def crossF (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- coordinate determinant of three vectors -/
noncomputable def fdet (a b c : Fin 3 → ℝ) : ℝ := (Matrix.of ![a, b, c]).det

/-- the six Gram entries -/
def gvec (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  ![G 0 0, G 1 1, G 2 2, G 0 1, G 0 2, G 1 2]

/-- the linear translation part `A g` -/
def Avec (A : Fin 3 → Fin 6 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  fun c => ∑ k, A c k * gvec G k

/-- the velocity coefficient `u(y) = σ × (G y) + A g` -/
def uvec (σ : Fin 3 → ℝ) (A : Fin 3 → Fin 6 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  crossF σ (G *ᵥ y) + Avec A G

/-- the row matrix `M` with `tr(G M) = det(p, u(y), v)` for symmetric `G` -/
noncomputable def spinM (σ : Fin 3 → ℝ) (A : Fin 3 → Fin 6 → ℝ) (v p y : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun a b =>
    (crossF (crossF v p) σ a * y b + crossF (crossF v p) σ b * y a) / 2 +
    (let w : Fin 6 → ℝ := fun k => ∑ c, crossF v p c * A c k
     ![![w 0, w 3 / 2, w 4 / 2], ![w 3 / 2, w 1, w 5 / 2], ![w 4 / 2, w 5 / 2, w 2]] a b)

/-- the combined dual-cone matrix -/
noncomputable def spinS {ι κ : Type*} [Fintype ι] [Fintype κ] (α : ι → ℝ) (ρ σ : ι → Fin 3 → ℝ)
    (μ : κ → ℝ) (M : κ → Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  pivM α ρ σ a b + ∑ i, μ i * M i a b

/-- row direction: `y1 - y` (true) or `y - y0` (false) -/
def rowP (y0 y1 y : Fin 3 → ℝ) (b : Bool) : Fin 3 → ℝ := if b then y1 - y else y - y0

/-- metric-free triangle data at view `v` -/
def SpinTri (Y : Finset (Fin 3 → ℝ)) (v y : Fin 3 → ℝ) : Prop :=
  ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, 0 < fdet (b - a) (c - a) v ∧ 0 < fdet (b - a) (y - a) v ∧
    0 < fdet (c - b) (y - b) v ∧ 0 < fdet (a - c) (y - c) v

/-- metric-free corner wedge data at view `v` -/
def SpinCorner (Y : Finset (Fin 3 → ℝ)) (v y0 y1 y : Fin 3 → ℝ) : Prop :=
  y0 ∈ Y ∧ y1 ∈ Y ∧ 0 < fdet (y1 - y) (y0 - y) v

theorem Avec_apply (A : Fin 3 → Fin 6 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3) :
    Avec A G c = A c 0 * G 0 0 + A c 1 * G 1 1 + A c 2 * G 2 2 + A c 3 * G 0 1 + A c 4 * G 0 2 +
      A c 5 * G 1 2 := by
  simp [Avec, gvec, Fin.sum_univ_succ]; ring

theorem uvec_apply (σ : Fin 3 → ℝ) (A : Fin 3 → Fin 6 → ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (y : Fin 3 → ℝ) (c : Fin 3) : uvec σ A G y c = crossF σ (G *ᵥ y) c + Avec A G c := rfl

theorem fdet_eq (a b c : Fin 3 → ℝ) : fdet a b c =
    (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 + (a 0 * b 1 - a 1 * b 0) * c 2 := by
  simp [fdet, Matrix.det_fin_three]; ring

theorem fdet_smul_mid (p u v : Fin 3 → ℝ) (c : ℝ) : fdet p (c • u) v = c * fdet p u v := by
  simp only [fdet_eq, Pi.smul_apply, smul_eq_mul]; ring

theorem fdet_add_mid (p u u' v : Fin 3 → ℝ) : fdet p (u + u') v = fdet p u v + fdet p u' v := by
  simp only [fdet_eq, Pi.add_apply]; ring

/-- frame identity, vector form -/
theorem crossF_key (E : Matrix (Fin 3) (Fin 3) ℝ) (a x : Fin 3 → ℝ) :
    E *ᵥ crossF (Eᵀ *ᵥ a) (Eᵀ *ᵥ x) = E.det • crossF a x := by
  ext i
  fin_cases i <;>
    simp [crossF, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.det_fin_three] <;> ring

theorem cross_emb (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) (σ y : Fin 3 → ℝ) :
    Minimality.cross (WithLp.toLp 2 ((Eᵀ)⁻¹ *ᵥ σ)) (emb E y) =
      emb E (E.det⁻¹ • crossF σ ((Eᵀ * E) *ᵥ y)) := by
  have hu : IsUnit (Eᵀ).det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hE.ne'
  have h1 : Eᵀ *ᵥ ((Eᵀ)⁻¹ *ᵥ σ) = σ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h2 := crossF_key E ((Eᵀ)⁻¹ *ᵥ σ) (E *ᵥ y)
  rw [h1, Matrix.mulVec_mulVec] at h2
  have h4 : emb E (E.det⁻¹ • crossF σ ((Eᵀ * E) *ᵥ y)) =
      WithLp.toLp 2 (crossF ((Eᵀ)⁻¹ *ᵥ σ) (E *ᵥ y)) := by
    unfold emb
    rw [Matrix.mulVec_smul, h2, smul_smul, inv_mul_cancel₀ hE.ne', one_smul]
  rw [h4]
  ext i
  fin_cases i <;> simp [Minimality.cross, crossF, emb_apply]

theorem emb_add (E : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    emb E a + emb E b = emb E (a + b) := by
  ext i; simp [emb_apply, Matrix.mulVec_add]

theorem tilt_row (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) (σ : Fin 3 → ℝ)
    (A : Fin 3 → Fin 6 → ℝ) (y p v : Fin 3 → ℝ) :
    Minimality.det3 (emb E p)
      (Minimality.cross (WithLp.toLp 2 ((Eᵀ)⁻¹ *ᵥ σ)) (emb E y) +
        emb E (E.det⁻¹ • Avec A (Eᵀ * E))) (emb E v) = fdet p (uvec σ A (Eᵀ * E) y) v := by
  rw [cross_emb E hE, emb_add, det3_emb]
  have : E.det⁻¹ • crossF σ ((Eᵀ * E) *ᵥ y) + E.det⁻¹ • Avec A (Eᵀ * E) =
      E.det⁻¹ • uvec σ A (Eᵀ * E) y := by
    rw [uvec, smul_add]
  rw [this]
  show E.det * fdet p _ v = _
  rw [fdet_smul_mid, ← mul_assoc, mul_inv_cancel₀ hE.ne', one_mul]

theorem tr_spinM (σ : Fin 3 → ℝ) (A : Fin 3 → Fin 6 → ℝ) (v p y : Fin 3 → ℝ)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : ∀ a b, G a b = G b a) :
    ∑ a, ∑ b, G a b * spinM σ A v p y a b = fdet p (uvec σ A G y) v := by
  have h10 := hG 1 0
  have h20 := hG 2 0
  have h21 := hG 2 1
  rw [fdet_eq]
  simp only [uvec_apply, Avec_apply]
  simp [spinM, crossF, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
    h10, h20, h21]
  ring

theorem trace_pos_sqrt {n : ℕ} (G S : Fin n → Fin n → ℝ)
    (hquad : ∀ r : Fin n → ℝ, r ≠ 0 → 0 < ∑ a, ∑ b, r a * G a b * r b)
    (hoff : ∀ a b, a ≠ b → G a b ≤ 0)
    (hdiag : ∀ a, 0 ≤ S a a) (hex : ∃ a, 0 < S a a)
    (hpair : ∀ a b, a ≠ b → S a b ≤ Real.sqrt (S a a * S b b)) :
    0 < ∑ a, ∑ b, G a b * S a b := by
  set r : Fin n → ℝ := fun a => Real.sqrt (S a a) with hr
  have key : ∀ a b, G a b * (r a * r b) ≤ G a b * S a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have : r a * r a = S a a := Real.mul_self_sqrt (hdiag a)
      rw [this]
    · have h1 : S a b ≤ r a * r b := by
        have := hpair a b hab
        rwa [Real.sqrt_mul (hdiag a)] at this
      exact mul_le_mul_of_nonpos_left h1 (hoff a b hab)
  obtain ⟨a0, ha0⟩ := hex
  have hr0 : r ≠ 0 := fun h => by
    have := congrFun h a0
    simp only [hr, Pi.zero_apply] at this
    exact ha0.ne' ((Real.sqrt_eq_zero (hdiag a0)).1 this)
  calc (0:ℝ) < ∑ a, ∑ b, r a * G a b * r b := hquad r hr0
    _ = ∑ a, ∑ b, G a b * (r a * r b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring
    _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => key a b


theorem isRupert_of_pivot_spin_ob1 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : Finset (Fin 3 → ℝ)) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hGo : ∀ a b, a ≠ b → (Eᵀ * E) a b ≤ 0)
    (ρ σ : ι → Fin 3 → ℝ)
    (htrip : ∀ t, ∃ (k : ℕ) (_ : NeZero k) (_ : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ),
      Function.Injective y ∧ (∀ i, y i ∈ Y) ∧ ρ t ∈ closure (cellSet Y y) ∧
        σ t ∈ closure (convSet y))
    (v sg : κ → Fin 3 → ℝ) (A : κ → Fin 3 → Fin 6 → ℝ)
    (y0 y1 : κ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hv : ∀ i, v i ≠ 0)
    (hview : ∀ i, ∀ y ∈ Y, SpinTri Y (v i) y ∨ SpinCorner Y (v i) (y0 i y) (y1 i y) y)
    (hcert : ∀ e : κ → (Fin 3 → ℝ) × Bool,
      (∀ i, (e i).1 ∈ Y ∧ SpinCorner Y (v i) (y0 i (e i).1) (y1 i (e i).1) (e i).1) →
      ∃ (α : ι → ℝ) (μ : κ → ℝ), (∀ t, 0 ≤ α t) ∧ (∀ i, 0 ≤ μ i) ∧
        (let S := spinS α ρ σ μ (fun i => spinM (sg i) (A i) (v i)
            (rowP (y0 i (e i).1) (y1 i (e i).1) (e i).1 (e i).2) (e i).1)
         (∀ a, 0 ≤ S a a) ∧ (∃ a, 0 < S a a) ∧
          ∀ a b, a ≠ b → S a b ≤ Real.sqrt (S a a * S b b))) :
    IsRupert (Y.image (emb E)) := by
  classical
  by_contra hnot
  set G := Eᵀ * E with hGdef
  have hGs : ∀ a b, G a b = G b a := fun a b => by
    simp [hGdef, Matrix.mul_apply, mul_comm]
  have hquad : ∀ r : Fin 3 → ℝ, r ≠ 0 → 0 < ∑ a, ∑ b, r a * G a b * r b := fun r hr => by
    have h := gram_pos E hE hr
    have e : (G *ᵥ r) ⬝ᵥ r = ∑ a, ∑ b, r a * G a b * r b := by
      simp only [mulVec, dotProduct, Fin.sum_univ_three]; ring
    rwa [e] at h
  have hpiv : ∀ t, 0 ≤ (G *ᵥ σ t) ⬝ᵥ ρ t := fun t => by
    by_contra h
    push Not at h
    obtain ⟨k, hk0, hk, y, hy, hyY, hρ, hσ⟩ := htrip t
    exact hnot (isRupert_of_conv_pair_closure hk E hE y hy Y hyY hρ hσ h)
  have hitem : ∀ i, ∃ y ∈ Y, ∃ b : Bool, SpinCorner Y (v i) (y0 i y) (y1 i y) y ∧
      fdet (rowP (y0 i y) (y1 i y) y b) (uvec (sg i) (A i) G y) (v i) ≤ 0 := by
    intro i
    by_contra hcon
    push Not at hcon
    apply hnot
    have hw : emb E (v i) ≠ 0 := fun h => hv i (emb_injective hE.ne' (by rw [h]; ext j; simp [emb_apply]))
    refine isRupert_of_tiltCert _ (emb E (v i)) hw (WithLp.toLp 2 ((Eᵀ)⁻¹ *ᵥ sg i))
      (emb E (E.det⁻¹ • Avec (A i) G)) ?_
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rcases hview i y hy with ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4⟩ | ⟨h0, h1', hw'⟩
    · right
      refine ⟨emb E a, Finset.mem_image_of_mem _ ha, emb E b, Finset.mem_image_of_mem _ hb,
        emb E c, Finset.mem_image_of_mem _ hc, ?_, ?_, ?_, ?_⟩ <;>
        simp only [← emb_sub, det3_emb] <;> exact mul_pos hE ‹_›
    · left
      have hr1 := hcon y hy true ⟨h0, h1', hw'⟩
      have hr2 := hcon y hy false ⟨h0, h1', hw'⟩
      refine ⟨emb E (y0 i y), Finset.mem_image_of_mem _ h0, emb E (y1 i y),
        Finset.mem_image_of_mem _ h1', ?_, ?_, ?_⟩
      · simp only [← emb_sub, det3_emb]; exact mul_pos hE hw'
      · rw [← emb_sub, tilt_row E hE]; simpa [rowP] using hr1
      · rw [← emb_sub, tilt_row E hE]; simpa [rowP] using hr2
  choose y hyY b hC hrow using hitem
  obtain ⟨α, μ, hα, hμ, hSS⟩ := hcert (fun i => (y i, b i)) (fun i => ⟨hyY i, hC i⟩)
  obtain ⟨hd, hex, hp⟩ := hSS
  set Mi : κ → Fin 3 → Fin 3 → ℝ := fun i => spinM (sg i) (A i) (v i)
    (rowP (y0 i (y i)) (y1 i (y i)) (y i) (b i)) (y i) with hMi
  have hpos := trace_pos_sqrt G (spinS α ρ σ μ Mi) hquad hGo hd hex hp
  have e1 : ∑ a, ∑ b', G a b' * spinS α ρ σ μ Mi a b' =
      (∑ a, ∑ b', G a b' * pivM α ρ σ a b') + ∑ i, μ i * ∑ a, ∑ b', G a b' * Mi i a b' := by
    have h : ∀ a b', G a b' * spinS α ρ σ μ Mi a b' =
        G a b' * pivM α ρ σ a b' + ∑ i, μ i * (G a b' * Mi i a b') := fun a b' => by
      rw [spinS, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [h, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    have inner : ∀ a : Fin 3, ∑ b', ∑ i, μ i * (G a b' * Mi i a b') =
        ∑ i, ∑ b', μ i * (G a b' * Mi i a b') := fun a => Finset.sum_comm
    simp_rw [inner]
    rw [Finset.sum_comm]
  have e2 : ∀ i, ∑ a, ∑ b', G a b' * Mi i a b' = fdet (rowP (y0 i (y i)) (y1 i (y i)) (y i) (b i))
      (uvec (sg i) (A i) G (y i)) (v i) := fun i => tr_spinM _ _ _ _ _ G hGs
  have e3 := sum_pivot_eq G hGs α ρ σ
  have h4 : 0 ≤ ∑ t, α t * ((G *ᵥ σ t) ⬝ᵥ ρ t) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (hα t) (hpiv t)
  have h5 : ∑ i, μ i * ∑ a, ∑ b', G a b' * Mi i a b' ≤ 0 :=
    Finset.sum_nonpos fun i _ => by rw [e2 i]; exact mul_nonpos_of_nonneg_of_nonpos (hμ i) (hrow i)
  linarith

end

end Minimality.CornerEQ
