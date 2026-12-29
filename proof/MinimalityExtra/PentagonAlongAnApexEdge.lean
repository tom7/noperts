module

public import MinimalityExtra.AnEdgeAndOneMoreView
public import MinimalityExtra.TwoWalls
public import MinimalityExtra.EdgeViewOfABipyramid
public import MinimalityExtra.AnglesOfABipyramid
public import MinimalityExtra.PentagonOutline
public import MinimalityExtra.EdgeShadowRules

/-!
# A pentagon shadow along an apex edge

Proof of `BipyramidWithAPentagonShadowAlongAnApexEdgeIsLocallyRupert` and of
`BipyramidWithAPentagonShadowAlongAnApexEdgeBySignsIsLocallyRupert`.

- `never_two_peaks`: The heights do not fall into any case of `TwoPeaksAtAnEdge`. This is a statement about numbers.
- `Faces`: The ten faces and the three equations. `Faces.numbers`: What follows from them.
- `Solid`: The hypotheses with a view. `Solid.finish`: The theorem for one solid.
- `support`, `outline_perm`, `det_comb`, `independent`, `has_two_peaks`: Small facts about outlines and determinants.
- `ex_solid`, `ex_isLocallyRupert`, `ex2_isLocallyRupert`: examples.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace PentagonAlongAnApexEdge

open Minimality.TricappedViews (on off off')
open PlaneThroughTwoEdges (Bip outer_of)
open TwoWalls (outline_b coordinates)
open EdgeViewOfABipyramid (adjoint_inner)
open AnglesOfABipyramid (bip_of)
open TwoFaces (UnimodalOutline)

/-- The heights. `P`, `B`, `C`, `E`, `A`, `Q` are the heights of the vertices `5`, `1`, `2`, `4`, `0`, `6` over the vertex `3`, and `t`, `G` come from the normal of `015`. -/
theorem never_two_peaks {P B C E A Q a b m i d f J c k h t G : ℝ} (a0 : 0 < a) (b0 : 0 < b) (m0 : 0 < m) (c0 : 0 < c) (d0 : 0 < d) (k0 : 0 < k)
    (iJ : i ≤ J) (J1 : J < 1) (km : k ≤ J * m) (six : 0 < J * m - k + c * m + k * b - m) (L0 : 0 < b * f - d * m) (t0 : 0 < t) (G0 : 0 < G)
    (h0 : 0 < h) (ht : h ≤ b * t) (hb : h ≤ b) (hn : b * t ≤ 1 ∨ b * t ≤ m * G)
    (A1 : J + c * t + k * G = 1) (B1 : i - d * t + f * G = 1)
    (hP : P = a * C + b * E - m * Q) (hA : A = J * P + c * E + k * Q) (hB : B = i * P - d * E + f * Q) (PB : P < B) (row : b * E ≤ h * P)
    (CP : P ≤ C) (C0 : 0 ≤ C) (AP : P ≤ A) :
    ¬ TwoPeaksAtAnEdge P B C 0 E A := by
  have i1 : m * A = (J * m - k) * P + (c * m + k * b) * E + k * a * C := by subst hA; rw [hP]; ring
  have i2 : m * B = -(f - i * m) * P + (b * f - d * m) * E + f * a * C := by subst hB; rw [hP]; ring
  have iii : f * A - k * B = (J * f - i * k) * P + (c * f + k * d) * E := by subst hA hB; ring
  have β0 : 0 ≤ J * m - k := by linarith
  have Gfk : G * (f - k) = J - i + (c + d) * t := by linear_combination B1 - A1
  have fk : 0 < f - k := pos_of_mul_pos_right (by rw [Gfk]; linarith [mul_pos (add_pos c0 d0) t0]) G0.le
  have P_of : 0 ≤ E → 0 ≤ P := fun E0 => nonneg_of_mul_nonneg_right ((mul_nonneg b0.le E0).trans row) h0
  rintro (⟨CP', AP', h3⟩ | ⟨BC, BA, h3⟩ | ⟨-, E0, AE, -⟩ | ⟨EA, E0, C0', -⟩)
  · obtain ⟨C1, AE⟩ : C ≤ 0 ∧ A ≤ E := by
      rcases h3 with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩ <;> exact ⟨by assumption, by assumption⟩
    have C00 : C = 0 := le_antisymm C1 C0
    have P00 : P = 0 := le_antisymm (by linarith) (by linarith)
    have A00 : A = 0 := by linarith
    have E00 : E = 0 := by
      refine le_antisymm ?_ (by linarith)
      rw [P00, mul_zero] at row
      exact nonpos_of_mul_nonpos_right row b0
    rw [P00, A00, E00] at iii
    have : k * B = 0 := by linarith
    have : B = 0 := (mul_eq_zero.1 this).resolve_left k0.ne'
    linarith
  · have EA : E ≤ A := by
      rcases h3 with ⟨-, -, h2⟩ | ⟨h2, -, -⟩ <;> assumption
    have e : f * (1 - J) - k * (1 - i) = (c * f + d * k) * t := by linear_combination -f * A1 + k * B1
    have cfdk : 0 < c * f + d * k := add_pos (mul_pos c0 (by linarith)) (mul_pos d0 k0)
    have tPE : t * P < E := by
      refine lt_of_mul_lt_mul_left (a := c * f + d * k) ?_ cfdk.le
      have h1 := mul_lt_mul_of_pos_left PB fk
      have h2 := mul_le_mul_of_nonneg_left BA (show 0 ≤ f by linarith)
      rw [← mul_assoc, ← e]; linarith
    have h1 := mul_lt_mul_of_pos_left tPE b0
    have Pn : P < 0 := by
      by_contra! P0
      linarith [mul_le_mul_of_nonneg_right ht P0]
    have En : E < 0 := by
      have h2 := mul_neg_of_pos_of_neg h0 Pn
      exact neg_of_mul_neg_right (a := b) (by linarith) b0.le
    have al : f - k ≤ f - i * m + (J * m - k) := by linarith [mul_le_mul_of_nonneg_right iJ m0.le]
    have main : (f - i * m + (J * m - k)) * -P ≤ (b * f - d * m - c * m - k * b) * -E := by
      have mBA := mul_le_mul_of_nonneg_left BA m0.le
      have aC : 0 ≤ a * ((f - k) * C) := mul_nonneg a0.le (mul_nonneg fk.le C0)
      linarith
    rcases hn with t1 | n0
    · have h2 := mul_le_mul_of_nonneg_right al (show 0 ≤ -P by linarith)
      have h3 : (b * f - d * m - c * m - k * b) * -E ≤ (b * (f - k)) * -E :=
        mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (add_pos c0 d0).le m0.le]) (by linarith)
      have h4 : -P ≤ b * -E := le_of_mul_le_mul_left (a := f - k) (by linarith) fk
      have h5 := mul_le_mul_of_nonpos_right t1 Pn.le
      linarith
    · have key : t * (b * f - d * m - c * m - k * b) < f - i * m + (J * m - k) := by
        have e2 : G * (t * (b * f - d * m - c * m - k * b) - (f - i * m + (J * m - k))) = -(G * (f - k)) + (m * G - b * t) * (i - J - (c + d) * t) := by
          linear_combination (b * t) * Gfk
        have h2 : (m * G - b * t) * (i - J - (c + d) * t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [mul_pos (add_pos c0 d0) t0])
        have h3 := mul_pos G0 fk
        have := neg_of_mul_neg_right (a := G) (b := t * (b * f - d * m - c * m - k * b) - (f - i * m + (J * m - k))) (by linarith) G0.le
        linarith
      rcases le_or_gt (b * f - d * m - c * m - k * b) 0 with s | s
      · have h2 := mul_nonpos_of_nonpos_of_nonneg s (show 0 ≤ -E by linarith)
        have h3 := mul_pos (fk.trans_le al) (neg_pos.2 Pn)
        linarith
      · have h2 := mul_lt_mul_of_pos_left (show -E < t * -P by linarith) s
        have h3 := mul_lt_mul_of_pos_right key (neg_pos.2 Pn)
        linarith
  · have P0 := P_of E0
    have EP : E ≤ P := le_of_mul_le_mul_left (row.trans (mul_le_mul_of_nonneg_right hb P0)) b0
    have h1 := mul_le_mul_of_nonneg_left AE m0.le
    have h2 := mul_le_mul_of_nonneg_left EP β0
    have h3 : 0 ≤ k * a * C := mul_nonneg (mul_pos k0 a0).le C0
    have h4 : 0 ≤ (J * m - k + c * m + k * b - m) * E := mul_nonneg six.le E0
    have E00 : E = 0 := by
      have : (J * m - k + c * m + k * b - m) * E ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right this six) E0
    have C00 : C = 0 := by
      subst E00
      have : k * a * C ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right this (mul_pos k0 a0)) C0
    subst E00 C00
    have Pβ : (J * m - k) * P ≤ 0 := by linarith
    rcases β0.lt_or_eq with β | β
    · have P00 : P = 0 := le_antisymm (nonpos_of_mul_nonpos_right Pβ β) P0
      have Q00 : Q = 0 := by
        have : m * Q = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left m0.ne'
      rw [hB, P00, Q00] at PB; simp at PB
    · have h5 := mul_lt_mul_of_pos_left PB m0
      have al : 0 ≤ f - i * m := by linarith [mul_le_mul_of_nonneg_right iJ m0.le]
      linarith [mul_nonneg al P0, mul_nonneg m0.le P0]
  · have C00 : C = 0 := le_antisymm C0' C0
    have h1 := mul_lt_mul_of_pos_left PB m0
    have h2 := mul_nonpos_of_nonneg_of_nonpos L0.le E0
    have al : 0 < f - i * m + m := by linarith [mul_le_mul_of_nonneg_right iJ m0.le, mul_le_mul_of_nonneg_right J1.le m0.le]
    rw [C00, mul_zero] at i2
    have Pn : P < 0 := neg_of_mul_neg_right (a := f - i * m + m) (by linarith) al.le
    have En : E < 0 := by
      have h3 := mul_neg_of_pos_of_neg h0 Pn
      exact neg_of_mul_neg_right (a := b) (by linarith) b0.le
    have h4 : max P E < 0 := max_lt Pn En
    have h5 := mul_le_mul_of_nonneg_left (le_max_left P E) β0
    have h6 := mul_le_mul_of_nonneg_left (le_max_right P E) (show 0 ≤ c * m + k * b by linarith [mul_pos c0 m0, mul_pos k0 b0])
    have h7 := mul_le_mul_of_nonneg_left (max_le AP EA) m0.le
    have h8 := mul_neg_of_pos_of_neg six h4
    rw [C00, mul_zero] at i1
    linarith

/-- The ten faces and the three equations. -/
structure Faces (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k : ℝ) : Prop where
  a0 : IsOuterNormal x {0, 1, 5} (U 0)
  a1 : IsOuterNormal x {1, 2, 5} (U 1)
  a2 : IsOuterNormal x {2, 3, 5} (U 2)
  a3 : IsOuterNormal x {3, 4, 5} (U 3)
  a4 : IsOuterNormal x {0, 4, 5} (U 4)
  b0 : IsOuterNormal x {0, 1, 6} (V 0)
  b1 : IsOuterNormal x {1, 2, 6} (V 1)
  b2 : IsOuterNormal x {2, 3, 6} (V 2)
  b3 : IsOuterNormal x {3, 4, 6} (V 3)
  b4 : IsOuterNormal x {0, 4, 6} (V 4)
  hm : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3)
  hA : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3)
  hB : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3)
  c0 : 0 < c
  d0 : 0 < d
  iJ : i ≤ J
  J1 : J < 1
  km : k ≤ J * m
  six : ⟪U 4, x 2 - x 3⟫ < 0
  v4 : 0 < ⟪V 4, x 1 - x 5⟫

/-- The hypotheses with a view. -/
structure Solid (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k h : ℝ) : Prop extends Faces x U V a b m i d f J c k where
  hn : ⟪U 0, b • (x 4 - x 3) - (x 5 - x 3)⟫ ≤ 0 ∨ ⟪U 0, b • (x 4 - x 3) - m • (x 6 - x 3)⟫ ≤ 0
  h0 : 0 < h
  h1 : h ≤ 1
  hw : b • (x 4 - x 3) - h • (x 5 - x 3) ∈ closure {u | 0 < ⟪U 0, u⟫ ∧ ⟪U 1, u⟫ < 0 ∧ 0 < ⟪U 3, u⟫ ∧ 0 < ⟪V 0, u⟫ ∧ ⟪V 1, u⟫ < 0 ∧ ⟪V 2, u⟫ < 0}

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k h : ℝ}

/-- A support of an edge of the outline that two faces share. -/
theorem support {t1 t2 : Finset (Fin 7)} {n1 n2 : ℝ³} (h1 : IsOuterNormal x t1 n1) (h2 : IsOuterNormal x t2 n2) {α β : ℝ} (α0 : 0 ≤ α) (β0 : 0 ≤ β) (v j : Fin 7)
    (v1 : v ∈ t1) (v2 : v ∈ t2) (hj : 0 < α ∧ j ∉ t1 ∨ 0 < β ∧ j ∉ t2) : ⟪α • n1 + β • n2, x j - x v⟫ < 0 := by
  have l : ∀ (t : Finset (Fin 7)) (n : ℝ³), IsOuterNormal x t n → v ∈ t → ⟪n, x j - x v⟫ ≤ 0 := fun t n hn hv => by
    by_cases hj : j ∈ t
    · exact (on hn j v hj hv).le
    · exact (off hn j v hj hv).le
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases hj with ⟨p, hj⟩ | ⟨p, hj⟩
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg p (off h1 j v hj v1)) (mul_nonpos_of_nonneg_of_nonpos β0 (l _ _ h2 v2))
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos α0 (l _ _ h1 v1)) (mul_neg_of_pos_of_neg p (off h2 j v hj v2))

theorem reindex {u : ℝ³} {r : Fin 4 → Fin 7} (σ : Equiv.Perm (Fin 7)) (H : HasOutline x u r) : HasOutline (fun j => x (σ j)) (-u) (fun j => σ.symm (r j)) := by
  refine ⟨neg_ne_zero.2 H.1, fun l => ?_⟩
  obtain ⟨n, n1, n2, n3⟩ := H.2 l
  refine ⟨n, by rw [inner_neg_right, n1, neg_zero], by simpa only [Equiv.apply_symm_apply] using n2, fun j j1 j2 => ?_⟩
  simpa only [Equiv.apply_symm_apply] using n3 (σ j) (fun e => j1 ((σ.eq_symm_apply).2 e)) (fun e => j2 ((σ.eq_symm_apply).2 e))

theorem det_comb (p e g : ℝ³) (α β γ : ℝ) :
    det3 (α • p + β • e + γ • g) e g = α * det3 p e g ∧ det3 p (α • p + β • e + γ • g) g = β * det3 p e g ∧ det3 p e (α • p + β • e + γ • g) = γ * det3 p e g := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem independent {p e g n1 n2 n3 : ℝ³} (p1 : ⟪n1, p⟫ ≠ 0) (e1 : ⟪n1, e⟫ = 0) (g1 : ⟪n1, g⟫ = 0) (p2 : ⟪n2, p⟫ = 0) (e2 : ⟪n2, e⟫ ≠ 0) (p3 : ⟪n3, p⟫ = 0) (e3 : ⟪n3, e⟫ = 0) (g3 : ⟪n3, g⟫ ≠ 0) :
    det3 p e g ≠ 0 := by
  intro z
  have key : det3 n1 n2 n3 * det3 p e g =
      ⟪n1, p⟫ * (⟪n2, e⟫ * ⟪n3, g⟫ - ⟪n2, g⟫ * ⟪n3, e⟫) - ⟪n1, e⟫ * (⟪n2, p⟫ * ⟪n3, g⟫ - ⟪n2, g⟫ * ⟪n3, p⟫) + ⟪n1, g⟫ * (⟪n2, p⟫ * ⟪n3, e⟫ - ⟪n2, e⟫ * ⟪n3, p⟫) := by
    simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  rw [z, mul_zero, e1, g1, p2, p3, e3] at key
  exact mul_ne_zero p1 (mul_ne_zero e2 g3) (by linear_combination -key)

theorem Faces.ev (W : Faces x U V a b m i d f J c k) (n : ℝ³) :
    ⟪n, x 5 - x 3⟫ = a * ⟪n, x 2 - x 3⟫ + b * ⟪n, x 4 - x 3⟫ - m * ⟪n, x 6 - x 3⟫ ∧
      ⟪n, x 0 - x 3⟫ = J * ⟪n, x 5 - x 3⟫ + c * ⟪n, x 4 - x 3⟫ + k * ⟪n, x 6 - x 3⟫ ∧ ⟪n, x 1 - x 3⟫ = i * ⟪n, x 5 - x 3⟫ - d * ⟪n, x 4 - x 3⟫ + f * ⟪n, x 6 - x 3⟫ := by
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [W.hm]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  · conv_lhs => rw [W.hA]
    simp only [inner_add_right, real_inner_smul_right]
  · conv_lhs => rw [W.hB]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]

theorem shift (n : ℝ³) (p q o : ℝ³) : ⟪n, p - q⟫ = ⟪n, p - o⟫ - ⟪n, q - o⟫ := by
  rw [← inner_sub_right, sub_sub_sub_cancel_right]

/-- Two determinants that have the same sign. -/
theorem Faces.sides (W : Faces x U V a b m i d f J c k) (a0 : 0 < a) (K0 : d * (1 - a + m) < b * (i + f - 1))
    (Δ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0) :
    0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) := by
  have e1 : x 1 - x 5 = (i - 1) • (x 5 - x 3) + (-d) • (x 4 - x 3) + f • (x 6 - x 3) := by
    rw [← sub_sub_sub_cancel_right (x 1) (x 5) (x 3), W.hB]; module
  have e2 : x 2 - x 5 = ((1 - a) / a) • (x 5 - x 3) + (-(b / a)) • (x 4 - x 3) + (m / a) • (x 6 - x 3) := by
    have eC : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
      rw [eq_inv_smul_iff₀ a0.ne']
      conv_rhs => rw [W.hm]
      module
    rw [← sub_sub_sub_cancel_right (x 2) (x 5) (x 3), eC]
    match_scalars <;> field_simp
    ring
  have e3 : x 3 - x 5 = -(x 5 - x 3) := by abel
  have e4 : x 6 - x 5 = (x 6 - x 3) - (x 5 - x 3) := by abel
  have d3 : det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) = d * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
    rw [e1, e3, e4]; simp only [det3, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have d2 : det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) = (b * (i + f - 1) - d * (1 - a + m)) / a * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
    rw [e1, e2, e4]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
  rw [d2, d3]
  have : 0 < d * ((b * (i + f - 1) - d * (1 - a + m)) / a) := mul_pos W.d0 (div_pos (sub_pos.2 K0) a0)
  have := mul_pos this (mul_self_pos.2 Δ)
  linarith

/-- What the faces say about the numbers. `p0`, `t`, `G` come from the normal of `015`, and `p1`, `s`, `g` from the normal of `125`. -/
theorem Faces.numbers (W : Faces x U V a b m i d f J c k) :
    0 < a ∧ 0 < b ∧ 0 < m ∧ 0 < k ∧ 0 < b * f - d * m ∧ d * (1 - a + m) < b * (i + f - 1) ∧ 0 < J * m - k + c * m + k * b - m ∧
    det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 ∧
    ∃ p0 t G p1 s g : ℝ, 0 < p0 ∧ ⟪U 0, x 5 - x 3⟫ = p0 ∧ ⟪U 0, x 4 - x 3⟫ = t * p0 ∧ ⟪U 0, x 6 - x 3⟫ = G * p0 ∧
      0 < p1 ∧ ⟪U 1, x 5 - x 3⟫ = p1 ∧ ⟪U 1, x 4 - x 3⟫ = s * p1 ∧ ⟪U 1, x 6 - x 3⟫ = g * p1 ∧
      J + c * t + k * G = 1 ∧ i - d * t + f * G = 1 ∧ 0 < G ∧ G < 1 ∧ t < 1 ∧ g < G ∧ a = 1 - b * s + m * g ∧ m * G < a - 1 + b * t := by
  have c0 := W.c0
  have d0 := W.d0
  have iJ := W.iJ
  have J1 := W.J1
  have ev := W.ev
  have V3p : ⟪V 3, x 5 - x 3⟫ < 0 := off W.b3 5 3
  have V3e : ⟪V 3, x 4 - x 3⟫ = 0 := on W.b3 4 3
  have V3g : ⟪V 3, x 6 - x 3⟫ = 0 := on W.b3 6 3
  have V3C : ⟪V 3, x 2 - x 3⟫ < 0 := off W.b3 2 3
  have U3p : ⟪U 3, x 5 - x 3⟫ = 0 := on W.a3 5 3
  have U3e : ⟪U 3, x 4 - x 3⟫ = 0 := on W.a3 4 3
  have U3g : ⟪U 3, x 6 - x 3⟫ < 0 := off W.a3 6 3
  have U3C : ⟪U 3, x 2 - x 3⟫ < 0 := off W.a3 2 3
  have U2p : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
  have U2C : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
  have U2e : ⟪U 2, x 4 - x 3⟫ < 0 := off W.a2 4 3
  have U2g : ⟪U 2, x 6 - x 3⟫ < 0 := off W.a2 6 3
  have U2m : b * ⟪U 2, x 4 - x 3⟫ = m * ⟪U 2, x 6 - x 3⟫ := by
    have e := (ev (U 2)).1
    rw [U2p, U2C] at e; linarith
  have a0 : 0 < a := by
    have e := (ev (V 3)).1
    rw [V3e, V3g] at e
    exact pos_of_mul_neg_left (b := ⟪V 3, x 2 - x 3⟫) (by linarith) V3C.le
  have m0 : 0 < m := by
    have e := (ev (U 3)).1
    rw [U3p, U3e] at e
    refine pos_of_mul_neg_left (b := ⟪U 3, x 6 - x 3⟫) ?_ U3g.le
    linarith [mul_neg_of_pos_of_neg a0 U3C]
  have b0 : 0 < b := pos_of_mul_neg_left (b := ⟪U 2, x 4 - x 3⟫) (U2m ▸ mul_neg_of_pos_of_neg m0 U2g) U2e.le
  have k0 : 0 < k := by
    have e := (ev (U 3)).2.1
    rw [U3p, U3e] at e
    have h1 : ⟪U 3, x 0 - x 3⟫ < 0 := off W.a3 0 3
    exact pos_of_mul_neg_left (b := ⟪U 3, x 6 - x 3⟫) (by linarith) U3g.le
  have L0 : 0 < b * f - d * m := by
    have e := (ev (U 2)).2.2
    rw [U2p] at e
    have h1 : ⟪U 2, x 1 - x 3⟫ < 0 := off W.a2 1 3
    have e' : (b * f - d * m) * ⟪U 2, x 6 - x 3⟫ = b * ⟪U 2, x 1 - x 3⟫ := by linear_combination -b * e + d * U2m
    exact pos_of_mul_neg_left (b := ⟪U 2, x 6 - x 3⟫) (e' ▸ mul_neg_of_pos_of_neg b0 h1) U2g.le
  have six : 0 < J * m - k + c * m + k * b - m := by
    obtain ⟨q, hq⟩ : ∃ y, y = ⟪U 4, x 5 - x 3⟫ := ⟨_, rfl⟩
    have q0 : 0 < q := hq ▸ off' W.a4 5 3
    have eA : ⟪U 4, x 0 - x 3⟫ = q := by
      have := on W.a4 0 5
      rw [shift _ _ _ (x 3), ← hq] at this; linarith
    have eE : ⟪U 4, x 4 - x 3⟫ = q := by
      have := on W.a4 4 5
      rw [shift _ _ _ (x 3), ← hq] at this; linarith
    have e1 := (ev (U 4)).1
    have e2 := (ev (U 4)).2.1
    rw [← hq, eE] at e1
    rw [eA, ← hq, eE] at e2
    have h1 := mul_neg_of_pos_of_neg (mul_pos k0 a0) W.six
    have : (-(J * m - k + c * m + k * b - m)) * q < 0 := by
      have e3 : (-(J * m - k + c * m + k * b - m)) * q = k * a * ⟪U 4, x 2 - x 3⟫ := by linear_combination k * e1 + m * e2
      rw [e3]; exact h1
    exact neg_lt_zero.1 (neg_of_mul_neg_left this q0.le)
  obtain ⟨p0, hp0⟩ : ∃ y, y = ⟪U 0, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P0 : 0 < p0 := hp0 ▸ off' W.a0 5 3
  obtain ⟨t, ht⟩ : ∃ t, ⟪U 0, x 4 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  obtain ⟨G, hG⟩ : ∃ t, ⟪U 0, x 6 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  have below : ∀ j : Fin 7, j ∉ ({0, 1, 5} : Finset (Fin 7)) → ⟪U 0, x j - x 3⟫ < p0 := fun j hj => by
    have := off W.a0 j 5 hj
    rw [shift _ _ _ (x 3), ← hp0] at this; linarith
  have level : ∀ j : Fin 7, j ∈ ({0, 1, 5} : Finset (Fin 7)) → ⟪U 0, x j - x 3⟫ = p0 := fun j hj => by
    have := on W.a0 j 5 hj
    rw [shift _ _ _ (x 3), ← hp0] at this; linarith
  have G1 : G < 1 := by
    have h1 := below 6 (by decide)
    rw [hG] at h1
    exact lt_of_mul_lt_mul_right (a := p0) (by linarith) P0.le
  have t1 : t < 1 := by
    have h1 := below 4 (by decide)
    rw [ht] at h1
    exact lt_of_mul_lt_mul_right (a := p0) (by linarith) P0.le
  have A1 : J + c * t + k * G = 1 := by
    have e := (ev (U 0)).2.1
    rw [level 0 (by decide), ← hp0, ht, hG] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  have B1 : i - d * t + f * G = 1 := by
    have e := (ev (U 0)).2.2
    rw [level 1 (by decide), ← hp0, ht, hG] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  obtain ⟨p1, hp1⟩ : ∃ y, y = ⟪U 1, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P1 : 0 < p1 := hp1 ▸ off' W.a1 5 3
  obtain ⟨s, hs⟩ : ∃ t, ⟪U 1, x 4 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
  obtain ⟨g, hg⟩ : ∃ t, ⟪U 1, x 6 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
  have level1 : ∀ j : Fin 7, j ∈ ({1, 2, 5} : Finset (Fin 7)) → ⟪U 1, x j - x 3⟫ = p1 := fun j hj => by
    have := on W.a1 j 5 hj
    rw [shift _ _ _ (x 3), ← hp1] at this; linarith
  have C2 : a = 1 - b * s + m * g := by
    have e := (ev (U 1)).1
    rw [level1 2 (by decide), ← hp1, hs, hg] at e
    exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
  have B2 : i - d * s + f * g = 1 := by
    have e := (ev (U 1)).2.2
    rw [level1 1 (by decide), ← hp1, hs, hg] at e
    exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
  have G0 : 0 < G := by
    have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
    have e : G * (c * f + d * k) = c * (1 - i) + d * (1 - J) := by linear_combination d * A1 + c * B1
    exact pos_of_mul_pos_left (b := c * f + d * k) (e ▸ add_pos (mul_pos c0 (by linarith)) (mul_pos d0 (sub_pos.2 J1))) (add_pos (mul_pos c0 f0) (mul_pos d0 k0)).le
  have Cn : m * G < a - 1 + b * t := by
    have h1 := below 2 (by decide)
    have e := (ev (U 0)).1
    rw [← hp0, ht, hG] at e
    have h2 := mul_lt_mul_of_pos_left h1 a0
    have : (m * G) * p0 < (a - 1 + b * t) * p0 := by linarith
    exact lt_of_mul_lt_mul_right this P0.le
  have gG : g < G := by
    have e : d * (t - s) = f * (G - g) := by linear_combination B2 - B1
    have h1 := mul_lt_mul_of_pos_left (show m * (G - g) < b * (t - s) by linarith) d0
    have : 0 < (b * f - d * m) * (G - g) := by
      have e2 : d * (b * (t - s)) = b * f * (G - g) := by linear_combination b * e
      linarith
    exact sub_pos.1 (pos_of_mul_pos_right this L0.le)
  have K0 : d * (1 - a + m) < b * (i + f - 1) := by
    have e : b * (1 - i) - d * (a - 1) = (b * f - d * m) * g := by linear_combination -d * C2 - b * B2
    linarith [mul_lt_mul_of_pos_left (gG.trans G1) L0]
  have Δ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 :=
    independent (n1 := V 3) (n2 := U 2) (n3 := U 3) V3p.ne V3e V3g U2p U2e.ne U3p U3e U3g.ne
  exact ⟨a0, b0, m0, k0, L0, K0, six, Δ, p0, t, G, p1, s, g, P0, hp0.symm, ht, hG, P1, hp1.symm, hs, hg, A1, B1, G0, G1, t1, gG, C2, Cn⟩

theorem Faces.map (W : Faces x U V a b m i d f J c k) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Faces (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) a b m i d f J c k := by
  have n : ∀ {t n}, IsOuterNormal x t n → IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) n) := fun h i hi j => by
    simpa only [adjoint_inner] using h i hi j
  exact
    { a0 := n W.a0, a1 := n W.a1, a2 := n W.a2, a3 := n W.a3, a4 := n W.a4, b0 := n W.b0, b1 := n W.b1, b2 := n W.b2, b3 := n W.b3, b4 := n W.b4
      hm := by simp only [← map_sub, ← map_smul, ← map_add]; rw [← W.hm]
      hA := by simp only [← map_sub, ← map_smul, ← map_add]; rw [← W.hA]
      hB := by simp only [← map_sub, ← map_smul, ← map_add]; rw [← W.hB]
      c0 := W.c0, d0 := W.d0, iJ := W.iJ, J1 := W.J1, km := W.km
      six := by rw [← map_sub, adjoint_inner]; exact W.six
      v4 := by rw [← map_sub, adjoint_inner]; exact W.v4 }

theorem Solid.map (W : Solid x U V a b m i d f J c k h) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Solid (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) a b m i d f J c k h :=
  { W.toFaces.map A with
    hn := by simp only [← map_sub, ← map_smul, adjoint_inner]; exact W.hn
    h0 := W.h0
    h1 := W.h1
    hw := by
      simp only [← map_sub, ← map_smul]
      refine map_mem_closure (LinearMap.continuous_of_finiteDimensional (A : ℝ³ →ₗ[ℝ] ℝ³)) W.hw fun u hu => ?_
      simpa only [Set.mem_ofPred_eq, LinearEquiv.coe_coe, adjoint_inner] using hu }

theorem outline_perm {u : ℝ³} {r : Fin 5 → Fin 7} (σ : Equiv.Perm (Fin 7)) (H : HasOutline (fun j => x (σ j)) u r) : HasOutline x u (fun j => σ (r j)) := by
  refine ⟨H.1, fun l => ?_⟩
  obtain ⟨n, n1, n2, n3⟩ := H.2 l
  refine ⟨n, n1, n2, fun j j1 j2 => ?_⟩
  simpa only [Equiv.apply_symm_apply] using n3 (σ.symm j) (fun e => j1 ((σ.symm_apply_eq).1 e)) (fun e => j2 ((σ.symm_apply_eq).1 e))

/-- In a view along an edge of a solid that is not locally Rupert, with a pentagon as shadow, the heights have two peaks. -/
theorem has_two_peaks {n : ℕ} {y : Fin n → ℝ³} {p : ℝ³} {r : Fin 5 → Fin n} (hr : Function.Injective r) (H : HasOutline y (p - y (r 0)) r)
    (hL : ¬ IsLocallyRupert (univ.image (Fin.cons p y : Fin (n + 1) → ℝ³))) :
    let v := p - y (r 0)
    TwoPeaksAtAnEdge ⟪v, y (r 0)⟫ ⟪v, p⟫ ⟪v, y (r 1)⟫ ⟪v, y (r 2)⟫ ⟪v, y (r 3)⟫ ⟪v, y (r 4)⟫ := by
  intro v
  have pq : ⟪v, y (r 0)⟫ < ⟪v, p⟫ := by rw [← sub_pos, ← inner_sub_right]; exact real_inner_self_pos.2 H.1
  have one : ∀ b, (b = 0 ∨ b = (r 0).succ) → ¬ UnimodalOutline ![⟪v, (Fin.cons p y : Fin (n + 1) → ℝ³) b⟫, ⟪v, y (r 1)⟫, ⟪v, y (r 2)⟫, ⟪v, y (r 3)⟫, ⟪v, y (r 4)⟫] := by
    rintro b hb ⟨q, hq⟩
    have e : ∀ l, ⟪v, (Fin.cons p y : Fin (n + 1) → ℝ³) (EdgeRow.corner r b l)⟫ =
        (![⟪v, (Fin.cons p y : Fin (n + 1) → ℝ³) b⟫, ⟪v, y (r 1)⟫, ⟪v, y (r 2)⟫, ⟪v, y (r 3)⟫, ⟪v, y (r 4)⟫] : Fin 5 → ℝ) l := by
      intro l; fin_cases l <;> rfl
    have near : ∀ a c : ℝ³, ⟪v, a⟫ < ⟪v, c⟫ → ∀ᶠ w in 𝓝 v, ⟪a, w⟫ < ⟪c, w⟫ := fun a c h => by
      rw [real_inner_comm, real_inner_comm c] at h
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h
    have ev : ∀ᶠ w in 𝓝 v, ∀ i, i ≠ q → i ≠ q + 1 → ⟪(Fin.cons p y : Fin (n + 1) → ℝ³) (EdgeRow.corner r b i), w⟫ < ⟪(Fin.cons p y : Fin (n + 1) → ℝ³) (EdgeRow.corner r b (i - 1)), w⟫ ∨
        ⟪(Fin.cons p y : Fin (n + 1) → ℝ³) (EdgeRow.corner r b i), w⟫ < ⟪(Fin.cons p y : Fin (n + 1) → ℝ³) (EdgeRow.corner r b (i + 1)), w⟫ := by
      refine eventually_all.2 fun i => ?_
      by_cases h1 : i = q
      · exact .of_forall fun _ h => absurd h1 h
      by_cases h2 : i = q + 1
      · exact .of_forall fun _ _ h => absurd h2 h
      rcases hq i h1 h2 with h | h
      · exact (near _ _ (by simp only [e]; exact h)).mono fun _ h _ _ => .inl h
      · exact (near _ _ (by simp only [e]; exact h)).mono fun _ h _ _ => .inr h
    have he := EdgeRow.near_edge (x := y) (a := p) (by decide) hr H hb
    obtain ⟨w, ho, hw⟩ := ((mem_closure_iff_frequently.1 he).and_eventually ev).exists
    exact hL (LeverPentagon.locallyRupert_of_outline (Nat.le_add_left 2 2) (EdgeRow.corner_injective hr hb) ho q hw)
  exact (EdgeRow.twoPeaks_iff pq).2 ⟨one _ (.inr rfl), one _ (.inl rfl)⟩

/-- The rows of the pentagon `5 2 3 4 0`, in which `54` passes in front of `20`, at the view from `1` to `5`. -/
theorem Faces.rows (W : Faces x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x))
    (H : x 5 - x 1 ∈ closure {w | HasOutline x w ![5, 2, 3, 4, 0]}) :
    0 ≤ ⟪x 5 - x 1, x 5 - x 2⟫ ∧ 0 ≤ ⟪x 5 - x 1, x 3 - x 2⟫ ∧ 0 ≤ ⟪x 5 - x 1, x 5 - x 0⟫ := by
  obtain ⟨a0, b0, m0, k0, L0, -, six, Δ, -⟩ := W.numbers
  have c0 := W.c0
  have J1 := W.J1
  have β0 : 0 ≤ J * m - k := sub_nonneg.2 W.km
  have βm : J * m - k < m := by linarith [mul_le_mul_of_nonneg_right J1.le m0.le]
  obtain ⟨l, hl⟩ : ∃ l, l = c * m + k * b := ⟨_, rfl⟩
  have l0 : 0 < l := hl ▸ add_pos (mul_pos c0 m0) (mul_pos k0 b0)
  have eA : x 0 = x 3 + (x 0 - x 3) := by abel
  have e2 : x 2 = x 3 + (x 2 - x 3) := by abel
  have e4 : x 4 = x 3 + (x 4 - x 3) := by abel
  have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
  have eg : x 6 - x 3 = m⁻¹ • (a • (x 2 - x 3) + b • (x 4 - x 3) - (x 5 - x 3)) := by
    rw [eq_inv_smul_iff₀ m0.ne']
    conv_rhs => rw [W.hm]
    module
  have rel : ((J * m - k + l - m + a * k) / l) • x (![5, 2, 3, 4, 0] 2) + (m / l) • x (![5, 2, 3, 4, 0] 4) =
      ((J * m - k) / l) • x (![5, 2, 3, 4, 0] 0) + (a * k / l) • x (![5, 2, 3, 4, 0] 1) + x (![5, 2, 3, 4, 0] 3) := by
    change ((J * m - k + l - m + a * k) / l) • x 3 + (m / l) • x 0 = ((J * m - k) / l) • x 5 + (a * k / l) • x 2 + x 4
    conv_lhs => rw [eA, W.hA, eg]
    conv_rhs => rw [e2, e4, e5]
    have l1 := l0.ne'
    have m1 := m0.ne'
    match_scalars <;> field_simp <;> (try rw [hl]) <;> ring
  have P := pentagonalOutlineInequalities 7 x ![5, 2, 3, 4, 0] ((J * m - k) / l) (a * k / l) ((J * m - k + l - m + a * k) / l) (m / l)
    (by decide) (div_nonneg β0 l0.le) (div_nonneg (mul_pos a0 k0).le l0.le) (by field_simp; ring) rel hL
  have κ0 : 0 ≤ m / l - (J * m - k) / l := by rw [← sub_div]; exact div_nonneg (by linarith) l0.le
  have κ1 : m / l - (J * m - k) / l ≤ 1 := by rw [← sub_div, div_le_one l0]; linarith
  -- the crossing
  have hu : x 5 - x 1 ∈ closure {u | HasOutline x u ![5, 2, 3, 4, 0] ∧ ∃ y ∈ segment ℝ (x 5) (x 4), ∃ z ∈ segment ℝ (x 2) (x 0), ∃ t : ℝ, 0 < t ∧ y - z = t • u} := by
    obtain ⟨N, hN⟩ : ∃ N : Set ℝ³, N = {w | 0 < det3 (x 2 - x 5) (x 3 - x 5) w * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)} := ⟨_, rfl⟩
    have oN : IsOpen N := by
      rw [hN]; unfold det3
      exact isOpen_lt (by fun_prop) (by fun_prop)
    have eC : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
      rw [eq_inv_smul_iff₀ a0.ne']
      conv_rhs => rw [W.hm]
      module
    have e25 : x 2 - x 5 = (x 2 - x 3) - (x 5 - x 3) := by abel
    have e35 : x 3 - x 5 = -(x 5 - x 3) := by abel
    have e45 : x 4 - x 5 = (x 4 - x 3) - (x 5 - x 3) := by abel
    have e05 : x 0 - x 5 = (x 0 - x 3) - (x 5 - x 3) := by abel
    have e51 : x 5 - x 1 = (x 5 - x 3) - (x 1 - x 3) := by abel
    have d1 : det3 (x 2 - x 5) (x 3 - x 5) (x 5 - x 1) = (b * f - d * m) / a * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
      rw [e25, e35, e51, W.hB, eC]; simp only [det3, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    have d2 : PentagonOutline.vol (x 5) (x 2) (x 4) (x 0) = -((J * m - k + c * m + k * b - m + a * k) / a) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
      unfold PentagonOutline.vol
      rw [e25, e45, e05, eC, W.hA]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    have wN : x 5 - x 1 ∈ N := by
      rw [hN]; change 0 < _ * _
      rw [d1, mul_assoc]
      exact mul_pos (div_pos L0 a0) (mul_self_pos.2 Δ)
    refine closure_mono ?_ (oN.inter_closure ⟨wN, H⟩)
    rintro w ⟨wN, ho⟩
    refine ⟨ho, ?_⟩
    have hr : Function.Injective (![5, 2, 3, 4, 0] : Fin 5 → Fin 7) := by decide
    obtain ⟨s, hs⟩ := PentagonOutline.turns_of_outline (by decide) hr ho
    have A := PentagonOutline.areas hr hs
    refine PentagonOutline.crossing (s := s) (A 0 1 3 (by decide) (by decide)) (A 0 3 4 (by decide) (by decide)) (A 0 1 4 (by decide) (by decide)) (A 1 3 4 (by decide) (by decide)) ?_
    have h1 : 0 < s * det3 (x 2 - x 5) (x 3 - x 5) w := A 0 1 2 (by decide) (by decide)
    rw [hN] at wN
    change 0 < det3 (x 2 - x 5) (x 3 - x 5) w * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) at wN
    have h2 : 0 < s * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
      have h3 := mul_pos h1 wN
      have h4 : 0 < (s * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)) * det3 (x 2 - x 5) (x 3 - x 5) w ^ 2 := by linarith
      exact pos_of_mul_pos_left h4 (sq_nonneg _)
    change s * PentagonOutline.vol (x 5) (x 2) (x 4) (x 0) < 0
    rw [d2]
    have h5 : 0 < (J * m - k + c * m + k * b - m + a * k) / a := div_pos (add_pos six (mul_pos a0 k0)) a0
    have := mul_pos h5 h2
    linarith
  exact ⟨(P _ (.inl rfl)).2 _ hu, (P _ (.inr (.inl ⟨κ1, rfl⟩))).2 _ hu, (P _ (.inr (.inr (.inl ⟨κ0, rfl⟩)))).2 _ hu⟩

/-- The view along the edge from `5` to `1`: The heights have two peaks, and near this view from the other side the five vertices `5 2 3 4 0` are the outline. -/
theorem Faces.edge (W : Faces x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (hx : Function.Injective x) :
    TwoPeaksAtAnEdge ⟪x 1 - x 5, x 5⟫ ⟪x 1 - x 5, x 1⟫ ⟪x 1 - x 5, x 2⟫ ⟪x 1 - x 5, x 3⟫ ⟪x 1 - x 5, x 4⟫ ⟪x 1 - x 5, x 0⟫ ∧
      x 5 - x 1 ∈ closure {w | HasOutline x w ![5, 2, 3, 4, 0]} := by
  obtain ⟨-, b0, -⟩ := W.numbers
  have i1 : i < 1 := W.iJ.trans_lt W.J1
  have ev := W.ev
  have d0 := W.d0
  have U3p : ⟪U 3, x 5 - x 3⟫ = 0 := on W.a3 5 3
  have U3e : ⟪U 3, x 4 - x 3⟫ = 0 := on W.a3 4 3
  have U3g : ⟪U 3, x 6 - x 3⟫ < 0 := off W.a3 6 3
  have V3p : ⟪V 3, x 5 - x 3⟫ < 0 := off W.b3 5 3
  have V3e : ⟪V 3, x 4 - x 3⟫ = 0 := on W.b3 4 3
  have V3g : ⟪V 3, x 6 - x 3⟫ = 0 := on W.b3 6 3
  have U2p : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
  have U2e : ⟪U 2, x 4 - x 3⟫ < 0 := off W.a2 4 3
  -- `236`
  have V2g : ⟪V 2, x 6 - x 3⟫ = 0 := on W.b2 6 3
  have V2e : ⟪V 2, x 4 - x 3⟫ < 0 := off W.b2 4 3
  have V2p : ⟪V 2, x 5 - x 3⟫ = b * ⟪V 2, x 4 - x 3⟫ := by
    have e := (ev (V 2)).1
    have h1 : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
    rw [h1, V2g] at e; linarith
  have V2B : ⟪V 2, x 1 - x 3⟫ = (i * b - d) * ⟪V 2, x 4 - x 3⟫ := by
    rw [(ev (V 2)).2.2, V2p, V2g]; ring
  have di : d < i * b := by
    have h1 : ⟪V 2, x 1 - x 3⟫ < 0 := off W.b2 1 3
    rw [V2B] at h1
    exact sub_pos.1 (pos_of_mul_neg_left (b := ⟪V 2, x 4 - x 3⟫) h1 V2e.le)
  -- the pentagon along the edge `15`
  have n15 : x 1 - x 5 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  have o : HasOutline (fun j => x ((![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7) j)) (x 1 - x 5) ![4, 1, 2, 3, 0] := by
    have split : ∀ n : ℝ³, ⟪n, x 1 - x 5⟫ = ⟪n, x 1 - x 3⟫ - ⟪n, x 5 - x 3⟫ := fun n => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
    have u0 : ⟪U 0, x 1 - x 5⟫ = 0 := on W.a0 1 5
    have u1 : ⟪U 1, x 1 - x 5⟫ = 0 := on W.a1 1 5
    have u2 : ⟪U 2, x 1 - x 5⟫ < 0 := off W.a2 1 5
    have u3 : ⟪U 3, x 1 - x 5⟫ < 0 := off W.a3 1 5
    have u4 : ⟪U 4, x 1 - x 5⟫ < 0 := off W.a4 1 5
    have v2 : 0 < ⟪V 2, x 1 - x 5⟫ := by
      rw [split, V2B, V2p, ← sub_mul]
      exact mul_pos_of_neg_of_neg (by linarith [mul_pos b0 (sub_pos.2 i1)]) V2e
    have v3 : 0 < ⟪V 3, x 1 - x 5⟫ := by
      rw [split, (ev (V 3)).2.2, V3e, V3g]
      linarith [mul_pos (sub_pos.2 i1) (neg_pos.2 V3p)]
    have v4 := W.v4
    have edge : ∀ (l : Fin 5) (t1 t2 : Finset (Fin 7)) (n1 n2 : ℝ³), IsOuterNormal x t1 n1 → IsOuterNormal x t2 n2 → ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α * ⟪n1, x 1 - x 5⟫ + β * ⟪n2, x 1 - x 5⟫ = 0 →
        let v := (![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7) ((![4, 1, 2, 3, 0] : Fin 5 → Fin 6) l)
        let v' := (![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7) ((![4, 1, 2, 3, 0] : Fin 5 → Fin 6) (l + 1))
        v ∈ t1 → v ∈ t2 → v' ∈ t1 → v' ∈ t2 →
        (∀ j : Fin 6, j ≠ (![4, 1, 2, 3, 0] : Fin 5 → Fin 6) l → j ≠ (![4, 1, 2, 3, 0] : Fin 5 → Fin 6) (l + 1) →
          0 < α ∧ (![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7) j ∉ t1 ∨ 0 < β ∧ (![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7) j ∉ t2) →
        ∃ n : ℝ³, ⟪n, x 1 - x 5⟫ = 0 ∧ ⟪n, x v' - x v⟫ = 0 ∧ ∀ j : Fin 6, j ≠ (![4, 1, 2, 3, 0] : Fin 5 → Fin 6) l → j ≠ (![4, 1, 2, 3, 0] : Fin 5 → Fin 6) (l + 1) →
          ⟪n, x ((![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7) j) - x v⟫ < 0 := by
      intro l t1 t2 n1 n2 h1 h2 α β α0 β0 perp v v' m1 m2 m3 m4 hj
      refine ⟨α • n1 + β • n2, ?_, ?_, fun j j1 j2 => support h1 h2 α0 β0 v _ m1 m2 (hj j j1 j2)⟩
      · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, perp]
      · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, on h1 v' v m3 m1, on h2 v' v m4 m2, mul_zero, mul_zero, add_zero]
    refine ⟨n15, fun l => ?_⟩
    fin_cases l
    · refine edge 0 _ _ _ _ W.a1 W.a1 1 0 zero_le_one le_rfl (by rw [u1]; ring) (by decide) (by decide) (by decide) (by decide) fun j j1 j2 => .inl ⟨one_pos, ?_⟩
      revert j; decide
    · refine edge 1 _ _ _ _ W.a2 W.b2 ⟪V 2, x 1 - x 5⟫ (-⟪U 2, x 1 - x 5⟫) v2.le (neg_pos.2 u2).le (by ring) (by decide) (by decide) (by decide) (by decide) fun j j1 j2 => ?_
      rw [and_iff_right v2, and_iff_right (neg_pos.2 u2)]
      revert j; decide
    · refine edge 2 _ _ _ _ W.a3 W.b3 ⟪V 3, x 1 - x 5⟫ (-⟪U 3, x 1 - x 5⟫) v3.le (neg_pos.2 u3).le (by ring) (by decide) (by decide) (by decide) (by decide) fun j j1 j2 => ?_
      rw [and_iff_right v3, and_iff_right (neg_pos.2 u3)]
      revert j; decide
    · refine edge 3 _ _ _ _ W.a4 W.b4 ⟪V 4, x 1 - x 5⟫ (-⟪U 4, x 1 - x 5⟫) v4.le (neg_pos.2 u4).le (by ring) (by decide) (by decide) (by decide) (by decide) fun j j1 j2 => ?_
      rw [and_iff_right v4, and_iff_right (neg_pos.2 u4)]
      revert j; decide
    · refine edge 4 _ _ _ _ W.a0 W.a0 1 0 zero_le_one le_rfl (by rw [u0]; ring) (by decide) (by decide) (by decide) (by decide) fun j j1 j2 => .inl ⟨one_pos, ?_⟩
      revert j; decide
  -- the swap of the names `0` and `1`
  have e : (Fin.cons (x 1) (fun j => x ((![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7) j)) : Fin 7 → ℝ³) = fun j => x (Equiv.swap (0 : Fin 7) 1 j) := by
    funext j
    fin_cases j <;> rfl
  have img : univ.image (fun j => x (Equiv.swap (0 : Fin 7) 1 j)) = univ.image x := by
    change univ.image (x ∘ Equiv.swap (0 : Fin 7) 1) = _
    rw [← Finset.image_image, Finset.image_univ_equiv]
  have hL' : ¬ IsLocallyRupert (univ.image (Fin.cons (x 1) (fun j => x ((![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7) j)) : Fin 7 → ℝ³)) := by
    rw [e, img]; exact hL
  have hn' : ∀ u, RisesInView (fun j => x (Equiv.swap (0 : Fin 7) 1 j)) u (x 1 - x 5) → 0 < ⟪x 1 - x 5, u⟫ := fun u hu =>
    hu.pos (img.symm ▸ hL) n15
  have q : ∀ l : Fin 5, (![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7) ((![4, 1, 2, 3, 0] : Fin 5 → Fin 6) l) = (![5, 2, 3, 4, 0] : Fin 5 → Fin 7) l := by decide
  have two := has_two_peaks (y := fun j => x ((![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 7) j)) (p := x 1) (r := ![4, 1, 2, 3, 0]) (by decide) o hL'
  simp only [q] at two
  have near : x 5 - x 1 ∈ closure {w | HasOutline x w ![5, 2, 3, 4, 0]} := by
    have h1 := EdgeRow.near_edge (a := x 1) (by decide) (by decide : Function.Injective (![4, 1, 2, 3, 0] : Fin 5 → Fin 6)) o (.inr rfl)
    rw [e] at h1
    have h2 := map_mem_closure (t := {w | HasOutline x w ![5, 2, 3, 4, 0]}) continuous_neg h1 fun w hw => by
      have h3 := outline_perm (Equiv.swap (0 : Fin 7) 1) hw
      have h4 : (fun j => Equiv.swap (0 : Fin 7) 1 (EdgeRow.corner (![4, 1, 2, 3, 0] : Fin 5 → Fin 6) (Fin.succ 4) j)) = ![5, 2, 3, 4, 0] := by decide
      rw [show (![4, 1, 2, 3, 0] : Fin 5 → Fin 6) 0 = 4 from rfl, h4] at h3
      refine ⟨neg_ne_zero.2 h3.1, fun l => ?_⟩
      obtain ⟨n, n1, n2⟩ := h3.2 l
      exact ⟨n, by rw [inner_neg_right, n1, neg_zero], n2⟩
    simp only [q, neg_sub] at h2
    exact h2
  exact ⟨two, near⟩

theorem Solid.finish (W : Solid x U V a b m i d f J c k h) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨σ0, H⟩ : ∃ s, Bip x s 5 6 U V := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4
  obtain ⟨a0, b0, m0, k0, L0, K0, six, Δ, p0, t, G, p1, s, g1, P0, hp0, ht, hG, P1, hp1, hs, hg1, A1, B1, G0, G1, t1, gG, C2, Cn⟩ := W.toFaces.numbers
  have d0 := W.d0
  have c0 := W.c0
  have h1 := W.h1
  have J1 := W.J1
  have i1 : i < 1 := W.iJ.trans_lt J1
  have ev := W.ev
  have U3p : ⟪U 3, x 5 - x 3⟫ = 0 := on W.a3 5 3
  have U3e : ⟪U 3, x 4 - x 3⟫ = 0 := on W.a3 4 3
  have U3g : ⟪U 3, x 6 - x 3⟫ < 0 := off W.a3 6 3
  have V3p : ⟪V 3, x 5 - x 3⟫ < 0 := off W.b3 5 3
  have V3e : ⟪V 3, x 4 - x 3⟫ = 0 := on W.b3 4 3
  have V3g : ⟪V 3, x 6 - x 3⟫ = 0 := on W.b3 6 3
  have U2p : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
  have U2e : ⟪U 2, x 4 - x 3⟫ < 0 := off W.a2 4 3
  -- the view in the plane of `345`
  have w0 : 0 ≤ ⟪U 0, b • (x 4 - x 3) - h • (x 5 - x 3)⟫ :=
    closure_minimal (fun u hu => by exact hu.1.le) (isClosed_le continuous_const (by fun_prop : Continuous fun u : ℝ³ => ⟪U 0, u⟫)) W.hw
  simp only [inner_sub_right, real_inner_smul_right, hp0, ht] at w0
  have ht' : h ≤ b * t := le_of_mul_le_mul_right (a := p0) (by linarith) P0
  have t0 : 0 < t := pos_of_mul_pos_right (W.h0.trans_le ht') b0.le
  have hn : b * t ≤ 1 ∨ b * t ≤ m * G := by
    refine W.hn.imp (fun q => ?_) fun q => ?_
    · simp only [inner_sub_right, real_inner_smul_right, hp0, ht] at q
      exact le_of_mul_le_mul_right (a := p0) (by linarith) P0
    · simp only [inner_sub_right, real_inner_smul_right, ht, hG] at q
      exact le_of_mul_le_mul_right (a := p0) (by linarith) P0
  -- `236`
  have V2g : ⟪V 2, x 6 - x 3⟫ = 0 := on W.b2 6 3
  have V2e : ⟪V 2, x 4 - x 3⟫ < 0 := off W.b2 4 3
  have V2p : ⟪V 2, x 5 - x 3⟫ = b * ⟪V 2, x 4 - x 3⟫ := by
    have e := (ev (V 2)).1
    have h1 : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
    rw [h1, V2g] at e; linarith
  have V2B : ⟪V 2, x 1 - x 3⟫ = (i * b - d) * ⟪V 2, x 4 - x 3⟫ := by
    rw [(ev (V 2)).2.2, V2p, V2g]; ring
  have di : d < i * b := by
    have h1 : ⟪V 2, x 1 - x 3⟫ < 0 := off W.b2 1 3
    rw [V2B] at h1
    exact sub_pos.1 (pos_of_mul_neg_left (b := ⟪V 2, x 4 - x 3⟫) h1 V2e.le)
  have n15 : x 1 - x 5 ≠ 0 := sub_ne_zero.2 (H.hx.ne (by decide))
  obtain ⟨two, near⟩ := W.toFaces.edge hL H.hx
  obtain ⟨r1, r2, r3⟩ := W.toFaces.rows hL near
  have d0 := W.d0
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos W.d0 m0) (sub_pos.1 L0)) b0.le
  have img : univ.image (fun j => x (Equiv.swap (0 : Fin 7) 1 j)) = univ.image x := by
    change univ.image (x ∘ Equiv.swap (0 : Fin 7) 1) = _
    rw [← Finset.image_image, Finset.image_univ_equiv]
  have hn' : ∀ u, RisesInView (fun j => x (Equiv.swap (0 : Fin 7) 1 j)) u (x 1 - x 5) → 0 < ⟪x 1 - x 5, u⟫ := fun u hu =>
    hu.pos (img.symm ▸ hL) n15
  -- the row of the view in the plane of `345`
  have Δ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 :=
    independent (n1 := V 3) (n2 := U 2) (n3 := U 3) V3p.ne V3e V3g U2p U2e.ne U3p U3e U3g.ne
  have row : ⟪x 1 - x 5, b • (x 4 - x 3) - h • (x 5 - x 3)⟫ ≤ 0 := by
    obtain ⟨α, hα⟩ : ∃ α : ℝ³ → ℝ, α = fun u => det3 u (x 4 - x 3) (x 6 - x 3) / det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ α : ℝ³ → ℝ, α = fun u => det3 (x 5 - x 3) u (x 6 - x 3) / det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := ⟨_, rfl⟩
    obtain ⟨γ, hγ⟩ : ∃ α : ℝ³ → ℝ, α = fun u => det3 (x 5 - x 3) (x 4 - x 3) u / det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := ⟨_, rfl⟩
    have cα : Continuous α := by rw [hα]; unfold det3; fun_prop
    have cβ : Continuous β := by rw [hβ]; unfold det3; fun_prop
    have cγ : Continuous γ := by rw [hγ]; unfold det3; fun_prop
    let N : Set ℝ³ := {u | ⟪U 2, u⟫ < 0 ∧ 0 < ⟪V 3, u⟫ ∧ 0 < β u ∧ β u < d * (α u + γ u) + β u * (i + f) ∧ 0 < β u * f + γ u * d ∧ 0 < β u * i + α u * d}
    have oN : IsOpen N := by
      refine IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_)))) <;> exact isOpen_lt (by fun_prop) (by fun_prop)
    have wN : b • (x 4 - x 3) - h • (x 5 - x 3) ∈ N := by
      have ec : b • (x 4 - x 3) - h • (x 5 - x 3) = (-h) • (x 5 - x 3) + b • (x 4 - x 3) + (0 : ℝ) • (x 6 - x 3) := by module
      obtain ⟨d1, d2, d3⟩ := det_comb (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) (-h) b 0
      have αw : α (b • (x 4 - x 3) - h • (x 5 - x 3)) = -h := by rw [hα]; dsimp only; rw [ec, d1, mul_div_cancel_right₀ _ Δ]
      have βw : β (b • (x 4 - x 3) - h • (x 5 - x 3)) = b := by rw [hβ]; dsimp only; rw [ec, d2, mul_div_cancel_right₀ _ Δ]
      have γw : γ (b • (x 4 - x 3) - h • (x 5 - x 3)) = 0 := by rw [hγ]; dsimp only; rw [ec, d3, mul_div_cancel_right₀ _ Δ]
      have hd : h * d ≤ d := mul_le_of_le_one_left d0.le h1
      have tG : i - d * t = 1 - f * G := by linarith
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, U2p, mul_zero, sub_zero]; exact mul_neg_of_pos_of_neg b0 U2e
      · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, V3e, mul_zero, zero_sub]; exact neg_pos.2 (mul_neg_of_pos_of_neg W.h0 V3p)
      · rw [βw]; exact b0
      · rw [αw, βw, γw]
        have k1 := mul_le_mul_of_nonneg_left ht' d0.le
        have k2 := mul_pos (mul_pos b0 f0) (sub_pos.2 G1)
        have k3 : b * (i - d * t) = b * (1 - f * G) := by rw [tG]
        linarith
      · rw [βw, γw, zero_mul, add_zero]; exact mul_pos b0 f0
      · rw [αw, βw]; linarith
    refine closure_minimal (t := {u | ⟪x 1 - x 5, u⟫ ≤ 0}) (s := N ∩ {u | 0 < ⟪U 0, u⟫ ∧ ⟪U 1, u⟫ < 0 ∧ 0 < ⟪U 3, u⟫ ∧ 0 < ⟪V 0, u⟫ ∧ ⟪V 1, u⟫ < 0 ∧ ⟪V 2, u⟫ < 0}) ?_
      (isClosed_le (by fun_prop) continuous_const) (oN.inter_closure ⟨wN, W.hw⟩)
    rintro u ⟨⟨n2, p3, β0, βD, ν0, ν1⟩, q0, q1, q3, r0, r1, r2⟩
    have h3 : 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) := by
      have e1 : x 1 - x 5 = (i - 1) • (x 5 - x 3) + (-d) • (x 4 - x 3) + f • (x 6 - x 3) := by
        rw [← sub_sub_sub_cancel_right (x 1) (x 5) (x 3), W.hB]; module
      have e2 : x 2 - x 5 = ((1 - a) / a) • (x 5 - x 3) + (-(b / a)) • (x 4 - x 3) + (m / a) • (x 6 - x 3) := by
        have eC : x 2 - x 3 = a⁻¹ • ((x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3)) := by
          rw [eq_inv_smul_iff₀ a0.ne']
          conv_rhs => rw [W.hm]
          module
        rw [← sub_sub_sub_cancel_right (x 2) (x 5) (x 3), eC]
        match_scalars <;> field_simp
        ring
      have e3 : x 3 - x 5 = -(x 5 - x 3) := by abel
      have e4 : x 6 - x 5 = (x 6 - x 3) - (x 5 - x 3) := by abel
      have d3 : det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) = d * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
        rw [e1, e3, e4]; simp only [det3, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have d2 : det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) = (b * (i + f - 1) - d * (1 - a + m)) / a * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
        rw [e1, e2, e4]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
      rw [d2, d3]
      have : 0 < d * ((b * (i + f - 1) - d * (1 - a + m)) / a) := mul_pos d0 (div_pos (sub_pos.2 K0) a0)
      have := mul_pos this (mul_self_pos.2 Δ)
      linarith
    have O := (outline_b H h3 q0 q1 n2 q3 r0 r1 r2 p3).1
    have R : RisesInView (fun j => x (Equiv.swap (0 : Fin 7) 1 j)) (-u) (x 1 - x 5) := by
      have O' := reindex (Equiv.swap (0 : Fin 7) 1) (PentagonOutline.outline_rot O 1)
      refine ⟨_, ?_, O', ?_, ?_⟩
      · exact (Equiv.swap (0 : Fin 7) 1).symm.injective.comp (by decide)
      · simp only [Equiv.apply_symm_apply]
        change (∃ y ∈ openSegment ℝ (x 3) (x 1), ∃ z ∈ openSegment ℝ (x 6) (x 5), ∃ t : ℝ, 0 ≤ t ∧ y - z = t • -u)
        obtain ⟨D, hD⟩ : ∃ D, D = d * (α u + γ u) + β u * (i + f) := ⟨_, rfl⟩
        rw [← hD] at βD
        have D0 : 0 < D := β0.trans βD
        have eu : u = α u • (x 5 - x 3) + β u • (x 4 - x 3) + γ u • (x 6 - x 3) := by
          rw [hα, hβ, hγ]; exact coordinates Δ u
        have l1 : β u / D < 1 := (div_lt_one D0).2 βD
        have μ0 : 0 < (β u * f + γ u * d) / D := div_pos ν0 D0
        have μ1 : 0 < (β u * i + α u * d) / D := div_pos ν1 D0
        have μs : (β u * i + α u * d) / D + (β u * f + γ u * d) / D = 1 := by
          rw [← add_div, div_eq_one_iff_eq D0.ne', hD]; ring
        refine ⟨x 3 + (β u / D) • (x 1 - x 3), ?_, ((β u * f + γ u * d) / D) • x 6 + ((β u * i + α u * d) / D) • x 5, ?_, d / D, (div_pos d0 D0).le, ?_⟩
        · rw [openSegment_eq_image']
          exact ⟨_, ⟨div_pos β0 D0, l1⟩, rfl⟩
        · exact ⟨_, _, μ0, μ1, by rw [add_comm]; exact μs, rfl⟩
        · have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
          have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
          conv_rhs => rw [eu]
          rw [W.hB]
          conv_lhs => arg 2; rw [e5, e6]
          have μ1' : (β u * i + α u * d) / D = 1 - (β u * f + γ u * d) / D := by linarith
          rw [μ1']
          match_scalars <;> field_simp <;> (try rw [hD]) <;> ring
      · simp only [Equiv.apply_symm_apply]
        refine ⟨x 1, ?_, x 5, ?_, 1, one_pos, (one_smul _ _).symm⟩
        · exact right_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
    have := hn' (-u) R
    rw [inner_neg_right] at this
    exact (neg_pos.1 this).le
  -- the heights
  have PB : ⟪x 1 - x 5, x 5 - x 3⟫ < ⟪x 1 - x 5, x 1 - x 3⟫ := by
    have n0 : 0 < ⟪x 1 - x 5, x 1 - x 5⟫ := real_inner_self_pos.2 n15
    conv at n0 => rhs; arg 3; rw [show x 1 - x 5 = (x 1 - x 3) - (x 5 - x 3) by abel]
    rw [inner_sub_right] at n0
    linarith
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right] at row
  have flip : ∀ q : ℝ³, ⟪x 5 - x 1, q⟫ = -⟪x 1 - x 5, q⟫ := fun q => by rw [← neg_sub, inner_neg_left]
  rw [flip, shift _ _ _ (x 3)] at r1 r2 r3
  rw [sub_self, inner_zero_right] at r2
  refine never_two_peaks a0 b0 m0 c0 d0 k0 W.iJ J1 W.km six L0 t0 G0 W.h0 ht' (ht'.trans (mul_le_of_le_one_right b0.le t1.le)) hn A1 B1
    (ev _).1 (ev _).2.1 (ev _).2.2 PB (by linarith) (by linarith) (by linarith) (by linarith) ?_
  have e0 : (0 : ℝ) = ⟪x 1 - x 5, x 3⟫ - ⟪x 1 - x 5, x 3⟫ := (sub_self _).symm
  rw [e0]
  unfold TwoPeaksAtAnEdge at two ⊢
  simpa only [inner_sub_right, sub_le_sub_iff_right] using two

/-- The theorem by signs, for one solid. -/
theorem Faces.finish (W : Faces x U V a b m i d f J c k) (tv : 0 < ⟪U 0, x 4 - x 3⟫)
    (hn : ⟪U 0, b • (x 4 - x 3) - (x 5 - x 3)⟫ ≤ 0 ∨ ⟪U 0, b • (x 4 - x 3) - m • (x 6 - x 3)⟫ ≤ 0)
    (wide : 0 ≤ ⟪U 0, b • (x 4 - x 3) - (1 + m - a) • (x 5 - x 3)⟫) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (x i)) := by
  obtain ⟨a0, b0, m0, k0, L0, K0, -, Δ, p0, t, G, p1, s, g1, P0, hp0, ht, hG, P1, hp1, hs, hg1, A1, B1, G0, G1, t1, gG, C2, Cn⟩ := W.numbers
  have c0 := W.c0
  have d0 := W.d0
  have ev := W.ev
  have t0 : 0 < t := pos_of_mul_pos_left (ht ▸ tv) P0.le
  have wide' : 0 ≤ a - 1 - m + b * t := by
    simp only [inner_sub_right, real_inner_smul_right, hp0, ht] at wide
    exact nonneg_of_mul_nonneg_left (b := p0) (by linarith) P0
  rcases lt_or_ge a m with am | am
  · -- the angle at `2` is narrow
    have h3 := W.sides a0 K0 Δ
    have e1 : x ∘ ![1, 2, 3, 4, 0, 6, 5] = fun j => x (![1, 2, 3, 4, 0, 6, 5] j) := rfl
    have img : univ.image (fun j => A (x (![1, 2, 3, 4, 0, 6, 5] j))) = univ.image fun j => A (x j) := by
      change univ.image ((fun j => A (x j)) ∘ ![1, 2, 3, 4, 0, 6, 5]) = _
      rw [← Finset.image_image, Finset.image_univ_of_surjective (by decide)]
    have perm : ∀ (s t : Finset (Fin 7)) (n : ℝ³), IsOuterNormal x s n → t.image ![1, 2, 3, 4, 0, 6, 5] = s →
        IsOuterNormal (fun j => x (![1, 2, 3, 4, 0, 6, 5] j)) t n := by
      intro s t n hn he i hi j
      have hi' : ![1, 2, 3, 4, 0, 6, 5] i ∈ s := he ▸ Finset.mem_image_of_mem _ hi
      have key : ∀ j : Fin 7, j ∈ t ↔ ![1, 2, 3, 4, 0, 6, 5] j ∈ s := fun j => by
        rw [← he, Function.Injective.mem_finset_image (by decide)]
      simpa only [key] using hn _ hi' (![1, 2, 3, 4, 0, 6, 5] j)
    have U0C : 0 < ⟪U 0, x 6 - x 2⟫ := by
      have e := (ev (U 0)).1
      rw [hp0, ht, hG] at e
      have h1 : 0 < a * G - 1 + b * t - m * G := by
        have h2 : 0 < (1 - G) * (b * t - 1) := mul_pos (sub_pos.2 G1) (by linarith)
        have h4 := mul_nonneg G0.le wide'
        linarith
      have h5 := mul_pos h1 P0
      have h6 : 0 < a * ⟪U 0, x 6 - x 2⟫ := by rw [shift _ _ _ (x 3), hG]; linarith
      exact pos_of_mul_pos_right h6 a0.le
    have U3C : 0 < ⟪U 3, x 6 - x 2⟫ := by
      have e := (ev (U 3)).1
      have U3p : ⟪U 3, x 5 - x 3⟫ = 0 := on W.a3 5 3
      have U3e : ⟪U 3, x 4 - x 3⟫ = 0 := on W.a3 4 3
      have U3g : ⟪U 3, x 6 - x 3⟫ < 0 := off W.a3 6 3
      rw [U3p, U3e] at e
      have h5 := mul_neg_of_pos_of_neg (sub_pos.2 am) U3g
      have h6 : 0 < a * ⟪U 3, x 6 - x 2⟫ := by rw [shift _ _ _ (x 3)]; linarith
      exact pos_of_mul_pos_right h6 a0.le
    have sp := bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert (fun j => x (![1, 2, 3, 4, 0, 6, 5] j))
      ![V 1, V 2, 0, 0, 0] ![U 1, U 2, U 3, 0, U 0]
      (perm _ _ _ W.b1 (by decide)) (perm _ _ _ W.b2 (by decide)) (perm _ _ _ W.a1 (by decide)) (perm _ _ _ W.a2 (by decide))
      (perm _ _ _ W.a3 (by decide)) (perm _ _ _ W.a0 (by decide))
    refine img ▸ sp ?_ U3C U0C A
    change 0 ≤ det3 (x 6 - x 1) (x 5 - x 1) (x 2 - x 1) * det3 (x 6 - x 1) (x 5 - x 1) (x 3 - x 1)
    have o1 : det3 (x 6 - x 1) (x 5 - x 1) (x 2 - x 1) = det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) := by
      simp only [det3, PiLp.sub_apply]; ring
    have o2 : det3 (x 6 - x 1) (x 5 - x 1) (x 3 - x 1) = det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) := by
      simp only [det3, PiLp.sub_apply]; ring
    rw [o1, o2, mul_comm]
    exact h3.le
  · obtain ⟨h, hh⟩ : ∃ h, h = min 1 (b * t) := ⟨_, rfl⟩
    have h0 : 0 < h := hh ▸ lt_min one_pos (mul_pos b0 t0)
    have h1 : h ≤ 1 := hh ▸ min_le_left _ _
    have ht' : h ≤ b * t := hh ▸ min_le_right _ _
    refine (Solid.map (h := h) { W with hn := hn, h0 := h0, h1 := h1, hw := ?_ } A).finish
    -- `125`
    have bs : b * s < h := by
      have e : b * s = m * g1 - (a - 1) := by linarith
      have h2 := mul_lt_mul_of_pos_left gG m0
      have h3 := mul_lt_mul_of_pos_left (gG.trans G1) m0
      rw [hh]; exact lt_min (by linarith) (by linarith)
    -- `016`
    obtain ⟨q, hq⟩ : ∃ y, y = ⟪V 0, x 6 - x 3⟫ := ⟨_, rfl⟩
    have q0 : 0 < q := hq ▸ off' W.b0 6 3
    obtain ⟨σ, hσ⟩ : ∃ t, ⟪V 0, x 4 - x 3⟫ = t * q := ⟨_, (div_mul_cancel₀ _ q0.ne').symm⟩
    obtain ⟨H, hH⟩ : ∃ t, ⟪V 0, x 5 - x 3⟫ = t * q := ⟨_, (div_mul_cancel₀ _ q0.ne').symm⟩
    have H1 : H < 1 := by
      have := off W.b0 5 6
      rw [shift _ _ _ (x 3), ← hq, hH] at this
      exact lt_of_mul_lt_mul_right (a := q) (by linarith) q0.le
    have level : ∀ j : Fin 7, j ∈ ({0, 1, 6} : Finset (Fin 7)) → ⟪V 0, x j - x 3⟫ = q := fun j hj => by
      have := on W.b0 j 6 hj
      rw [shift _ _ _ (x 3), ← hq] at this; linarith
    have A0 : J * H + c * σ + k = 1 := by
      have e := (ev (V 0)).2.1
      rw [level 0 (by decide), ← hq, hσ, hH] at e
      exact mul_right_cancel₀ q0.ne' (by linear_combination -e)
    have B0 : i * H - d * σ + f = 1 := by
      have e := (ev (V 0)).2.2
      rw [level 1 (by decide), ← hq, hσ, hH] at e
      exact mul_right_cancel₀ q0.ne' (by linear_combination -e)
    have tσ : t < σ := by
      have e : (c + d) * (σ * G - t) = (J - i) * (1 - H * G) := by linear_combination G * A0 - G * B0 - A1 + B1
      have HG : H * G < 1 := by
        have h2 := mul_lt_mul_of_pos_right H1 G0
        linarith
      have h3 : 0 ≤ (c + d) * (σ * G - t) := e ▸ mul_nonneg (sub_nonneg.2 W.iJ) (sub_pos.2 HG).le
      have h4 := nonneg_of_mul_nonneg_right h3 (add_pos c0 d0)
      have h5 := mul_lt_mul_of_pos_left G1 t0
      exact lt_of_mul_lt_mul_right (a := G) (by linarith) G0.le
    have Hh : H * h < b * σ := by
      have h2 := mul_lt_mul_of_pos_left tσ b0
      rcases le_or_gt H 0 with H0 | H0
      · linarith [mul_nonpos_of_nonpos_of_nonneg H0 h0.le, mul_pos b0 (t0.trans tσ)]
      · linarith [mul_lt_mul_of_pos_right H1 h0]
    -- `126`
    obtain ⟨r, hr⟩ : ∃ y, y = ⟪V 1, x 6 - x 3⟫ := ⟨_, rfl⟩
    have r0 : 0 < r := hr ▸ off' W.b1 6 3
    obtain ⟨v, hv⟩ : ∃ t, ⟪V 1, x 4 - x 3⟫ = t * r := ⟨_, (div_mul_cancel₀ _ r0.ne').symm⟩
    obtain ⟨N, hN⟩ : ∃ t, ⟪V 1, x 5 - x 3⟫ = t * r := ⟨_, (div_mul_cancel₀ _ r0.ne').symm⟩
    have N1 : N < 1 := by
      have := off W.b1 5 6
      rw [shift _ _ _ (x 3), ← hr, hN] at this
      exact lt_of_mul_lt_mul_right (a := r) (by linarith) r0.le
    have C1 : N - b * v + m = a := by
      have e := (ev (V 1)).1
      have h2 : ⟪V 1, x 2 - x 3⟫ = r := by
        have := on W.b1 2 6
        rw [shift _ _ _ (x 3), ← hr] at this; linarith
      rw [h2, ← hr, hv, hN] at e
      exact mul_right_cancel₀ r0.ne' (by linear_combination e)
    have bv : b * v - N * h ≤ 0 := by
      have e : b * v - N * h = N * (1 - h) + (m - a) := by linear_combination -C1
      rcases le_total 1 (b * t) with q1 | q1
      · rw [e, hh, min_eq_left q1]; linarith
      · have h2 := mul_le_mul_of_nonneg_right N1.le (sub_nonneg.2 h1)
        have h3 : h = b * t := by rw [hh, min_eq_right q1]
        linarith
    -- `236`
    have V2g : ⟪V 2, x 6 - x 3⟫ = 0 := on W.b2 6 3
    have V2e : ⟪V 2, x 4 - x 3⟫ < 0 := off W.b2 4 3
    have V2p : ⟪V 2, x 5 - x 3⟫ = b * ⟪V 2, x 4 - x 3⟫ := by
      have e := (ev (V 2)).1
      have h2 : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
      rw [h2, V2g] at e; linarith
    have U3p : ⟪U 3, x 5 - x 3⟫ = 0 := on W.a3 5 3
    have U3e : ⟪U 3, x 4 - x 3⟫ = 0 := on W.a3 4 3
    have U3g : ⟪U 3, x 6 - x 3⟫ < 0 := off W.a3 6 3
    refine TwoWalls.near ![U 0, -U 1, U 3, V 0, -V 1, -V 2] _ ((x 5 - x 3) - (x 6 - x 3)) (fun j => ?_) fun u hu =>
      ⟨hu 0, TwoWalls.neg_side' (hu 1), hu 2, hu 3, TwoWalls.neg_side' (hu 4), TwoWalls.neg_side' (hu 5)⟩
    have w : ∀ n : ℝ³, ⟪n, b • (x 4 - x 3) - h • (x 5 - x 3)⟫ = b * ⟪n, x 4 - x 3⟫ - h * ⟪n, x 5 - x 3⟫ := fun n => by
      simp only [inner_sub_right, real_inner_smul_right]
    have z : ∀ n : ℝ³, ⟪n, (x 5 - x 3) - (x 6 - x 3)⟫ = ⟪n, x 5 - x 3⟫ - ⟪n, x 6 - x 3⟫ := fun n => inner_sub_right _ _ _
    fin_cases j
    · change 0 < ⟪U 0, _⟫ ∨ ⟪U 0, _⟫ = 0 ∧ 0 < ⟪U 0, _⟫
      rw [w, z, hp0, ht, hG]
      have h2 := mul_le_mul_of_nonneg_right ht' P0.le
      have h3 : 0 < p0 - G * p0 := by linarith [mul_lt_mul_of_pos_right G1 P0]
      rcases ht'.lt_or_eq with q | q
      · exact .inl (by linarith [mul_lt_mul_of_pos_right q P0])
      · exact .inr ⟨by rw [q]; ring, h3⟩
    · change 0 < ⟪-U 1, _⟫ ∨ _
      refine .inl ?_
      rw [inner_neg_left, w, hp1, hs]
      linarith [mul_lt_mul_of_pos_right bs P1]
    · change 0 < ⟪U 3, _⟫ ∨ ⟪U 3, _⟫ = 0 ∧ 0 < ⟪U 3, _⟫
      rw [w, z, U3p, U3e]
      exact .inr ⟨by ring, by linarith⟩
    · change 0 < ⟪V 0, _⟫ ∨ _
      refine .inl ?_
      rw [w, hσ, hH]
      linarith [mul_lt_mul_of_pos_right Hh q0]
    · change 0 < ⟪-V 1, _⟫ ∨ ⟪-V 1, _⟫ = 0 ∧ 0 < ⟪-V 1, _⟫
      rw [inner_neg_left, inner_neg_left, w, z, hv, hN, ← hr]
      have h2 : 0 < -(N * r - r) := by linarith [mul_lt_mul_of_pos_right N1 r0]
      rcases bv.lt_or_eq with q | q
      · exact .inl (by linarith [mul_neg_of_neg_of_pos q r0])
      · exact .inr ⟨by linear_combination (-r) * q, h2⟩
    · change 0 < ⟪-V 2, _⟫ ∨ ⟪-V 2, _⟫ = 0 ∧ 0 < ⟪-V 2, _⟫
      rw [inner_neg_left, inner_neg_left, w, z, V2p, V2g, sub_zero]
      have h2 := mul_neg_of_pos_of_neg b0 V2e
      rcases h1.lt_or_eq with q | q
      · exact .inl (by linarith [mul_neg_of_pos_of_neg (sub_pos.2 q) h2])
      · exact .inr ⟨by rw [q]; ring, by linarith⟩

/-- The example of the theorem with a view. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[4, 4, 2], !₂[2, -2, 6], !₂[3, -4, 3], !₂[0, 0, 0], !₂[0, 6, 0], !₂[6, 0, 0], !₂[0, 0, 6]]

noncomputable def exU : Fin 5 → ℝ³ := ![!₂[7, 1, 5], !₂[9, -3, 5], !₂[0, -3, -4], !₂[0, 0, -1], !₂[1, 1, -1]]

noncomputable def exV : Fin 5 → ℝ³ := ![!₂[1, 1, 2], !₂[-3, -3, 1], !₂[-4, -3, 0], !₂[-1, 0, 0], !₂[0, 1, 1]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))
local macro "sign" : tactic => `(tactic| (simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))
local macro "point" : tactic => `(tactic| (ext j; fin_cases j <;> simp [ex] <;> norm_num))

theorem ex_solid : Solid ex exU exV 2 (4 / 3) 1 (1 / 3) (1 / 3) 1 (2 / 3) (2 / 3) (1 / 3) (1 / 6) where
  a0 := outer_of 42 (by face)
  a1 := outer_of 54 (by face)
  a2 := outer_of 0 (by face)
  a3 := outer_of 0 (by face)
  a4 := outer_of 6 (by face)
  b0 := outer_of 12 (by face)
  b1 := outer_of 6 (by face)
  b2 := outer_of 0 (by face)
  b3 := outer_of 0 (by face)
  b4 := outer_of 6 (by face)
  hm := by point
  hA := by point
  hB := by point
  c0 := by norm_num
  d0 := by norm_num
  iJ := by norm_num
  J1 := by norm_num
  km := by norm_num
  six := by sign
  v4 := by sign
  hn := .inl (by sign)
  h0 := by norm_num
  h1 := by norm_num
  hw := by
    refine TwoWalls.near ![exU 0, -exU 1, exU 3, exV 0, -exV 1, -exV 2] _ (!₂[0, 0, -1]) (fun j => ?_) fun u hu =>
      ⟨hu 0, TwoWalls.neg_side' (hu 1), hu 2, hu 3, TwoWalls.neg_side' (hu 4), TwoWalls.neg_side' (hu 5)⟩
    fin_cases j
    exacts [.inl (by sign), .inl (by sign), .inr ⟨by sign, by sign⟩, .inl (by sign), .inl (by sign), .inl (by sign)]

theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex i)) := (ex_solid.map A).finish

/-- The example of the theorem by signs. -/
noncomputable def ex2 : Fin 7 → ℝ³ :=
  ![!₂[1, 1, 2], !₂[1, -2, 3], !₂[1, -3, 2], !₂[0, 0, 0], !₂[0, 3, 0], !₂[3, 0, 0], !₂[0, 0, 3]]

noncomputable def ex2U : Fin 5 → ℝ³ := ![!₂[7, 2, 6], !₂[5, -2, 2], !₂[0, -2, -3], !₂[0, 0, -1], !₂[2, 2, 1]]

noncomputable def ex2V : Fin 5 → ℝ³ := ![!₂[2, 1, 3], !₂[-2, -1, 1], !₂[-3, -1, 0], !₂[-1, 0, 0], !₂[0, 1, 1]]

local macro "face2" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex2, ex2U, ex2V, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))
local macro "sign2" : tactic => `(tactic| (simp [ex2, ex2U, ex2V, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))
local macro "point2" : tactic => `(tactic| (ext j; fin_cases j <;> simp [ex2] <;> norm_num))

theorem ex2_faces : Faces ex2 ex2U ex2V 3 3 2 (1 / 3) (2 / 3) 1 (1 / 3) (1 / 3) (2 / 3) where
  a0 := outer_of 21 (by face2)
  a1 := outer_of 15 (by face2)
  a2 := outer_of 0 (by face2)
  a3 := outer_of 0 (by face2)
  a4 := outer_of 6 (by face2)
  b0 := outer_of 9 (by face2)
  b1 := outer_of 3 (by face2)
  b2 := outer_of 0 (by face2)
  b3 := outer_of 0 (by face2)
  b4 := outer_of 3 (by face2)
  hm := by point2
  hA := by point2
  hB := by point2
  c0 := by norm_num
  d0 := by norm_num
  iJ := by norm_num
  J1 := by norm_num
  km := by norm_num
  six := by sign2
  v4 := by sign2

theorem ex2_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex2 i)) :=
  ex2_faces.finish (by sign2) (.inl (by sign2)) (by sign2) A

end PentagonAlongAnApexEdge

theorem bipyramidWithAPentagonShadowAlongAnApexEdgeIsLocallyRupert : BipyramidWithAPentagonShadowAlongAnApexEdgeIsLocallyRupert := by
  intro x U V a b m i d f J c k h a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 km six v4 hn h0 h1 hw A
  exact (PentagonAlongAnApexEdge.Solid.map ⟨⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1, km, six, v4⟩, hn, h0, h1, hw⟩ A).finish

theorem bipyramidWithAPentagonShadowAlongAnApexEdgeBySignsIsLocallyRupert : BipyramidWithAPentagonShadowAlongAnApexEdgeBySignsIsLocallyRupert := by
  intro x U V a b m i d f J c k a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 km six v4 tv hn wide A
  exact PentagonAlongAnApexEdge.Faces.finish ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1, km, six, v4⟩ tv hn wide A

end MinimalityExtra
