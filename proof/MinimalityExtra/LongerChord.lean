module

public import MinimalityExtra
public import MinimalityExtra.ChordEdgeView
public import MinimalityExtra.TypeOfFaces
public import MinimalityExtra.Simplicial.Chain
public import MinimalityExtra.CappedOctahedron.Statements1

/-!
# An octahedron with one cap and a mirror: the longer chord away from the tip

Proof of `LongerChordAwayFromTheTipLocally`. `isLocallyRupert_of_section` moves the section by the mirror plane to the coordinates of `MirrorSection`, and
`isLocallyRupert_of_hasType` is the theorem for a solid that is labelled as in `Simplicial.faces 4`.
-/

@[expose] public section

namespace MinimalityExtra.MirrorSection

open scoped RealInnerProductSpace
open Minimality hiding pt
open MinimalityExtra.SliceMirror MinimalityExtra.ThreefoldNormalForm Simplicial
open MinimalityExtra.ChordWalls (dot pt_eq mirrorSolid_eq exists_frame_of_mirror)

/-! ## The tip is the origin, and the edge from the tip is an axis -/

/-- The isometry of space that fixes the first coordinate and maps the second and third axis to `(τ d, -τ c)` and `(c, d)`. -/
theorem exists_turn {c d τ : ℝ} (h : c ^ 2 + d ^ 2 = 1) (hτ : τ = 1 ∨ τ = -1) :
    ∃ Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³, ∀ (x : ℝ) (P : ℝ × ℝ), Φ (pt x P) = pt x (τ * d * P.1 + c * P.2, -(τ * c) * P.1 + d * P.2) := by
  let F : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := fun v => !₂[v 0, τ * d * v 1 + c * v 2, -(τ * c) * v 1 + d * v 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
  have t2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hF : ∀ v, ‖F v‖ = ‖v‖ := fun v => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change v 0 ^ 2 + (τ * d * v 1 + c * v 2) ^ 2 + (-(τ * c) * v 1 + d * v 2) ^ 2 = _
    linear_combination (v 1 ^ 2 * τ ^ 2 + v 2 ^ 2) * h + v 1 ^ 2 * t2
  refine ⟨(⟨F, hF⟩ : ℝ³ →ₗᵢ[ℝ] ℝ³).toLinearIsometryEquiv rfl, fun x P => ?_⟩
  change F (pt x P) = _
  ext i
  fin_cases i <;> simp [F, pt]

theorem either_signs {T S A R B : ℝ × ℝ} (hP : EitherPentagon T S A R B) : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
    (0 < τ * orient T B R ∧ 0 < τ * orient T B A ∧ 0 < τ * orient T B S ∧ 0 < τ * orient T R A ∧ 0 < τ * orient T R S ∧
      0 < τ * orient T A S ∧ 0 < τ * orient B R A ∧ 0 < τ * orient B R S ∧ 0 < τ * orient B A S ∧ 0 < τ * orient R A S) := by
  rcases hP with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ | ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [orient_refl] at h012 h013 h014 h023 h024 h034 h123 h124 h134 h234
    refine ⟨1, Or.inl rfl, ?_⟩
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The theorem for any position of the section.** -/
theorem isLocallyRupert_of_section {T S A R B : ℝ × ℝ} {b α : ℝ} (hP : EitherPentagon T S A R B) (hb : b ≠ 0)
    (HB : |α| * |orient T S B| < |b| * |orient T S A|) (hab : |b| ≤ |α|) : IsLocallyRupert (mirrorSolid T S R B A b α) := by
  classical
  obtain ⟨τ, hτ, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := either_signs hP
  have t2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have at1 : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
  obtain ⟨L, hL⟩ : ∃ L, L = √((S.1 - T.1) ^ 2 + (S.2 - T.2) ^ 2) := ⟨_, rfl⟩
  have pos : 0 < (S.1 - T.1) ^ 2 + (S.2 - T.2) ^ 2 := by
    rcases (add_nonneg (sq_nonneg (S.1 - T.1)) (sq_nonneg (S.2 - T.2))).eq_or_lt with g | g
    · have g1 : S.1 - T.1 = 0 := by nlinarith only [g, sq_nonneg (S.2 - T.2)]
      have g2 : S.2 - T.2 = 0 := by nlinarith only [g, sq_nonneg (S.1 - T.1)]
      simp [orient, det2, g1, g2] at h014
    · exact g
  have L0 : 0 < L := by rw [hL]; exact Real.sqrt_pos.2 pos
  have L2 : L ^ 2 = (S.1 - T.1) ^ 2 + (S.2 - T.2) ^ 2 := by rw [hL]; exact Real.sq_sqrt pos.le
  obtain ⟨c, hc⟩ : ∃ c, S.1 - T.1 = L * c := ⟨(S.1 - T.1) / L, by field_simp⟩
  obtain ⟨d, hd⟩ : ∃ d, S.2 - T.2 = L * d := ⟨(S.2 - T.2) / L, by field_simp⟩
  have cd : c ^ 2 + d ^ 2 = 1 := by
    rw [hc, hd] at L2
    exact mul_left_cancel₀ (pow_pos L0 2).ne' (by linarith)
  obtain ⟨Φ, hΦ⟩ := exists_turn cd hτ
  -- the new coordinates
  let N : ℝ × ℝ → ℝ × ℝ := fun P => (τ * ((P.1 - T.1) * d - (P.2 - T.2) * c), (P.1 - T.1) * c + (P.2 - T.2) * d)
  have back : ∀ x P, pt 0 T + (1 : ℝ) • Φ (pt x (N P)) = pt x P := fun x P => by
    rw [hΦ]
    ext i
    fin_cases i
    · simp [pt]
    · simp [pt, N]; linear_combination ((P.1 - T.1) * d ^ 2 - (P.2 - T.2) * c * d) * t2 + (P.1 - T.1) * cd
    · simp [pt, N]; linear_combination (-(P.1 - T.1) * c * d + (P.2 - T.2) * c ^ 2) * t2 + (P.2 - T.2) * cd
  have or : ∀ P Q W, orient (N P) (N Q) (N W) = τ * orient P Q W := fun P Q W => by
    simp only [orient, det2, N, Prod.fst_sub, Prod.snd_sub]
    linear_combination (τ * ((Q.1 - P.1) * (W.2 - P.2) - (Q.2 - P.2) * (W.1 - P.1))) * cd
  have NT : N T = (0, 0) := by simp [N]
  have NS : N S = (0, L) := by
    ext
    · simp only [N, hc, hd]; ring
    · simp only [N, hc, hd]; linear_combination L * cd
  have y1 : ∀ P, |orient T S P| = L * |(N P).1| := fun P => by
    have : orient T S P = -(L * (τ * (N P).1)) := by
      simp only [orient, det2, N, Prod.fst_sub, Prod.snd_sub, hc, hd]
      linear_combination (L * ((P.1 - T.1) * d - (P.2 - T.2) * c)) * t2
    rw [this, abs_neg, abs_mul, abs_mul, at1, one_mul, abs_of_pos L0]
  have pent : Pentagon (0, 0) (N B) (N R) (N A) (0, L) := by
    rw [← NT, ← NS]
    constructor <;> rw [or] <;> assumption
  have hL' : ∀ P, 0 < τ * orient T P S → 0 < (N P).1 := fun P h => by
    rw [← or, NT, NS] at h
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, sub_zero, mul_zero] at h
    exact pos_of_mul_pos_left h L0.le
  have hα : 0 < |α| := (abs_pos.2 hb).trans_le hab
  rw [y1, y1, abs_of_pos (hL' _ h014), abs_of_pos (hL' _ h034)] at HB
  have key := isLocallyRupert_of_le (L := L) (a := |α|) (b := |b|) (B := N B) (A := N A) (R := N R) ⟨L0, hα, abs_pos.2 hb, pent⟩
    (lt_of_mul_lt_mul_left (by linarith) L0.le) hab
  have := isLocallyRupert_image_isometry Φ (r := 1) one_ne_zero (pt 0 T) key
  rw [← NT, ← NS] at this
  have e : (mirrorSolid (N T) (N S) (N R) (N B) (N A) |b| |α|).image (fun x => pt 0 T + (1 : ℝ) • Φ x) = mirrorSolid T S R B A |b| |α| := by
    simp only [mirrorSolid, Finset.image_insert, Finset.image_singleton, back]
  rw [e, mirrorSolid_eq, abs_abs, abs_abs, ← mirrorSolid_eq] at this
  exact this

/-! ## The labelled solid -/

theorem len (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (o : ℝ³) (s : ℝ) (p : ℝ × ℝ) : dist (o + Φ (pt s p)) (o + Φ (pt (-s) p)) = 2 * |s| := by
  rw [dist_add_left, Φ.dist_map, dist_eq_norm, pt_eq s, pt_eq (-s)]
  have : s • EuclideanSpace.single 0 1 + pt 0 p - (-s • EuclideanSpace.single 0 1 + pt 0 p) = (2 * s) • (EuclideanSpace.single 0 1 : ℝ³) := by module
  rw [this, norm_smul, Real.norm_eq_abs, abs_mul]
  simp

/-- The vertex `4` is on the inner side of the face `0 6 1`. -/
theorem inner_side {T S R B A : ℝ × ℝ} {b α D : ℝ}
    (h4 : 0 < D * det4 (mirrorLabel T S R B A b α 0) (mirrorLabel T S R B A b α 6) (mirrorLabel T S R B A b α 1) (mirrorLabel T S R B A b α 4))
    (h5 : 0 < D * det4 (mirrorLabel T S R B A b α 0) (mirrorLabel T S R B A b α 6) (mirrorLabel T S R B A b α 1) (mirrorLabel T S R B A b α 5)) :
    |α| * |orient T S B| < |b| * |orient T S A| := by
  have a4 : 0 < D * (b * orient T S A - α * orient T S B) := by
    refine h4.trans_eq ?_
    simp only [mirrorLabel, Matrix.cons_val, det4_pt, orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have a5 : 0 < D * (b * orient T S A + α * orient T S B) := by
    refine h5.trans_eq ?_
    simp only [mirrorLabel, Matrix.cons_val, det4_pt, orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  rw [← abs_mul, ← abs_mul, ← sq_lt_sq]
  have k := mul_pos a4 a5
  have D2 : 0 ≤ D ^ 2 := sq_nonneg D
  have k' : 0 < D ^ 2 * ((b * orient T S A) ^ 2 - (α * orient T S B) ^ 2) := k.trans_eq (by ring)
  linarith [pos_of_mul_pos_right k' D2]

/-- **The theorem for a labelled solid.** -/
theorem isLocallyRupert_of_hasType {x : Fin 7 → ℝ³} {n o : ℝ³} (hx : HasType 4 x) (hn : ‖n‖ = 1)
    (hm : ∀ i, x ((![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i) = x i - (2 * ⟪x i - o, n⟫) • n)
    (hd : dist (x 1) (x 2) ≤ dist (x 4) (x 5)) : IsLocallyRupert (Finset.univ.image x) := by
  classical
  obtain ⟨Φ, T, S, R, B, A, b, α, hαb, hP, hxy⟩ := exists_frame_of_mirror hx hn hm
  have hb : b ≠ 0 := fun h => by rw [h, mul_zero] at hαb; exact lt_irrefl _ hαb
  obtain ⟨D, -, hdet⟩ := det4_isometry Φ o
  have dx : ∀ i j k l, det4 (x i) (x j) (x k) (x l) =
      D * det4 (mirrorLabel T S R B A b α i) (mirrorLabel T S R B A b α j) (mirrorLabel T S R B A b α k) (mirrorLabel T S R B A b α l) := fun i j k l => by
    rw [← hdet, hxy i, hxy j, hxy k, hxy l, add_comm o, add_comm o, add_comm o, add_comm o]
  have HB : |α| * |orient T S B| < |b| * |orient T S A| := by
    rcases hx with hx | hx
    · have a4 := hx (0, 6, 1) (by decide) 4 (by decide) (by decide) (by decide)
      have a5 := hx (0, 6, 1) (by decide) 5 (by decide) (by decide) (by decide)
      rw [dx] at a4 a5
      exact inner_side a4 a5
    · have neg : ∀ a b c d : ℝ³, det4 (-a) (-b) (-c) (-d) = -det4 a b c d := fun a b c d => by
        simp only [TypeOfFaces.det4_expand, PiLp.neg_apply]; ring
      have a4 := hx (0, 6, 1) (by decide) 4 (by decide) (by decide) (by decide)
      have a5 := hx (0, 6, 1) (by decide) 5 (by decide) (by decide) (by decide)
      rw [neg, dx, ← neg_mul] at a4 a5
      exact inner_side a4 a5
  have hab : |b| ≤ |α| := by
    have e1 : dist (x 1) (x 2) = 2 * |b| := by rw [hxy 1, hxy 2]; exact len Φ o b B
    have e4 : dist (x 4) (x 5) = 2 * |α| := by rw [hxy 4, hxy 5]; exact len Φ o α A
    rw [e1, e4] at hd; linarith
  have := isLocallyRupert_image_isometry Φ (r := 1) one_ne_zero o (isLocallyRupert_of_section hP hb HB hab)
  rw [← image_mirrorLabel, Finset.image_image] at this
  have e' : ((fun v => o + (1 : ℝ) • Φ v) ∘ mirrorLabel T S R B A b α) = x := by
    funext i; simp [hxy i]
  rwa [e'] at this

theorem _root_.MinimalityExtra.longerChordAwayFromTheTipLocally : LongerChordAwayFromTheTipLocally := by
  intro x n h hf hn h0 h3 h6 h12 h45 hd
  have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have pr : ∀ i, ⟪x i - h • n, n⟫ = ⟪n, x i⟫ - h := fun i => by
    rw [inner_sub_left, real_inner_smul_left, nn, real_inner_comm]; ring
  have a2 : ⟪n, x 2⟫ - h = -(⟪n, x 1⟫ - h) := by rw [h12, inner_sub_right, real_inner_smul_right, nn]; ring
  have a5 : ⟪n, x 5⟫ - h = -(⟪n, x 4⟫ - h) := by rw [h45, inner_sub_right, real_inner_smul_right, nn]; ring
  refine isLocallyRupert_of_hasType (o := h • n) (TypeOfFaces.hasType_of_faces hf) hn (fun i => ?_) hd
  rw [pr]
  fin_cases i
  · change x 0 = x 0 - (2 * (⟪n, x 0⟫ - h)) • n; rw [h0]; simp
  · exact h12
  · change x 1 = x 2 - (2 * (⟪n, x 2⟫ - h)) • n
    rw [a2, h12]; module
  · change x 3 = x 3 - (2 * (⟪n, x 3⟫ - h)) • n; rw [h3]; simp
  · exact h45
  · change x 4 = x 5 - (2 * (⟪n, x 5⟫ - h)) • n
    rw [a5, h45]; module
  · change x 6 = x 6 - (2 * (⟪n, x 6⟫ - h)) • n; rw [h6]; simp

/-- The points of an example: The edge next to the tip has length 3, and the other one has length 4. -/
theorem example_faces : OrientedFaces 4 (mirrorLabel (0, 0) (0, 2) (4, 1) (1, 0) (3, 2) (-(3 / 2)) 2) := by
  intro f hf l h1 h2 h3
  fin_cases hf <;> fin_cases l <;> (try exact absurd rfl h1) <;> (try exact absurd rfl h2) <;> (try exact absurd rfl h3) <;>
    simp [mirrorLabel, det4_pt, orient, det2] <;> norm_num

set_option maxRecDepth 100000 in
/-- The hypotheses of the theorem can be satisfied. -/
example : ∃ (x : Fin 7 → ℝ³) (n : ℝ³) (h : ℝ),
    (∀ f ∈ TypeOfFaces.capFaces, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) ∧
    ‖n‖ = 1 ∧ ⟪n, x 0⟫ = h ∧ ⟪n, x 3⟫ = h ∧ ⟪n, x 6⟫ = h ∧
    x 2 = x 1 - (2 * (⟪n, x 1⟫ - h)) • n ∧ x 5 = x 4 - (2 * (⟪n, x 4⟫ - h)) • n ∧ dist (x 1) (x 2) ≤ dist (x 4) (x 5) := by
  refine ⟨mirrorLabel (0, 0) (0, 2) (4, 1) (1, 0) (3, 2) (-(3 / 2)) 2, EuclideanSpace.single 0 1, 0, fun f hf => ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := (by decide : ∀ f ∈ TypeOfFaces.capFaces, ∃ g ∈ faces 4, ({g.1, g.2.1, g.2.2} : Finset (Fin 7)) = f) f hf
    obtain ⟨φ, hφ⟩ := example_faces.exists_affine hg
    exact ⟨φ, fun i => by simpa only [Finset.mem_insert, Finset.mem_singleton] using hφ i⟩
  · simp [mirrorLabel, pt, EuclideanSpace.inner_single_left]
  · simp [mirrorLabel, pt, EuclideanSpace.inner_single_left]
  · simp [mirrorLabel, pt, EuclideanSpace.inner_single_left]
  · ext i; fin_cases i <;> simp [mirrorLabel, pt, EuclideanSpace.inner_single_left]; norm_num
  · ext i; fin_cases i <;> simp [mirrorLabel, pt, EuclideanSpace.inner_single_left]; norm_num
  · have e : ∀ (s : ℝ) (p : ℝ × ℝ), dist (pt s p) (pt (-s) p) = 2 * |s| := fun s p => by
      simpa using len (LinearIsometryEquiv.refl ℝ ℝ³) 0 s p
    change dist (pt (-(3 / 2)) (1, 0)) (pt (-(-(3 / 2))) (1, 0)) ≤ dist (pt 2 (3, 2)) (pt (-2) (3, 2))
    rw [e, e]; norm_num [abs_of_pos]

end MinimalityExtra.MirrorSection
