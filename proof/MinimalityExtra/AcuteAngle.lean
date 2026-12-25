module

public import MinimalityExtra
public import MinimalityExtra.LongerChord
public import MinimalityExtra.MirrorTip
public import MinimalityExtra.AcuteViewsR

/-!
# An acute angle at the tip of a capped octahedron with a mirror

`isLocallyRupert_of_section_acute`: `isLocallyRupert_of_acute` for any position of the section by the mirror. `isLocallyRupert_of_hasType_acute`: the theorem for a labelled solid.
-/

@[expose] public section

namespace MinimalityExtra.MirrorSection

open scoped RealInnerProductSpace
open Minimality hiding pt
open MinimalityExtra.SliceMirror MinimalityExtra.ThreefoldNormalForm Simplicial
open MinimalityExtra.ChordWalls (dot pt_eq mirrorSolid_eq exists_frame_of_mirror)

/-- **The theorem for any position of the section.** -/
theorem isLocallyRupert_of_section_acute {T S A R B : ℝ × ℝ} {b α : ℝ} (hP : EitherPentagon T S A R B) (hb : b ≠ 0) (hα0 : α ≠ 0)
    (HB : |α| * |orient T S B| < |b| * |orient T S A|) (hq : 0 < dot (S - T) (B - T)) : IsLocallyRupert (mirrorSolid T S R B A b α) := by
  classical
  obtain ⟨τ, hτ, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := either_signs hP
  have t2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have at1 : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
  obtain ⟨L, hL⟩ : ∃ L, L = √((S.1 - T.1) ^ 2 + (S.2 - T.2) ^ 2) := ⟨_, rfl⟩
  have pos : 0 < (S.1 - T.1) ^ 2 + (S.2 - T.2) ^ 2 := by
    rcases (add_nonneg (sq_nonneg (S.1 - T.1)) (sq_nonneg (S.2 - T.2))).eq_or_lt with g | g
    · have g1 : S.1 - T.1 = 0 := by nlinarith [sq_nonneg (S.1 - T.1), sq_nonneg (S.2 - T.2)]
      have g2 : S.2 - T.2 = 0 := by nlinarith [sq_nonneg (S.1 - T.1), sq_nonneg (S.2 - T.2)]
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
  have hα : 0 < |α| := abs_pos.2 hα0
  have q0 : 0 < (N B).2 := by
    refine pos_of_mul_pos_right (a := L) (hq.trans_eq ?_) L0.le
    simp only [dot, N, Prod.fst_sub, Prod.snd_sub, hc, hd]; ring
  rw [y1, y1, abs_of_pos (hL' _ h014), abs_of_pos (hL' _ h034)] at HB
  have key := isLocallyRupert_of_acute (L := L) (a := |α|) (b := |b|) (p := (N B).1) (q := (N B).2) (y := (N A).1) (z := (N A).2) (u := (N R).1) (w := (N R).2) ⟨L0, hα, abs_pos.2 hb, pent⟩
    (lt_of_mul_lt_mul_left (by linarith) L0.le) q0
  have := isLocallyRupert_image_isometry Φ (r := 1) one_ne_zero (pt 0 T) key
  rw [← NT, ← NS] at this
  have e : (mirrorSolid (N T) (N S) (N R) (N B) (N A) |b| |α|).image (fun x => pt 0 T + (1 : ℝ) • Φ x) = mirrorSolid T S R B A |b| |α| := by
    simp only [mirrorSolid, Finset.image_insert, Finset.image_singleton, back]
  rw [e, mirrorSolid_eq, abs_abs, abs_abs, ← mirrorSolid_eq] at this
  exact this

/-- **The theorem for a labelled solid.** -/
theorem isLocallyRupert_of_hasType_acute {x : Fin 7 → ℝ³} {n o : ℝ³} (hx : HasType 4 x) (hn : ‖n‖ = 1)
    (hm : ∀ i, x ((![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i) = x i - (2 * ⟪x i - o, n⟫) • n)
    (hq : 0 < ⟪x 0 - x 6, x 1 - x 6⟫) : IsLocallyRupert (Finset.univ.image x) := by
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
  have hα : α ≠ 0 := fun h => by rw [h, zero_mul] at hαb; exact lt_irrefl _ hαb
  rw [hxy 0, hxy 6, hxy 1, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← map_sub, ← map_sub, Φ.inner_map_map] at hq
  have hq' : 0 < dot (S - T) (B - T) := by
    refine hq.trans_eq ?_
    simp [mirrorLabel, pt, dot, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have := isLocallyRupert_image_isometry Φ (r := 1) one_ne_zero o (isLocallyRupert_of_section_acute hP hb hα HB hq')
  rw [← image_mirrorLabel, Finset.image_image] at this
  have e' : ((fun v => o + (1 : ℝ) • Φ v) ∘ mirrorLabel T S R B A b α) = x := by
    funext i; simp [hxy i]
  rwa [e'] at this

/-- The faces fix the type, and the reflection in the plane `⟪n, y⟫ = h` permutes the vertices. -/
theorem type_of_faces_of_mirror {x : Fin 7 → ℝ³} {n : ℝ³} {h : ℝ}
    (hf : ∀ f ∈ TypeOfFaces.capFaces, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0))
    (hn : ‖n‖ = 1) (h0 : ⟪n, x 0⟫ = h) (h3 : ⟪n, x 3⟫ = h) (h6 : ⟪n, x 6⟫ = h)
    (h12 : x 2 = x 1 - (2 * (⟪n, x 1⟫ - h)) • n) (h45 : x 5 = x 4 - (2 * (⟪n, x 4⟫ - h)) • n) :
    HasType 4 x ∧ ∀ i, x ((![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i) = x i - (2 * ⟪x i - h • n, n⟫) • n := by
  have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have pr : ∀ i, ⟪x i - h • n, n⟫ = ⟪n, x i⟫ - h := fun i => by
    rw [inner_sub_left, real_inner_smul_left, nn, real_inner_comm]; ring
  have a2 : ⟪n, x 2⟫ - h = -(⟪n, x 1⟫ - h) := by rw [h12, inner_sub_right, real_inner_smul_right, nn]; ring
  have a5 : ⟪n, x 5⟫ - h = -(⟪n, x 4⟫ - h) := by rw [h45, inner_sub_right, real_inner_smul_right, nn]; ring
  refine ⟨TypeOfFaces.hasType_of_faces hf, fun i => ?_⟩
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

theorem _root_.MinimalityExtra.acuteAngleAtTheTipIsLocallyRupert : AcuteAngleAtTheTipIsLocallyRupert := by
  intro x n h hf hn h0 h3 h6 h12 h45 hq
  obtain ⟨t, m⟩ := type_of_faces_of_mirror hf hn h0 h3 h6 h12 h45
  exact isLocallyRupert_of_hasType_acute t hn m hq

theorem _root_.MinimalityExtra.obtuseTipOfMirrorSolidThatIsNotLocallyRupert : ObtuseTipOfMirrorSolidThatIsNotLocallyRupert := by
  intro x n h hf hn h0 h3 h6 h12 h45 hN
  obtain ⟨t, m⟩ := type_of_faces_of_mirror hf hn h0 h3 h6 h12 h45
  have k1 : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0 := not_lt.1 fun hq => hN (isLocallyRupert_of_hasType_acute t hn m hq)
  refine ⟨k1, ?_, not_lt.1 fun hq => hN (MirrorTip.obtuseTip_of_mirror t hn m k1 hq), not_le.1 fun hd => hN (isLocallyRupert_of_hasType t hn m hd)⟩
  have e : ⟪x 0 - x 6, n⟫ = 0 := by rw [inner_sub_left, real_inner_comm, real_inner_comm n (x 6), h0, h6, sub_self]
  have : x 2 - x 6 = (x 1 - x 6) - (2 * (⟪n, x 1⟫ - h)) • n := by rw [h12]; abel
  rw [this, inner_sub_right, real_inner_smul_right, e, mul_zero, sub_zero]
  exact k1

/-- The hypotheses of the coordinate theorem can be satisfied. -/
example : Section 5 1 2 (1, 1) (2, 4) (11 / 5, 3) ∧ (1 : ℝ) * 1 < 2 * 2 ∧ (0 : ℝ) < 1 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_⟩, by norm_num, by norm_num⟩
  constructor <;> norm_num [orient, det2]

end MinimalityExtra.MirrorSection
