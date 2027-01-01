module

public import MinimalityExtra
public import MinimalityExtra.AcuteAngle
public import MinimalityExtra.ObtuseViews
public import MinimalityExtra.CappedOctahedron.Statements1

/-!
# Four views of a capped octahedron with a mirror

`exists_section`: the coordinates of a labelled solid with a mirror. Then the theorem follows from `viewTP`, `viewPR`, `viewLine` and `viewSA`.
-/

@[expose] public section

namespace MinimalityExtra.MirrorSection

open scoped RealInnerProductSpace
open Minimality hiding pt
open MinimalityExtra.SliceMirror MinimalityExtra.ThreefoldNormalForm Simplicial
open MinimalityExtra.ChordWalls (dot pt_eq mirrorSolid_eq exists_frame_of_mirror)

/-! ## The frame -/

/-- The reflection in the plane `x = 0`. -/
theorem exists_flip : ∃ Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³, ∀ (x : ℝ) (P : ℝ × ℝ), Φ (pt x P) = pt (-x) P := by
  let F : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := fun v => !₂[-v 0, v 1, v 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp }
  have hF : ∀ v, ‖F v‖ = ‖v‖ := fun v => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [F, Fin.sum_univ_three]
  refine ⟨(⟨F, hF⟩ : ℝ³ →ₗᵢ[ℝ] ℝ³).toLinearIsometryEquiv rfl, fun x P => ?_⟩
  change F (pt x P) = _
  ext i
  fin_cases i <;> simp [F, pt]

/-- **The coordinates of a labelled solid with a mirror.** The points `x 1` and `x 5` are on the same side of the mirror. -/
theorem exists_section {x : Fin 7 → ℝ³} {n o : ℝ³} (hx : HasType 4 x) (hn : ‖n‖ = 1)
    (hm : ∀ i, x ((![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i) = x i - (2 * ⟪x i - o, n⟫) • n) :
    ∃ (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³) (L a b : ℝ) (B A R : ℝ × ℝ), Section L a b B A R ∧ a * B.1 < b * A.1 ∧
      ∀ i, x i = c + Φ (mirrorLabel (0, 0) (0, L) R B A b (-a) i) := by
  classical
  obtain ⟨Ψ, T, S, R, B, A, b, α, hαb, hP, hxy⟩ := exists_frame_of_mirror hx hn hm
  have hb : b ≠ 0 := fun h => by rw [h, mul_zero] at hαb; exact lt_irrefl _ hαb
  have hα0 : α ≠ 0 := fun h => by rw [h, zero_mul] at hαb; exact lt_irrefl _ hαb
  obtain ⟨D, -, hdet⟩ := det4_isometry Ψ o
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
  have back : ∀ x P, pt 0 T + Φ (pt x (N P)) = pt x P := fun x P => by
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
  rw [y1, y1, abs_of_pos (hL' _ h014), abs_of_pos (hL' _ h034)] at HB
  have key : ∀ i, x i = (o + Ψ (pt 0 T)) + Ψ (Φ (mirrorLabel (0, 0) (0, L) (N R) (N B) (N A) b α i)) := fun i => by
    rw [hxy i, add_assoc, ← map_add, ← NT, ← NS]
    congr 2
    fin_cases i <;> exact (back _ _).symm
  have sec : Section L |α| |b| (N B) (N A) (N R) := ⟨L0, abs_pos.2 hα0, abs_pos.2 hb, pent⟩
  have HB' : |α| * (N B).1 < |b| * (N A).1 := lt_of_mul_lt_mul_left (by linarith) L0.le
  rcases lt_or_gt_of_ne hb with g | g
  · have ha : 0 < α := by by_contra hc; linarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hc) g.le]
    obtain ⟨F, hF⟩ := exists_flip
    refine ⟨F.trans (Φ.trans Ψ), o + Ψ (pt 0 T), L, |α|, |b|, N B, N A, N R, sec, HB', fun i => ?_⟩
    rw [key i, abs_of_pos ha, abs_of_neg g]
    simp only [LinearIsometryEquiv.trans_apply]
    congr 3
    fin_cases i <;> simp [mirrorLabel, hF]
  · have ha : α < 0 := by by_contra hc; linarith [mul_nonneg (not_lt.1 hc) g.le]
    refine ⟨Φ.trans Ψ, o + Ψ (pt 0 T), L, |α|, |b|, N B, N A, N R, sec, HB', fun i => ?_⟩
    rw [key i, abs_of_neg ha, abs_of_pos g, neg_neg]
    rfl

/-! ## The theorem -/

theorem inner_pts (s t : ℝ) (V W : ℝ × ℝ) : ⟪pt s V, pt t W⟫ = s * t + V.1 * W.1 + V.2 * W.2 := by
  simp only [pt, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

/-- Evaluate the inner products. -/
macro "evp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [LinearIsometryEquiv.inner_map_map, inner_pts, Prod.fst_sub, Prod.snd_sub, sub_zero, zero_sub, mul_zero, zero_mul, zero_add, sub_neg_eq_add] $(loc)?)

theorem _root_.MinimalityExtra.viewsOfMirrorSolidThatIsNotLocallyRupert : ViewsOfMirrorSolidThatIsNotLocallyRupert := by
  classical
  intro x n k hf hn h0 h3 h6 h12 h45 hN P Q hP hQ
  have tip := (obtuseTipOfMirrorNotLocally x n k hf hn h0 h3 h6 h12 h45 hN).1
  obtain ⟨t, m⟩ := type_of_faces_of_mirror hf hn h0 h3 h6 h12 h45
  have long : dist (x 4) (x 5) < dist (x 1) (x 2) := not_le.1 fun hd => hN (isLocallyRupert_of_hasType t hn m hd)
  obtain ⟨Φ, c, L, a, b, ⟨p, q⟩, ⟨y, z⟩, ⟨u, w⟩, sec, HB, hx⟩ := exists_section t hn m
  have a0 := sec.ha
  have b0 := sec.hb
  have hL := sec.hL
  have x0 : x 0 = c + Φ (pt 0 (0, L)) := hx 0
  have x1 : x 1 = c + Φ (pt b (p, q)) := hx 1
  have x2 : x 2 = c + Φ (pt (-b) (p, q)) := hx 2
  have x3 : x 3 = c + Φ (pt 0 (u, w)) := hx 3
  have x4 : x 4 = c + Φ (pt (-a) (y, z)) := hx 4
  have x5 : x 5 = c + Φ (pt a (y, z)) := by have := hx 5; simpa [mirrorLabel] using this
  have x6 : x 6 = c + Φ (pt 0 (0, 0)) := hx 6
  have md : ∀ s V, midpoint ℝ (c + Φ (pt s V)) (c + Φ (pt (-s) V)) = c + Φ (pt 0 V) := fun s V => by
    have : pt 0 V = (1 / 2 : ℝ) • (pt s V + pt (-s) V) := by ext i; fin_cases i <;> simp [pt] <;> ring
    rw [this, map_smul, map_add, midpoint_eq_smul_add, invOf_eq_inv]; module
  have eP : P = c + Φ (pt 0 (p, q)) := by rw [hP, x1, x2, md]
  have eQ : Q = c + Φ (pt 0 (y, z)) := by rw [hQ, x4, x5, midpoint_comm, md]
  have sb : ∀ s t V W, (c + Φ (pt s V)) - (c + Φ (pt t W)) = Φ (pt (s - t) (V - W)) := fun s t V W => by
    rw [add_sub_add_left_eq_sub, ← map_sub]; congr 1; ext i; fin_cases i <;> simp [pt]
  have ds : ∀ s V, 0 < s → dist (c + Φ (pt s V)) (c + Φ (pt (-s) V)) = 2 * s := fun s V hs => by
    rw [dist_eq_norm, sb, LinearIsometryEquiv.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (by linarith), ← real_inner_self_eq_norm_sq, inner_pts, sub_self]; simp; ring
  have d12 : dist (x 1) (x 2) = 2 * b := by rw [x1, x2, ds _ _ b0]
  have d45 : dist (x 4) (x 5) = 2 * a := by rw [x4, x5, dist_comm, ds _ _ a0]
  rw [d12, d45] at long
  -- the solid in coordinates
  have hN' : ¬ IsLocallyRupert (mirrorSolid (0, 0) (0, L) (u, w) (p, q) (y, z) b a) := fun hl => hN (by
    have := isLocallyRupert_image_isometry Φ (r := 1) one_ne_zero c hl
    rw [mirrorSolid_eq, ← abs_neg a, ← mirrorSolid_eq, ← image_mirrorLabel, Finset.image_image] at this
    have e' : ((fun v => c + (1 : ℝ) • Φ v) ∘ mirrorLabel (0, 0) (0, L) (u, w) (p, q) (y, z) b (-a)) = x := by
      funext i; simp [hx i]
    rwa [e'] at this)
  have hS : NoView L a b (p, q) (y, z) (u, w) := fun hM => hN' (by rw [← image_pts]; exact hM.isLocallyRupert)
  have q0 : q ≤ 0 := by
    rw [x0, x1, x6, sb, sb, Φ.inner_map_map, inner_pts] at tip
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, zero_mul, zero_add] at tip
    exact nonpos_of_mul_nonpos_right tip hL
  have qz : q ≤ z := by
    have := not_locallyRupert_mid sec.either b0.ne' a0.ne' hN'
    simp only [sub_zero, zero_mul, zero_add] at this
    linarith [nonpos_of_mul_nonpos_right this hL]
  have pent := sec.pent
  have Bs : p * (z - L) - q * y < 0 := by
    have e : det2 ((p, q) - (0, 0)) ((y, z) - (0, L)) = p * (z - L) - q * y := by simp [det2]
    rcases lt_trichotomy (p * (z - L) - q * y) 0 with g | g | g
    · exact g
    · exact absurd (ParallelChords.parallel pent a0 b0 (by rw [e, g])) hN'
    · exact absurd (ParallelChords.trapezoid pent a0 b0 (by rw [e]; exact g)) hN'
  have O : Obtuse L a b p q y z u w := ⟨sec, by linarith, HB, q0, qz, Bs⟩
  obtain ⟨p0, y0, u0, Be, G, PP, NN, QQ, K, Bm⟩ := O.areas
  obtain ⟨eB, V1⟩ := viewTP O hN'
  obtain ⟨r1, D⟩ := O.right eB
  obtain ⟨re, rs, V2⟩ := viewPR O eB hN'
  -- a direction in coordinates
  have dir : ∀ v : ℝ³, ∃ (s : ℝ) (V : ℝ × ℝ), v = Φ (pt s V) := fun v => by
    refine ⟨Φ.symm v 0, (Φ.symm v 1, Φ.symm v 2), ?_⟩
    rw [← Φ.symm_apply_eq]; ext i; fin_cases i <;> rfl
  have nz : ∀ s V, ⟪Φ (pt s V), n⟫ = 0 → s = 0 := fun s V hs => by
    have e : x 1 - x 2 = (2 * (⟪n, x 1⟫ - k)) • n := by rw [h12]; abel
    have : ⟪Φ (pt s V), x 1 - x 2⟫ = 0 := by rw [e, real_inner_smul_right, hs, mul_zero]
    rw [x1, x2, sb, Φ.inner_map_map, inner_pts] at this
    simp only [sub_self, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  rw [d12, d45, eP, eQ, x0, x2, x3, x4, x5, x6]
  simp only [sb]
  evp
  refine ⟨⟨eB, fun v vn h1 h2 => ?_⟩, ⟨re, by linarith, fun v vn h1 h2 => ?_⟩, fun h1 v vn h2 h3 => ?_, fun H => ?_⟩
  · obtain ⟨s, ⟨v1, v2⟩, rfl⟩ := dir v
    obtain rfl := nz _ _ vn
    evp at h1 h2 ⊢
    have v0 : 0 < v2 := pos_of_mul_pos_left h2 hL.le
    refine le_of_mul_le_mul_left ?_ p0
    linear_combination 2 * v2 * V1 - 2 * b * y * h1
  · obtain ⟨s, ⟨v1, v2⟩, rfl⟩ := dir v
    obtain rfl := nz _ _ vn
    evp at h1 h2 ⊢
    have v0 : 0 < v2 := by
      have : 0 < v2 * ((u - p) * (L - q) + (w - q) * p) := by linarith [mul_pos r1 h2, congrArg (p * ·) h1]
      exact pos_of_mul_pos_left this K.le
    refine le_of_mul_le_mul_left ?_ r1
    linear_combination 2 * v2 * V2 + (2 * a * p - 2 * b * y) * h1
  · obtain ⟨s, ⟨v1, v2⟩, rfl⟩ := dir v
    obtain rfl := nz _ _ vn
    evp at h2 h3 ⊢
    obtain rfl : v2 = 0 := (mul_eq_zero.1 h2).resolve_right hL.ne'
    have v0 : 0 < v1 := by rw [zero_mul, add_zero] at h3; exact pos_of_mul_pos_left h3 p0.le
    have V3 := viewLine O r1 D re rs (by linarith) hS
    linear_combination 4 * v1 * V3
  · have V4 := viewSA O D (by
      obtain ⟨f1, hf1⟩ : ∃ f1, f1 = a * (y - p) - (b - a) * y := ⟨_, rfl⟩
      obtain ⟨f2, hf2⟩ : ∃ f2, f2 = a * (z - q) - (b - a) * (z - L) := ⟨_, rfl⟩
      have := H (Φ (pt (y * f2 - (z - L) * f1) (-(a * f2), a * f1)))
      evp at this
      have := this (by ring) (by rw [hf1, hf2]; ring) (by
        have := mul_pos (mul_pos a0 a0) PP
        rw [hf1, hf2]; linarith)
      rw [hf1, hf2] at this
      refine le_of_mul_le_mul_left ?_ a0
      linarith) hS
    constructor <;> linarith [V4.1, V4.2]

end MinimalityExtra.MirrorSection
