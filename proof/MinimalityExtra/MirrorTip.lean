module

public import MinimalityExtra.ObtuseTip

/-!
# Two chords perpendicular to a pentagon, and an obtuse corner next to one of them

* `isLocallyRupert_of_open_sides`, `isLocallyRupert_of_obtuse_corner`: `ParallelChords.trapezoid`, `ParallelChords.parallel` and `ObtuseTip.isLocallyRupert_coords` for a
  plane in general position.
* `obtuseTip_of_mirror`: a solid of type 34 with a mirror is locally Rupert if the angle at the tip between the two mirror images is acute, and the one between one of them and the
  neighbor in the mirror is not.
-/

@[expose] public section

namespace MinimalityExtra.MirrorTip

open scoped RealInnerProductSpace
open Minimality hiding pt
open MinimalityExtra.SliceMirror Simplicial MinimalityExtra.ThreefoldNormalForm MinimalityExtra.ParallelChords
open MinimalityExtra.ChordWalls (dot dot_refl_sub exists_frame exists_frame_of_mirror det4_add inner_frame pt_eq)

variable {T S R B A : ℝ × ℝ} {a b : ℝ}

/-! ## Turns of the plane -/

/-- A turn of the plane `x = 0`. -/
theorem exists_turn {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³, ∀ (x : ℝ) (p : ℝ × ℝ), Φ (pt x p) = pt x (c * p.1 + s * p.2, -s * p.1 + c * p.2) := by
  let f : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := fun v => pt (v 0) (c * v 1 + s * v 2, -s * v 1 + c * v 2)
      map_add' := by intro v w; ext i; fin_cases i <;> simp [pt] <;> ring
      map_smul' := by intro r v; ext i; fin_cases i <;> simp [pt] <;> ring }
  have hf : ∀ v, ‖f v‖ = ‖v‖ := by
    intro v
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change v 0 ^ 2 + (c * v 1 + s * v 2) ^ 2 + (-s * v 1 + c * v 2) ^ 2 = _
    linear_combination (v 1 ^ 2 + v 2 ^ 2) * h
  refine ⟨LinearIsometry.toLinearIsometryEquiv ⟨f, hf⟩ rfl, fun x p => ?_⟩
  rw [LinearIsometry.coe_toLinearIsometryEquiv]
  change pt ((pt x p) 0) (c * (pt x p) 1 + s * (pt x p) 2, -s * (pt x p) 1 + c * (pt x p) 2) = _
  simp [pt]

open Classical in
theorem image_mirrorSolid (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (o : ℝ³) (T S R B A : ℝ × ℝ) (b a : ℝ) :
    (mirrorSolid T S R B A b a).image (fun x => o + (1 : ℝ) • Φ x) =
      {o + Φ (pt 0 T), o + Φ (pt 0 S), o + Φ (pt 0 R), o + Φ (pt b B), o + Φ (pt (-b) B), o + Φ (pt a A), o + Φ (pt (-a) A)} := by
  simp only [mirrorSolid, Finset.image_insert, Finset.image_singleton, one_smul]

/-- `ObtuseTip.isLocallyRupert_coords` for a pentagon that turns left, anywhere in the plane. -/
theorem obtuse_left (hP : Pentagon T B R A S) (ha : 0 < a) (hb : 0 < b) (HB : a * orient T B S < b * orient T A S) (hz : dot (S - T) (B - T) ≤ 0)
    (hB : b ^ 2 < dot (B - T) (B - T)) : IsLocallyRupert (mirrorSolid T S R B A b a) := by
  classical
  set u := S - T with hu
  have uu : 0 < u.1 ^ 2 + u.2 ^ 2 := by
    have g : 0 ≤ u.1 ^ 2 + u.2 ^ 2 := by positivity
    refine g.lt_of_ne fun h => hP.h014.ne' ?_
    have z1 : S.1 - T.1 = 0 := by have : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
                                  exact this
    have z2 : S.2 - T.2 = 0 := by have : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
                                  exact this
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, z1, z2]; ring
  set L := √(u.1 ^ 2 + u.2 ^ 2) with hL
  have L0 : 0 < L := Real.sqrt_pos.2 uu
  have LL : L * L = u.1 ^ 2 + u.2 ^ 2 := Real.mul_self_sqrt uu.le
  set c := u.2 / L with hc
  set s := u.1 / L with hs
  have ec : L * c = u.2 := by rw [hc]; field_simp
  have es : L * s = u.1 := by rw [hs]; field_simp
  have h1 : c ^ 2 + s ^ 2 = 1 := by
    have : L * L * (c ^ 2 + s ^ 2) = L * L * 1 := by linear_combination (L * c + u.2) * ec + (L * s + u.1) * es - LL
    exact mul_left_cancel₀ (mul_pos L0 L0).ne' this
  -- the coordinates of a point `p` of the plane
  let q : ℝ × ℝ → ℝ × ℝ := fun p => (c * (p.1 - T.1) - s * (p.2 - T.2), s * (p.1 - T.1) + c * (p.2 - T.2))
  have o : ∀ p p' p'' : ℝ × ℝ, orient (q p) (q p') (q p'') = orient p p' p'' := by
    intro p p' p''
    simp only [q, orient, det2, Prod.fst_sub, Prod.snd_sub]
    linear_combination ((p'.1 - p.1) * (p''.2 - p.2) - (p'.2 - p.2) * (p''.1 - p.1)) * h1
  have qT : q T = (0, 0) := by ext <;> simp [q]
  have qS : q S = (0, L) := by
    have u1 : S.1 - T.1 = L * s := es.symm
    have u2 : S.2 - T.2 = L * c := ec.symm
    ext
    · simp only [q, u1, u2]; ring
    · simp only [q, u1, u2]; linear_combination L * h1
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := hP
  have hP' : Pentagon (0, 0) (q B) (q R) (q A) (0, L) := by
    rw [← qT, ← qS]
    constructor <;> rw [o] <;> assumption
  have y1 : ∀ p, orient T p S = L * (q p).1 := by
    intro p; rw [← o, qT, qS]; simp [orient, det2]; ring
  have key := ObtuseTip.isLocallyRupert_coords (B := q B) (A := q A) (R := q R) L0 ha hb
    (by rw [y1, y1] at HB; exact lt_of_mul_lt_mul_left (by linarith : L * (a * (q B).1) < L * (b * (q A).1)) L0.le) hP'
    (by
      refine nonpos_of_mul_nonpos_right (a := L) ?_ L0
      have : L * (q B).2 = dot u (B - T) := by
        simp only [q, dot, Prod.fst_sub, Prod.snd_sub]; linear_combination (B.1 - T.1) * es + (B.2 - T.2) * ec
      rw [this]; exact hz)
    (by
      have : dot (q B) (q B) = dot (B - T) (B - T) := by
        simp only [q, dot, Prod.fst_sub, Prod.snd_sub]; linear_combination ((B.1 - T.1) ^ 2 + (B.2 - T.2) ^ 2) * h1
      rw [this]; exact hB)
  obtain ⟨Φ, hΦ⟩ := exists_turn h1
  have back : ∀ (x : ℝ) (p : ℝ × ℝ), pt 0 T + Φ (pt x (q p)) = pt x p := by
    intro x p
    rw [hΦ]
    ext i
    fin_cases i
    · simp [pt]
    · simp only [q, pt]; simp; linear_combination (p.1 - T.1) * h1
    · simp only [q, pt]; simp; linear_combination (p.2 - T.2) * h1
  have := isLocallyRupert_image_isometry Φ (r := 1) one_ne_zero (pt 0 T) key
  rw [← qT, ← qS, image_mirrorSolid] at this
  simp only [back] at this
  exact this

/-- `T, S, A, R, B` turns left: then `T, B, R, A, S` turns left after a reflection. -/
theorem refl_pentagon (hP : Pentagon T S A R B) : Pentagon (refl T) (refl B) (refl R) (refl A) (refl S) := by
  have f : ∀ p q r, orient (refl p) (refl r) (refl q) = orient p q r := by
    intro p q r; rw [orient_refl]; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have c : ∀ p q r : ℝ × ℝ, orient q r p = orient p q r := by
    intro p q r; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := hP
  exact ⟨by rwa [f], by rwa [f], by rwa [f], by rwa [f], by rwa [f], by rwa [f], by rwa [f, c, c], by rwa [f, c, c], by rwa [f, c, c], by rwa [f, c, c]⟩

theorem refl_refl' (p : ℝ × ℝ) : refl (refl p) = p := by simp [SliceMirror.refl]

/-- Either orientation. -/
theorem either (hP : EitherPentagon T S A R B) : Pentagon T B R A S ∨ Pentagon (refl T) (refl B) (refl R) (refl A) (refl S) := by
  rcases hP with hP | hP
  · exact Or.inr (refl_pentagon hP)
  · left; simpa only [refl_refl'] using refl_pentagon hP

/-- The condition `h` says that the ends of the chords on one side of the plane, and `R`, are on the same side of the plane of `T`, `S` and `(b, B)`. -/
theorem obtuse_plane (hP : EitherPentagon T S A R B) (ha : 0 < a) (hb : 0 < b) (h : 0 < orient T R S * (b * orient T A S - a * orient T B S))
    (hz : dot (S - T) (B - T) ≤ 0) (hB : b ^ 2 < dot (B - T) (B - T)) : IsLocallyRupert (mirrorSolid T S R B A b a) := by
  rcases either hP with hP | hP
  · exact obtuse_left hP ha hb (by linarith [pos_of_mul_pos_right h hP.h024.le]) hz hB
  · refine isLocallyRupert_of_refl (obtuse_left hP ha hb ?_ (by rwa [dot_refl_sub]) (by rwa [dot_refl_sub]))
    have h2 := hP.h024
    rw [orient_refl] at h2 ⊢
    rw [orient_refl]
    have := pos_of_mul_pos_right (by linarith : 0 < -orient T R S * -(b * orient T A S - a * orient T B S)) h2.le
    linarith

/-- The sides `T B` and `S A` are parallel, or their lines meet on the side of `T S`. -/
theorem open_plane (hP : EitherPentagon T S A R B) (ha : 0 < a) (hb : 0 < b) (h : 0 ≤ orient T B S * det2 (B - T) (A - S)) :
    IsLocallyRupert (mirrorSolid T S R B A b a) := by
  have main : ∀ {T S R B A : ℝ × ℝ}, Pentagon T B R A S → 0 ≤ det2 (B - T) (A - S) → IsLocallyRupert (mirrorSolid T S R B A b a) := fun hP h => by
    rcases h.eq_or_lt with h | h
    · exact parallel hP ha hb h.symm
    · exact trapezoid hP ha hb h
  rcases either hP with hP | hP
  · exact main hP (nonneg_of_mul_nonneg_right h hP.h014)
  · refine isLocallyRupert_of_refl (main hP ?_)
    have h2 := hP.h014
    rw [orient_refl] at h2
    rw [det2_refl_sub]
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ -orient T B S * -det2 (B - T) (A - S)) h2

/-! ## A plane in general position -/

theorem det3_frame {Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} {n : ℝ³} (hΦ : Φ (EuclideanSpace.single 0 1) = n) (o : ℝ³) :
    ∃ D : ℝ, (D = 1 ∨ D = -1) ∧
      (∀ (m : ℝ³) (p q r : ℝ × ℝ), MinimalityExtra.det3 ((o + Φ (pt 0 q)) - (o + Φ (pt 0 p))) ((o + Φ (pt 0 r)) - (o + Φ (pt 0 p))) m =
        D * (Φ.symm m) 0 * orient p q r) ∧
      ∀ (x y : ℝ) (p q r s : ℝ × ℝ), MinimalityExtra.det3 ((o + Φ (pt 0 q)) - (o + Φ (pt 0 p))) ((o + Φ (pt 0 r)) + x • n - (o + Φ (pt 0 p)))
        ((o + Φ (pt 0 s)) + y • n - (o + Φ (pt 0 p))) = D * (y * orient p q r - x * orient p q s) := by
  obtain ⟨D, hD, hdet⟩ := det4_isometry Φ o
  have lift : ∀ (x : ℝ) (p : ℝ × ℝ), (o + Φ (pt 0 p)) + x • n = Φ (pt x p) + o := by
    intro x p; rw [pt_eq x p, map_add, map_smul, hΦ]; module
  have lift0 : ∀ p : ℝ × ℝ, o + Φ (pt 0 p) = Φ (pt 0 p) + o := fun p => add_comm _ _
  refine ⟨D, hD, fun m p q r => ?_, fun x y p q r s => ?_⟩
  · rw [← det4_add, lift0, lift0, lift0]
    have e1 : Φ (pt 0 p) + o + m = Φ (pt 0 p + Φ.symm m) + o := by rw [map_add, Φ.apply_symm_apply]; abel
    rw [e1, hdet, det4_add]
    simp only [MinimalityExtra.det3, pt, orient, det2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Prod.fst_sub, Prod.snd_sub]
    ring
  · rw [← det4_add, add_sub_cancel, lift, lift, lift0, lift0, hdet, det4_pt]
    ring

open Classical in
theorem image_frame {Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} {n : ℝ³} (hΦ : Φ (EuclideanSpace.single 0 1) = n) (o : ℝ³) (h : IsLocallyRupert (mirrorSolid T S R B A b a)) :
    IsLocallyRupert {o + Φ (pt 0 T), o + Φ (pt 0 S), o + Φ (pt 0 R), o + Φ (pt 0 B) - b • n, o + Φ (pt 0 B) + b • n, o + Φ (pt 0 A) - a • n,
      o + Φ (pt 0 A) + a • n} := by
  have := isLocallyRupert_image_isometry Φ (r := 1) one_ne_zero o h
  rw [image_mirrorSolid] at this
  convert this using 1
  have lift : ∀ (x : ℝ) (p : ℝ × ℝ), o + Φ (pt x p) = o + Φ (pt 0 p) + x • n := by
    intro x p; rw [pt_eq x p, map_add, map_smul, hΦ]; module
  rw [lift b, lift (-b), lift a, lift (-a)]
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton, neg_smul, ← sub_eq_add_neg]
  tauto

open Classical in
/-- **The sides next to `p 1 p 2` do not meet on the side of `p 4`.** -/
theorem isLocallyRupert_of_open_sides (p : ZMod 5 → ℝ³) (n m : ℝ³) (b a : ℝ) (hn : ‖n‖ = 1) (h0 : ∀ i, ⟪n, p i - p 0⟫ = 0)
    (hc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < MinimalityExtra.det3 (p (i + 1) - p i) (p j - p i) m) (hb : 0 < b) (ha : 0 < a)
    (h : MinimalityExtra.det3 (p 0 - p 1) (p 3 - p 2) m ≤ 0) :
    IsLocallyRupert {p 1, p 2, p 4, p 0 - b • n, p 0 + b • n, p 3 - a • n, p 3 + a • n} := by
  obtain ⟨Φ, q, hΦ, hp, hP⟩ := exists_frame hn h0 hc
  obtain ⟨D, -, h3, -⟩ := det3_frame hΦ (p 0)
  have key : ∀ i j k, MinimalityExtra.det3 (p j - p i) (p k - p i) m = D * (Φ.symm m) 0 * orient (q i) (q j) (q k) := by
    intro i j k
    have := h3 m (q i) (q j) (q k)
    rwa [← hp, ← hp, ← hp] at this
  set E := D * (Φ.symm m) 0
  have e : MinimalityExtra.det3 (p 0 - p 1) (p 3 - p 2) m =
      MinimalityExtra.det3 (p 0 - p 1) (p 3 - p 1) m - MinimalityExtra.det3 (p 0 - p 1) (p 2 - p 1) m := by
    simp only [MinimalityExtra.det3, PiLp.sub_apply]; ring
  have e' : orient (q 1) (q 0) (q 3) - orient (q 1) (q 0) (q 2) = det2 (q 0 - q 1) (q 3 - q 2) := by
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  rw [e, key, key, ← mul_sub, e'] at h
  have g := hc 1 0 (by decide) (by decide)
  have g' : (1 : ZMod 5) + 1 = 2 := rfl
  rw [g', key] at g
  have sw : orient (q 1) (q 2) (q 0) = -orient (q 1) (q 0) (q 2) := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have := image_frame hΦ (p 0) (open_plane hP ha hb (by
    refine nonneg_of_mul_nonneg_right (a := E * E) ?_ (mul_self_pos.2 fun h0 => by rw [h0, zero_mul] at g; exact lt_irrefl _ g)
    rw [sw] at g
    have := mul_nonneg (by linarith : 0 ≤ -(E * orient (q 1) (q 0) (q 2))) (by linarith : 0 ≤ -(E * det2 (q 0 - q 1) (q 3 - q 2)))
    linarith))
  rwa [← hp, ← hp, ← hp, ← hp, ← hp] at this

open Classical in
/-- **An obtuse corner next to a long side.** -/
theorem isLocallyRupert_of_obtuse_corner (p : ZMod 5 → ℝ³) (n m : ℝ³) (b a : ℝ) (hn : ‖n‖ = 1) (h0 : ∀ i, ⟪n, p i - p 0⟫ = 0)
    (hc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < MinimalityExtra.det3 (p (i + 1) - p i) (p j - p i) m) (hb : 0 < b) (ha : 0 < a)
    (hf : 0 < MinimalityExtra.det3 (p 2 - p 1) (p 0 + b • n - p 1) (p 4 - p 1) *
      MinimalityExtra.det3 (p 2 - p 1) (p 0 + b • n - p 1) (p 3 + a • n - p 1))
    (h1 : ⟪p 2 - p 1, p 0 - p 1⟫ ≤ 0) (h2 : b < ‖p 0 - p 1‖) :
    IsLocallyRupert {p 1, p 2, p 4, p 0 - b • n, p 0 + b • n, p 3 - a • n, p 3 + a • n} := by
  obtain ⟨Φ, q, hΦ, hp, hP⟩ := exists_frame hn h0 hc
  obtain ⟨D, hD, -, h4⟩ := det3_frame hΦ (p 0)
  have ip : ∀ i j k l, ⟪p i - p j, p k - p l⟫ = dot (q i - q j) (q k - q l) := by
    intro i j k l
    have := inner_frame Φ (p 0) (q i) (q j) (q k) (q l)
    rwa [← hp, ← hp, ← hp, ← hp] at this
  have k1 := h4 b 0 (q 1) (q 2) (q 0) (q 4)
  have k2 := h4 b a (q 1) (q 2) (q 0) (q 3)
  rw [← hp, ← hp, ← hp, ← hp, zero_smul, add_zero] at k1
  rw [← hp, ← hp, ← hp, ← hp] at k2
  rw [k1, k2] at hf
  have sw : ∀ i, orient (q 1) (q 2) (q i) = -orient (q 1) (q i) (q 2) := fun i => by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have DD : D * D = 1 := by rcases hD with rfl | rfl <;> norm_num
  have h2' : b ^ 2 < dot (q 0 - q 1) (q 0 - q 1) := by
    rw [← ip, real_inner_self_eq_norm_sq]; exact pow_lt_pow_left₀ h2 hb.le two_ne_zero
  rw [ip] at h1
  have := image_frame hΦ (p 0) (obtuse_plane hP ha hb (by
    refine pos_of_mul_pos_right (a := b) (lt_of_lt_of_eq hf ?_) hb.le
    rw [sw, sw, sw]
    linear_combination (b * orient (q 1) (q 4) (q 2) * (b * orient (q 1) (q 3) (q 2) - a * orient (q 1) (q 0) (q 2))) * DD) h1 h2')
  rwa [← hp, ← hp, ← hp, ← hp, ← hp] at this

/-! ## Type 34 with a mirror -/

theorem mirrorSolid_abs (T S R B A : ℝ × ℝ) (b α : ℝ) : mirrorSolid T S R B A b α = mirrorSolid T S R B A |b| |α| := by
  classical
  ext y
  simp only [mirrorSolid, Finset.mem_insert, Finset.mem_singleton]
  rcases abs_choice α with h | h <;> rcases abs_choice b with h' | h' <;> rw [h, h'] <;> simp only [neg_neg] <;> tauto

/-- **Type 34 with a mirror and an obtuse corner at the tip.** The vertices are `x 6` (the tip), its neighbors `x 0`, `x 1`, `x 2`, and `x 3`, `x 4`, `x 5`. The reflection in the
plane through `o` with unit normal `n` exchanges `x 1` with `x 2`, and `x 4` with `x 5`. If the angle at the tip between `x 1` and `x 2` is acute, and the one between `x 0` and `x 1` is not,
then the solid is locally Rupert. -/
theorem obtuseTip_of_mirror {x : Fin 7 → ℝ³} {n o : ℝ³} (hx : HasType 4 x) (hn : ‖n‖ = 1)
    (hm : ∀ i, x ((![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i) = x i - (2 * ⟪x i - o, n⟫) • n)
    (h1 : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0) (h2 : 0 < ⟪x 1 - x 6, x 2 - x 6⟫) : IsLocallyRupert (Finset.univ.image x) := by
  classical
  obtain ⟨Φ, T, S, R, B, A, β, α, hαβ, hP, hxy⟩ := exists_frame_of_mirror hx hn hm
  have hβ0 : β ≠ 0 := fun h => by rw [h, mul_zero] at hαβ; exact lt_irrefl _ hαβ
  have hα0 : α ≠ 0 := fun h => by rw [h, zero_mul] at hαβ; exact lt_irrefl _ hαβ
  -- `x 3` and `x 5` are on the same side of the face `x 0 x 6 x 1`
  have face : 0 < det4 (x 0) (x 6) (x 1) (x 3) * det4 (x 0) (x 6) (x 1) (x 5) := by
    have f : ∀ y : Fin 7 → ℝ³, OrientedFaces 4 y → 0 < det4 (y 0) (y 6) (y 1) (y 3) * det4 (y 0) (y 6) (y 1) (y 5) := fun y h =>
      mul_pos (h (0, 6, 1) (by decide) 3 (by decide) (by decide) (by decide)) (h (0, 6, 1) (by decide) 5 (by decide) (by decide) (by decide))
    have neg : ∀ a b c d : ℝ³, det4 (-a) (-b) (-c) (-d) = -det4 a b c d := by
      intro a b c d
      have e : ∀ a b c d : ℝ³, det4 a b c d = MinimalityExtra.det3 (b - a) (c - a) (d - a) := fun a b c d => by
        rw [← det4_add, add_sub_cancel]
      rw [e, e]; simp only [MinimalityExtra.det3, PiLp.sub_apply, PiLp.neg_apply]; ring
    rcases hx with h | h
    · exact f x h
    · have := f _ h
      simp only [neg] at this
      linarith
  obtain ⟨D, hD, hdet⟩ := det4_isometry Φ o
  have DD : D * D = 1 := by rcases hD with rfl | rfl <;> norm_num
  have x0 : x 0 = Φ (pt 0 S) + o := (hxy 0).trans (add_comm _ _)
  have x1 : x 1 = Φ (pt β B) + o := (hxy 1).trans (add_comm _ _)
  have x2 : x 2 = Φ (pt (-β) B) + o := (hxy 2).trans (add_comm _ _)
  have x3 : x 3 = Φ (pt 0 R) + o := (hxy 3).trans (add_comm _ _)
  have x5 : x 5 = Φ (pt (-α) A) + o := (hxy 5).trans (add_comm _ _)
  have x6 : x 6 = Φ (pt 0 T) + o := (hxy 6).trans (add_comm _ _)
  rw [x0, x6, x1, x3, x5, hdet, hdet, det4_pt, det4_pt] at face
  rw [x0, x6, x1, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← map_sub, ← map_sub, Φ.inner_map_map] at h1
  rw [x1, x6, x2, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← map_sub, ← map_sub, Φ.inner_map_map] at h2
  have cy : ∀ p, orient S T p = orient T p S := fun p => by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have ab : |α| * |β| = -(α * β) := by rw [← abs_mul, abs_of_neg hαβ]
  have bb : |β| * |β| = β * β := abs_mul_abs_self β
  have key := obtuse_plane hP (abs_pos.2 hα0) (abs_pos.2 hβ0) (by
    refine pos_of_mul_pos_right (a := |β|) (lt_of_lt_of_eq face ?_) (abs_nonneg β)
    simp only [cy]
    linear_combination (β * orient T R S * (β * orient T A S + α * orient T B S)) * DD - orient T R S * orient T A S * bb + orient T R S * orient T B S * ab)
    (by
      refine le_of_eq_of_le ?_ h1
      simp only [pt, dot, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Prod.fst_sub, Prod.snd_sub]; ring)
    (by
      rw [sq_abs, ← sub_pos]
      refine lt_of_lt_of_eq h2 ?_
      simp only [pt, dot, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Prod.fst_sub, Prod.snd_sub]; ring)
  rw [← mirrorSolid_abs, ← image_mirrorLabel] at key
  have := isLocallyRupert_image_isometry Φ (r := 1) one_ne_zero o key
  rw [Finset.image_image] at this
  have e' : ((fun v => o + (1 : ℝ) • Φ v) ∘ mirrorLabel T S R B A β α) = x := by
    funext i; simp [hxy i]
  rwa [e'] at this

/-- An example for `obtuseTip_of_mirror`, in integers. The products of the edge vectors at the tip are `-4` and `13`. -/
def sample : Fin 7 → Fin 3 → ℤ := ![![0, 0, 4], ![-2, 4, -1], ![2, 4, -1], ![0, 6, 1], ![1, 5, 2], ![-1, 5, 2], ![0, 0, 0]]

theorem hasType_sample : HasType 4 (ofInt sample) := by
  have h : ∀ f ∈ faces 4, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 → 0 < det4Z (sample f.1) (sample f.2.1) (sample f.2.2) (sample l) := by decide +kernel
  exact Or.inl fun f hf l h1 h2 h3 => by rw [det4_ofInt]; exact_mod_cast h f hf l h1 h2 h3

example : IsLocallyRupert (Finset.univ.image (ofInt sample)) := by
  refine obtuseTip_of_mirror (n := EuclideanSpace.single 0 1) (o := 0) hasType_sample (by simp) ?_ ?_ ?_
  · intro i; ext l; fin_cases i <;> fin_cases l <;> simp [ofInt, sample, EuclideanSpace.inner_single_right] <;> norm_num
  · simp [ofInt, sample, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [ofInt, sample, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end MinimalityExtra.MirrorTip
