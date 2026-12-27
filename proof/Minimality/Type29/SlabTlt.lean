module

public import Minimality.Type29.Edge34
public import Minimality.Type29.EdgeStrata

/-!
# Type 29: a Nopert on the Stage G domain has `t < 1`

Let `V = p (x3 - x6) + q (x4 - x6)` with `p, q > 0`, a view in the plane of facet 346. `OB6` puts `x5` below or at `x6` along `V`, and one of `x3`, `x4` above. For `1 ≤ t`
this contradicts the rows of two rims:

* `closedA`: rim 1435, facets 015 and 035 on the side of 012.
* `closedB`: rim 0143, facets 015 and 035 on the other side.

The exact ties fall to a tilt, and to `EdgeStrata.rightAngles_false` for the right angles at `t = 1`. Three choices of `(p, q)` suffice: the view also edge-on to 035,
to 023, or close to the one edge-on to 015.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29K1
open Minimality.H29 Minimality.H29.QuadView Minimality.H29.RimCerts Minimality.H29.Edge34 Minimality.H29.StageG

namespace Minimality.H29.SlabT

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- The facings of the view `p (x3 - x6) + q (x4 - x6)`. -/
def fV (a b h c e k s t p q : ℝ) : Fin 9 → ℝ := ffp a b h c e k s t (p * s + q * (s - 1)) ((p + q) * t) (-p)

private theorem Y_eq (N : NF29 x) (L : Lt N a b h c e k s t) (p q : ℝ) :
    Y N (p * s + q * (s - 1)) ((p + q) * t) (-p) = p • (x 3 - x 6) + q • (x 4 - x 6) := by
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, h6]
  unfold Y; module

/-- The heights along the view: `x5` is not above `x6`, the view has a positive square, and `x5` is level with `x6` only at right angles. -/
private theorem heights (N : NF29 x) (hOB : OB6 x) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {V : ℝ³} (hV : V = p • (x 3 - x 6) + q • (x 4 - x 6)) :
    ⟪x 5 - x 6, V⟫ ≤ 0 ∧ 0 < p * ⟪x 3 - x 6, V⟫ + q * ⟪x 4 - x 6, V⟫ ∧
      (⟪x 5 - x 6, V⟫ = 0 → ⟪x 3 - x 6, x 5 - x 6⟫ = 0 ∧ ⟪x 4 - x 6, x 5 - x 6⟫ = 0) := by
  have h5 : ⟪x 5 - x 6, V⟫ = p * ⟪x 3 - x 6, x 5 - x 6⟫ + q * ⟪x 4 - x 6, x 5 - x 6⟫ := by
    rw [hV, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 3 - x 6), real_inner_comm (x 4 - x 6)]
  have a1 := mul_nonneg hp.le (neg_nonneg.2 hOB.2.1)
  have a2 := mul_nonneg hq.le (neg_nonneg.2 hOB.2.2)
  refine ⟨by linarith, ?_, fun h0 => ⟨(mul_eq_zero.1 (by linarith : p * ⟪x 3 - x 6, x 5 - x 6⟫ = 0)).resolve_left hp.ne',
    (mul_eq_zero.1 (by linarith : q * ⟪x 4 - x 6, x 5 - x 6⟫ = 0)).resolve_left hq.ne'⟩⟩
  rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← hV]
  refine real_inner_self_pos.2 fun h0 => ?_
  have h1 := (s0x_fac29 N.facets).inner_sub 5 3 6
  have h2 := (s0x_fac29 N.facets).inner_sub 5 4 6
  rw [(s0x_fac29 N.facets).zero 5 6 (by decide)] at h1 h2
  rw [(s0x_fac29 N.facets).zero 5 4 (by decide)] at h2
  have h3 := congrArg (fun w => ⟪(s0x_fac29 N.facets).N 5, w⟫) (hV.symm.trans h0)
  simp only [inner_add_right, real_inner_smul_right, h1, h2, inner_zero_right] at h3
  linarith [mul_pos hp (neg_pos.2 ((s0x_fac29 N.facets).neg 5 3 (by decide)))]

/-- `1, 3` weakly below `0, 4` is impossible, unless `t = 1` and `c = 0`. -/
private theorem algB (a b h p q s t d0 d1 u v c : ℝ) (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hh1 : h ≤ 1)
    (hp : 0 < p) (hs : 0 < s) (ht : 1 ≤ t)
    (hd1 : (s + t - 1) * d1 = s * v + t * c) (hS : 0 < s + t - 1) (hc : 0 ≤ c) (hv : p * u + q * v < 0)
    (hd0 : d0 - d1 = a * (d1 - v) + b * (c - d1) + h * (u - d1)) (hT : 1 < t ∨ 0 < c) :
    ¬ (d1 ≤ d0 ∧ d1 ≤ v ∧ u ≤ d0 ∧ u ≤ v) := by
  rintro ⟨e1, e2, e3, e4⟩
  have h3 : t * c ≤ (t - 1) * v := by linarith only [mul_nonneg hS.le (sub_nonneg.2 e2), hd1, hS, e2]
  have hv0 : 0 ≤ v := by
    rcases eq_or_lt_of_le ht with ht1 | ht1
    · subst ht1; rcases hT with h | h
      · exact absurd h (lt_irrefl _)
      · linarith only [h3, h]
    · by_contra hn; push Not at hn; linarith only [mul_pos (sub_pos.2 ht1) (neg_pos.2 hn), mul_nonneg (by linarith : 0 ≤ t) hc, ht1, h3, hn, hc]
  have h4 : (s + t - 1) * (c - d1) = (s - 1) * c - s * v := by linear_combination (-1 : ℝ) * hd1
  have h5 : (s - 1) * c - s * v ≤ 0 := by
    rcases le_total s 1 with h | h
    · linarith only [mul_nonneg (sub_nonneg.2 h) hc, mul_nonneg hs.le hv0, h, hc, hs, hv0]
    · have : t * ((s - 1) * c - s * v) ≤ -((s + t - 1) * v) := by linarith only [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h3), h, h3]
      by_contra hn; push Not at hn
      linarith only [mul_pos (by linarith : 0 < t) hn, mul_nonneg hS.le hv0, ht, this, hn, hS,
        hv0]
  have h6 : c - d1 ≤ 0 := by by_contra hn; push Not at hn; linarith only [mul_pos hS hn, hd1, h5, hS, hn]
  have h7 : 0 ≤ a * (v - d1) := mul_nonneg ha.le (by linarith)
  have h8 : 0 ≤ b * (d1 - c) := mul_nonneg hb.le (by linarith)
  have h9 : 0 ≤ u - d1 := by by_contra hn; push Not at hn; linarith only [mul_pos hh (neg_pos.2 hn), hd0, e1, h7, h8, hh, hn]
  have h10 : 0 ≤ (1 - h) * (u - d1) := mul_nonneg (by linarith) h9
  have h11 : a * (v - d1) = 0 := by linarith only [h7, hd0, e3, h8, h10]
  have h12 : b * (d1 - c) = 0 := by linarith only [h8, hd0, e3, h7, h10]
  have h13 : v = d1 := by rcases mul_eq_zero.1 h11 with h | h <;> linarith only [ha, h, e2]
  have h14 : c = d1 := by rcases mul_eq_zero.1 h12 with h | h <;> linarith only [hb, h, h6]
  have h15 : d1 = 0 := by rw [h13, h14] at hd1; linarith
  subst h15; subst h13
  linarith only [mul_nonneg hp.le h9, hv, hp, h9]

/-- **Rim 1435.** -/
theorem closedA (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (ht : 1 ≤ t) (hg : b + h < 1) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (f0 : 0 < fV a b h c e k s t p q 0) (f1 : 0 ≤ fV a b h c e k s t p q 1)
    (f2 : 0 < fV a b h c e k s t p q 2) (f3 : 0 ≤ fV a b h c e k s t p q 3) (f4 : 0 < fV a b h c e k s t p q 4) : False := by
  have hS := sub_pos.2 H.hst
  have hY := Y_eq N L p q
  obtain ⟨h5, -, h0⟩ := heights N hD.hOB hp hq hY
  simp only [fV, ffp, Matrix.cons_val, Fin.isValue] at f0 f1 f2 f3 f4
  have r := row_gen N hN hD.ha2 hD.hb0 L 2 (v := ![p * s + q * (s - 1), (p + q) * t, -p]) (d := ![|1 - s| + 1, -t, 0]) (by
    have m0 := abs_nonneg (1 - s)
    have m1 := le_abs_self (1 - s)
    facing_lex only [rimSgn] [f0, f1, f2, f3, f4, hp, mul_nonneg m0 H.hh.le, H.hh, mul_nonneg m0 (sub_nonneg.2 hg.le), mul_pos H.ht H.ha, mul_pos (add_pos hp hq) H.x2F7,
      mul_nonneg H.ht.le (sub_nonneg.2 m1), m0, H.ht, mul_pos hq hS, hg])
  have r4 := r 0
  have r5 := r 1
  simp only [rimPair, Matrix.cons_val, Fin.isValue] at r4 r5
  have e4 := frame14 N L (Y N (p * s + q * (s - 1)) ((p + q) * t) (-p))
  have e5 := frame15 N L (Y N (p * s + q * (s - 1)) ((p + q) * t) (-p))
  have k4 := mul_nonneg hS.le r4
  have k5 := mul_nonneg hS.le r5
  rw [e4] at k4
  rw [e5] at k5
  have ht' := sub_nonneg.2 ht
  have z5 : ⟪x 5 - x 6, Y N (p * s + q * (s - 1)) ((p + q) * t) (-p)⟫ = 0 :=
    le_antisymm h5 (nonneg_of_mul_nonneg_right (a := s + t - 1) (by linarith [mul_nonneg H.hs.le k4, mul_nonneg ht' k5]) hS)
  obtain ⟨hUC, hBC⟩ := h0 z5
  rcases eq_or_lt_of_le ht with ht1 | ht1
  · exact Minimality.EdgeStrata.rightAngles_false N hN hD (by rw [← L.hb, ← L.hh]; exact hg) (L.ht ▸ ht1.symm) hUC hBC
  rw [z5] at e5 k4 k5
  have z4 : ⟪x 4 - x 6, Y N (p * s + q * (s - 1)) ((p + q) * t) (-p)⟫ = 0 :=
    le_antisymm (by by_contra hn; push Not at hn; linarith [mul_pos (sub_pos.2 ht1) hn]) (nonneg_of_mul_nonneg_right (a := s) (by linarith) H.hs)
  have hr := row_lex N hN hD.ha2 hD.hb0 L 2 (v := ![p * s + q * (s - 1), (p + q) * t, -p]) (d := ![|1 - s|, -t, 0]) (d' := ![1, 0, 0]) (by
    have m0 := abs_nonneg (1 - s)
    have m1 := le_abs_self (1 - s)
    facing_lex only [rimSgn] [f0, f1, f2, f3, f4, hp, mul_nonneg m0 H.hh.le, H.hh, mul_nonneg m0 (sub_nonneg.2 hg.le), mul_pos H.ht H.ha, mul_pos (add_pos hp hq) H.x2F7,
      mul_nonneg H.ht.le (sub_nonneg.2 m1), m0, H.ht, mul_pos hq hS, hg]) 1 (by
    simp only [rimPair, Matrix.cons_val, Fin.isValue]
    exact nonpos_of_mul_nonpos_right (a := s + t - 1) (by rw [e5, z4]; linarith) hS)
  simp only [rimPair, Matrix.cons_val, Fin.isValue] at hr
  have e := frame15 N L (Y N |1 - s| (-t) 0)
  have e' (w) := congrArg (fun y => ⟪w, y⟫) (frame_Y N L |1 - s| (-t) 0)
  have e1 := e' (x 4 - x 6)
  have e2 := e' (x 5 - x 6)
  simp only [ffp, Matrix.cons_val, Fin.isValue, inner_neg_right, inner_add_right, real_inner_smul_right, hBC, (real_inner_comm _ _).trans hBC] at e1 e2
  have hB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hμ : 0 ≤ (s - 1) * (s - 1 + |1 - s|) := by
    rcases le_total s 1 with h | h
    · rw [abs_of_nonneg (by linarith)]; linarith
    · exact mul_nonneg (by linarith) (by positivity)
  have e3 : (s + t - 1) * ((s + t - 1) * ⟪x 1 - x 5, Y N |1 - s| (-t) 0⟫) =
      -(s * (|1 - s| * (t - 1) + s * t) * ⟪x 4 - x 6, x 4 - x 6⟫) - t * ((s - 1) * (s - 1 + |1 - s|)) * ⟪x 5 - x 6, x 5 - x 6⟫ := by
    rw [e]; linear_combination s * e1 + (1 - s) * e2
  have p1 := mul_pos (mul_pos H.hs (add_pos_of_nonneg_of_pos (mul_nonneg (abs_nonneg (1 - s)) ht') (mul_pos H.hs H.ht))) hB
  linarith [mul_nonneg (mul_nonneg H.ht.le hμ) hC.le, mul_nonneg hS.le (mul_nonneg hS.le hr)]

/-- **Rim 0143.** -/
theorem closedB (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (ht : 1 ≤ t) (h1 : h ≤ 1) (hg : b + h < 1) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (f0 : 0 ≤ fV a b h c e k s t p q 0) (f1 : fV a b h c e k s t p q 1 < 0)
    (f2 : 0 ≤ fV a b h c e k s t p q 2) (f3 : fV a b h c e k s t p q 3 < 0) (f4 : 0 < fV a b h c e k s t p q 4) : False := by
  have hS := sub_pos.2 H.hst
  have hY := Y_eq N L p q
  obtain ⟨h5, hV, h0⟩ := heights N hD.hOB hp hq hY
  simp only [fV, ffp, Matrix.cons_val, Fin.isValue] at f0 f1 f2 f3 f4
  have r := row_gen N hN hD.ha2 hD.hb0 L 0 (v := ![p * s + q * (s - 1), (p + q) * t, -p]) (d := ![a + 1, -b, -h]) (by
    facing_lex only [rimSgn] [f0, f1, f2, f3, f4, hp, mul_pos H.hk H.hb, mul_pos H.hh H.he, H.x4F2, mul_pos (add_pos hp hq) H.x2F7, H.x0F7, mul_pos hq hS])
  have r10 := r 0
  have r14 := r 1
  have r30 := r 2
  have r34 := r 3
  simp only [rimPair, Matrix.cons_val, Fin.isValue] at r10 r14 r30 r34
  have e4 := frame14 N L (Y N (p * s + q * (s - 1)) ((p + q) * t) (-p))
  have e0 : x 0 - x 1 = -a • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by simpa [rimCpt] using coord N L 0
  generalize Y N (p * s + q * (s - 1)) ((p + q) * t) (-p) = V at *
  have e0' := congrArg (fun y => ⟪y, V⟫) e0
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at *
  refine algB a b h p q s t (⟪x 6, V⟫ - ⟪x 0, V⟫) (⟪x 6, V⟫ - ⟪x 1, V⟫) (⟪x 6, V⟫ - ⟪x 3, V⟫) (⟪x 6, V⟫ - ⟪x 4, V⟫) (⟪x 6, V⟫ - ⟪x 5, V⟫) H.ha H.hb H.hh h1 hp H.hs ht
    (by linarith) hS (by linarith) (by linarith) (by linarith) ?_ ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases eq_or_lt_of_le ht with ht1 | ht1
  · refine Or.inr (lt_of_le_of_ne (by linarith) fun h => ?_)
    obtain ⟨hUC, hBC⟩ := h0 (by linarith)
    exact Minimality.EdgeStrata.rightAngles_false N hN hD (by rw [← L.hb, ← L.hh]; exact hg) (L.ht ▸ ht1.symm)
      (by simpa only [inner_sub_left] using hUC) (by simpa only [inner_sub_left] using hBC)
  · exact Or.inl ht1

/-- A positive number below three positive bounds. -/
private theorem exists_small (A B C X Y Z : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    ∃ ε : ℝ, 0 < ε ∧ ε * A ≤ X ∧ ε * B ≤ Y ∧ ε * C ≤ Z := by
  refine ⟨min (min (X / A) (Y / B)) (Z / C), by positivity, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ hA).1 ((min_le_left _ _).trans (min_le_left _ _))
  · exact (le_div_iff₀ hB).1 ((min_le_left _ _).trans (min_le_right _ _))
  · exact (le_div_iff₀ hC).1 (min_le_right _ _)

/-- Some `p, q > 0` satisfies the hypotheses of `closedA` or `closedB`. The slope `q / p` at which 035 is edge-on is `q3 / p3`, that of 023 is `R / r`, and that of 015 is
`(a - h s) / (h (s - 1))`. -/
private theorem choice (H : Cvx a b h c e k s t) (ht : 1 ≤ t) (hg : b + h < 1)
    (hR : 0 < a * e + b * c + s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) (hV : h * (1 + c + e) < k * (1 + a - b))
    (h02 : h < k → t * (1 + c - k) - (s - 1) * e ≤ t * (1 + a - h) + (s - 1) * b) (hsl : k ≤ h → 0 < a * (1 - k) - c * (1 - h) ∧ s = 1)
    (hs1 : s < 1 → a * (1 - k) - c * (1 - h) ≤ 0)
    (A : ∀ p q, 0 < p → 0 < q → 0 < fV a b h c e k s t p q 0 → 0 ≤ fV a b h c e k s t p q 1 → 0 < fV a b h c e k s t p q 2 → 0 ≤ fV a b h c e k s t p q 3 →
      0 < fV a b h c e k s t p q 4 → False)
    (B : ∀ p q, 0 < p → 0 < q → 0 ≤ fV a b h c e k s t p q 0 → fV a b h c e k s t p q 1 < 0 → 0 ≤ fV a b h c e k s t p q 2 → fV a b h c e k s t p q 3 < 0 →
      0 < fV a b h c e k s t p q 4 → False) : False := by
  have hS := sub_pos.2 H.hst
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hP : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hQ := H.x0F4
  have ha := H.ha
  have hh := H.hh
  have ht0 := H.ht
  simp only [fV, ffp, Matrix.cons_val, Fin.isValue] at A B
  obtain ⟨p3, hp3⟩ : ∃ p3, p3 = a * t - (s - 1) * (1 - b - h) := ⟨_, rfl⟩
  obtain ⟨q3, hq3⟩ : ∃ q3, q3 = s * (1 - b - h) - a * (t - 1) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - s) * (b * (1 - k) + e * (1 - h)) - t * (a * (1 - k) - c * (1 - h)) := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = a * e + b * c + s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E, E = p3 - h * (s + t - 1) := ⟨_, rfl⟩
  have q0 : 0 < q3 := by linarith [H.x0F8]
  have R0 : 0 < R := by linarith
  have PJ := mul_pos H.x0F7 H.x5F2
  have hdet : p3 * R - q3 * r = (t * a + (s - 1) * b - t * h + t) * ((a * e + b * c) + (a * (1 - k) - c * (1 - h))) := by subst hp3 hq3 hr hR'; ring
  have hEa : a * E = p3 * (a - h * s) - q3 * (h * (s - 1)) := by subst hE' hp3 hq3; ring
  have hpE : p3 = E + h * (s + t - 1) := by linarith
  have g0 : 0 < t * (a + (1 - b - h)) := mul_pos ht0 (by linarith)
  have hF4 : 0 < k * (t * (a + (1 - b - h))) - e * (h * (s + t - 1)) := by linarith [mul_pos hh H.x2F7, mul_pos ht0 (sub_pos.2 hV)]
  rcases le_or_gt E 0 with hE | hE
  · rcases lt_or_ge 0 p3 with hp | hp
    · refine A p3 q3 hp q0 ?_ ?_ ?_ ?_ ?_
      · have := mul_pos (add_pos (mul_pos hS H.hb) g0) hQ
        have := mul_nonneg hM.le (neg_nonneg.2 hE)
        subst hE' hp3 hq3; linarith
      · linarith [mul_nonneg ha.le (neg_nonneg.2 hE)]
      · subst hR' hr; linarith
      · subst hp3 hq3; linarith
      · have := mul_nonneg H.he.le (neg_nonneg.2 hE)
        subst hE' hp3 hq3; linarith
    · have hg1 : 0 < 1 - b - h := by linarith
      have hs : 1 < s := by
        by_contra hn; push Not at hn
        linarith [mul_pos ha ht0, mul_nonneg (sub_nonneg.2 hn) hg1.le]
      have hr0 : r < 0 := by
        by_contra hn; push Not at hn
        linarith [mul_nonneg q0.le hn, mul_nonneg (neg_nonneg.2 hp) R0.le]
      have hσ := sub_pos.2 hs
      have hs0 := H.hs
      have hk := H.hk
      obtain ⟨ε, hε, h1, h2, h3⟩ := exists_small (a * e + b * c) a e ((s - 1) * (k * b + h * e) + t * (k * a - h * c)) (h * (s - 1)) (k * t) hM ha H.he
        (by positivity) (by positivity) (by positivity)
      refine A ε 1 hε one_pos ?_ ?_ ?_ ?_ ?_
      · linarith [mul_pos hε (add_pos (mul_pos hs0 hP) (mul_pos ht0 hQ))]
      · linarith [mul_pos hε (mul_pos hh hs0)]
      · have := mul_pos hε R0
        subst hR' hr; linarith
      · have := mul_pos hε q0
        subst hp3 hq3; linarith
      · linarith [mul_pos hε (mul_pos hk ht0)]
  have hp : 0 < p3 := by linarith [mul_pos hh hS]
  -- the view edge-on to 023
  have key : 0 < r → 0 < r * (a - h * s) - R * (h * (s - 1)) → False := fun h1 h2 => by
    have hP0 : t * (1 + c - k) - (s - 1) * e ≤ t * (1 + a - h) + (s - 1) * b := by
      refine h02 (not_le.1 fun hk => ?_)
      obtain ⟨h5, hs⟩ := hsl hk
      subst hr hs
      linarith [mul_pos ht0 h5]
    refine B r R h1 R0 ?_ (by linarith) ?_ ?_ ?_
    · have := mul_nonneg hM.le (sub_nonneg.2 hP0)
      subst hr hR'; linarith
    · subst hr hR'; linarith
    · subst hp3 hq3; linarith
    · have := mul_nonneg H.he.le (sub_nonneg.2 hP0)
      have := mul_pos hP H.x2F7
      subst hr hR'; linarith
  rcases lt_or_ge s 1 with hs | hs
  · have g4 : 0 < b * (1 - k) + e * (1 - h) := by
      by_contra hn
      push Not at hn
      linarith [mul_pos H.hb H.x5F2, mul_nonneg ha.le (neg_nonneg.2 hn), mul_pos (mul_pos ha H.he) (sub_pos.2 hg), mul_pos (mul_pos H.hb H.hc) (sub_pos.2 hg)]
    have hr0 : 0 < r := by linarith [mul_pos (sub_pos.2 hs) g4, mul_nonneg ht0.le (neg_nonneg.2 (hs1 hs))]
    have h1s : 0 < h * (1 - s) := mul_pos hh (sub_pos.2 hs)
    refine key hr0 ?_
    rcases le_or_gt 0 (a - h * s) with h1 | h1
    · linarith [mul_nonneg hr0.le h1, mul_pos R0 h1s]
    · refine pos_of_mul_pos_right (a := q3) ?_ q0.le
      have e1 : q3 * (r * (a - h * s) - R * (h * (s - 1))) = R * (a * E) - (a - h * s) * (p3 * R - q3 * r) := by rw [hEa]; ring
      rw [e1, hdet]
      linarith [mul_pos R0 (mul_pos ha hE), mul_pos (neg_pos.2 h1) PJ]
  have hσ := mul_nonneg hh.le (sub_nonneg.2 hs)
  have hq' : 0 < a - h * s := by
    by_contra hn; push Not at hn
    linarith [mul_pos ha hE, mul_nonneg hp.le (neg_nonneg.2 hn), mul_nonneg q0.le hσ]
  rcases le_or_gt (r * (a - h * s) - R * (h * (s - 1))) 0 with hB | hB
  · -- a view close to the one edge-on to 015
    have h4 : 0 < k * t * (a - h) - h * (s - 1) * e := by
      by_contra hn; push Not at hn
      have h1 : 0 < k * E := mul_pos H.hk hE
      have h3 : 0 < h * e - k * (1 - b) := by
        by_contra h2; push Not at h2
        subst hE' hp3
        linarith [mul_nonneg (sub_nonneg.2 hs) (neg_nonneg.2 h2)]
      linarith [mul_pos hh H.x2F7, mul_pos ht0 (by linarith : 0 < k * a - h * (1 + c))]
    obtain ⟨ε, hε, h1, h2, h3⟩ := exists_small (a * e + b * c) (2 * q3) e ((k * a - h * c) * (E + (s - 1))) (a * E) _ hM (by positivity) H.he
      (mul_pos hQ (by linarith)) (mul_pos ha hE) h4
    refine B (h * (s - 1) + ε) (a - h * s) (by linarith) hq' ?_ ?_ ?_ ?_ ?_
    · have := mul_pos hε (add_pos (mul_pos H.hs hP) (mul_pos ht0 hQ))
      subst hE' hp3; linarith
    · linarith [mul_pos hε hq']
    · have := mul_pos hε R0
      subst hr hR'; linarith
    · have := mul_pos ha hE
      subst hE' hp3 hq3; linarith
    · linarith [mul_pos hε (mul_pos H.hk ht0)]
  · refine key ?_ hB
    by_contra hn; push Not at hn
    linarith [mul_nonneg (neg_nonneg.2 hn) hq'.le, mul_nonneg R0.le hσ]

/-- **A type-29 Nopert on the Stage G domain has `t < 1`.** -/
theorem t_lt_one (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) : N.t < 1 := by
  by_contra ht
  push Not at ht
  have hh1 := Minimality.EdgeStrata.h0_le_one N hN hD
  have H := cvx_of N hD.ha2 hD.hb0
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hg : N.b0 + N.h0 < 1 := by
    by_contra hn
    push Not at hn
    linarith [mul_nonneg H.hs.le (sub_nonneg.2 hn), mul_nonneg H.ha.le (sub_nonneg.2 ht), H.x0F8]
  have hV := hD.hV
  unfold NF29.V at hV
  refine choice H ht hg (by linarith [N.d023]) (by linarith) (fun hk => ?_) (fun hk => ?_) (fun hs => ?_) (fun p q hp hq => closedA N hN hD L H ht hg hp hq)
    (fun p q hp hq => closedB N hN hD L H ht hh1 hg hp hq)
  · by_contra hn
    push Not at hn
    refine (Minimality.EdgeStrata.no_edge_cell_live_of_nopert N hN hD).2.2.2.1 ⟨?_, ?_⟩
    · rw [EdgeTie.facing_eq, slk_1456, slk_1456]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
    · rw [EdgeTie.facing_eq, slk_346, slk_346]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
  · rcases Minimality.EdgeStrata.slab_h2 N hN hD hk with ⟨h5, hs⟩ | ⟨h1, -⟩
    · unfold g5 at h5
      exact ⟨by linarith, hs⟩
    · linarith [H.hb]
  · by_contra hn
    push Not at hn
    rcases lt_or_ge (N.a2 + N.h2) 1 with h | h
    · exact hs.ne (Minimality.EdgeStrata.s_eq_one N hN hD (by unfold g5; linarith) h)
    · linarith [mul_nonneg H.hc.le (sub_nonneg.2 hh1), mul_nonneg H.ha.le (by linarith [H.hc] : 0 ≤ N.h2 - 1)]

end Minimality.H29.SlabT
