module

public import Pipeline.ArcCapDecode

@[expose] public section

/-!
# The arc cap of SeptopertM12: the claim

SeptopertM12 = permutations of (-11, 7, 7), (12, 3, 3), (-5, -5, -5) over 16. Same frame, charts and
radii as M18 (`Pipeline.ArcCapClaim`), with the regime change t* = 4/19, the flexes
f₀ = (4 - 5t)/14 and f₁ = (4 - 14t)/5 and the end t_s = 5/14 of the piece W1, t_e = 13/32. This
file repeats the lemmas of `Pipeline.ArcCapClaim` that use these constants (`*_m12`); the
others (`Fits`, `fit_cube`, `FrameOk`, `InPolygon`, `rdot_sq_le`) are shared.

With a checked certificate, `arc_not_rupert_of_norm_m12`: no pose with view in the polygon
`InPolygon` (the half square |a|, |b| <= 1/8, b <= a, and the wedge |b| <= t/8, t <= 13/32)
and a rotation of Cayley norm at most 1/46 is Rupert.
-/

namespace SeptopertM12

open Noperts
open Noperts.Pipeline
open Noperts.Pipeline.ArcCap
open Noperts.Pipeline.KCap
open Noperts.Pipeline.KCap.PVec

/-- The parameters of the certificate of SeptopertM12. -/
def m12Params : ArcCap.Params where
  mu0 := 1 / 8
  R := 2
  S := 8
  Rc := 1 / 2
  Sc := 8
  nu0 := 1 / 8
  R1 := 3
  R2 := 32
  R3 := 128
  Z := 16
  tstar := 4 / 19
  zh := 2
  zmid := 6
  bmid := 5 / 4 * (4 / 19)
  tsplit := 5 / 14
  tend := 13 / 32
  f0c := 2 / 7
  f0d := -5 / 14
  f1c := 4 / 5
  f1d := -14 / 5
  wedge := true

theorem m12Params_ok : m12Params.Ok := by norm_num [ArcCap.Params.Ok, m12Params]

/-- The first flex and the second. -/
noncomputable def F0 (t : ℝ) : ℝ := 2 / 7 + -5 / 14 * t
noncomputable def F1 (t : ℝ) : ℝ := 4 / 5 + -14 / 5 * t

section real

variable {K : Type} [ExactScalarOps K] [ExactScalarVal K]
variable {V : Array (KCap.KVec K)} {fr : ArcCap.Frame K}

theorem good_of_goodW_m12 {π : Piece} {μ p al s1 s2 s3 t b x y z : ℝ}
    (ht : tR m12Params π μ p al = t) (hb : bR m12Params π μ t al = b) (e1 : 2 * x = μ * t * s1)
    (e2 : 2 * y - fR m12Params π t * (2 * x) = μ ^ 2 * t * s2) (e3 : z - t * x = μ ^ 2 * t ^ 2 * s3)
    (h : GoodW V fr m12Params π μ p al s1 s2 s3) : Good V fr t b x y z := by
  simp only [GoodW, ht, hb] at h
  have a1 : 1 / 2 * (μ * t * s1) = x := by rw [← e1]; ring
  have a2 : 1 / 2 * (μ * t * s1 * fR m12Params π t + μ * μ * (t * s2)) = y := by
    rw [← e1]
    have : μ * μ * (t * s2) = 2 * y - fR m12Params π t * (2 * x) := by rw [e2]; ring
    rw [this]; ring
  have a3 : 1 / 2 * (μ * t * s1 * t) + μ * μ * (t * t) * s3 = z := by
    rw [← e1]
    have : μ * μ * (t * t) * s3 = z - t * x := by rw [e3]; ring
    rw [this]; ring
  rw [a1, a2, a3] at h
  exact h

/-- The chart cube of a piece, from a checked certificate. -/
theorem cube_good_m12 {c : Cert} (hc : certCheck V fr m12Params c = true) (π : Piece) {μ p al s1 s2 s3 : ℝ}
    (h0 : 0 ≤ μ) (h1 : μ ≤ 1 / 8) (hp : Mem (p1Box m12Params π) p) (hal : |al| ≤ 1) (hs1 : |s1| ≤ 3)
    (hs2 : |s2| ≤ 32) (hs3 : |s3| ≤ 128) (hf : |al| = 1 ∨ |s1| = 3 ∨ |s2| = 32 ∨ |s3| = 128) :
    GoodW V fr m12Params π μ p al s1 s2 s3 := by
  have cZ : (m12Params.Z : ℝ) = 16 := by norm_num [m12Params]
  have c0 : (m12Params.nu0 : ℝ) = 1 / 8 := by norm_num [m12Params]
  have c1 : (m12Params.R1 : ℝ) = 3 := by norm_num [m12Params]
  have c2 : (m12Params.R2 : ℝ) = 32 := by norm_num [m12Params]
  have c3 : (m12Params.R3 : ℝ) = 128 := by norm_num [m12Params]
  exact goodW_of_cube V fr m12Params π (cert_goodW m12Params_ok hc π) (by norm_num [cZ]) (by norm_num [c2])
    (by norm_num [c3]) h0 (by rw [c0]; exact h1) hp hal (by rw [c1]; exact hs1) (by rw [c2]; exact hs2)
    (by rw [c3]; exact hs3) (by rw [c1, c2, c3]; exact hf)

theorem w0_good_m12 {c : Cert} (hc : certCheck V fr m12Params c = true) {t b x y z ν : ℝ} (ht : 0 < t) (hν : 0 ≤ ν)
    (hν1 : ν ≤ 1 / 8) (hF : Fits t (F0 t) t b x y z ν) (hle : t ≤ 4 / 19 * (1 - 2 * ν)) :
    Good V fr t b x y z := by
  obtain ⟨μ, al, s1, s2, s3, h0, h1, hal, hs1, hs2, hs3, hf, hb, e1, e2, e3⟩ := fit_cube ht ht hν hF
  have hd : 0 < 4 / 19 * (1 - 2 * μ) := by nlinarith
  have hp0 : 0 ≤ t / (4 / 19 * (1 - 2 * μ)) := div_nonneg ht.le hd.le
  have hp1 : t / (4 / 19 * (1 - 2 * μ)) ≤ 1 := by rw [div_le_one hd]; nlinarith
  refine good_of_goodW_m12 (π := .w0) (p := t / (4 / 19 * (1 - 2 * μ))) (al := al) (s1 := s1) (s2 := s2) (s3 := s3)
    ?_ ?_ e1 ?_ e3 (cube_good_m12 hc .w0 h0 (by linarith) ?_ hal hs1 hs2 hs3 hf)
  · simp only [tR, m12Params]; push_cast; exact mul_div_cancel₀ _ hd.ne'
  · simp only [bR]; exact hb.symm
  · simp only [fR, m12Params]; push_cast; rw [← e2]; simp only [F0]
  · simpa [p1Box] using mem_zero hp0 (by simpa using hp1)

theorem w1_good_m12 {c : Cert} (hc : certCheck V fr m12Params c = true) {t b x y z ν : ℝ} (ht : 0 < t) (hν : 0 ≤ ν)
    (hν1 : ν ≤ 1 / 8) (hF : Fits t (F1 t) t b x y z ν) (hlo : 4 / 19 * (1 + 2 * ν) ≤ t) (hhi : t ≤ 5 / 14) :
    Good V fr t b x y z := by
  obtain ⟨μ, al, s1, s2, s3, h0, h1, hal, hs1, hs2, hs3, hf, hb, e1, e2, e3⟩ := fit_cube ht ht hν hF
  have hd : 0 < 5 / 14 - 4 / 19 * (1 + 2 * μ) := by nlinarith
  have hp0 : 0 ≤ (t - 4 / 19 * (1 + 2 * μ)) / (5 / 14 - 4 / 19 * (1 + 2 * μ)) :=
    div_nonneg (by nlinarith) hd.le
  have hp1 : (t - 4 / 19 * (1 + 2 * μ)) / (5 / 14 - 4 / 19 * (1 + 2 * μ)) ≤ 1 := by
    rw [div_le_one hd]; linarith
  refine good_of_goodW_m12 (π := .w1) (p := (t - 4 / 19 * (1 + 2 * μ)) / (5 / 14 - 4 / 19 * (1 + 2 * μ))) (al := al)
    (s1 := s1) (s2 := s2) (s3 := s3) ?_ ?_ e1 ?_ e3 (cube_good_m12 hc .w1 h0 (by linarith) ?_ hal hs1 hs2 hs3 hf)
  · simp only [tR, m12Params]; push_cast
    rw [mul_div_cancel₀ _ hd.ne']; ring
  · simp only [bR]; exact hb.symm
  · simp only [fR, m12Params]; push_cast; rw [← e2]; simp only [F1]
  · simpa [p1Box] using mem_zero hp0 (by simpa using hp1)

theorem w2_good_m12 {c : Cert} (hc : certCheck V fr m12Params c = true) {t b x y z ν : ℝ} (ht : 0 < t) (hν : 0 ≤ ν)
    (hν1 : ν ≤ 1 / 8) (hF : Fits t (F1 t) t b x y z ν) (hlo : 5 / 14 ≤ t) (hhi : t ≤ 13 / 32) :
    Good V fr t b x y z := by
  obtain ⟨μ, al, s1, s2, s3, h0, h1, hal, hs1, hs2, hs3, hf, hb, e1, e2, e3⟩ := fit_cube ht ht hν hF
  refine good_of_goodW_m12 (π := .w2) (p := (t - 5 / 14) * (224 / 11)) (al := al) (s1 := s1) (s2 := s2) (s3 := s3)
    ?_ ?_ e1 ?_ e3 (cube_good_m12 hc .w2 h0 (by linarith) ?_ hal hs1 hs2 hs3 hf)
  · simp only [tR, m12Params]; push_cast; ring
  · simp only [bR]; exact hb.symm
  · simp only [fR, m12Params]; push_cast; rw [← e2]; simp only [F1]
  · simpa [p1Box] using mem_zero (w := 1) (by linarith) (by push_cast; linarith)

/-- The mid chart's fit gives a point of Wm if |t − t*| / (2 t*) ≤ (5/3) μ. -/
theorem wm_good_m12 {c : Cert} (hc : certCheck V fr m12Params c = true) {t b x y z μ al s1 s2 s3 : ℝ}
    (h0 : 0 ≤ μ) (h1 : μ ≤ 1 / 8) (hal : |al| ≤ 1) (hs1 : |s1| ≤ 3) (hs2 : |s2| ≤ 32) (hs3 : |s3| ≤ 128)
    (hf : |al| = 1 ∨ |s1| = 3 ∨ |s2| = 32 ∨ |s3| = 128)
    (hb : b = 5 / 4 * (4 / 19) * (μ * al)) (e1 : 2 * x = μ * t * s1)
    (e2 : 2 * y - F0 t * (2 * x) = μ ^ 2 * t * s2) (e3 : z - t * x = μ ^ 2 * t ^ 2 * s3)
    (hδ : |t - 4 / 19| ≤ 2 * (4 / 19) * (5 / 3 * μ)) : Good V fr t b x y z := by
  have hbb : |b| ≤ 5 / 4 * (4 / 19) * μ := by
    rw [hb, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4 * (4 / 19)), abs_mul, abs_of_nonneg h0]
    have := mul_le_mul_of_nonneg_left hal h0
    nlinarith
  -- r μ = t / t* − 1 + b.
  have hr : ∃ r : ℝ, |r| ≤ 6 ∧ μ * r = t / (4 / 19) - 1 + b := by
    rcases h0.lt_or_eq with hpos | hz
    · refine ⟨(t / (4 / 19) - 1 + b) / μ, ?_, by field_simp⟩
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      have ha := abs_le.mp hδ
      have hbb' := abs_le.mp hbb
      refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [ha.1, ha.2, hbb'.1, hbb'.2]
    · subst hz
      have hδ0 : t = 4 / 19 := by
        have : |t - 4 / 19| ≤ 0 := by simpa using hδ
        have := abs_nonpos_iff.mp this
        linarith
      have hb0 : b = 0 := by simpa using hb
      exact ⟨0, by norm_num, by rw [hδ0, hb0]; norm_num⟩
  obtain ⟨r, hr6, hrμ⟩ := hr
  refine good_of_goodW_m12 (π := .wm) (p := r) (al := al) (s1 := s1) (s2 := s2) (s3 := s3)
    ?_ ?_ e1 ?_ e3 (cube_good_m12 hc .wm h0 h1 ?_ hal hs1 hs2 hs3 hf)
  · simp only [tR, m12Params]; push_cast
    rw [hrμ, ← hb]; ring
  · simp only [bR, m12Params]; push_cast; exact hb.symm
  · simp only [fR, m12Params]; push_cast; rw [← e2]; simp only [F0]
  · have : p1Box m12Params .wm = sym 6 := by simp [p1Box, m12Params]
    rw [this]
    exact mem_sym (by simpa using hr6)

/-- **The regime change**: the pose near t* is in W0, Wm or W1, by the lemma on the norms. -/
theorem arc_good_m12 {c : Cert} (hc : certCheck V fr m12Params c = true) {t b x y z : ℝ}
    (hlo : 3 / 4 * (4 / 19) ≤ t) (hhi : t ≤ 5 / 4 * (4 / 19)) (hF : Fits t (F0 t) t b x y z (1 / 8)) :
    Good V fr t b x y z := by
  have ht : 0 < t := by linarith
  have hFm : Fits (5 / 4 * (4 / 19)) (F0 t) t b x y z (1 / 8) :=
    ⟨le_trans hF.hb (by nlinarith), hF.h1, hF.h2, hF.h3⟩
  obtain ⟨μ, al, s1, s2, s3, h0, h1, hal, hs1, hs2, hs3, hf, hb, e1, e2, e3⟩ :=
    fit_cube (by norm_num) ht (by norm_num) hFm
  have hbb : |b| ≤ 5 / 4 * (4 / 19) * μ := by
    rw [hb, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4 * (4 / 19)), abs_mul, abs_of_nonneg h0]
    have := mul_le_mul_of_nonneg_left hal h0
    nlinarith
  have hm1 : |2 * x| ≤ 3 * μ * t := by
    rw [e1, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_pos ht]
    nlinarith [mul_nonneg h0 ht.le]
  have hm2 : |2 * y - F0 t * (2 * x)| ≤ 32 * μ ^ 2 * t := by
    rw [e2, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0 2), abs_of_pos ht]
    nlinarith [mul_nonneg (pow_nonneg h0 2) ht.le]
  have hm3 : |z - t * x| ≤ 128 * μ ^ 2 * t ^ 2 := by
    rw [e3, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0 2), abs_of_pos (pow_pos ht 2)]
    nlinarith [mul_nonneg (pow_nonneg h0 2) (pow_pos ht 2).le]
  have hwm : |t - 4 / 19| ≤ 2 * (4 / 19) * (5 / 3 * μ) → Good V fr t b x y z :=
    wm_good_m12 hc h0 h1 hal hs1 hs2 hs3 hf hb e1 e2 e3
  have step : ∀ δ : ℝ, 0 ≤ δ → 5 / 3 * μ < δ → |b| ≤ t * δ ∧ |2 * x| ≤ 3 * δ * t ∧
      32 * μ ^ 2 * t ≤ 32 * δ ^ 2 * t ∧ |z - t * x| ≤ 128 * δ ^ 2 * t ^ 2 := by
    intro δ hδ0 hlt
    have hμδ : μ ≤ δ := by linarith
    have hsq : μ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ h0 hμδ 2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right hlo hδ0
      linarith
    · exact le_trans hm1 (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    · exact mul_le_mul_of_nonneg_right (by linarith) ht.le
    · exact le_trans hm3 (mul_le_mul_of_nonneg_right (by linarith) (pow_pos ht 2).le)
  rcases le_total t (4 / 19) with hle | hge
  · -- Below t*: the first flex at the radius δ.
    set δ := (4 / 19 - t) / (2 * (4 / 19)) with hδ
    have hδt : t = 4 / 19 * (1 - 2 * δ) := by rw [hδ]; ring
    have hδ0 : 0 ≤ δ := by rw [hδ]; apply div_nonneg <;> linarith
    have hδ1 : δ ≤ 1 / 8 := by rw [hδ]; rw [div_le_iff₀ (by norm_num)]; linarith
    by_cases hc' : 5 / 3 * μ < δ
    · obtain ⟨c1, c2, c3, c4⟩ := step δ hδ0 hc'
      exact w0_good_m12 hc ht hδ0 hδ1 ⟨c1, c2, le_trans hm2 c3, c4⟩ hδt.le
    · apply hwm
      rw [abs_of_nonpos (by linarith)]
      have : δ ≤ 5 / 3 * μ := not_lt.mp hc'
      rw [hδ, div_le_iff₀ (by norm_num)] at this
      linarith
  · -- Above t*: the second flex at the radius δ.
    set δ := (t - 4 / 19) / (2 * (4 / 19)) with hδ
    have hδt : t = 4 / 19 * (1 + 2 * δ) := by rw [hδ]; ring
    have hδ0 : 0 ≤ δ := by rw [hδ]; apply div_nonneg <;> linarith
    have hδ1 : δ ≤ 1 / 8 := by rw [hδ]; rw [div_le_iff₀ (by norm_num)]; linarith
    by_cases hc' : 5 / 3 * μ < δ
    · have hμ35 : μ ≤ 3 / 5 * δ := by linarith
      obtain ⟨c1, c2, c3, c4⟩ := step δ hδ0 hc'
      refine w1_good_m12 hc ht hδ0 hδ1 ⟨c1, c2, ?_, c4⟩ hδt.ge (by linarith)
      · -- The flexes differ by (903/352) (t − t*).
        have hdiff : 2 * y - F1 t * (2 * x) = (2 * y - F0 t * (2 * x)) + 171 / 70 * (t - 4 / 19) * (2 * x) := by
          simp only [F0, F1]; ring
        have h2 : |171 / 70 * (t - 4 / 19) * (2 * x)| ≤ 171 / 70 * (2 * (4 / 19) * δ) * (3 * μ * t) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 171 / 70),
            abs_of_nonneg (by linarith : 0 ≤ t - 4 / 19)]
          have e : t - 4 / 19 = 2 * (4 / 19) * δ := by rw [hδ]; ring
          rw [e]
          exact mul_le_mul_of_nonneg_left hm1 (by positivity)
        rw [hdiff]
        refine le_trans (abs_add_le _ _) ?_
        have hμ2 : μ ^ 2 ≤ 9 / 25 * δ ^ 2 := by
          have := pow_le_pow_left₀ h0 hμ35 2
          rw [mul_pow] at this; norm_num at this ⊢; linarith
        have hμd : μ * δ ≤ 3 / 5 * δ ^ 2 := by
          have := mul_le_mul_of_nonneg_right hμ35 hδ0
          rw [pow_two]; linarith
        have a1 : 32 * μ ^ 2 * t ≤ 32 * (9 / 25 * δ ^ 2) * t := by
          apply mul_le_mul_of_nonneg_right _ ht.le; linarith
        have a2 : 171 / 70 * (2 * (4 / 19) * δ) * (3 * μ * t) ≤ 171 / 70 * (2 * (4 / 19)) * 3 * (3 / 5 * δ ^ 2) * t := by
          have : 171 / 70 * (2 * (4 / 19) * δ) * (3 * μ * t) = 171 / 70 * (2 * (4 / 19)) * 3 * (μ * δ) * t := by ring
          rw [this]
          apply mul_le_mul_of_nonneg_right _ ht.le
          apply mul_le_mul_of_nonneg_left hμd (by norm_num)
        have a3 : 0 ≤ δ ^ 2 * t := by positivity
        have a4 := hm2
        nlinarith
    · apply hwm
      rw [abs_of_nonneg (by linarith)]
      have : δ ≤ 5 / 3 * μ := not_lt.mp hc'
      rw [hδ, div_le_iff₀ (by norm_num)] at this
      linarith

/-- A rotation within 1/46 fits at the radius 1/8 from t = 1/8 on: the first flex, -/
theorem fit0_m12 {t b x y z : ℝ} (hlo : 1 / 8 ≤ t) (hhi : t ≤ 13 / 32) (hb : |b| ≤ t / 8)
    (hx : |x| ≤ 1 / 46) (hy : |y| ≤ 1 / 46) (hz : |z| ≤ 1 / 46) : Fits t (F0 t) t b x y z (1 / 8) := by
  have ax := abs_le.mp hx
  have ay := abs_le.mp hy
  have az := abs_le.mp hz
  have hf : |F0 t| ≤ 1 / 4 := by
    simp only [F0]; rw [abs_le]; constructor <;> linarith
  have hfx : |F0 t * (2 * x)| ≤ 1 / 4 * (1 / 23) := by
    rw [abs_mul]
    apply mul_le_mul hf _ (abs_nonneg _) (by norm_num)
    rw [abs_mul]; norm_num; linarith
  have hfx' := abs_le.mp hfx
  have htx : |t * x| ≤ t * (1 / 46) := by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left hx (by linarith)
  have htx' := abs_le.mp htx
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> nlinarith

/-- and the second, from t = 1/5 on. -/
theorem fit1_m12 {t b x y z : ℝ} (hlo : 1 / 5 ≤ t) (hhi : t ≤ 13 / 32) (hb : |b| ≤ t / 8)
    (hx : |x| ≤ 1 / 46) (hy : |y| ≤ 1 / 46) (hz : |z| ≤ 1 / 46) : Fits t (F1 t) t b x y z (1 / 8) := by
  have ax := abs_le.mp hx
  have ay := abs_le.mp hy
  have az := abs_le.mp hz
  have hf : |F1 t| ≤ 1 / 2 := by
    simp only [F1]; rw [abs_le]; constructor <;> linarith
  have hfx : |F1 t * (2 * x)| ≤ 1 / 2 * (1 / 23) := by
    rw [abs_mul]
    apply mul_le_mul hf _ (abs_nonneg _) (by norm_num)
    rw [abs_mul]; norm_num; linarith
  have hfx' := abs_le.mp hfx
  have htx : |t * x| ≤ t * (1 / 46) := by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left hx (by linarith)
  have htx' := abs_le.mp htx
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> nlinarith

/-- **The wedge**: every view t ∈ [1/8, 13/32], |b| ≤ t/8, every rotation within 1/46. -/
theorem wedge_good_m12 {c : Cert} (hc : certCheck V fr m12Params c = true) {t b x y z : ℝ}
    (hlo : 1 / 8 ≤ t) (hhi : t ≤ 13 / 32) (hb : |b| ≤ t / 8)
    (hx : |x| ≤ 1 / 46) (hy : |y| ≤ 1 / 46) (hz : |z| ≤ 1 / 46) : Good V fr t b x y z := by
  have ht : 0 < t := by linarith
  rcases le_total t (3 / 4 * (4 / 19)) with h1 | h1
  · exact w0_good_m12 hc ht (by norm_num) le_rfl (fit0_m12 hlo hhi hb hx hy hz) (by linarith)
  rcases le_total t (5 / 4 * (4 / 19)) with h2 | h2
  · exact arc_good_m12 hc h1 h2 (fit0_m12 hlo hhi hb hx hy hz)
  rcases le_total t (5 / 14) with h3 | h3
  · exact w1_good_m12 hc ht (by norm_num) le_rfl (fit1_m12 (by linarith) hhi hb hx hy hz) (by linarith) h3
  · exact w2_good_m12 hc ht (by norm_num) le_rfl (fit1_m12 (by linarith) hhi hb hx hy hz) h3 hhi

omit [ExactScalarVal K] in
theorem prune_fit_m12 {μ τ q σ1 σ3 : ℝ} (hpos : 0 < μ) (hq0 : 0 ≤ q) (hτ : |τ| ≤ 1 / 8) (hq34 : q ≤ 3 / 4)
    (k3 : q * |σ1 - F0 μ| ≤ 1) (k4 : q * |8 * σ3 - 1 / 4| ≤ 2) :
    Fits μ (F0 μ) μ (μ * τ) (-1 / 2 * (μ * -(1 / 2 * q))) (1 / 2 * (μ * (1 / 2 * (q * σ1))))
      (μ * μ * (8 * (q * σ3))) (1 / 8) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left hτ hpos.le
  · have : 2 * (-1 / 2 * (μ * -(1 / 2 * q))) = 1 / 2 * (μ * q) := by ring
    rw [this, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left hq34 hpos.le
    linarith
  · have : 2 * (1 / 2 * (μ * (1 / 2 * (q * σ1)))) - F0 μ * (2 * (-1 / 2 * (μ * -(1 / 2 * q)))) =
        1 / 2 * μ * (q * (σ1 - F0 μ)) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity), abs_mul, abs_of_nonneg hq0]
    have := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ 1 / 2 * μ)
    linarith
  · have : μ * μ * (8 * (q * σ3)) - μ * (-1 / 2 * (μ * -(1 / 2 * q))) = μ ^ 2 * (q * (8 * σ3 - 1 / 4)) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity), abs_mul, abs_of_nonneg hq0]
    have := mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ μ ^ 2)
    linarith

/-- Points of the wedge boxes of the cone (1, −) of side true are wedge poses. -/
theorem prune_point_m12 {c : Cert} (hc : certCheck V fr m12Params c = true) (box : Box)
    (h : wedgeBoxOk m12Params box = true) (y : Fin 5 → ℝ) (hy : KPoly.InBox box y)
    (hr : KPoly.InBox (ArcCap.rootBox m12Params (.u 0 (.cone 1 false))) y) :
    PointGood V fr m12Params (.u 0 (.cone 1 false)) y := by
  rw [pointGood_u]
  have e0 : KPoly.eval 5 (uS (K := K) m12Params (.cone 1 false) 0) y = 1 / 2 * (y 2 * y 3) := by
    simp [uS, KPoly.eval_mul, eval_pconst, eval_pvar, eval_faceCoord, rc, m12Params, freeVar]
  have e1 : KPoly.eval 5 (uS (K := K) m12Params (.cone 1 false) 1) y = -(1 / 2 * y 2) := by
    simp [uS, KPoly.eval_mul, eval_pconst, eval_pvar, eval_faceCoord, rc, m12Params, signQ]
  have e2 : KPoly.eval 5 (uS (K := K) m12Params (.cone 1 false) 2) y = 8 * (y 2 * y 4) := by
    simp [uS, KPoly.eval_mul, eval_pconst, eval_pvar, eval_faceCoord, rc, m12Params, freeVar]
  rw [e0, e1, e2]
  simp only [uE, eval_kOne, GoodU, mul_one, ↓reduceIte, Nat.zero_ne_one, or_false]
  set μ := y 0 with hμ
  set τ := y 1
  set q := y 2
  set σ1 := y 3
  set σ3 := y 4
  have hμ0 : 0 ≤ μ := by simpa [ArcCap.rootBox] using (hr 0).1
  have hμ1 : μ ≤ 1 / 8 := by simpa [ArcCap.rootBox, m12Params] using (hr 0).2
  have hq0 : 0 ≤ q := by simpa [ArcCap.rootBox] using (hr 2).1
  have x0 := hy 0; have x1 := hy 1; have x2 := hy 2; have x3 := hy 3; have x4 := hy 4
  rcases hμ0.lt_or_eq with hpos | hz
  swap
  · -- μ = 0: the view X at the identity, a point of W0.
    have hG := cube_good_m12 (V := V) (fr := fr) hc .w0 (μ := 0) (p := 0) (al := 1) (s1 := 0) (s2 := 0) (s3 := 0)
      le_rfl (by norm_num) (by simpa [p1Box] using mem_zero (w := 1) le_rfl (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa [GoodW, tR, bR, ← hz] using hG
  simp only [wedgeBoxOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h
  simp only [m12Params] at a1 a2 a3 a4
  set L0 := (box 0).1
  set H0 := (box 0).1 + (box 0).2
  set L1 := (box 1).1
  set H1 := (box 1).1 + (box 1).2
  set H2 := (box 2).1 + (box 2).2
  set L3 := (box 3).1
  set H3 := (box 3).1 + (box 3).2
  set L4 := (box 4).1
  set H4 := (box 4).1 + (box 4).2
  set dsig := max |L3 - (2 / 7 + -5 / 14 * L0)| |H3 - (2 / 7 + -5 / 14 * H0)| with hdsig
  set dspin := max |8 * L4 - 1 / 2 / 2| |8 * H4 - 1 / 2 / 2| with hdspin
  have r1 : (max |(L1 : ℝ)| |(H1 : ℝ)|) ≤ 1 / 8 := by
    have := (Rat.cast_le (K := ℝ)).mpr a1; push_cast at this; exact this
  have r2 : (1 / 2 : ℝ) * H2 ≤ 3 * (1 / 8) := by
    have := (Rat.cast_le (K := ℝ)).mpr a2; push_cast at this; exact this
  have r3 : (1 / 2 : ℝ) * H2 * dsig ≤ 32 * (1 / 8) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr a3
    rw [Rat.cast_mul, Rat.cast_mul] at this
    push_cast at this ⊢; exact this
  have r4 : (H2 : ℝ) * dspin ≤ 128 * (1 / 8) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr a4
    rw [Rat.cast_mul] at this
    push_cast at this ⊢; exact this
  have y1L : (L1 : ℝ) ≤ τ := x1.1
  have y1H : τ ≤ (H1 : ℝ) := by simpa [H1] using x1.2
  have y2H : q ≤ (H2 : ℝ) := by simpa [H2] using x2.2
  have y0L : (L0 : ℝ) ≤ μ := x0.1
  have y0H : μ ≤ (H0 : ℝ) := by simpa [H0] using x0.2
  have y3L : (L3 : ℝ) ≤ σ1 := x3.1
  have y3H : σ1 ≤ (H3 : ℝ) := by simpa [H3] using x3.2
  have y4L : (L4 : ℝ) ≤ σ3 := x4.1
  have y4H : σ3 ≤ (H4 : ℝ) := by simpa [H4] using x4.2
  have absMax : ∀ {lo hi v : ℝ}, lo ≤ v → v ≤ hi → |v| ≤ max |lo| |hi| := by
    intro lo hi v h1 h2
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h]; exact le_trans (le_trans h2 (le_abs_self hi)) (le_max_right _ _)
    · rw [abs_of_nonpos h]; exact le_trans (le_trans (by linarith) (neg_le_abs lo)) (le_max_left _ _)
  have hτ : |τ| ≤ 1 / 8 := le_trans (absMax y1L y1H) r1
  have hdsig' : |σ1 - F0 μ| ≤ (dsig : ℝ) := by
    have := absMax (lo := (L3 : ℝ) - (2 / 7 + -5 / 14 * L0)) (hi := (H3 : ℝ) - (2 / 7 + -5 / 14 * H0))
      (v := σ1 - F0 μ) (by simp only [F0]; linarith) (by simp only [F0]; linarith)
    rw [hdsig]; push_cast; exact this
  have hdspin' : |8 * σ3 - 1 / 4| ≤ (dspin : ℝ) := by
    have := absMax (lo := 8 * (L4 : ℝ) - 1 / 2 / 2) (hi := 8 * (H4 : ℝ) - 1 / 2 / 2) (v := 8 * σ3 - 1 / 4)
      (by linarith) (by linarith)
    rw [hdspin]; push_cast; exact this
  have hd0 : (0 : ℝ) ≤ dsig := le_trans (abs_nonneg _) hdsig'
  have hd1 : (0 : ℝ) ≤ dspin := le_trans (abs_nonneg _) hdspin'
  have hq34 : q ≤ 3 / 4 := by linarith
  have k3 : q * |σ1 - F0 μ| ≤ 1 := by
    have := mul_le_mul y2H hdsig' (abs_nonneg _) (le_trans hq0 y2H)
    nlinarith
  have k4 : q * |8 * σ3 - 1 / 4| ≤ 2 := by
    have := mul_le_mul y2H hdspin' (abs_nonneg _) (le_trans hq0 y2H)
    nlinarith
  have hF := prune_fit_m12 hpos hq0 hτ hq34 k3 k4
  exact w0_good_m12 hc hpos (by norm_num) le_rfl hF (by linarith)

/-- **The U cap**: every view of the half square, every rotation of the weighted box. -/
theorem u_good_m12 {c : Cert} (hc : certCheck V fr m12Params c = true) {a b x y z : ℝ}
    (ha : |a| ≤ 1 / 8) (hb : |b| ≤ 1 / 8) (hab : b ≤ a) (hx : |x| ≤ 1 / 8) (hy : |y| ≤ 1 / 8)
    (hz : |z| ≤ 1 / 8) : Good V fr a b x y z := by
  have cube := fun side (hs : side = 0 ∨ side = 3) => cert_goodU (V := V) (fr := fr) m12Params_ok hc
    (by norm_num [m12Params]) (by norm_num [m12Params]) (fun _ => prune_point_m12 hc) side
    (fun k hk => mem_required_u hs hk)
  have hm0 : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg _)
  obtain ⟨μ, e, s, h0, h1, he0, he1, hme, hs, hcase⟩ :=
    Cap.weighted_cube ![1, 1, 2] (by intro i; fin_cases i <;> simp) ![2, 2, 8]
      (by intro i; fin_cases i <;> simp) (1 / 8) (max |a| |b|) hm0 (max_le ha hb) ![2 * y, -2 * x, z]
      (by
        intro i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, pow_one, abs_mul, abs_two]; linarith
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, pow_one, abs_mul, abs_neg, abs_two]
          linarith
        · norm_num [Fin.reduceFinMk, Matrix.cons_val]; linarith)
  have s0 := hs 0; have s1 := hs 1; have s2 := hs 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_one] at s0 s1 s2
  have hr : ∀ i : Fin 3, |s i| ≤ rng m12Params i := by
    intro i
    fin_cases i
    · simpa [rng, m12Params] using s0.2
    · simpa [rng, m12Params] using s1.2
    · simpa [rng, m12Params] using s2.2
  have hf : e = 1 ∨ ∃ k : Fin 3, |s k| = rng m12Params k := by
    rcases hcase with h | ⟨k, hk⟩
    · exact Or.inl h
    · right
      refine ⟨k, ?_⟩
      fin_cases k
      · simpa [rng, m12Params] using hk
      · simpa [rng, m12Params] using hk
      · simpa [rng, m12Params] using hk
  have hμ1 : μ ≤ m12Params.mu0 := by simpa [m12Params] using h1
  have ex : -1 / 2 * (μ * s 1) = x := by have := s1.1; linarith
  have ey : 1 / 2 * (μ * s 0) = y := by have := s0.1; linarith
  have ez : μ * μ * s 2 = z := by have := s2.1; rw [this]; ring
  by_cases hba : |b| ≤ a
  · have ha0 : 0 ≤ a := le_trans (abs_nonneg _) hba
    have hm : μ * e = a := by
      rw [← hme, abs_of_nonneg ha0]; exact max_eq_left hba
    rcases ha0.lt_or_eq with hpos | hz0
    · have hτ : |b / a| ≤ 1 := by
        rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact hba
      have hG := goodU_of_cube V fr m12Params 0 (cube 0 (Or.inl rfl)) h0 hμ1 hτ he0 he1 hr hf
      simp only [GoodU, hm, ex, ey, ez] at hG
      rwa [mul_div_cancel₀ _ hpos.ne'] at hG
    · have hb0 : b = 0 := by
        have : |b| ≤ 0 := by rw [hz0]; exact hba
        exact abs_nonpos_iff.mp this
      have hG := goodU_of_cube V fr m12Params 0 (cube 0 (Or.inl rfl)) h0 hμ1 (τ := 0) (by norm_num) he0 he1 hr hf
      simp only [GoodU, hm, ex, ey, ez, mul_zero] at hG
      rwa [hb0]
  · have hlt := not_le.mp hba
    have hb0 : b < 0 := by
      by_contra hcon
      rw [abs_of_nonneg (not_lt.mp hcon)] at hlt
      linarith
    rw [abs_of_neg hb0] at hlt
    have hnb : 0 < -b := by linarith
    have hab' : |a| ≤ -b := abs_le.mpr ⟨by linarith, by linarith⟩
    have hm : μ * e = -b := by
      rw [← hme, abs_of_neg hb0]; exact max_eq_right hab'
    have hτ : |a / -b| ≤ 1 := by
      rw [abs_div, abs_of_pos hnb, div_le_one hnb]; exact hab'
    have hG := goodU_of_cube V fr m12Params 3 (cube 3 (Or.inr rfl)) h0 hμ1 hτ he0 he1 hr hf
    simp only [GoodU, hm, ex, ey, ez] at hG
    rw [mul_div_cancel₀ _ hnb.ne'] at hG
    simpa using hG

/-- **The cover**: a view of the half square or the wedge, a rotation within 1/46 in each apex
coordinate. -/
theorem cover_good_m12 {c : Cert} (hc : certCheck V fr m12Params c = true) {a b x y z : ℝ}
    (hv : (|a| ≤ 1 / 8 ∧ |b| ≤ 1 / 8 ∧ b ≤ a) ∨ (|b| ≤ a / 8 ∧ a ≤ 13 / 32))
    (hx : |x| ≤ 1 / 46) (hy : |y| ≤ 1 / 46) (hz : |z| ≤ 1 / 46) : Good V fr a b x y z := by
  have hx' : |x| ≤ 1 / 8 := by linarith
  have hy' : |y| ≤ 1 / 8 := by linarith
  have hz' : |z| ≤ 1 / 8 := by linarith
  rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact u_good_m12 hc h1 h2 h3 hx' hy' hz'
  · have ha0 : 0 ≤ a := by linarith [abs_nonneg b]
    rcases lt_or_ge a (1 / 8) with hlt | hge
    · exact u_good_m12 hc (by rw [abs_of_nonneg ha0]; linarith) (by linarith) (by linarith [le_abs_self b]) hx' hy' hz'
    · exact wedge_good_m12 hc hge h2 h1 hx hy hz


/-- **The arc cap**: with a checked certificate, no pose whose view lies in the polygon P and whose
relative rotation is the Cayley rotation of w, |w·E₁|, |w·E₂|, |w·X| ≤ 3/46 (each apex coordinate at
most 1/46), is Rupert, whatever the offset. -/
theorem arc_pose_m12 {c : Cert} (hc : certCheck V fr m12Params c = true) (hf : FrameOk fr)
    (p : MatrixPose) (hv : InPolygon fr p.view) (w : Fin 3 → ℝ)
    (hR : p.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2))
    (h1 : |rdot w (kval fr.E1)| ≤ 3 / 46) (h2 : |rdot w (kval fr.E2)| ≤ 3 / 46)
    (h3 : |rdot w (kval fr.X)| ≤ 3 / 46) :
    ¬ RupertPose p (hull V) ∧ (fr.strict = true → FitsWithin 0 p (hull V) → w = 0) := by
  have hn : ∀ {a : ℝ}, a = 9 → a ≠ 0 := fun h => by rw [h]; norm_num
  have dec : ∀ v : Fin 3 → ℝ, v = (rdot v (kval fr.E1) / 9) • kval fr.E1 + (rdot v (kval fr.E2) / 9) • kval fr.E2 +
      (rdot v (kval fr.X) / 9) • kval fr.X := by
    intro v
    have := decomp3 _ _ _ v hf.h12 hf.h1x hf.h2x (hn hf.n1) (hn hf.n2) (hn hf.nx)
    rwa [hf.n1, hf.n2, hf.nx] at this
  obtain ⟨hx0, hreg⟩ := hv
  set e1 := rdot p.view (kval fr.E1) with he1
  set e2 := rdot p.view (kval fr.E2) with he2
  set xx := rdot p.view (kval fr.X) with hxx
  have hreg' : (|-e1 / xx| ≤ 1 / 8 ∧ |-e2 / xx| ≤ 1 / 8 ∧ -e2 / xx ≤ -e1 / xx) ∨
      (|-e2 / xx| ≤ -e1 / xx / 8 ∧ -e1 / xx ≤ 13 / 32) := by
    have absd : ∀ {q r : ℝ}, |q| ≤ r * xx → |-q / xx| ≤ r := by
      intro q r h
      rw [abs_div, abs_neg, abs_of_pos hx0, div_le_iff₀ hx0]; exact h
    rcases hreg with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
    · left
      refine ⟨absd (by linarith), absd (by linarith), ?_⟩
      rw [div_le_div_iff_of_pos_right hx0]; linarith
    · right
      constructor
      · have e : -e1 / xx / 8 = (-e1 / 8) / xx := by ring
        rw [e, abs_div, abs_neg, abs_of_pos hx0]
        exact (div_le_div_iff_of_pos_right hx0).mpr (by linarith)
      · rw [div_le_iff₀ hx0]; exact a2
  have hG := cover_good_m12 (V := V) (fr := fr) hc (a := -e1 / xx) (b := -e2 / xx) (x := rdot w (kval fr.E1) / 3)
    (y := rdot w (kval fr.E2) / 3) (z := rdot w (kval fr.X) / 3) hreg'
    (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
    (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
    (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
  have hw : wR fr (rdot w (kval fr.E1) / 3) (rdot w (kval fr.E2) / 3) (rdot w (kval fr.X) / 3) = w := by
    conv_rhs => rw [dec w]
    funext i
    simp only [wR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.k1, hf.k2, hf.k3, hf.w1, hf.w2, hf.w3]
    ring
  obtain ⟨g1, g2⟩ := hG p (xx / 9) (by
    conv_lhs => rw [dec p.view]
    funext i
    simp only [uR, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring) (by rw [hw]; exact hR)
  exact ⟨g1, fun hs hfit => hw ▸ g2 hs hfit⟩

/-- The arc cap for a Cayley vector of Euclidean length at most 1/46 (what `CayleyNear` gives for a
rotation within 1/46 of the identity). -/
theorem arc_pose_of_norm_m12 {c : Cert} (hc : certCheck V fr m12Params c = true) (hf : FrameOk fr)
    (p : MatrixPose) (hv : InPolygon fr p.view) (w : Fin 3 → ℝ)
    (hR : p.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2))
    (hw : rdot w w ≤ (1 / 46) ^ 2) :
    ¬ RupertPose p (hull V) ∧ (fr.strict = true → FitsWithin 0 p (hull V) → w = 0) := by
  have hb : ∀ e : Fin 3 → ℝ, rdot e e = 9 → |rdot w e| ≤ 3 / 46 := by
    intro e he
    have h := rdot_sq_le w e
    rw [he] at h
    apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith
  exact arc_pose_m12 hc hf p hv w hR (hb _ hf.n1) (hb _ hf.n2) (hb _ hf.nx)

theorem arc_not_rupert_of_norm_m12 {c : Cert} (hc : certCheck V fr m12Params c = true) (hf : FrameOk fr)
    (p : MatrixPose) (hv : InPolygon fr p.view) (w : Fin 3 → ℝ)
    (hR : p.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2))
    (hw : rdot w w ≤ (1 / 46) ^ 2) : ¬ RupertPose p (hull V) := (arc_pose_of_norm_m12 hc hf p hv w hR hw).1


end real

end SeptopertM12

end
