module

public import MinimalityExtra.OneCloseOuterFace

/-!
# A tetrahedron with three caps, one cap not beyond the middle corner

Proof of `TricappedWithCapNotBeyondTheMiddleCornerIsLocallyRupert` and of `TricappedWithSteepCapIsLocallyRupert`. The vertex `0` is the hub, `l`, `m`, `w` are the vectors from the
hub to `1`, `2`, `3`, the number of the cap on `023` is `d`, and `β = b₁₂ / d`, `y = w - m`, `z = w - l`, `r = β y - z`.

* `closing`, `lower`, `determinant_pos`: The inequality for the scalar products alone. It says that the cap `4` is higher than the hub in a view in which `3` is level with the hub.
* `bound_b`, `bound_case`: The same at the view where the face `136` changes its side.
* `rows_0635`: Three inequalities from three views with the outline `0 6 3 5`.
* `w_level_I`, `w_level_C`: Two outlines with four corners, where `124` or `024` changes its side.
* `unimodal`: The unimodal view.
* `of_determinant`: A positive determinant is enough.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.CapNotBeyondTheMiddleCorner

open Minimality.TricappedInterval Minimality.HubInFront Minimality.FourViews Minimality.OneCloseOuterFace
open Minimality.ViewsAlongAHubFace Minimality.NextToAHubEdge

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³}

/-- The two ranges of `d` at the end of the argument. -/
theorem closing {d a s n B p t x D β Z : ℝ} (hd : 1 < d) (ha : 0 < a) (hs : 0 < s) (hsd : s < d) (hn : 0 < n) (hnβ : n ≤ β) (hβ1 : β < 1) (hB : 0 ≤ B)
    (hp : 0 < p) (ht : 0 < t) (hx : 0 ≤ x) (hD0 : 0 ≤ D) (hda : d * a + D ≤ 1) (hpβ : p = β - B) (hZ : Z = d * (B + a) + x) (htZ : t * Z = p)
    (h12 : x * (1 + s * t) ≤ D * (1 + s * n)) (h16 : (d - 1) * p + d * β * D * (a + B) < x * (d * a * β - t)) : False := by
  have hβ : 0 < β := hn.trans_le hnβ
  have has : a * s ≤ 1 - D := by nlinarith only [mul_lt_mul_of_pos_left hsd ha, hda]
  have has0 : 0 < a * s := mul_pos ha hs
  have hD1 : D ≤ 1 := by linarith only [has, has0]
  have hasn : a * s * n ≤ β := by
    calc a * s * n ≤ 1 * β := mul_le_mul (by linarith) hnβ hn.le zero_le_one
      _ = β := one_mul β
  have h17 : a * s * n - B ≤ a * s * p := by
    have h1 : (a * s * n - B) * β ≤ a * s * n * p := by
      rw [hpβ]; nlinarith only [mul_le_mul_of_nonneg_left hasn hB]
    have h2 : a * s * n * p ≤ a * s * p * β := by
      have := mul_le_mul_of_nonneg_left hnβ (mul_pos has0 hp).le
      nlinarith only [this]
    exact le_of_mul_le_mul_right (h1.trans h2) hβ
  have h17' : a * s * n - B ≤ (1 - D) * p := h17.trans (mul_le_mul_of_nonneg_right has hp.le)
  have hxle : x ≤ D * (1 + s * n) := by nlinarith only [h12, mul_nonneg hx (mul_pos hs ht).le]
  have hq : D * (1 - D) ≤ 1 / 4 := by nlinarith only [sq_nonneg (D - 1 / 2)]
  have hrhs : 0 < (d - 1) * p + d * β * D * (a + B) := by
    have h1 := mul_pos (sub_pos.2 hd) hp
    have h2 : 0 ≤ d * β * D * (a + B) := by
      have : 0 ≤ d := by linarith
      have : 0 ≤ a + B := by linarith
      positivity
    linarith
  have hpos : 0 < d * a * β - t := pos_of_mul_pos_right (hrhs.trans h16) hx
  have hdβ : 0 < d * β := mul_pos (by linarith) hβ
  rcases le_total 4 d with h4 | h4
  · have h1 : x * (d * a * β - t) ≤ D * (1 + s * n) * (d * a * β) :=
      mul_le_mul hxle (by linarith) hpos.le (mul_nonneg hD0 (by have := mul_pos hs hn; linarith))
    have h2 : d * β * D * (a * s * n - B) ≤ d * β * D * (a * s * p) := mul_le_mul_of_nonneg_left h17 (mul_nonneg hdβ.le hD0)
    have h3 : d * β * D * (a * s * p) ≤ d * p / 4 := by
      have e1 : β * (a * s) ≤ 1 - D := by
        have := mul_le_mul hβ1.le has has0.le zero_le_one
        linarith
      have e2 := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ d by linarith) hD0) hp.le)
      have e3 := mul_le_mul_of_nonneg_left hq (mul_nonneg (show (0:ℝ) ≤ d by linarith) hp.le)
      nlinarith only [e2, e3]
    have h4' : d * p / 4 ≤ (d - 1) * p := by nlinarith only [mul_nonneg (show (0:ℝ) ≤ 3 * d - 4 by linarith) hp.le]
    nlinarith only [h16, h1, h2, h3, h4']
  · have hst : 0 < 1 + s * t := by have := mul_pos hs ht; linarith
    have key : d * β * (a * s * n - B) ≤ t * (d * β * (a + B) * s + (1 + s * n)) := by
      have hsn := mul_pos hs hn
      rcases le_total (a * s * n) B with hc | hc
      · have h1 := mul_nonpos_of_nonneg_of_nonpos hdβ.le (sub_nonpos.2 hc)
        have h2 : 0 ≤ t * (d * β * (a + B) * s + (1 + s * n)) := by
          have : 0 ≤ a + B := by linarith
          positivity
        linarith
      · have hZ1 : Z ≤ 1 + d * B + D * (s * n) := by rw [hZ]; nlinarith only [hxle, hda]
        have hZ0 : 0 < Z := by rw [hZ]; have := mul_pos (show (0:ℝ) < d by linarith) (show 0 < B + a by linarith); linarith
        have h1 : (a * s * n - B) * Z ≤ (a * s * n - B) * (1 + d * B + D * (s * n)) := mul_le_mul_of_nonneg_left hZ1 (sub_nonneg.2 hc)
        have h2 : (a * s * n - B) * (1 + d * B) ≤ a * s * p * (1 + d * B) :=
          mul_le_mul_of_nonneg_right h17 (by have := mul_nonneg (show (0:ℝ) ≤ d by linarith) hB; linarith)
        have h3 : (a * s * n - B) * (D * (s * n)) ≤ (1 - D) * p * (D * (s * n)) := mul_le_mul_of_nonneg_right h17' (mul_nonneg hD0 hsn.le)
        have h4a : a * s * p * (d * B) ≤ p * (s * B) := by
          have e : d * a ≤ 1 := by linarith
          have := mul_le_mul_of_nonneg_right e (mul_nonneg (mul_nonneg hs.le hp.le) hB)
          nlinarith only [this]
        have h5 : (1 - D) * p * (D * (s * n)) ≤ p * (s * n) / 4 := by
          have := mul_le_mul_of_nonneg_left hq (mul_nonneg hp.le hsn.le)
          nlinarith only [this]
        have h6 : (a * s * n - B) * Z ≤ p * (a * s + s * B + s * n / 4) := by nlinarith only [h1, h2, h3, h4a, h5]
        have h7 : d * β * (s * n / 4) ≤ 1 + s * n := by
          have : d * β ≤ 4 := by linarith only [h4, mul_le_mul_of_nonneg_left hβ1.le (show (0:ℝ) ≤ d by linarith)]
          have := mul_le_mul_of_nonneg_right this hsn.le
          nlinarith only [this, hsn]
        have h8 : d * β * (a * s + s * B + s * n / 4) ≤ d * β * (a + B) * s + (1 + s * n) := by nlinarith only [h7]
        have h9 : d * β * (a * s * n - B) * Z ≤ t * (d * β * (a + B) * s + (1 + s * n)) * Z := by
          have e1 := mul_le_mul_of_nonneg_left h6 hdβ.le
          have e2 := mul_le_mul_of_nonneg_left h8 hp.le
          have e3 : t * (d * β * (a + B) * s + (1 + s * n)) * Z = p * (d * β * (a + B) * s + (1 + s * n)) := by rw [← htZ]; ring
          rw [e3]; nlinarith only [e1, e2]
        exact le_of_mul_le_mul_right h9 hZ0
    have h1 : (1 + s * n) * (d * a * β - t) ≤ d * β * (a + B) * (1 + s * t) := by nlinarith only [key]
    have h2 : x * (d * a * β - t) * (1 + s * t) ≤ D * (1 + s * n) * (d * a * β - t) := by
      have := mul_le_mul_of_nonneg_right h12 hpos.le
      nlinarith only [this]
    have h3 := mul_le_mul_of_nonneg_left h1 hD0
    have h4' : x * (d * a * β - t) * (1 + s * t) ≤ (d * β * D * (a + B)) * (1 + s * t) := by nlinarith only [h2, h3]
    have h5 := le_of_mul_le_mul_right h4' hst
    have h6 := mul_pos (sub_pos.2 hd) hp
    linarith

/-- The lower bound from the direction of the cap on `013`. -/
theorem lower {d a c I J β u τ lam n B Z p t x D E δ ε : ℝ} (ha : 0 < a) (hI : 0 < I) (hc : 0 < c) (haI : a * I = J) (hJ : c < J * τ) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (huβ : u < β) (hlam : 0 < lam) (hn : n = β - lam) (hn0 : 0 < n) (hd : 1 < d) (hdσ : 1 ≤ d * (1 - u * (1 - τ))) (hdβ : 1 ≤ d * β ∨ c * (1 + (1 - τ) * a) * (β * (1 - d * lam)) ≤ J * n)
    (hp : 0 < p) (ht : 0 < t) (hx : 0 ≤ x) (hD0 : 0 ≤ D) (hD : D = 1 - d * lam - d * a) (hE0 : 0 ≤ E) (hE : E = (a + B) * t - a * δ - ε) (hBu : B ≤ u)
    (htZ : t * Z = p) (hZ : Z = d * (B + a) + x) (hL : n - (1 - τ) * (n * B - ε) ≤ δ)
    (h13 : I * ((1 - u * (1 - τ)) * p + (u * δ - ε)) ≤ c * β * ((1 - u * (1 - τ)) * Z + (u - B))) :
    (d - 1) * p + d * β * D * (a + B) < x * (d * a * β - t) := by
  set σ := 1 - u * (1 - τ) with hσ
  set η := 1 - τ with hη
  have hη0 : 0 < η := by linarith
  have hσ0 : 0 < σ := by rw [hσ]; linarith only [mul_pos hu0 hτ0, hu1]
  have hda : d * a ≤ 1 := by linarith only [mul_pos (show (0:ℝ) < d by linarith) hlam, hD, hD0]
  have ha1 : a < 1 := by linarith only [mul_lt_mul_of_pos_right hd ha, hda]
  have h14 : σ * ((u + a) * n - (a + B) * t + E) ≤ (1 + η * a) * (u * δ - ε) := by
    have h1 : n * (1 - η * B) + η * (a + B) * t - η * E ≤ (1 + η * a) * δ := by
      have e : ε = (a + B) * t - a * δ - E := by linarith
      rw [e] at hL; nlinarith only [hL]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ u + a by linarith)
    have h3 : σ ≤ 1 - η * B := by rw [hσ, mul_comm u]; linarith [mul_le_mul_of_nonneg_left hBu hη0.le]
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (show 0 ≤ u + a by linarith) hn0.le)
    have e : ε = (a + B) * t - a * δ - E := by linarith
    have e' : (1 + η * a) * (u * δ - ε) = (u + a) * ((1 + η * a) * δ) - (1 + η * a) * ((a + B) * t - E) := by rw [e]; ring
    have e'' : (u + a) * (η * (a + B) * t - η * E) - (1 + η * a) * ((a + B) * t - E) = -(σ * ((a + B) * t - E)) := by rw [hσ]; ring
    rw [e']; nlinarith only [h2, h4, e'']
  set P := p * (1 + η * a - 1 / d) + (u + a) * n + x * t / d + E with hP
  have hd0 : 0 < d := by linarith
  have eP : (a + B) * t * d = p - x * t := by rw [← htZ, hZ]; ring
  have eP' : P = (1 + η * a) * p + (u + a) * n - (a + B) * t + E := by
    have : (a + B) * t = (p - x * t) / d := by rw [eq_div_iff hd0.ne']; exact eP
    rw [hP, this]; ring
  have h1d : 1 / d < 1 := by rw [div_lt_one hd0]; exact hd
  have hηa : 0 ≤ η * a := mul_nonneg hη0.le ha.le
  have hP0 : 0 < P := by
    have h1 : 0 < p * (1 + η * a - 1 / d) := mul_pos hp (by linarith)
    have h2 : 0 < (u + a) * n := mul_pos (by linarith) hn0
    have h3 : 0 ≤ x * t / d := div_nonneg (mul_nonneg hx ht.le) hd0.le
    linarith
  have h15 : I * σ * P ≤ c * β * (σ * Z + (u - B)) * (1 + η * a) := by
    have h1 := mul_le_mul_of_nonneg_right h13 (show 0 ≤ 1 + η * a by linarith)
    have h2 := mul_le_mul_of_nonneg_left h14 hI.le
    rw [eP']; nlinarith only [h1, h2]
  have hJc : c * (1 + η * a) < a * I := by
    rw [haI]
    have h1 : τ * (1 + η * a) < 1 := by
      have := mul_lt_mul_of_pos_left ha1 (mul_pos hτ0 hη0)
      rw [hη] at this ⊢; nlinarith only [this, sq_nonneg (1 - τ), hτ1, hτ0]
    have h2 := mul_lt_mul_of_pos_right hJ (show 0 < 1 + η * a by linarith)
    have h3 := mul_lt_mul_of_pos_left h1 (show 0 < J by rw [← haI]; positivity)
    nlinarith only [h2, h3]
  have hβ0 : 0 < β := hu0.trans huβ
  have hj : d * a ≤ 1 - d * lam := by linarith only [hD, hD0]
  have h9 : c * (1 + η * a) * (β * (1 - d * lam)) ≤ J * n := by
    rcases hdβ with h | h
    · have h1 : β * (1 - d * lam) ≤ n := by rw [hn]; nlinarith only [mul_le_mul_of_nonneg_left h hlam.le]
      have h2 : 0 ≤ β * (1 - d * lam) := mul_nonneg hβ0.le (le_trans (mul_nonneg (by linarith only [hd]) ha.le) hj)
      exact mul_le_mul (by rw [← haI]; exact hJc.le) h1 h2 (by rw [← haI]; positivity)
    · exact h
  set Q := p * (1 + η * a - 1 / d) + x * t / d + E with hQdef
  have hQ0 : 0 < Q := by
    have h1 : 0 < p * (1 + η * a - 1 / d) := mul_pos hp (by linarith only [h1d, hηa])
    have h2 : 0 ≤ x * t / d := div_nonneg (mul_nonneg hx ht.le) hd0.le
    linarith only [h1, h2, hE0]
  have h16 : σ * ((u + a) * (β * (1 - d * lam)) + Q) < a * β * (σ * Z + (u - B)) := by
    have hc1 : 0 < c * (1 + η * a) := mul_pos hc (by linarith only [hηa])
    have h1 : c * (1 + η * a) * (σ * Q) < J * (σ * Q) := by rw [← haI]; exact mul_lt_mul_of_pos_right hJc (mul_pos hσ0 hQ0)
    have h2 := mul_le_mul_of_nonneg_left h9 (mul_nonneg hσ0.le (show 0 ≤ u + a by linarith only [hu0, ha]))
    have h3 := mul_le_mul_of_nonneg_left h15 ha.le
    have eQ : P = (u + a) * n + Q := by rw [hP, hQdef]; ring
    rw [eQ] at h3
    rw [← haI] at h2 h1
    refine lt_of_mul_lt_mul_left (a := c * (1 + η * a)) ?_ hc1.le
    nlinarith only [h1, h2, h3]
  have h17 : σ * ((u + a) * (β * (1 - d * lam)) + p * (1 - 1 / d) + x * t / d) ≤ σ * ((u + a) * (β * (1 - d * lam)) + Q) := by
    refine mul_le_mul_of_nonneg_left ?_ hσ0.le
    have := mul_nonneg hp.le hηa
    rw [hQdef]; nlinarith only [this, hE0]
  have haσ : a ≤ σ * (1 - d * lam) := by
    have h1 := mul_le_mul_of_nonneg_right hdσ ha.le
    have h2 := mul_le_mul_of_nonneg_left hj hσ0.le
    nlinarith only [h1, h2]
  have h18 : β * a * (u - B) ≤ β * (σ * (1 - d * lam)) * (u - B) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haσ hβ0.le) (sub_nonneg.2 hBu)
  have h19 : (B + a) * (β * (1 - d * lam)) + p * (1 - 1 / d) + x * t / d < a * β * Z := by
    refine lt_of_mul_lt_mul_left (a := σ) ?_ hσ0.le
    nlinarith only [h16, h17, h18]
  have h20 : (B + a) * (β * (1 - d * lam)) * d + p * (d - 1) + x * t < a * β * Z * d := by
    have e : ((B + a) * (β * (1 - d * lam)) + p * (1 - 1 / d) + x * t / d) * d = (B + a) * (β * (1 - d * lam)) * d + p * (d - 1) + x * t := by field_simp
    rw [← e]; exact mul_lt_mul_of_pos_right h19 hd0
  have ej : 1 - d * lam = D + d * a := by rw [hD]; ring
  rw [ej, hZ] at h20
  nlinarith only [h20]

/-- **The determinant.** The variables are the products of `y = w - m`, `z = w - l` and `w`, with `w · y = 1`: `Y = y·y`, `A = y·z`, `C = z·z`, `Z = w·w`, `B = w·z`. -/
theorem determinant_pos {d b c I J β u τ lam Y A C Z B : ℝ} (hu0 : 0 < u) (huβ : u < β) (hβ1 : β < 1) (hl0 : 0 < lam) (hlu : lam < u) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hJ : c < J * τ) (hd : 1 < d)
    (hcase : d * lam + d * (J / I) ≤ 1 → 1 ≤ d * (1 - u * (1 - τ)) ∧ (1 ≤ d * β ∨ c * (1 + (1 - τ) * (J / I)) * (β * (1 - d * lam)) ≤ J * (β - lam))) (hI : 0 < I) (hZ : 0 < Z) (hA : 0 < A)
    (hpd : (β - B) ^ 2 < Z * (β * (β * Y - A) - (β * A - C))) (hBu : B ≤ u) (hq : 0 ≤ u * Y - A) (hLy : β * Y - A ≤ β - lam)
    (hLyz : β - lam - (1 - τ) * ((β - lam) * B - (β * A - C)) ≤ β * Y - A) (hMz : 0 ≤ (1 - u * (1 - τ)) * B + (u * A - C))
    (h7a : 0 ≤ (β - lam) * (Z - (1 - d * lam) - d * B) - (β - B - (1 - d * lam) * (β * Y - A) - d * (β * A - C)))
    (h7b : Z - (1 - d * lam) - d * B + (β - B - (1 - d * lam) * (β * Y - A) - d * (β * A - C)) ≤ 0)
    (h7c : b * (1 - u * (1 - τ) + (u * Y - A)) + d * ((1 - u * (1 - τ)) * B + (u * A - C)) ≤ (1 - u * (1 - τ)) * Z + (u - B))
    (h2 : d * lam + d * (J / I) ≤ 1 → I * (1 - u * (1 - τ) + (u * Y - A) - ((1 - u * (1 - τ)) * B + (u * A - C))) ≤
      (c - 1) * (1 - u * (1 - τ) + (u * Y - A)) + ((1 - u * (1 - τ)) * Z + (u - B))) :
    0 < Z * (J * (β * Y - A) + I * (β * A - C)) - (β - B) * (J + I * B) := by
  have hn0 : 0 < β - lam := by linarith
  have hσ0 : 0 < 1 - u * (1 - τ) := by linarith only [mul_pos hu0 hτ0, huβ, hβ1]
  have hLz : β * A - C ≤ (β - lam) * B := by
    have : 0 ≤ (1 - τ) * ((β - lam) * B - (β * A - C)) := by linarith
    have := nonneg_of_mul_nonneg_right this (by linarith : (0:ℝ) < 1 - τ)
    linarith
  have hB : 0 ≤ B := by
    by_contra h
    have h1 := mul_pos (sub_pos.2 huβ) hA
    have h3 : (β - lam + (1 - u * (1 - τ))) * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge h)
    nlinarith only [h1, h3, hLz, hMz]
  have hJ0 : 0 < J := pos_of_mul_pos_left ((zero_lt_one.trans_le hc).trans hJ) hτ0.le
  have hd0 : 0 < d := zero_lt_one.trans hd
  set p := β - B with hp
  set δ := β * Y - A with hδ
  set ε := β * A - C with hε
  set n := β - lam with hn
  set j := 1 - d * lam with hj
  set X := Z - j - d * B with hX
  set G := p - j * δ - d * ε with hG
  set t := p / Z with ht
  have hp0 : 0 < p := by rw [hp]; linarith
  have ht0 : 0 < t := div_pos hp0 hZ
  have htZ : t * Z = p := div_mul_cancel₀ _ hZ.ne'
  have hRR : p * t < β * δ - ε := by
    rw [ht, ← mul_div_assoc, ← sq, div_lt_iff₀ hZ, mul_comm (β * δ - ε)]; exact hpd
  have hLr : n * p - (β * δ - ε) ≤ 0 := by
    have h1 : n - δ ≤ n * B - ε := by
      have := mul_le_mul_of_nonneg_right (show 1 - τ ≤ 1 by linarith) (sub_nonneg.2 hLz)
      linarith
    have h3 : β * (n - δ) ≤ n - δ := by linarith only [mul_le_mul_of_nonneg_right hβ1.le (sub_nonneg.2 hLy)]
    have e : n * p - (β * δ - ε) = β * (n - δ) - (n * B - ε) := by rw [hp]; ring
    rw [e]; linarith
  have htn : t < n := by
    have e : n * X - G = (n * Z - p) + d * (n * p - (β * δ - ε)) - (1 + d * n) * (n - δ) := by
      rw [hX, hG, hj, hp, hn]; ring
    have h1 : 0 ≤ (1 + d * n) * (n - δ) := mul_nonneg (by have := mul_pos hd0 hn0; linarith) (sub_nonneg.2 hLy)
    have h3 : d * (n * p - (β * δ - ε)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0.le hLr
    rw [ht, div_lt_iff₀ hZ]
    by_contra h
    have h4 : d * (n * p - (β * δ - ε)) = 0 := by linarith
    have h5 := (mul_eq_zero.1 h4).resolve_left hd0.ne'
    have h6 : n = t := by
      have : n * Z = p := by linarith
      rw [ht, eq_div_iff hZ.ne']; exact this
    rw [h6] at h5; linarith
  have hsG : X + G ≤ 0 := h7b
  have hG0 : G ≤ 0 := by
    by_contra h
    have h1 := not_le.1 h
    have h3 := mul_nonpos_of_nonneg_of_nonpos hn0.le (show X ≤ 0 by linarith)
    linarith
  have hN : G - t * X ≤ 0 := by
    rcases le_total 0 X with h | h
    · have := mul_nonneg ht0.le h; linarith
    · have := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 htn).le h
      nlinarith only [this, h7a]
  have eN : G - t * X = d * (β * δ - ε - p * t) - (1 + d * n) * (δ - t) := by
    rw [hG, hX, hj, ← htZ, hn]
    have e : β = t * Z + B := by rw [htZ, hp]; ring
    rw [e]; ring
  have hδt : t < δ := by
    have h1 := mul_pos hd0 (sub_pos.2 hRR)
    have h3 : 0 < (1 + d * n) * (δ - t) := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right h3 (by have := mul_pos hd0 hn0; linarith))
  by_contra hK
  set a := J / I with haa
  have ha : 0 < a := div_pos hJ0 hI
  have haI : a * I = J := div_mul_cancel₀ _ hI.ne'
  set E := (a + B) * t - a * δ - ε with hE
  have hE0 : 0 ≤ E := by
    have e : Z * (J * δ + I * ε) - p * (J + I * B) = -(Z * I * E) := by rw [hE, ← haI, ← htZ]; ring
    rw [e, not_lt] at hK
    exact nonneg_of_mul_nonneg_right (by linarith) (mul_pos hZ hI)
  set D := j - d * a with hDD
  have eN' : G - t * X = -(D * (δ - t)) + d * E := by
    rw [hDD, hE, hG, hX, ← htZ]; ring
  have hD0 : 0 ≤ D := by
    have h1 := mul_nonneg hd0.le hE0
    have h3 : 0 ≤ D * (δ - t) := by linarith
    exact nonneg_of_mul_nonneg_left h3 (sub_pos.2 hδt)
  set x := X + D with hx
  have hx0 : 0 ≤ x := by
    have h1 := mul_nonneg hd0.le hE0
    have h3 := mul_le_mul_of_nonneg_left (show δ - t ≤ n - t by linarith) hD0
    have h4 : 0 ≤ (n - t) * x := by rw [hx]; nlinarith only [h1, h3, h7a, eN']
    exact nonneg_of_mul_nonneg_right h4 (sub_pos.2 htn)
  have h12 : x * (1 + 1 * t) ≤ D * (1 + 1 * n) := by
    have h1 := mul_nonneg hd0.le hE0
    have h3 := mul_le_mul_of_nonneg_left (show δ - t ≤ n - t by linarith) hD0
    have e : G = t * X - D * (δ - t) + d * E := by linarith
    rw [e] at hsG; rw [hx]; nlinarith only [hsG, h1, h3]
  have hZx : Z = d * (B + a) + x := by rw [hx, hDD, hX]; ring
  have small : d * lam + d * a ≤ 1 := by rw [hDD, hj] at hD0; linarith only [hD0]
  have h13 : I * ((1 - u * (1 - τ)) * p + (u * δ - ε)) ≤ c * β * ((1 - u * (1 - τ)) * Z + (u - B)) := by
    set σ := 1 - u * (1 - τ) with hσ
    set q := u * Y - A with hqq
    set k := u * A - C with hk
    have hMy : 0 < σ + q := by linarith
    have hMw : σ + q ≤ σ * Z + (u - B) := by
      have h1 := mul_le_mul_of_nonneg_right hb hMy.le
      have h3 := mul_nonneg hd0.le hMz
      linarith
    have h3 : I * (σ + q - (σ * B + k)) ≤ c * (σ * Z + (u - B)) := by
      have := mul_le_mul_of_nonneg_left hMw (sub_nonneg.2 hc)
      nlinarith only [this, h2 small]
    have h4 : σ * p + (u * δ - ε) ≤ β * (σ + q - (σ * B + k)) := by
      have e : β * (q - k) = u * δ - ε + (1 - β) * k := by rw [hqq, hk, hδ, hε]; ring
      have := mul_le_mul_of_nonneg_left (show -(σ * B) ≤ k by linarith) (sub_nonneg.2 hβ1.le)
      rw [hp]; nlinarith only [e, this]
    have h5 := mul_le_mul_of_nonneg_left h4 hI.le
    have h6 := mul_le_mul_of_nonneg_left h3 (hu0.trans huβ).le
    nlinarith only [h5, h6]
  obtain ⟨hdσ, hdβ⟩ := hcase small
  have h16 := lower (d := d) (a := a) (c := c) (I := I) (J := J) (β := β) (u := u) (τ := τ) (lam := lam) (n := n) (B := B) (Z := Z) (p := p) (t := t) (x := x) (D := D)
    (E := E) (δ := δ) (ε := ε) ha hI (zero_lt_one.trans_le hc) haI hJ hτ0 hτ1 hu0 (huβ.trans hβ1) huβ hl0 hn hn0 hd hdσ hdβ hp0 ht0 hx0 hD0 (by rw [hDD, hj]) hE0 hE hBu htZ hZx hLyz h13
  have hda : d * a + D ≤ 1 := by
    have := mul_pos hd0 hl0
    rw [hDD, hj]; linarith
  exact closing hd ha one_pos hd hn0 (by linarith) hβ1 hB hp0 ht0 hx0 hD0 hda hp hZx htZ h12 h16

/-- **The bound `β / b`.** `v = w - (b / β) r`, `N = v·w`, `X = v·(m - w)`, `T = v·(l - w)`. -/
theorem bound_b {b c I J β u σ N X T : ℝ} (hb : 0 < b) (hβ : 0 < β) (huβ : u < β) (hI : 0 < I) (hcJ : c < J) (hc : 0 < c)
    (hσ0 : 1 - u < σ) (hσ1 : σ < 1) (hβ1 : β < 1) (hN : N < 0) (hMv : 0 ≤ σ * N - u * X + T) (hvv : 0 < N + b * X - b / β * T) :
    0 < (I + J - c) * N + J * X + I * T := by
  have h1 : 0 < N * (β + σ * b) + X * (b * (β - u)) := by
    have h := mul_pos hvv hβ
    have e : (N + b * X - b / β * T) * β = N * β + b * X * β - b * T := by field_simp
    rw [e] at h
    have := mul_le_mul_of_nonneg_left (show u * X - σ * N ≤ T by linarith) hb.le
    nlinarith only [h, this]
  have h2 : -N < X := by
    have h3 : β - u < σ := by linarith
    have h4 := mul_le_mul_of_nonpos_right (show b * (β - u) ≤ β + σ * b by nlinarith only [mul_lt_mul_of_pos_left h3 hb, hβ]) hN.le
    have h5 : 0 < (X + N) * (b * (β - u)) := by nlinarith only [h1, h4]
    have := pos_of_mul_pos_left h5 (mul_nonneg hb.le (sub_pos.2 huβ).le)
    linarith
  have h6 := mul_le_mul_of_nonneg_left (show u * X - σ * N ≤ T by linarith) hI.le
  have h7 : 0 < J - c + I * (1 - σ) := by have := mul_pos hI (sub_pos.2 hσ1); linarith
  have h8 := mul_lt_mul_of_pos_left h2 h7
  have h9 : 0 ≤ (I * (u - 1 + σ) + c) * X := by
    have : 0 ≤ X := by linarith
    have : 0 ≤ u - 1 + σ := by linarith
    have := hI.le
    have := hc.le
    positivity
  nlinarith only [h6, h8, h9]


/-! ### The faces and the outlines -/

/-- The signs of the ten faces in the view `p l + q m + r w`. -/
theorem signs (hS : Solid x) (F : Frame x d b e f g) (p q r : ℝ) :
    (Sign x (dir x p q r) {1, 2, 3} (p + q + r) ∧ Sign x (dir x p q r) {0, 3, 5} (-(b 1 2 * p) - d 1 * q) ∧ Sign x (dir x p q r) {0, 2, 5} (-(b 1 3 * p) - d 1 * r) ∧
      Sign x (dir x p q r) {0, 3, 6} (-(d 2 * p) - b 2 1 * q) ∧ Sign x (dir x p q r) {0, 1, 6} (-(d 2 * r) - b 2 3 * q)) ∧
    Sign x (dir x p q r) {0, 2, 4} (-(d 3 * p) - b 3 1 * r) ∧ Sign x (dir x p q r) {0, 1, 4} (-(d 3 * q) - b 3 2 * r) ∧ Sign x (dir x p q r) {2, 3, 5} (d 1 * (p + q + r) - p) ∧
      Sign x (dir x p q r) {1, 3, 6} (d 2 * (p + q + r) - q) ∧ Sign x (dir x p q r) {1, 2, 4} (d 3 * (p + q + r) - r) := by
  obtain ⟨ce, cf, cg⟩ := dir_coords F p q r
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  on_goal 1 => obtain ⟨m, n⟩ := hS {1, 2, 3} (by decide); obtain ⟨K, K0, k⟩ := s1 _ n
  on_goal 2 => obtain ⟨m, n⟩ := hS {0, 3, 5} (by decide); obtain ⟨K, K0, k⟩ := s2 _ n
  on_goal 3 => obtain ⟨m, n⟩ := hS {0, 2, 5} (by decide); obtain ⟨K, K0, k⟩ := s3 _ n
  on_goal 4 => obtain ⟨m, n⟩ := hS {0, 3, 6} (by decide); obtain ⟨K, K0, k⟩ := s4 _ n
  on_goal 5 => obtain ⟨m, n⟩ := hS {0, 1, 6} (by decide); obtain ⟨K, K0, k⟩ := s5 _ n
  on_goal 6 => obtain ⟨m, n⟩ := hS {0, 2, 4} (by decide); obtain ⟨K, K0, k⟩ := s6 _ n
  on_goal 7 => obtain ⟨m, n⟩ := hS {0, 1, 4} (by decide); obtain ⟨K, K0, k⟩ := s7 _ n
  on_goal 8 => obtain ⟨m, n⟩ := hS {2, 3, 5} (by decide); obtain ⟨K, K0, k⟩ := s8 _ n
  on_goal 9 => obtain ⟨m, n⟩ := hS {1, 3, 6} (by decide); obtain ⟨K, K0, k⟩ := s9 _ n
  on_goal 10 => obtain ⟨m, n⟩ := hS {1, 2, 4} (by decide); obtain ⟨K, K0, k⟩ := s10 _ n
  all_goals
    refine ⟨m, n, K, K0, ?_⟩
    rw [k]; simp only [E2, ce, cf, cg]; ring

/-- A view with a positive first coefficient is not zero. -/
theorem dir_ne (F : Frame x d b e f g) {p q r : ℝ} (hp : p ≠ 0) : dir x p q r ≠ 0 := fun h => by
  have := (dir_coords F p q r).1
  rw [h, inner_zero_right] at this
  exact hp this.symm

/-- The outline `0 4 2 5`: The side `45` is in front. -/
theorem above_45 (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) {p q r A B C E : ℝ} (p0 : p ≠ 0)
    (s035 : 0 < -(b 1 2 * p) - d 1 * q) (s025 : -(b 1 3 * p) - d 1 * r < 0) (s024 : -(d 3 * p) - b 3 1 * r < 0) (s014 : 0 < -(d 3 * q) - b 3 2 * r)
    (s235 : 0 < d 1 * (p + q + r) - p) (s124 : 0 < d 3 * (p + q + r) - r) (A0 : 0 < A) (B0 : 0 < B) (C0 : 0 < C) (E0 : 0 < E) (hs : A + B = C + E)
    (h : C * ⟪dir x p q r, x 2 - x 0⟫ < A * ⟪dir x p q r, x 4 - x 0⟫ + B * ⟪dir x p q r, x 5 - x 0⟫) : 0 ≤ ⟪x 5 - x 2, dir x p q r⟫ := by
  obtain ⟨⟨-, S035, S025, -, -⟩, S024, S014, S235, -, S124⟩ := signs hS F p q r
  have O : HasOutline x (dir x p q r) ![4, 2, 5, 0] := QuadOutline.outline4 (dir_ne F p0)
    (side_of_signs S124 S024 s124 s024 4 2) (side_of_signs S235 S025 s235 s025 2 5) (side_of_signs S035 S025 s035 s025 5 0) (side_of_signs S014 S024 s014 s024 0 4)
  have k := ViewAlongAHubEdge.front hS.injective hN (by decide) O A0 B0 C0 E0 hs (by simpa using h)
  rw [real_inner_comm]; exact k.1.1

/-- The outline `0 4 1 3`: The side `43` is in front. Then the corner `3` is not lower than the hub. -/
theorem above_43 (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) {y z : ℝ} (s : 0 < y + z - 1) (y0 : 0 < y) (z0 : 0 < z) (h035 : d 1 * y < b 1 2)
    (h036 : d 2 < b 2 1 * y) (h024 : b 3 1 * z < d 3) (h136 : d 2 * (y + z - 1) < y) (h124 : z < d 3 * (y + z - 1)) : 0 ≤ ⟪x 3 - x 0, ray x y z⟫ := by
  rw [← dir_eq_ray]
  obtain ⟨⟨S123, S035, -, S036, -⟩, S024, S014, -, S136, S124⟩ := signs hS F (-1) y z
  have O : HasOutline x (dir x (-1) y z) ![4, 1, 3, 0] := QuadOutline.outline4 (dir_ne F (by norm_num))
    (side_of_signs S124 S014 (by linarith) (by linarith [mul_pos F.T.ck.d0 y0, mul_pos F.T.ck.b1 z0]) 4 1) (side_of_signs S123 S136 (by linarith) (by linarith) 1 3)
    (side_of_signs S035 S036 (by linarith) (by linarith) 3 0) (side_of_signs S024 S014 (by linarith) (by linarith [mul_pos F.T.ck.d0 y0, mul_pos F.T.ck.b1 z0]) 0 4)
  have uu := real_inner_self_pos.2 O.1
  conv at uu => rhs; arg 3; rw [dir]
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right] at uu
  have cap := F.T.ck.inner (dir x (-1) y z)
  have J0 := F.T.ck.b1
  have E0 : 0 < y + b 3 2 * (y + z - 1) := by linarith [mul_pos J0 s]
  have k := ViewAlongAHubEdge.front hS.injective hN (by decide) O (A := y * D d b 3 1 2) (B := b 3 2 * z + d 3 * y) (C := b 3 1 * y + b 3 2)
    (E := y + b 3 2 * (y + z - 1)) (mul_pos y0 F.T.ck.D0) (by linarith [mul_pos J0 z0, mul_pos F.T.ck.d0 y0]) (by linarith [mul_pos F.T.ck.b0 y0]) E0 (by simp only [D]; ring) (by
      simp only [sub_self, inner_zero_right, mul_zero, add_zero]
      rw [mul_assoc, cap]
      have := mul_pos J0 uu
      linear_combination this)
  rw [real_inner_comm]; exact k.2.1

/-- The rows from the outline `0 6 3 5`, in the views `d₁ l + (1 - d₁ + b₁₃) m - b₁₃ w`, `d₁ l + d₂ m + (1 - d₁ - d₂) w` and `d₁ l + b₁₃ m - b₁₃ w`. -/
theorem rows_0635 (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2) (d11 : 1 < d 1)
    (lamu : b 2 1 * (d 1 - b 1 3) < d 2 * d 1) :
    0 ≤ ⟪x 5 - x 0, dir x (d 1) (1 - d 1 + b 1 3) (-(b 1 3))⟫ ∧ 0 ≤ ⟪x 6 - x 0, dir x (d 1) (d 2) (1 - d 1 - d 2)⟫ ∧ 0 ≤ ⟪x 5 - x 3, dir x (d 1) (b 1 3) (-(b 1 3))⟫ := by
  have d10 := F.T.ci.d0
  have d20 := F.T.cj.d0
  have bg0 := F.T.cj.b0
  have D10 : 0 < D d b 1 2 3 := F.T.ci.D0
  have j1 : 1 - d 1 + b 1 3 < 1 := by linarith only [h13]
  have P : 0 < d 2 * d 1 + b 2 1 * (1 - d 1 + b 1 3) := by linarith only [lamu, bg0]
  have Q : 0 < d 1 * (1 - d 1 + b 1 3) + b 1 2 * d 1 := by
    have e : d 1 * (1 - d 1 + b 1 3) + b 1 2 * d 1 = d 1 * D d b 1 2 3 := by simp only [D]; ring
    rw [e]; exact mul_pos d10 D10
  have R : b 2 3 * (1 - d 1 + b 1 3) < d 2 * b 1 3 := by
    have h1 := mul_lt_mul_of_pos_right h23 F.T.ci.b1
    have h3 := mul_neg_of_pos_of_neg F.T.cj.b1 (show 1 - d 1 < 0 by linarith only [d11])
    linarith only [h1, h3]
  refine ⟨?_, ?_, ?_⟩
  · have k : Above x (dir x (d 1) (1 - d 1 + b 1 3) (-(b 1 3))) 0 3 5 6 := by
      refine Above.lim (P := -1) (Q := 1) (R := 0) ?_
      filter_upwards [pos_right, ev0 (f := fun ε => d 2 * b 1 3 - b 2 3 * (1 - d 1 + b 1 3 + ε)) (by fun_prop) (by simpa using R),
        ev0 (f := fun ε => d 2 - (1 - d 1 + b 1 3 + ε)) (by fun_prop) (by simp only [add_zero]; linarith only [j1, hb]),
        ev0 (f := fun ε => d 2 * (d 1 - ε) + b 2 1 * (1 - d 1 + b 1 3 + ε)) (by fun_prop) (by simpa using P),
        ev0 (f := fun ε => d 1 * (1 - d 1 + b 1 3 + ε) + b 1 2 * (d 1 - ε)) (by fun_prop) (by simpa using Q)] with ε e0 e1 e2 e3 e4
      have s1 : d 1 + ε * -1 + (1 - d 1 + b 1 3 + ε * 1) + (-(b 1 3) + ε * 0) = 1 := by ring
      refine above_56 hS F hN (by rw [s1]; exact one_pos) (by linarith only [F.T.ci.b1]) (by linarith only [e1]) (by rw [s1]; linarith only [e2]) (by rw [s1]; linarith only [e0])
        (by linarith only [mul_pos F.T.ci.b1 e0]) (by linarith only [e3]) (by linarith only [e4])
    exact k.1.1
  · have k : Above x (dir x (d 1) (d 2) (1 - d 1 - d 2)) 0 3 5 6 := by
      refine Above.lim (P := -1) (Q := -1) (R := 2) ?_
      have r1 : d 2 * (1 - d 1 - d 2) + b 2 3 * d 2 < 0 := by
        have := mul_neg_of_pos_of_neg d20 (show 1 - d 1 - d 2 + b 2 3 < 0 by linarith only [h23, d11])
        linarith only [this]
      have r2 : d 1 * (1 - d 1 - d 2) + b 1 3 * d 1 < 0 := by
        have := mul_neg_of_pos_of_neg d10 (show 1 - d 1 - d 2 + b 1 3 < 0 by linarith only [h13, hb])
        linarith only [this]
      filter_upwards [pos_right, ev0 (f := fun ε => -(d 2 * (1 - d 1 - d 2 + ε * 2) + b 2 3 * (d 2 - ε))) (by fun_prop) (by simp only [zero_mul, add_zero, sub_zero]; linarith only [r1]),
        ev0 (f := fun ε => -(d 1 * (1 - d 1 - d 2 + ε * 2) + b 1 3 * (d 1 - ε))) (by fun_prop) (by simp only [zero_mul, add_zero, sub_zero]; linarith only [r2]),
        ev0 (f := fun ε => -(1 - d 1 - d 2 + ε * 2)) (by fun_prop) (by simp only [zero_mul, add_zero]; linarith only [d11, hb]),
        ev0 (f := fun ε => d 2 * (d 1 - ε) + b 2 1 * (d 2 - ε)) (by fun_prop) (by simp only [sub_zero]; positivity),
        ev0 (f := fun ε => d 1 * (d 2 - ε) + b 1 2 * (d 1 - ε)) (by fun_prop) (by have := F.T.ci.b0; simp only [sub_zero]; positivity)] with ε e0 e1 e2 e3 e4 e5
      have s1 : d 1 + ε * -1 + (d 2 + ε * -1) + (1 - d 1 - d 2 + ε * 2) = 1 := by ring
      refine above_56 hS F hN (by rw [s1]; exact one_pos) (by linarith only [e3]) (by linarith only [e1]) (by rw [s1]; linarith only [e0]) (by rw [s1]; linarith only [e0])
        (by linarith only [e2]) (by linarith only [e4]) (by linarith only [e5])
    exact k.2.1

  · have b130 := F.T.ci.b1
    have b120 := F.T.ci.b0
    have k : Above x (dir x (d 1) (b 1 3) (-(b 1 3))) 0 3 5 6 := by
      refine Above.lim (P := -1) (Q := 1) (R := 0) ?_
      have r1 : d 2 * -(b 1 3) + b 2 3 * b 1 3 < 0 := by linarith only [mul_lt_mul_of_pos_right h23 b130]
      have r2 : b 1 3 < d 2 * d 1 := by
        have := mul_le_mul_of_nonneg_right hb d10.le
        linarith only [this, h13]
      have r3 : d 1 < d 1 * d 1 := by
        have := mul_lt_mul_of_pos_left d11 d10
        linarith only [this]
      filter_upwards [pos_right, ev0 (f := fun ε => -(d 2 * -(b 1 3) + b 2 3 * (b 1 3 + ε))) (by fun_prop) (by simp only [add_zero]; linarith only [r1]),
        ev0 (f := fun ε => d 2 * d 1 - (b 1 3 + ε)) (by fun_prop) (by simp only [add_zero]; linarith only [r2]),
        ev0 (f := fun ε => d 1 * d 1 - (d 1 - ε)) (by fun_prop) (by simp only [sub_zero]; linarith only [r3]),
        ev0 (f := fun ε => d 2 * (d 1 - ε) + b 2 1 * (b 1 3 + ε)) (by fun_prop) (by simp only [sub_zero, add_zero]; positivity),
        ev0 (f := fun ε => d 1 * (b 1 3 + ε) + b 1 2 * (d 1 - ε)) (by fun_prop) (by simp only [sub_zero, add_zero]; positivity)] with ε e0 e1 e2 e3 e4 e5
      have s1 : d 1 + ε * -1 + (b 1 3 + ε * 1) + (-(b 1 3) + ε * 0) = d 1 := by ring
      refine above_56 hS F hN (by rw [s1]; exact d10) (by linarith only [b130]) (by linarith only [e1]) (by rw [s1]; linarith only [e2]) (by rw [s1]; linarith only [e3])
        (by linarith only [mul_pos b130 e0]) (by linarith only [e4]) (by linarith only [e5])
    exact k.1.2

/-- The bound `β / d₂`: If `w` is not below the hub at this parameter, then the cap on `012` is above the hub. -/
theorem bound_case (F : Frame x d b e f g) {l m w r : ℝ³} {β u τ d₁ Y A C Z B V : ℝ} (u0 : 0 < u) (uβ : u < β) (β1 : β < 1) (τ0 : 0 < τ) (τ1 : τ < 1) (hJc : d 3 < b 3 2)
    (d10 : 0 < d₁) (V0' : 0 < V) (pZ : ⟪w, w⟫ = V * Z) (wr : ⟪w, r⟫ = V * (β - B)) (rr : ⟪r, r⟫ = V * (β * (β * Y - A) - (β * A - C))) (yw : ⟪w - m, w⟫ = V)
    (zw : ⟪w - l, w⟫ = V * B) (yr : ⟪w - m, r⟫ = V * (β * Y - A)) (zr : ⟪w - l, r⟫ = V * (β * A - C)) (er : ⟪e, r⟫ = 1) (ew : ⟪e, w⟫ = 0)
    (eW : D d b 3 1 2 • (x 4 - x 0) = -(d 3) • w + b 3 1 • l + b 3 2 • m) (hMz : 0 ≤ (1 - u * (1 - τ)) * B + (u * A - C))
    (h7c : d 2 * (1 - u * (1 - τ) + (u * Y - A)) + d₁ * ((1 - u * (1 - τ)) * B + (u * A - C)) ≤ (1 - u * (1 - τ)) * Z + (u - B)) (hn : β / d 2 * Z < β - B) :
    0 < ⟪(β / d 2) • w - r, x 4 - x 0⟫ := by
  have d20 := F.T.cj.d0
  have d30 := F.T.ck.d0
  have I0 := F.T.ck.b0
  have D30 : 0 < D d b 3 1 2 := F.T.ck.D0
  have eD3 : D d b 3 1 2 = 1 - d 3 + b 3 1 + b 3 2 := rfl
  have ne_of : ∀ (a : ℝ³), ⟪e, a⟫ ≠ 0 → 0 < ⟪a, a⟫ := fun a h => real_inner_self_pos.2 fun h' => h (by rw [h', inner_zero_right])
  obtain ⟨v, hv⟩ : ∃ v, v = w - (d 2 / β) • r := ⟨_, rfl⟩
  have β0 : 0 < β := u0.trans uβ
  have b0 := d20
  have vw : ⟪v, w⟫ = V * (Z - d 2 / β * (β - B)) := by
    rw [hv, inner_sub_left, real_inner_smul_left, pZ, real_inner_comm w r, wr]; ring
  have vy : ⟪v, w - m⟫ = V * (1 - d 2 / β * (β * Y - A)) := by
    rw [hv, inner_sub_left, real_inner_smul_left, real_inner_comm (w - m) w, yw, real_inner_comm (w - m) r, yr]; ring
  have vz : ⟪v, w - l⟫ = V * (B - d 2 / β * (β * A - C)) := by
    rw [hv, inner_sub_left, real_inner_smul_left, real_inner_comm (w - l) w, zw, real_inner_comm (w - l) r, zr]; ring
  have N0 : Z - d 2 / β * (β - B) < 0 := by
    have := mul_lt_mul_of_pos_left hn (div_pos b0 β0)
    have e : d 2 / β * (β / d 2 * Z) = Z := by field_simp
    linarith only [this, e]
  have vr : ⟪v, r⟫ = V * (β - B - d 2 / β * (β * (β * Y - A) - (β * A - C))) := by
    rw [hv, inner_sub_left, real_inner_smul_left, wr, rr]; ring
  have vv : 0 < (Z - d 2 / β * (β - B)) + d 2 * (-(1 - d 2 / β * (β * Y - A))) - d 2 / β * (-(B - d 2 / β * (β * A - C))) := by
    have k := ne_of v (by
      rw [hv, inner_sub_right, real_inner_smul_right, er, ew, mul_one, zero_sub, neg_ne_zero]; exact (div_pos b0 β0).ne')
    have e1 : ⟪v, v⟫ = ⟪v, w⟫ - d 2 / β * ⟪v, r⟫ := by
      rw [← real_inner_smul_right, ← inner_sub_right, ← hv]
    rw [e1, vw, vr] at k
    refine pos_of_mul_pos_right (a := V) ?_ V0'.le
    have e2 : d 2 / β * β = d 2 := div_mul_cancel₀ _ β0.ne'
    linear_combination k - V * (1 - d 2 / β * (β * Y - A)) * e2
  have Mv : 0 ≤ (1 - u * (1 - τ)) * (Z - d 2 / β * (β - B)) - u * (-(1 - d 2 / β * (β * Y - A))) + -(B - d 2 / β * (β * A - C)) := by
    have e2 : d 2 / β * β = d 2 := div_mul_cancel₀ _ β0.ne'
    have k := mul_nonneg (show 0 ≤ d₁ + d 2 / β from add_nonneg d10.le (div_pos b0 β0).le) hMz
    have e : (1 - u * (1 - τ)) * (Z - d 2 / β * (β - B)) - u * (-(1 - d 2 / β * (β * Y - A))) + -(B - d 2 / β * (β * A - C)) =
        ((1 - u * (1 - τ)) * Z + (u - B) - (d 2 * (1 - u * (1 - τ) + (u * Y - A)) + d₁ * ((1 - u * (1 - τ)) * B + (u * A - C)))) +
        (d₁ + d 2 / β) * ((1 - u * (1 - τ)) * B + (u * A - C)) := by
      linear_combination (-(1 - u * (1 - τ)) - u * Y + A) * e2
    rw [e]; linarith only [h7c, k]
  have hσ0 : 1 - u < 1 - u * (1 - τ) := by linarith only [mul_pos u0 τ0]
  have hσ1 : 1 - u * (1 - τ) < 1 := by linarith only [mul_pos u0 (sub_pos.2 τ1)]
  have k := bound_b (b := d 2) (c := d 3) (I := b 3 1) (J := b 3 2) (β := β) (u := u) b0 β0 uβ I0 hJc d30 hσ0 hσ1 β1 N0 Mv vv
  have k2 : D d b 3 1 2 * ⟪v, x 4 - x 0⟫ = V * ((b 3 1 + b 3 2 - d 3) * (Z - d 2 / β * (β - B)) + b 3 2 * (-(1 - d 2 / β * (β * Y - A))) + b 3 1 * (-(B - d 2 / β * (β * A - C)))) := by
    have e : D d b 3 1 2 • (x 4 - x 0) = (b 3 1 + b 3 2 - d 3) • w - b 3 1 • (w - l) - b 3 2 • (w - m) := by rw [eW]; module
    have k5 : D d b 3 1 2 * ⟪v, x 4 - x 0⟫ = (b 3 1 + b 3 2 - d 3) * ⟪v, w⟫ - b 3 1 * ⟪v, w - l⟫ - b 3 2 * ⟪v, w - m⟫ := by
      rw [← real_inner_smul_right, e, inner_sub_right _ (_ - _) (_ • _), inner_sub_right _ (_ • _) (_ • _), real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    rw [k5, vw, vz, vy]; ring
  have k3 : 0 < ⟪v, x 4 - x 0⟫ := pos_of_mul_pos_right (a := D d b 3 1 2) (by rw [k2]; exact mul_pos V0' k) D30.le
  have e : (β / d 2) • w - r = (β / d 2) • v := by
    have : β / d 2 * (d 2 / β) = 1 := by field_simp
    rw [hv, smul_sub, smul_smul, this, one_smul]
  rw [e, real_inner_smul_left]; exact mul_pos (div_pos β0 b0) k3

/-- At the level of `W`, seen next to the face `024`: the corner `3` is not lower than the hub. The outline is `2 0 3 1`. The face `124` may change its side at the same level. -/
theorem w_level_I (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) {β z : ℝ} (eD : b 1 2 = β * d 1) (dbg : d 2 < b 2 1 * β)
    (h024 : d 3 ≤ b 3 1 * z) (h025 : d 1 * z < b 1 3) (s : 0 < β + z - 1) (h136 : d 2 * (β + z - 1) < β) (h124 : d 3 * (β + z - 1) ≤ z) : 0 ≤ ⟪x 3 - x 0, ray x β z⟫ := by
  have d10 := F.T.ci.d0
  have I0 := F.T.ck.b0
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪x 3 - x 0, ray x (β - ε) (z + ε)⟫ := by
    filter_upwards [pos_right, ev0 (f := fun ε => b 1 3 - d 1 * (z + ε)) (by fun_prop) (by simpa using h025),
      ev0 (f := fun ε => b 2 1 * (β - ε) - d 2) (by fun_prop) (by simpa using dbg),
      ev0 (f := fun ε => β - ε - d 2 * (β + z - 1)) (by fun_prop) (by simpa using h136)] with ε e0 e1 e2 e3
    have sum : β - ε + (z + ε) - 1 = β + z - 1 := by ring
    have k := above_23 hS F hN (y := β - ε) (z := z + ε) (by rw [sum]; exact s) (by rw [eD, mul_comm β]; exact mul_lt_mul_of_pos_left (by linarith only [e0]) d10)
      (by linarith only [e1]) (by linarith only [e2]) (by linarith only [h024, mul_pos I0 e0]) (by rw [sum]; linarith only [e3]) (by rw [sum]; linarith only [h124, e0])
    rw [dir_eq_ray] at k
    exact k.2.1
  have l := lim0 (f := fun ε => ⟪x 3 - x 0, ray x (β - ε) (z + ε)⟫) (by simp only [inner_ray]; fun_prop) key
  simpa using l

/-- At the level of `W`, seen next to the face `124`: the corner `3` is not lower than the hub. The outline is `0 4 1 3`. -/
theorem w_level_C (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) {β z : ℝ} (β0 : 0 < β) (eD : b 1 2 = β * d 1) (dbg : d 2 < b 2 1 * β)
    (c1 : 1 < d 3) (h024 : b 3 1 * z < d 3) (s : 0 < β + z - 1) (h136 : d 2 * (β + z - 1) < β) (h124 : d 3 * (β + z - 1) = z) : 0 ≤ ⟪x 3 - x 0, ray x β z⟫ := by
  have d10 := F.T.ci.d0
  have z0 : 0 < z := by rw [← h124]; exact mul_pos (zero_lt_one.trans c1) s
  -- along `(β - ε, z + κ ε)` the face `124` is visible
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (d 3 + 1) / (d 3 - 1) := ⟨_, rfl⟩
  have κ1 : 1 < κ := by rw [hκ, one_lt_div (sub_pos.2 c1)]; linarith only
  have eκ : (d 3 - 1) * κ = d 3 + 1 := by rw [hκ, mul_div_cancel₀ _ (sub_pos.2 c1).ne']
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪x 3 - x 0, ray x (β - ε) (z + κ * ε)⟫ := by
    filter_upwards [pos_right, ev0 (f := fun ε => β - ε) (by fun_prop) (by simpa using β0),
      ev0 (f := fun ε => d 3 - b 3 1 * (z + κ * ε)) (by fun_prop) (by simpa using h024),
      ev0 (f := fun ε => b 2 1 * (β - ε) - d 2) (by fun_prop) (by simpa using dbg),
      ev0 (f := fun ε => β - ε - d 2 * (β + z - 1 + (κ - 1) * ε)) (by fun_prop) (by simpa using h136)] with ε e0 e1 e2 e3 e4
    have sum : β - ε + (z + κ * ε) - 1 = β + z - 1 + (κ - 1) * ε := by ring
    have s' : 0 < β + z - 1 + (κ - 1) * ε := add_pos s (mul_pos (sub_pos.2 κ1) e0)
    have h4 : z + κ * ε < d 3 * (β + z - 1 + (κ - 1) * ε) := by
      have e : d 3 * (β + z - 1 + (κ - 1) * ε) - (z + κ * ε) = ε := by linear_combination h124 + ε * eκ
      linarith only [e, e0]
    have z0' : 0 < z + κ * ε := add_pos z0 (mul_pos (zero_lt_one.trans κ1) e0)
    have k := above_43 hS F hN (y := β - ε) (z := z + κ * ε) (by rw [sum]; exact s') e1 z0' (by rw [eD, mul_comm β]; exact mul_lt_mul_of_pos_left (by linarith only [e0]) d10)
      (by linarith only [e3]) (by linarith only [e2]) (by rw [sum]; linarith only [e4]) (by rw [sum]; exact h4)
    exact k
  have l := lim0 (f := fun ε => ⟪x 3 - x 0, ray x (β - ε) (z + κ * ε)⟫) (by simp only [inner_ray]; fun_prop) key
  simpa using l

/-- **Unimodal.** In the view `ray x β (1 - β + a)` the hub is below the cap on `012`, the corner `3` is below the hub, and `1` is below `2`. The outline next to it is `0 4 2 1 3`. -/
theorem unimodal (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) {β a : ℝ} (β0 : 0 < β) (eD : b 1 2 = β * d 1) (dbg : d 2 < b 2 1 * β)
    (a0 : 0 < a) (ab : d 2 * a < β) (za : b 3 1 * (1 - β + a) < d 3) (ac : (d 3 - 1) * a < 1 - β)
    (hW : 0 < ⟪x 4 - x 0, ray x β (1 - β + a)⟫) (hw : ⟪x 3 - x 0, ray x β (1 - β + a)⟫ < 0)
    (hlm : ⟪x 1 - x 0, ray x β (1 - β + a)⟫ < ⟪x 2 - x 0, ray x β (1 - β + a)⟫) (h0 : 0 < 1 - β) : False := by
  have d10 := F.T.ci.d0
  have d30 := F.T.ck.d0
  have J0 := F.T.ck.b1
  have cont : ∀ q : ℝ³, Continuous fun ε : ℝ => ⟪q, ray x (β - ε) (1 - β + a)⟫ := fun q => by simp only [inner_ray]; fun_prop
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [pos_right, ev0 (f := fun ε => a - ε) (by fun_prop) (by simpa using a0),
      ev0 (f := fun ε => b 2 1 * (β - ε) - d 2) (by fun_prop) (by simpa using dbg),
      ev0 (f := fun ε => β - ε - d 2 * (a - ε)) (by fun_prop) (by simpa using ab),
      ev0 (f := fun ε => β - ε) (by fun_prop) (by simpa using β0),
      ev0 (f := fun ε => ⟪x 4 - x 0, ray x (β - ε) (1 - β + a)⟫) (cont _) (by simpa using hW),
      ev0 (f := fun ε => -⟪x 3 - x 0, ray x (β - ε) (1 - β + a)⟫) (cont _).neg (by simpa using hw),
      ev0 (f := fun ε => ⟪x 2 - x 0, ray x (β - ε) (1 - β + a)⟫ - ⟪x 1 - x 0, ray x (β - ε) (1 - β + a)⟫) ((cont _).sub (cont _)) (by simpa using hlm)] with ε e0 e1 e2 e3 e4 e5 e6 e7
    obtain ⟨y, hy⟩ : ∃ y, y = β - ε := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = 1 - β + a := ⟨_, rfl⟩
    rw [← hy, ← hz] at e5 e6 e7
    have sum : -1 + y + z = a - ε := by rw [hy, hz]; ring
    have z0 : 0 < z := by linarith only [hz, h0, a0]
    have y0 : 0 < y := hy ▸ e4
    obtain ⟨⟨S123, S035, -, S036, -⟩, S024, S014, -, S136, S124⟩ := signs hS F (-1) y z
    rw [dir_eq_ray] at S123 S035 S036 S024 S014 S136 S124
    have p035 : 0 < -(b 1 2 * -1) - d 1 * y := by
      have := mul_pos d10 e0
      rw [hy, eD]; linear_combination this
    have p024 : 0 < -(d 3 * -1) - b 3 1 * z := by rw [hz]; linarith only [za]
    have n014 : -(d 3 * y) - b 3 2 * z < 0 := by linarith only [mul_pos d30 y0, mul_pos J0 z0]
    have n036 : -(d 2 * -1) - b 2 1 * y < 0 := by rw [hy]; linarith only [e2]
    have n136 : d 2 * (-1 + y + z) - y < 0 := by rw [sum, hy]; linarith only [e3]
    have n124 : d 3 * (-1 + y + z) - z < 0 := by
      have := mul_pos d30 e0
      rw [sum, hz]; linarith only [this, ac]
    have p123 : 0 < -1 + y + z := by rw [sum]; exact e1
    have O : HasOutline x (ray x y z) ![0, 4, 2, 1, 3] := by
      refine ⟨ray_ne F y z, fun i => ?_⟩
      fin_cases i
      exacts [side_of_signs S024 S014 p024 n014 0 4, side_of_signs S024 S124 p024 n124 4 2, side_of_signs S123 S124 p123 n124 2 1,
        side_of_signs S123 S136 p123 n136 1 3, side_of_signs S035 S036 p035 n036 3 0]
    refine hN (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 1 fun i i1 i2 => ?_)
    have h04 : ⟪x 0 - x 0, ray x y z⟫ < ⟪x 4 - x 0, ray x y z⟫ := by simpa using e5
    have h30 : ⟪x 3 - x 0, ray x y z⟫ < ⟪x 0 - x 0, ray x y z⟫ := by
      rw [sub_self, inner_zero_left]; exact neg_pos.1 e6
    have h12' : ⟪x 1 - x 0, ray x y z⟫ < ⟪x 2 - x 0, ray x y z⟫ := sub_pos.1 e7
    fin_cases i
    exacts [Or.inr (inner_lt h04), absurd rfl i1, absurd rfl i2, Or.inl (inner_lt h12'), Or.inr (inner_lt h30)]
  exact key.exists.elim fun _ h => h

/-- The end of the argument: In the view `v = a w - r` the corner `3` is below the hub and the cap on `012` is above it. Then `1` is below `2`, and the view is unimodal. -/
theorem last_view (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) {β a : ℝ} (β0 : 0 < β) (β1 : β < 1) (eD : b 1 2 = β * d 1) (dbg : d 2 < b 2 1 * β)
    (a0 : 0 < a) (ab : d 2 * a < β) (za : b 3 1 * (1 - β + a) < d 3) (ac : (d 3 - 1) * a < 1 - β) (hcI : d 3 < b 3 1) {l m w r v : ℝ³}
    (hl : l = x 1 - x 0) (hm : m = x 2 - x 0) (hw : w = x 3 - x 0) (hr : r = β • (w - m) - (w - l)) (hv : v = a • w - r) (ev : ray x β (1 - β + a) = v)
    (N0 : ⟪v, w⟫ < 0) (vW : 0 < ⟪v, x 4 - x 0⟫) (vv : 0 < ⟪v, v⟫) : False := by
  have I0 := F.T.ck.b0
  have J0 := F.T.ck.b1
  have D30 : 0 < D d b 3 1 2 := F.T.ck.D0
  have h0 : 0 < 1 - β := by linarith only [β1]
  have lm : ⟪v, l⟫ < ⟪v, m⟫ := by
    have pW : D d b 3 1 2 * ⟪v, x 4 - x 0⟫ = -(d 3) * ⟪v, w⟫ + b 3 1 * ⟪v, l⟫ + b 3 2 * ⟪v, m⟫ := by
      rw [← real_inner_smul_right, F.T.ck.eq, ← hl, ← hm, ← hw, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    have cap : D d b 3 1 2 * ⟪v, x 4 - x 0⟫ = -(d 3) * ⟪v, w⟫ + b 3 1 * ⟪v, l⟫ + b 3 2 * ⟪v, m⟫ := pW
    rw [show D d b 3 1 2 = 1 - d 3 + b 3 1 + b 3 2 from rfl] at cap
    have vr : ⟪v, r⟫ = β * (⟪v, w⟫ - ⟪v, m⟫) - (⟪v, w⟫ - ⟪v, l⟫) := by
      rw [hr, inner_sub_right, real_inner_smul_right, inner_sub_right, inner_sub_right]
    have e1 : ⟪v, v⟫ = a * ⟪v, w⟫ - ⟪v, r⟫ := by
      rw [← real_inner_smul_right, ← inner_sub_right, ← hv]
    rcases le_or_gt ⟪v, l⟫ ⟪v, w⟫ with h | h
    · have k : 0 < b 3 2 * (⟪v, m⟫ - ⟪v, x 4 - x 0⟫) := by
        have e : b 3 2 * (⟪v, m⟫ - ⟪v, x 4 - x 0⟫) = (1 + b 3 1 - d 3) * ⟪v, x 4 - x 0⟫ + b 3 1 * (⟪v, w⟫ - ⟪v, l⟫) + (d 3 - b 3 1) * ⟪v, w⟫ := by
          linear_combination -cap
        rw [e]
        have h1 := mul_pos (show 0 < 1 + b 3 1 - d 3 by linarith only [hcI]) vW
        have h2 := mul_nonneg I0.le (sub_nonneg.2 h)
        have h3 := mul_pos_of_neg_of_neg (sub_neg.2 hcI) N0
        linarith only [h1, h2, h3]
      have := pos_of_mul_pos_right k J0.le
      linarith only [this, h, N0, vW]
    · rw [e1, vr] at vv
      have h1 := mul_neg_of_pos_of_neg a0 N0
      have h2 : 0 < β * (⟪v, m⟫ - ⟪v, w⟫) := by linarith only [vv, h1, h]
      have h3 := pos_of_mul_pos_right h2 β0.le
      have h4 := mul_le_mul_of_nonneg_right β1.le h3.le
      linarith only [vv, h1, h4]
  have hw3 : ⟪x 3 - x 0, v⟫ < 0 := by rw [← hw, real_inner_comm]; exact N0
  have hW : 0 < ⟪x 4 - x 0, v⟫ := by rw [real_inner_comm]; exact vW
  have h12' : ⟪x 1 - x 0, v⟫ < ⟪x 2 - x 0, v⟫ := by rw [← hl, ← hm, real_inner_comm, real_inner_comm v]; exact lm
  exact unimodal hS F hN β0 eD dbg a0 ab za ac (by rw [ev]; exact hW) (by rw [ev]; exact hw3) (by rw [ev]; exact h12') h0

/-! ### The rows that both ends use -/

/-- The shape of a solid with three caps that is not locally Rupert, in the edge vectors `l`, `m`, `w` from the hub. The scalar products are divided by `V = w · (w - m)`:
`Z = w · w`, `B = w · (w - l)`, `Y`, `A`, `C` the products of `w - m` and `w - l`. -/
structure CommonRows (x : Fin 7 → ℝ³) (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (l m w r U : ℝ³) (β u τ lam V Z B Y A C : ℝ) : Prop where
  hβ : β = b 1 2 / d 1
  hr : r = β • (w - m) - (w - l)
  hU : U = u • (w - m) - (w - l)
  u0 : 0 < u
  uβ : u < β
  β1 : β < 1
  τ0 : 0 < τ
  τ1 : τ < 1
  lam0 : 0 < lam
  lamu : lam < u
  lamI : lam < 1 - d 3 / b 3 1
  Iu : 1 - d 3 / b 3 1 ≤ u
  eD : b 1 2 = β * d 1
  eb : d 2 = u * b 2 1
  eτ : b 2 3 = τ * d 2
  eα : b 1 3 = (1 - lam) * d 1
  hJτ : d 3 < b 3 2 * τ
  V0 : 0 < V
  pZ : ⟪w, w⟫ = V * Z
  pmw : ⟪m, w⟫ = V * (Z - 1)
  plw : ⟪l, w⟫ = V * (Z - B)
  pmm : ⟪m, m⟫ = V * (Y + Z - 2)
  pll : ⟪l, l⟫ = V * (C + Z - 2 * B)
  plm : ⟪l, m⟫ = V * (A + Z - B - 1)
  Z0 : 0 < Z
  A1 : 1 < A
  B0 : 0 < B
  wr : ⟪w, r⟫ = V * (β - B)
  rr : ⟪r, r⟫ = V * (β * (β * Y - A) - (β * A - C))
  yr : ⟪w - m, r⟫ = V * (β * Y - A)
  zr : ⟪w - l, r⟫ = V * (β * A - C)
  yw : ⟪w - m, w⟫ = V
  zw : ⟪w - l, w⟫ = V * B
  wU : ⟪w, U⟫ = V * (u - B)
  yU : ⟪w - m, U⟫ = V * (u * Y - A)
  zU : ⟪w - l, U⟫ = V * (u * A - C)
  hBu : B ≤ u
  hq : 0 ≤ u * Y - A
  hLy : β * Y - A ≤ β - lam
  hLyz : β - lam - (1 - τ) * ((β - lam) * B - (β * A - C)) ≤ β * Y - A
  hMz : 0 ≤ (1 - u * (1 - τ)) * B + (u * A - C)
  h7a : 0 ≤ (β - lam) * (Z - (1 - d 1 * lam) - d 1 * B) - (β - B - (1 - d 1 * lam) * (β * Y - A) - d 1 * (β * A - C))
  h7b : Z - (1 - d 1 * lam) - d 1 * B + (β - B - (1 - d 1 * lam) * (β * Y - A) - d 1 * (β * A - C)) ≤ 0
  h7c : d 2 * (1 - u * (1 - τ) + (u * Y - A)) + d 1 * ((1 - u * (1 - τ)) * B + (u * A - C)) ≤ (1 - u * (1 - τ)) * Z + (u - B)
  hpd : (β - B) ^ 2 < Z * (β * (β * Y - A) - (β * A - C))
  Wr : 0 ≤ ⟪x 4 - x 0, r⟫
  Wzy : 0 ≤ ⟪x 4 - x 0, x 2 - x 1⟫

theorem rows_of_not (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 < d 1) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2)
    (d11 : 1 < d 1) {l m w : ℝ³} (hl : l = x 1 - x 0) (hm : m = x 2 - x 0) (hw : w = x 3 - x 0) :
    ∃ r U : ℝ³, ∃ β u τ lam V Z B Y A C : ℝ, CommonRows x d b l m w r U β u τ lam V Z B Y A C := by
  have hx := hS.injective
  obtain ⟨⟨L0, E0⟩, ⟨A0, -⟩, hcI, hcJ, hbg⟩ := PathInTheBasePlane.order F.T hx hN h12.le h13.le h23.le
  have V0 := PathInTheBasePlane.acute_base F.T hx hN hbg hcJ
  have fold := folds F.T.rot hx hN
  have d10 := F.T.ci.d0
  have d20 := F.T.cj.d0
  have d30 := F.T.ck.d0
  have I0 := F.T.ck.b0
  have J0 := F.T.ck.b1
  have bg0 := F.T.cj.b0
  have hJc : d 3 < b 3 2 := hcJ
  -- the shape
  obtain ⟨β, hβ⟩ : ∃ β, β = b 1 2 / d 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = d 2 / b 2 1 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = b 2 3 / d 2 := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = 1 - b 1 3 / d 1 := ⟨_, rfl⟩
  have eD : b 1 2 = β * d 1 := by rw [hβ, div_mul_cancel₀ _ d10.ne']
  have eb : d 2 = u * b 2 1 := by rw [hu, div_mul_cancel₀ _ bg0.ne']
  have eτ : b 2 3 = τ * d 2 := by rw [hτ, div_mul_cancel₀ _ d20.ne']
  have eα : b 1 3 = (1 - lam) * d 1 := by rw [hlam, sub_sub_cancel, div_mul_cancel₀ _ d10.ne']
  have u0 : 0 < u := by rw [hu]; exact div_pos d20 bg0
  have β1 : β < 1 := by rw [hβ, div_lt_one d10]; exact h12
  have uβ : u < β := by
    rw [hu, hβ, div_lt_div_iff₀ bg0 d10]; linarith only [F.T.ij]
  have τ0 : 0 < τ := by rw [hτ]; exact div_pos F.T.cj.b1 d20
  have τ1 : τ < 1 := by rw [hτ, div_lt_one d20]; exact h23
  have lam0 : 0 < lam := by rw [hlam, sub_pos, div_lt_one d10]; exact h13
  have lamu : lam < u := by
    have h1 : 1 - b 1 3 / d 1 < 1 - d 3 / b 3 1 := by
      have : d 3 / b 3 1 < b 1 3 / d 1 := by rw [div_lt_div_iff₀ I0 d10]; linarith only [F.T.ik]
      linarith only [this]
    rw [hlam, hu]; linarith only [h1, fold]
  have hJτ : d 3 < b 3 2 * τ := by
    rw [hτ, ← mul_div_assoc, lt_div_iff₀ d20]; linarith only [F.T.jk]
  have eI' : b 3 1 * (b 3 2 / b 3 1) = b 3 2 := mul_div_cancel₀ _ I0.ne'
  have steep : d 1 * lam + d 1 * (b 3 2 / b 3 1) ≤ 1 → (d 1 - b 1 3) * b 3 1 + d 1 * b 3 2 ≤ b 3 1 := fun h => by
    have e1 : d 1 * lam = d 1 - b 1 3 := by rw [eα]; ring
    have := mul_le_mul_of_nonneg_left h I0.le
    rw [e1] at this
    linear_combination this - d 1 * eI'
  rw [← hl] at L0 A0
  rw [← hm] at E0 A0 V0
  rw [← hw] at L0 A0 E0 V0
  have hdir : ∀ p q r, dir x p q r = p • l + q • m + r • w := fun p q r => by rw [hl, hm, hw, dir]
  have c1 : ⟪m, l⟫ = ⟪l, m⟫ := real_inner_comm _ _
  have c2 : ⟪w, l⟫ = ⟪l, w⟫ := real_inner_comm _ _
  have c3 : ⟪w, m⟫ = ⟪m, w⟫ := real_inner_comm _ _
  obtain ⟨V, hV⟩ : ∃ V, V = ⟪w, w⟫ - ⟪m, w⟫ := ⟨_, rfl⟩
  have V0' : 0 < V := by rw [hV]; linarith only [V0]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ⟪w, w⟫ / V := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (⟪w, w⟫ - ⟪l, w⟫) / V := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (⟪m, m⟫ - 2 * ⟪m, w⟫ + ⟪w, w⟫) / V := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (⟪w, w⟫ - ⟪l, w⟫ - ⟪m, w⟫ + ⟪l, m⟫) / V := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (⟪l, l⟫ - 2 * ⟪l, w⟫ + ⟪w, w⟫) / V := ⟨_, rfl⟩
  have pZ : ⟪w, w⟫ = V * Z := by rw [hZ, mul_div_cancel₀ _ V0'.ne']
  have pmw : ⟪m, w⟫ = V * (Z - 1) := by linear_combination pZ + hV
  have plw : ⟪l, w⟫ = V * (Z - B) := by
    have : V * B = ⟪w, w⟫ - ⟪l, w⟫ := by rw [hB, mul_div_cancel₀ _ V0'.ne']
    linear_combination pZ + this
  have pmm : ⟪m, m⟫ = V * (Y + Z - 2) := by
    have : V * Y = ⟪m, m⟫ - 2 * ⟪m, w⟫ + ⟪w, w⟫ := by rw [hY, mul_div_cancel₀ _ V0'.ne']
    linear_combination -this + 2 * pmw - pZ
  have pll : ⟪l, l⟫ = V * (C + Z - 2 * B) := by
    have : V * C = ⟪l, l⟫ - 2 * ⟪l, w⟫ + ⟪w, w⟫ := by rw [hC, mul_div_cancel₀ _ V0'.ne']
    linear_combination -this + 2 * plw - pZ
  have plm : ⟪l, m⟫ = V * (A + Z - B - 1) := by
    have : V * A = ⟪w, w⟫ - ⟪l, w⟫ - ⟪m, w⟫ + ⟪l, m⟫ := by rw [hA, mul_div_cancel₀ _ V0'.ne']
    linear_combination -this + plw + pmw - pZ
  have Z0 : 0 < Z := by
    have : w ≠ 0 := fun h => by
      have := F.g3; rw [← hw, h, inner_zero_right] at this; exact zero_ne_one this
    rw [hZ]; exact div_pos (real_inner_self_pos.2 this) V0'
  have A1 : 1 < A := by
    have e : V * A = V + (⟪l, m⟫ - ⟪l, w⟫) := by rw [hA, mul_div_cancel₀ _ V0'.ne', hV]; ring
    have k : V * 1 < V * A := by linarith only [e, A0]
    exact lt_of_mul_lt_mul_left k V0'.le
  -- the vectors `r`, `U` and the caps
  obtain ⟨r, hr⟩ : ∃ r, r = β • (w - m) - (w - l) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = u • (w - m) - (w - l) := ⟨_, rfl⟩
  have el : ⟪e, l⟫ = 1 := hl ▸ F.e1
  have em : ⟪e, m⟫ = 0 := hm ▸ F.e2
  have ew : ⟪e, w⟫ = 0 := hw ▸ F.e3
  have D10 : 0 < D d b 1 2 3 := F.T.ci.D0
  have D20 : 0 < D d b 2 1 3 := F.T.cj.D0
  have D30 : 0 < D d b 3 1 2 := F.T.ck.D0
  have eL : D d b 1 2 3 • (x 5 - x 0) = d 1 • ((β - lam) • w - r) := by
    rw [F.T.ci.eq, ← hl, ← hm, ← hw, hr, eD, eα]; module
  have eM : D d b 2 1 3 • (x 6 - x 0) = b 2 1 • ((1 - u * (1 - τ)) • w + U) := by
    rw [F.T.cj.eq, ← hl, ← hm, ← hw, hU, eτ, eb]; module
  have eW : D d b 3 1 2 • (x 4 - x 0) = -(d 3) • w + b 3 1 • l + b 3 2 • m := by
    rw [F.T.ck.eq, ← hl, ← hm, ← hw]
  have eD1 : D d b 1 2 3 = 1 + d 1 * (β - lam) := by simp only [D]; rw [eD, eα]; ring
  have eD3 : D d b 3 1 2 = 1 - d 3 + b 3 1 + b 3 2 := rfl
  have pL : ∀ v : ℝ³, D d b 1 2 3 * ⟪v, x 5 - x 0⟫ = d 1 * ((β - lam) * ⟪v, w⟫ - ⟪v, r⟫) := fun v => by
    rw [← real_inner_smul_right, eL, real_inner_smul_right, inner_sub_right, real_inner_smul_right]
  have pM : ∀ v : ℝ³, D d b 2 1 3 * ⟪x 6 - x 0, v⟫ = b 2 1 * ((1 - u * (1 - τ)) * ⟪w, v⟫ + ⟪U, v⟫) := fun v => by
    rw [← real_inner_smul_left, eM, real_inner_smul_left, inner_add_left, real_inner_smul_left]
  have pW : ∀ v : ℝ³, D d b 3 1 2 * ⟪v, x 4 - x 0⟫ = -(d 3) * ⟪v, w⟫ + b 3 1 * ⟪v, l⟫ + b 3 2 * ⟪v, m⟫ := fun v => by
    rw [← real_inner_smul_right, eW, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  -- the interval lemma at `u`
  have euv : view x 3 1 2 (1 - u) u = U := by rw [view, ← hl, ← hm, ← hw, hU]; module
  have iu := interval F.T.rot hx hN hbg (s := u) (by rw [eb, mul_comm]) (by linarith only [uβ, β1]) (by
    have := mul_le_mul_of_nonneg_left uβ.le d10.le; rw [eD]; linarith only [this])
  rw [Order, euv, show x 3 - x 2 = w - m by rw [hw, hm]; abel, ← hw] at iu
  obtain ⟨o1, -, o3, -⟩ := iu
  -- the interval lemma at `τ`
  have eτv : view x 1 2 3 (1 - τ) τ = (1 - τ) • (w - l) - (w - m) := by rw [view, ← hl, ← hm, ← hw]; module
  have it := (interval F.T hx hN hcJ (s := τ) hJτ.le τ1.le (by rw [eτ, mul_comm])).2.1
  rw [eτv] at it
  -- the angles at the caps
  have iL := inner_cap_nonneg F.T.swap.rot hx hN hcJ.le
  have iM := inner_cap_nonneg F.T.rot.rot hx hN hcI.le
  rw [show x 3 - x 2 = w - m by rw [hw, hm]; abel, real_inner_comm] at iL
  rw [show x 3 - x 1 = w - l by rw [hw, hl]; abel] at iM
  -- the products with `r` and `U`, divided by `V`
  have wr : ⟪w, r⟫ = V * (β - B) := by
    simp only [hr, inner_sub_right, real_inner_smul_right, c2, c3, pZ, pmw, plw]; ring
  have rr : ⟪r, r⟫ = V * (β * (β * Y - A) - (β * A - C)) := by
    simp only [hr, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, c1, c2, c3, pZ, pmw, plw, pmm, pll, plm]; ring
  have yr : ⟪w - m, r⟫ = V * (β * Y - A) := by
    simp only [hr, inner_sub_left, inner_sub_right, real_inner_smul_right, c1, c2, c3, pZ, pmw, plw, pmm, plm]; ring
  have zr : ⟪w - l, r⟫ = V * (β * A - C) := by
    simp only [hr, inner_sub_left, inner_sub_right, real_inner_smul_right, c2, c3, pZ, pmw, plw, pll, plm]; ring
  have yw : ⟪w - m, w⟫ = V := by simp only [inner_sub_left, pZ, pmw]; ring
  have zw : ⟪w - l, w⟫ = V * B := by simp only [inner_sub_left, pZ, plw]; ring
  have wU : ⟪w, U⟫ = V * (u - B) := by
    simp only [hU, inner_sub_right, real_inner_smul_right, c2, c3, pZ, pmw, plw]; ring
  have yU : ⟪w - m, U⟫ = V * (u * Y - A) := by
    simp only [hU, inner_sub_left, inner_sub_right, real_inner_smul_right, c1, c2, c3, pZ, pmw, plw, pmm, plm]; ring
  have zU : ⟪w - l, U⟫ = V * (u * A - C) := by
    simp only [hU, inner_sub_left, inner_sub_right, real_inner_smul_right, c2, c3, pZ, pmw, plw, pll, plm]; ring
  have Vpos : ∀ a : ℝ, 0 ≤ V * a → 0 ≤ a := fun a h => nonneg_of_mul_nonneg_right h V0'
  have d1V := mul_pos d10 V0'
  have hBu : B ≤ u := by rw [wU] at o1; linarith only [Vpos _ o1]
  have hq : 0 ≤ u * Y - A := by rw [yU] at o3; exact Vpos _ o3
  have hLy : β * Y - A ≤ β - lam := by
    have k := mul_nonneg D10.le iL
    rw [pL, yw, yr] at k
    have : 0 ≤ (d 1 * V) * (β - lam - (β * Y - A)) := by linear_combination k
    linarith only [nonneg_of_mul_nonneg_right this d1V]
  have hLyz : β - lam - (1 - τ) * ((β - lam) * B - (β * A - C)) ≤ β * Y - A := by
    have k := mul_nonneg D10.le it
    rw [real_inner_comm, pL, inner_sub_left _ (w - m), inner_sub_left _ (w - m), real_inner_smul_left, real_inner_smul_left, yw, yr, zw, zr] at k
    have : 0 ≤ (d 1 * V) * ((1 - τ) * ((β - lam) * B - (β * A - C)) - (β - lam - (β * Y - A))) := by linear_combination k
    linarith only [nonneg_of_mul_nonneg_right this d1V]
  have hMz : 0 ≤ (1 - u * (1 - τ)) * B + (u * A - C) := by
    have k := mul_nonneg D20.le iM
    rw [pM, real_inner_comm (w - l) w, real_inner_comm (w - l) U, zw, zU] at k
    have : 0 ≤ (b 2 1 * V) * ((1 - u * (1 - τ)) * B + (u * A - C)) := by linear_combination k
    exact nonneg_of_mul_nonneg_right this (mul_pos bg0 V0')
  -- the three quadrilaterals
  -- the rows of the quadrilaterals
  have lamu' : b 2 1 * (d 1 - b 1 3) < d 2 * d 1 := by
    have h1 := mul_lt_mul_of_pos_right lamu (mul_pos bg0 d10)
    have e1 : lam * (b 2 1 * d 1) = b 2 1 * (d 1 - b 1 3) := by rw [eα]; ring
    have e2 : u * (b 2 1 * d 1) = d 2 * d 1 := by rw [eb]; ring
    linarith only [h1, e1, e2]
  obtain ⟨c5, c6, c4⟩ := rows_0635 hS F hN h13 h23 hb d11 lamu'
  have e7a : dir x (d 1) (1 - d 1 + b 1 3) (-(b 1 3)) = D d b 1 2 3 • (m - (x 5 - x 0)) := by
    rw [smul_sub, eL, hdir, hr, eD1, eα]; module
  have row : D d b 1 2 3 • (m - (x 5 - x 0)) = w + d 1 • r - D d b 1 2 3 • (w - m) := by
    rw [smul_sub, eL, eD1]; module
  have wX : ⟪w, D d b 1 2 3 • (m - (x 5 - x 0))⟫ = V * (Z - (1 - d 1 * lam) - d 1 * B) := by
    rw [row, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, pZ, wr, real_inner_comm (w - m) w, yw, eD1]; ring
  have rX : ⟪r, D d b 1 2 3 • (m - (x 5 - x 0))⟫ = V * (β - B - (1 - d 1 * lam) * (β * Y - A) - d 1 * (β * A - C)) := by
    rw [row, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm w r, wr, rr, real_inner_comm (w - m) r, yr, eD1]; ring
  have h7a : 0 ≤ (β - lam) * (Z - (1 - d 1 * lam) - d 1 * B) - (β - B - (1 - d 1 * lam) * (β * Y - A) - d 1 * (β * A - C)) := by
    rw [e7a, real_inner_smul_right, real_inner_comm] at c5
    have k := mul_nonneg D10.le (nonneg_of_mul_nonneg_right c5 D10)
    rw [pL, real_inner_comm w, real_inner_comm r] at k
    have k' := nonneg_of_mul_nonneg_right k d10
    have k'' := mul_nonneg D10.le k'
    have e : D d b 1 2 3 * ((β - lam) * ⟪w, m - (x 5 - x 0)⟫ - ⟪r, m - (x 5 - x 0)⟫) =
        (β - lam) * ⟪w, D d b 1 2 3 • (m - (x 5 - x 0))⟫ - ⟪r, D d b 1 2 3 • (m - (x 5 - x 0))⟫ := by
      rw [real_inner_smul_right, real_inner_smul_right]; ring
    rw [e, wX, rX] at k''
    refine Vpos _ ?_
    linear_combination k''
  have h7b : Z - (1 - d 1 * lam) - d 1 * B + (β - B - (1 - d 1 * lam) * (β * Y - A) - d 1 * (β * A - C)) ≤ 0 := by
    obtain ⟨y, hy⟩ : ∃ y, y = w - m := ⟨_, rfl⟩
    have e : dir x (d 1) (b 1 3) (-(b 1 3)) = d 1 • (w + r - (1 + β - lam) • y) := by rw [hdir, hr, hy, eα]; module
    have e2 : D d b 1 2 3 • (x 5 - x 3) = -(w + d 1 • r) := by
      rw [show x 5 - x 3 = (x 5 - x 0) - w by rw [hw]; abel, smul_sub, eL, eD1]; module
    have k := mul_nonneg D10.le c4
    rw [← real_inner_smul_left, e2, e, inner_neg_left, real_inner_smul_right] at k
    have yw' : ⟪w, y⟫ = V := by rw [hy, real_inner_comm, yw]
    have yr' : ⟪r, y⟫ = V * (β * Y - A) := by rw [hy, real_inner_comm, yr]
    simp only [inner_add_left, inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right] at k
    rw [real_inner_comm w r, pZ, wr, rr, yw', yr'] at k
    have k' : (d 1 * V) * (Z - (1 - d 1 * lam) - d 1 * B + (β - B - (1 - d 1 * lam) * (β * Y - A) - d 1 * (β * A - C)) + (d 1 - 1) * (β - lam - (β * Y - A))) ≤ 0 := by
      linear_combination k
    have := nonpos_of_mul_nonpos_right k' (mul_pos d10 V0')
    have := mul_nonneg (sub_nonneg.2 d11.le) (sub_nonneg.2 hLy)
    linarith
  have h7c : d 2 * (1 - u * (1 - τ) + (u * Y - A)) + d 1 * ((1 - u * (1 - τ)) * B + (u * A - C)) ≤ (1 - u * (1 - τ)) * Z + (u - B) := by
    have e : dir x (d 1) (d 2) (1 - d 1 - d 2) = w - d 2 • (w - m) - d 1 • (w - l) := by rw [hdir]; module
    rw [e] at c6
    have k := mul_nonneg D20.le c6
    rw [pM] at k
    simp only [inner_sub_right _ (_ - _) (_ • _), inner_sub_right _ w (_ • _), real_inner_smul_right, real_inner_comm (w - m) w, real_inner_comm (w - l) w, real_inner_comm (w - m) U,
      real_inner_comm (w - l) U, real_inner_comm w U] at k
    rw [yw, zw, yU, zU, pZ, wU] at k
    have : 0 ≤ (b 2 1 * V) * ((1 - u * (1 - τ)) * Z + (u - B) - (d 2 * (1 - u * (1 - τ) + (u * Y - A)) + d 1 * ((1 - u * (1 - τ)) * B + (u * A - C)))) := by linear_combination k
    linarith only [nonneg_of_mul_nonneg_right this (mul_pos bg0 V0')]
  -- the determinant
  have ne_of : ∀ (a : ℝ³), ⟪e, a⟫ ≠ 0 → 0 < ⟪a, a⟫ := fun a h => real_inner_self_pos.2 fun h' => h (by rw [h', inner_zero_right])
  have er : ⟪e, r⟫ = 1 := by
    simp only [hr, inner_sub_right, real_inner_smul_right, el, em, ew]; ring
  have hpd : (β - B) ^ 2 < Z * (β * (β * Y - A) - (β * A - C)) := by
    have ww0 : 0 < ⟪w, w⟫ := by rw [pZ]; exact mul_pos V0' Z0
    have k := ne_of (⟪w, w⟫ • r - ⟪w, r⟫ • w) (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, er, ew, mul_one, mul_zero, sub_zero]; exact ww0.ne')
    have e1 : ⟪⟪w, w⟫ • r - ⟪w, r⟫ • w, ⟪w, w⟫ • r - ⟪w, r⟫ • w⟫ = ⟪w, w⟫ * (⟪w, w⟫ * ⟪r, r⟫ - ⟪w, r⟫ ^ 2) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm w r]; ring
    rw [e1] at k
    have k' := pos_of_mul_pos_right k ww0.le
    rw [pZ, rr, wr] at k'
    have : 0 < V ^ 2 * (Z * (β * (β * Y - A) - (β * A - C)) - (β - B) ^ 2) := by linear_combination k'
    linarith only [pos_of_mul_pos_right this (sq_nonneg V)]
  -- the cap `4` at the two paths
  have iW := (interval F.T.rot hx hN hbg (s := β) (by have := mul_le_mul_of_nonneg_left uβ.le bg0.le; rw [eb, mul_comm]; exact this) β1.le
    (by rw [eD, mul_comm])).2.1
  have eβv : view x 3 1 2 (1 - β) β = r := by rw [view, ← hl, ← hm, ← hw, hr]; module
  rw [eβv] at iW
  have iZ := inner_cap_nonneg F.T.swap hx hN (show d 2 ≤ b 2 1 by rw [eb]; exact (mul_le_of_le_one_left bg0.le (uβ.trans β1).le))
  have B0 : 0 < B := by
    have hLz : β * A - C ≤ (β - lam) * B := by
      have : 0 ≤ (1 - τ) * ((β - lam) * B - (β * A - C)) := by linarith only [hLyz, hLy]
      linarith only [nonneg_of_mul_nonneg_right this (sub_pos.2 τ1)]
    by_contra h
    have h1 := mul_pos (sub_pos.2 uβ) (zero_lt_one.trans A1)
    have h3 : (β - lam + (1 - u * (1 - τ))) * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (by linarith only [lamu, uβ, β1, mul_pos u0 τ0]) (le_of_not_gt h)
    linarith only [h1, h3, hLz, hMz]
  have lamI : lam < 1 - d 3 / b 3 1 := by
    have : d 3 / b 3 1 < b 1 3 / d 1 := by rw [div_lt_div_iff₀ I0 d10]; linarith only [F.T.ik]
    linarith only [this, hlam]
  have Iu : 1 - d 3 / b 3 1 ≤ u := by rw [hu]; linarith only [fold]
  exact ⟨r, U, β, u, τ, lam, V, Z, B, Y, A, C, ⟨hβ, hr, hU, u0, uβ, β1, τ0, τ1, lam0, lamu, lamI, Iu, eD, eb, eτ, eα, hJτ, V0', pZ, pmw, plw, pmm, pll, plm, Z0, A1, B0,
    wr, rr, yr, zr, yw, zw, wU, yU, zU, hBu, hq, hLy, hLyz, hMz, h7a, h7b, h7c, hpd, iW, iZ⟩⟩

/-! ### The theorem -/

/-- The theorem with two ways to get the sign of the determinant: from the conditions of `of_frame` (`.inl`), or as a hypothesis (`.inr`).
The determinant is written without coordinates, with `w = x 3 - x 0`, `r = β (x 3 - x 2) - (x 3 - x 1)` and `n = b₃₂ (x 3 - x 2) + b₃₁ (x 3 - x 1)`. -/
theorem of_either (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 < d 1) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2) (hc : 1 ≤ d 3) (d11 : 1 < d 1)
    (hK : (((d 1 - b 1 3) * b 3 1 + d 1 * b 3 2 ≤ b 3 1 → b 2 1 ≤ d 1 * (b 2 1 - d 2 + b 2 3) ∧
        (1 ≤ b 1 2 ∨ d 3 * b 1 2 * (1 + b 1 3 - d 1) * (d 2 * b 3 1 + (d 2 - b 2 3) * b 3 2) ≤ d 2 * b 3 1 * b 3 2 * (b 1 2 + b 1 3 - d 1))) ∧
        ((d 1 - b 1 3) * b 3 1 + d 1 * b 3 2 ≤ b 3 1 → ⟪x 6 - x 0, x 4 - x 2⟫ ≤ 0)) ∨
      ⟪x 3 - x 0, (b 1 2 / d 1) • (x 3 - x 2) - (x 3 - x 1)⟫ * ⟪x 3 - x 0, b 3 2 • (x 3 - x 2) + b 3 1 • (x 3 - x 1)⟫ <
        ⟪x 3 - x 0, x 3 - x 0⟫ * ⟪(b 1 2 / d 1) • (x 3 - x 2) - (x 3 - x 1), b 3 2 • (x 3 - x 2) + b 3 1 • (x 3 - x 1)⟫) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have d10 := F.T.ci.d0
  have d20 := F.T.cj.d0
  have d30 := F.T.ck.d0
  have I0 := F.T.ck.b0
  have J0 := F.T.ck.b1
  have bg0 := F.T.cj.b0
  obtain ⟨l, hl⟩ : ∃ l, l = x 1 - x 0 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = x 2 - x 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x 3 - x 0 := ⟨_, rfl⟩
  obtain ⟨r, U, β, u, τ, lam, V, Z, B, Y, A, C, R⟩ := rows_of_not hS F hN h12 h13 h23 hb d11 hl hm hw
  have hβ := R.hβ
  have hr := R.hr
  have hU := R.hU
  have u0 := R.u0
  have uβ := R.uβ
  have β1 := R.β1
  have τ0 := R.τ0
  have τ1 := R.τ1
  have lam0 := R.lam0
  have lamu := R.lamu
  have eD := R.eD
  have eb := R.eb
  have eτ := R.eτ
  have eα := R.eα
  have hJτ := R.hJτ
  have V0' := R.V0
  have pZ := R.pZ
  have pmw := R.pmw
  have plw := R.plw
  have pmm := R.pmm
  have pll := R.pll
  have plm := R.plm
  have Z0 := R.Z0
  have A0' : 0 < A := zero_lt_one.trans R.A1
  have wr := R.wr
  have rr := R.rr
  have yr := R.yr
  have zr := R.zr
  have yw := R.yw
  have zw := R.zw
  have hBu := R.hBu
  have hq := R.hq
  have hLy := R.hLy
  have hLyz := R.hLyz
  have hMz := R.hMz
  have h7a := R.h7a
  have h7b := R.h7b
  have h7c := R.h7c
  have hpd := R.hpd
  have fold : 1 - d 3 / b 3 1 ≤ d 2 / b 2 1 := by
    have : u = d 2 / b 2 1 := by rw [eb, mul_div_cancel_right₀ _ bg0.ne']
    exact this ▸ R.Iu
  have hu : u = d 2 / b 2 1 := by rw [eb, mul_div_cancel_right₀ _ bg0.ne']
  have hJc : d 3 < b 3 2 := by
    have := mul_le_mul_of_nonneg_left τ1.le J0.le
    linarith only [this, hJτ]
  have eI' : b 3 1 * (b 3 2 / b 3 1) = b 3 2 := mul_div_cancel₀ _ I0.ne'
  have steep : d 1 * lam + d 1 * (b 3 2 / b 3 1) ≤ 1 → (d 1 - b 1 3) * b 3 1 + d 1 * b 3 2 ≤ b 3 1 := fun h => by
    have e1 : d 1 * lam = d 1 - b 1 3 := by rw [eα]; ring
    have := mul_le_mul_of_nonneg_left h I0.le
    rw [e1] at this
    linear_combination this - d 1 * eI'
  have hdir : ∀ p q r, dir x p q r = p • l + q • m + r • w := fun p q r => by rw [hl, hm, hw, dir]
  have c1 : ⟪m, l⟫ = ⟪l, m⟫ := real_inner_comm _ _
  have c2 : ⟪w, l⟫ = ⟪l, w⟫ := real_inner_comm _ _
  have c3 : ⟪w, m⟫ = ⟪m, w⟫ := real_inner_comm _ _
  have el : ⟪e, l⟫ = 1 := hl ▸ F.e1
  have em : ⟪e, m⟫ = 0 := hm ▸ F.e2
  have ew : ⟪e, w⟫ = 0 := hw ▸ F.e3
  have D20 : 0 < D d b 2 1 3 := F.T.cj.D0
  have D30 : 0 < D d b 3 1 2 := F.T.ck.D0
  have eM : D d b 2 1 3 • (x 6 - x 0) = b 2 1 • ((1 - u * (1 - τ)) • w + U) := by
    rw [F.T.cj.eq, ← hl, ← hm, ← hw, hU, eτ, eb]; module
  have eW : D d b 3 1 2 • (x 4 - x 0) = -(d 3) • w + b 3 1 • l + b 3 2 • m := by
    rw [F.T.ck.eq, ← hl, ← hm, ← hw]
  have eD3 : D d b 3 1 2 = 1 - d 3 + b 3 1 + b 3 2 := rfl
  have pM : ∀ v : ℝ³, D d b 2 1 3 * ⟪x 6 - x 0, v⟫ = b 2 1 * ((1 - u * (1 - τ)) * ⟪w, v⟫ + ⟪U, v⟫) := fun v => by
    rw [← real_inner_smul_left, eM, real_inner_smul_left, inner_add_left, real_inner_smul_left]
  have er : ⟪e, r⟫ = 1 := by
    simp only [hr, inner_sub_right, real_inner_smul_right, el, em, ew]; ring
  have ne_of : ∀ (a : ℝ³), ⟪e, a⟫ ≠ 0 → 0 < ⟪a, a⟫ := fun a h => real_inner_self_pos.2 fun h' => h (by rw [h', inner_zero_right])
  have hcI : d 3 < b 3 1 := by
    have : d 3 / b 3 1 < 1 := by linarith only [R.lamI, lam0]
    rwa [div_lt_one I0] at this
  have K : 0 < Z * (b 3 2 * (β * Y - A) + b 3 1 * (β * A - C)) - (β - B) * (b 3 2 + b 3 1 * B) := by
    rcases hK with ⟨hcase, hM⟩ | hK
    · have hcase' : d 1 * lam + d 1 * (b 3 2 / b 3 1) ≤ 1 → 1 ≤ d 1 * (1 - u * (1 - τ)) ∧
          (1 ≤ d 1 * β ∨ d 3 * (1 + (1 - τ) * (b 3 2 / b 3 1)) * (β * (1 - d 1 * lam)) ≤ b 3 2 * (β - lam)) := by
        intro h
        obtain ⟨k1, k2⟩ := hcase (steep h)
        constructor
        · have e2 : d 1 * (1 - u * (1 - τ)) * b 2 1 = d 1 * (b 2 1 - d 2 + b 2 3) := by rw [eτ, eb]; ring
          exact le_of_mul_le_mul_right (by rw [one_mul, e2]; exact k1) bg0
        · rcases k2 with k2 | k2
          · left; rwa [mul_comm, ← eD]
          · right
            have e1 : d 1 * lam = d 1 - b 1 3 := by rw [eα]; ring
            have hD : (0:ℝ) < d 1 * d 2 * b 3 1 := mul_pos (mul_pos d10 d20) I0
            refine le_of_mul_le_mul_right ?_ hD
            have eη : b 3 1 * (1 + (1 - τ) * (b 3 2 / b 3 1)) = b 3 1 + (1 - τ) * b 3 2 := by linear_combination (1 - τ) * eI'
            have eL : d 3 * (1 + (1 - τ) * (b 3 2 / b 3 1)) * (β * (1 - d 1 * lam)) * (d 1 * d 2 * b 3 1) =
                d 3 * b 1 2 * (1 + b 1 3 - d 1) * (d 2 * b 3 1 + (d 2 - b 2 3) * b 3 2) := by
              rw [show 1 - d 1 * lam = 1 + b 1 3 - d 1 by rw [e1]; ring, eD, eτ]
              linear_combination d 3 * β * (1 + b 1 3 - d 1) * d 1 * d 2 * eη
            have eR : b 3 2 * (β - lam) * (d 1 * d 2 * b 3 1) = d 2 * b 3 1 * b 3 2 * (b 1 2 + b 1 3 - d 1) := by rw [eD, eα]; ring
            rw [eL, eR]; exact k2
      -- the other end of the cap on `012`
      have h2 : d 1 * lam + d 1 * (b 3 2 / b 3 1) ≤ 1 → b 3 1 * (1 - u * (1 - τ) + (u * Y - A) - ((1 - u * (1 - τ)) * B + (u * A - C))) ≤
          (d 3 - 1) * (1 - u * (1 - τ) + (u * Y - A)) + ((1 - u * (1 - τ)) * Z + (u - B)) := fun hs => by
        have e1 : D d b 3 1 2 • (x 4 - x 2) = b 3 1 • (w - m) - b 3 1 • (w - l) - (d 3 - 1) • (w - m) - w := by
          have : x 4 - x 2 = (x 4 - x 0) - m := by rw [hm]; abel
          rw [this, smul_sub, eW, eD3]; module
        have k := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg D20.le D30.le) (hM (steep hs))
        have e2 : D d b 2 1 3 * D d b 3 1 2 * ⟪x 6 - x 0, x 4 - x 2⟫ = b 2 1 * ((1 - u * (1 - τ)) * ⟪w, D d b 3 1 2 • (x 4 - x 2)⟫ + ⟪U, D d b 3 1 2 • (x 4 - x 2)⟫) := by
          rw [mul_right_comm, pM, real_inner_smul_right, real_inner_smul_right]; ring
        rw [e2, e1] at k
        simp only [hU, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, c1, c2, c3, pZ, pmw, plw, pll, pmm, plm] at k
        have : (b 2 1 * V) * (b 3 1 * (1 - u * (1 - τ) + (u * Y - A) - ((1 - u * (1 - τ)) * B + (u * A - C))) -
            ((d 3 - 1) * (1 - u * (1 - τ) + (u * Y - A)) + ((1 - u * (1 - τ)) * Z + (u - B)))) ≤ 0 := by linear_combination k
        linarith only [nonpos_of_mul_nonpos_right this (mul_pos bg0 V0')]
      exact determinant_pos (d := d 1) (b := d 2) (c := d 3) (I := b 3 1) (J := b 3 2) u0 uβ β1 lam0 lamu τ0 τ1 hb hc hJτ d11 hcase' I0 Z0 A0' hpd hBu hq hLy hLyz hMz h7a h7b h7c h2
    · have ey : x 3 - x 2 = w - m := by rw [hw, hm]; abel
      have ez : x 3 - x 1 = w - l := by rw [hw, hl]; abel
      rw [← hw, ey, ez, ← hβ, ← hr] at hK
      have wn : ⟪w, b 3 2 • (w - m) + b 3 1 • (w - l)⟫ = V * (b 3 2 + b 3 1 * B) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (w - m) w, real_inner_comm (w - l) w, yw, zw]; ring
      have rn : ⟪r, b 3 2 • (w - m) + b 3 1 • (w - l)⟫ = V * (b 3 2 * (β * Y - A) + b 3 1 * (β * A - C)) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (w - m) r, real_inner_comm (w - l) r, yr, zr]; ring
      rw [wr, wn, pZ, rn] at hK
      have : 0 < V ^ 2 * (Z * (b 3 2 * (β * Y - A) + b 3 1 * (β * A - C)) - (β - B) * (b 3 2 + b 3 1 * B)) := by linear_combination hK
      exact pos_of_mul_pos_right this (sq_nonneg V)
  -- the heights of the cap on `012` and of the corner `3` next to the view along `r`
  obtain ⟨t, ht⟩ : ∃ t, t = (β - B) / Z := ⟨_, rfl⟩
  have htZ : t * Z = β - B := by rw [ht, div_mul_cancel₀ _ Z0.ne']
  have t0 : 0 < t := by rw [ht]; exact div_pos (by linarith only [uβ, hBu]) Z0
  have WW : ∀ a : ℝ, D d b 3 1 2 * ⟪a • w - r, x 4 - x 0⟫ =
      V * ((b 3 1 + b 3 2 - d 3) * (a * Z - (β - B)) - b 3 1 * (a * B - (β * A - C)) - b 3 2 * (a - (β * Y - A))) := fun a => by
    have e : D d b 3 1 2 • (x 4 - x 0) = (b 3 1 + b 3 2 - d 3) • w - b 3 1 • (w - l) - b 3 2 • (w - m) := by rw [eW]; module
    rw [← real_inner_smul_right, e]
    simp only [inner_sub_right _ (_ - _) (_ • _), inner_sub_right _ (_ • _) (_ • _), real_inner_smul_right, inner_sub_left, real_inner_smul_left]
    have k1 : ⟪w, w - l⟫ = V * B := by rw [real_inner_comm, zw]
    have k2 : ⟪w, w - m⟫ = V := by rw [real_inner_comm, yw]
    have k3 : ⟪r, w - l⟫ = V * (β * A - C) := by rw [real_inner_comm, zr]
    have k4 : ⟪r, w - m⟫ = V * (β * Y - A) := by rw [real_inner_comm, yr]
    rw [pZ, k1, k2, k3, k4, real_inner_comm w r, wr]; ring
  have Wt : 0 < ⟪t • w - r, x 4 - x 0⟫ := by
    have e : (b 3 1 + b 3 2 - d 3) * (t * Z - (β - B)) - b 3 1 * (t * B - (β * A - C)) - b 3 2 * (t - (β * Y - A)) =
        (Z * (b 3 2 * (β * Y - A) + b 3 1 * (β * A - C)) - (β - B) * (b 3 2 + b 3 1 * B)) / Z := by
      rw [eq_div_iff Z0.ne', ← htZ]; ring
    have k := WW t
    rw [e] at k
    exact pos_of_mul_pos_right (a := D d b 3 1 2) (by rw [k]; exact mul_pos V0' (div_pos K Z0)) D30.le
  have bound : β / d 2 * Z < β - B → 0 < ⟪(β / d 2) • w - r, x 4 - x 0⟫ := fun hn =>
    bound_case F (β := β) (u := u) (τ := τ) (d₁ := d 1) u0 uβ β1 τ0 τ1 hJc d10 V0' pZ wr rr yw zw yr zr er ew (hl ▸ hm ▸ hw ▸ by rw [F.T.ck.eq]) hMz h7c hn
  -- a parameter `a` with `w` below the hub and the cap on `012` above it
  have h0 : 0 < 1 - β := by linarith only [β1]
  have β0 : 0 < β := u0.trans uβ
  obtain ⟨tI, htI⟩ : ∃ tI, tI = d 3 / b 3 1 - (1 - β) := ⟨_, rfl⟩
  have tI0 : 0 < tI := by
    have h1 : 1 - d 3 / b 3 1 ≤ u := by rw [hu]; linarith only [fold]
    linarith only [h1, uβ, htI]
  have ik : d 1 * (d 3 / b 3 1) < b 1 3 := by
    rw [← mul_div_assoc, div_lt_iff₀ I0]; exact F.T.ik
  have eI : b 3 1 * (d 3 / b 3 1) = d 3 := mul_div_cancel₀ _ I0.ne'
  have dbg : d 2 < b 2 1 * β := by rw [eb, mul_comm (b 2 1)]; exact mul_lt_mul_of_pos_right uβ bg0
  have rayw : ∀ y z : ℝ, ⟪x 3 - x 0, ray x y z⟫ = V * (B - Z + y * (Z - 1) + z * Z) := fun y z => by
    rw [← dir_eq_ray, ← hw, hdir, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, c2, c3, plw, pmw, pZ]
    ring
  have endw : ∀ t : ℝ, 0 ≤ ⟪x 3 - x 0, ray x β (1 - β + t)⟫ → β - B ≤ t * Z := fun t h => by
    rw [rayw] at h
    have := nonneg_of_mul_nonneg_right h V0'
    linarith only [this]
  have cellI : d 2 * tI < β → (d 3 - 1) * tI ≤ 1 - β → β - B ≤ tI * Z := fun k1 k2 => by
    have z0 : 1 - β + tI = d 3 / b 3 1 := by rw [htI]; ring
    have sum : β + (1 - β + tI) - 1 = tI := by ring
    exact endw tI (w_level_I hS F hN eD dbg (by rw [z0, eI]) (by rw [z0]; exact ik) (by rw [sum]; exact tI0) (by rw [sum]; exact k1) (by rw [sum]; linarith only [k2]))
  have cellC : ∀ tc : ℝ, (d 3 - 1) * tc = 1 - β → d 2 * tc < β → tc < tI → β - B ≤ tc * Z := fun tc k0 k1 k2 => by
    have c1' : 0 < d 3 - 1 := by
      by_contra h
      have h' : d 3 - 1 = 0 := by linarith only [h, hc]
      rw [h', zero_mul] at k0
      linarith only [k0, h0]
    have tc0 : 0 < tc := pos_of_mul_pos_right (k0 ▸ h0) c1'.le
    have zc : b 3 1 * (1 - β + tc) < d 3 := by
      have := mul_lt_mul_of_pos_left (show 1 - β + tc < d 3 / b 3 1 by linarith only [k2, htI]) I0
      rwa [eI] at this
    have sum : β + (1 - β + tc) - 1 = tc := by ring
    exact endw tc (w_level_C hS F hN β0 eD dbg (by linarith only [c1']) zc (by rw [sum]; exact tc0) (by rw [sum]; exact k1) (by rw [sum]; linear_combination k0))
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = min t (β / d 2) := ⟨_, rfl⟩
  have m00 : 0 < m0 := hm0 ▸ lt_min t0 (div_pos β0 d20)
  have m0t : m0 ≤ t := hm0 ▸ min_le_left _ _
  have m0b : d 2 * m0 ≤ β := by
    have := mul_le_mul_of_nonneg_left (show m0 ≤ β / d 2 from hm0 ▸ min_le_right _ _) d20.le
    rwa [mul_div_cancel₀ _ d20.ne'] at this
  have Wm : 0 < ⟪m0 • w - r, x 4 - x 0⟫ := by
    rcases le_total t (β / d 2) with h | h
    · rw [hm0, min_eq_left h]; exact Wt
    · rcases h.lt_or_eq with h' | h'
      · rw [hm0, min_eq_right h]; exact bound (htZ ▸ mul_lt_mul_of_pos_right h' Z0)
      · rw [hm0, min_eq_right h, h']; exact Wt
  have below : ∀ a : ℝ, a < m0 → a * Z < β - B := fun a h => htZ ▸ mul_lt_mul_of_pos_right (h.trans_le m0t) Z0
  have m0c : m0 ≤ tI ∧ (d 3 - 1) * m0 ≤ 1 - β := by
    have c0 : 0 ≤ d 3 - 1 := by linarith only [hc]
    have less : ∀ a : ℝ, a < m0 → d 2 * a < β ∧ ¬ β - B ≤ a * Z := fun a h =>
      ⟨(mul_lt_mul_of_pos_left h d20).trans_le m0b, not_le.2 (below a h)⟩
    rcases le_or_gt ((d 3 - 1) * tI) (1 - β) with h | h
    · have k : m0 ≤ tI := by
        by_contra hn
        obtain ⟨k1, k2⟩ := less tI (not_le.1 hn)
        exact k2 (cellI k1 h)
      exact ⟨k, (mul_le_mul_of_nonneg_left k c0).trans h⟩
    · have c1' : 0 < d 3 - 1 := pos_of_mul_pos_left (h0.trans h) tI0.le
      obtain ⟨tc, htc⟩ : ∃ tc, tc = (1 - β) / (d 3 - 1) := ⟨_, rfl⟩
      have e : (d 3 - 1) * tc = 1 - β := by rw [htc, mul_div_cancel₀ _ c1'.ne']
      have lt : tc < tI := lt_of_mul_lt_mul_left (e ▸ h) c1'.le
      have k : m0 ≤ tc := by
        by_contra hn
        obtain ⟨k1, k2⟩ := less tc (not_le.1 hn)
        exact k2 (cellC tc e k1 lt)
      exact ⟨k.trans lt.le, e ▸ mul_le_mul_of_nonneg_left k c0⟩
  obtain ⟨a, a0, am, Wa⟩ : ∃ a, 0 < a ∧ a < m0 ∧ 0 < ⟪(a • w - r), x 4 - x 0⟫ := by
    have k : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 0 < m0 - ε ∧ 0 < ⟪((m0 - ε) • w - r), x 4 - x 0⟫ := by
      filter_upwards [pos_right, ev0 (f := fun ε => m0 - ε) (by fun_prop) (by simpa using m00),
        ev0 (f := fun ε => ⟪((m0 - ε) • w - r), x 4 - x 0⟫) (by fun_prop) (by simpa using Wm)] with ε e0 e1 e2
      exact ⟨e0, e1, e2⟩
    obtain ⟨ε, e0, e1, e2⟩ := k.exists
    exact ⟨m0 - ε, e1, by linarith only [e0], e2⟩
  -- unimodality
  have aZ := below a am
  have ab : d 2 * a < β := (mul_lt_mul_of_pos_left am d20).trans_le m0b
  have aI : a < tI := am.trans_le m0c.1
  have ac : (d 3 - 1) * a < 1 - β := by
    rcases (show 0 ≤ d 3 - 1 by linarith only [hc]).lt_or_eq with h | h
    · exact (mul_lt_mul_of_pos_left am h).trans_le m0c.2
    · rw [← h, zero_mul]; exact h0
  have za : b 3 1 * (1 - β + a) < d 3 := by
    have := mul_lt_mul_of_pos_left (show 1 - β + a < d 3 / b 3 1 by linarith only [aI, htI]) I0
    rwa [eI] at this
  obtain ⟨v, hv⟩ : ∃ v, v = a • w - r := ⟨_, rfl⟩
  have ev : ray x β (1 - β + a) = v := by
    rw [← dir_eq_ray, hdir, hv, hr]; module
  have vw : ⟪v, w⟫ = V * (a * Z - (β - B)) := by
    rw [hv, inner_sub_left, real_inner_smul_left, pZ, real_inner_comm w r, wr]; ring
  have N0 : ⟪v, w⟫ < 0 := by rw [vw]; exact mul_neg_of_pos_of_neg V0' (sub_neg.2 aZ)
  have vW : 0 < ⟪v, x 4 - x 0⟫ := hv ▸ Wa
  have vv : 0 < ⟪v, v⟫ := ne_of v (by
    rw [hv, inner_sub_right, real_inner_smul_right, ew, er]; norm_num)
  exact last_view hS F hN β0 β1 eD dbg a0 ab za ac hcI hl hm hw hr hv ev N0 vW vv

/-- Both theorems, with the numbers `d`, `b` of a frame. The hypotheses `hcase` and `hM` are only needed if the determinant test can fail. -/
theorem of_frame (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 < d 1) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2) (hc : 1 ≤ d 3) (d11 : 1 < d 1)
    (hcase : (d 1 - b 1 3) * b 3 1 + d 1 * b 3 2 ≤ b 3 1 → b 2 1 ≤ d 1 * (b 2 1 - d 2 + b 2 3) ∧
      (1 ≤ b 1 2 ∨ d 3 * b 1 2 * (1 + b 1 3 - d 1) * (d 2 * b 3 1 + (d 2 - b 2 3) * b 3 2) ≤ d 2 * b 3 1 * b 3 2 * (b 1 2 + b 1 3 - d 1)))
    (hM : (d 1 - b 1 3) * b 3 1 + d 1 * b 3 2 ≤ b 3 1 → ⟪x 6 - x 0, x 4 - x 2⟫ ≤ 0) : IsLocallyRupert (univ.image x) :=
  of_either hS F h12 h13 h23 hb hc d11 (.inl ⟨hcase, hM⟩)

/-- A positive determinant is enough. -/
theorem of_determinant (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 < d 1) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2) (hc : 1 ≤ d 3) (d11 : 1 < d 1)
    (hK : ⟪x 3 - x 0, (b 1 2 / d 1) • (x 3 - x 2) - (x 3 - x 1)⟫ * ⟪x 3 - x 0, b 3 2 • (x 3 - x 2) + b 3 1 • (x 3 - x 1)⟫ <
      ⟪x 3 - x 0, x 3 - x 0⟫ * ⟪(b 1 2 / d 1) • (x 3 - x 2) - (x 3 - x 1), b 3 2 • (x 3 - x 2) + b 3 1 • (x 3 - x 1)⟫) : IsLocallyRupert (univ.image x) :=
  of_either hS F h12 h13 h23 hb hc d11 (.inr hK)

theorem _root_.MinimalityExtra.tricappedWithCapNotBeyondTheMiddleCornerIsLocallyRupert : TricappedWithCapNotBeyondTheMiddleCornerIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h13 h23 hb hc hσ h9 hM
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  have d11 : 1 < d 1 := by
    by_contra h
    have h1 := mul_lt_mul_of_pos_left h23 F.T.ci.d0
    have h2 : d 2 < b 2 1 := by
      have k := mul_lt_mul_of_pos_left h12 F.T.cj.b0
      have := F.T.ij
      exact lt_of_mul_lt_mul_right (by linarith only [this, k]) F.T.ci.d0.le
    have h3 := mul_le_mul_of_nonneg_right (not_lt.1 h) (show 0 ≤ b 2 1 - d 2 + b 2 3 by linarith only [h2, F.T.cj.b1])
    linarith only [h3, h23, hσ]
  exact of_frame hS F h12 h13 h23 hb hc d11 (fun _ => ⟨hσ, h9⟩) (fun _ => hM)

theorem _root_.MinimalityExtra.tricappedWithSteepCapIsLocallyRupert : TricappedWithSteepCapIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h13 h23 d11 hb hc h7
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact of_frame hS F h12 h13 h23 hb hc d11 (fun h => absurd h7 (not_lt.2 h)) (fun h => absurd h7 (not_lt.2 h))

/-- The third condition of `TricappedWithCapNotBeyondTheMiddleCornerIsLocallyRupert` follows from `b₃₂ ≤ d₁ d₃`. -/
theorem third_of_le (F : Frame x d b e f g) (h12 : b 1 2 < d 1) (h23 : b 2 3 < d 2) (h : b 3 2 ≤ d 1 * d 3) : b 2 1 ≤ d 1 * (b 2 1 - d 2 + b 2 3) := by
  have h2 : d 2 < b 2 1 := by
    have k := mul_lt_mul_of_pos_left h12 F.T.cj.b0
    have := F.T.ij
    exact lt_of_mul_lt_mul_right (by linarith only [this, k]) F.T.ci.d0.le
  have h3 : d 2 < d 1 * b 2 3 := by
    have k := mul_le_mul_of_nonneg_right h F.T.cj.b1.le
    have := F.T.jk
    exact lt_of_mul_lt_mul_left (a := d 3) (by linarith only [this, k]) F.T.ck.d0.le
  have d11 : 1 < d 1 := by
    have k := mul_lt_mul_of_pos_left h23 F.T.ci.d0
    by_contra hn
    have := mul_le_mul_of_nonneg_right (not_lt.1 hn) F.T.cj.d0.le
    linarith only [this, k, h3]
  have h4 := mul_le_mul_of_nonneg_right d11.le (sub_nonneg.2 h2.le)
  linarith only [h3, h4]

/-- `TricappedWithCapNotBeyondTheMiddleCornerIsLocallyRupert` contains the case `b₃₂ < b₁₂`, without further conditions on `b₂₁` and `b₁₂`. -/
theorem of_lt (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) (hS : Solid x) (c1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (c2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (c3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁) (h23 : b₂₃ < d₂) (hb : 1 ≤ d₂) (hc : 1 ≤ d₃) (hJD : b₃₂ < b₁₂) (hM : ⟪x 6 - x 0, x 4 - x 2⟫ ≤ 0) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  have n1 := numbers F.T c1
  have n2 := numbers F.T.rot.swap c2
  have n3 := numbers F.T.rot c3
  have k2 : d₃ < b₃₂ * b₂₃ / d₂ := by
    obtain ⟨rfl, rfl, rfl⟩ := n1
    obtain ⟨rfl, rfl, rfl⟩ := n2
    obtain ⟨rfl, rfl, rfl⟩ := n3
    rw [lt_div_iff₀ F.T.cj.d0]; linarith only [F.T.jk]
  have k3 : b₂₁ ≤ d₁ * (b₂₁ - d₂ + b₂₃) ∧ 1 ≤ b₁₂ := by
    obtain ⟨rfl, rfl, rfl⟩ := n1
    obtain ⟨rfl, rfl, rfl⟩ := n2
    obtain ⟨rfl, rfl, rfl⟩ := n3
    have J0 := F.T.ck.b1
    have d11 : (1:ℝ) ≤ d 1 := by
      have : b 3 2 * b 2 3 / d 2 ≤ b 3 2 := by
        rw [div_le_iff₀ F.T.cj.d0]; exact mul_le_mul_of_nonneg_left h23.le J0.le
      linarith only [this, k2, hc, hJD, h12]
    refine ⟨third_of_le F h12 h23 ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hc (zero_le_one.trans d11)
      linarith only [this, hJD, h12]
    · have : b 3 2 * b 2 3 / d 2 ≤ b 3 2 := by
        rw [div_le_iff₀ F.T.cj.d0]; exact mul_le_mul_of_nonneg_left h23.le J0.le
      linarith only [this, k2, hc, hJD]
  exact tricappedWithCapNotBeyondTheMiddleCornerIsLocallyRupert x _ _ _ _ _ _ _ _ _ hS c1 c2 c3 h12 h13 h23 hb hc k3.1 (Or.inl k3.2) hM

/-! ### An example -/

/-- An example for `TricappedWithCapNotBeyondTheMiddleCornerIsLocallyRupert`, with `b₁₂ < b₃₂`. -/
noncomputable def exT : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 0, 3], !₂[1, 2 / 3, -1 / 2], !₂[-1 / 3, 1, 3], !₂[2 / 5, -2 / 5, 3 / 5]]

theorem exT_solid : Solid exT := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exT j⟫ = ⟪!₂[a, c, e], exT i⟫) ∧
      (j ∉ t → ⟪!₂[a, c, e], exT j⟫ < ⟪!₂[a, c, e], exT i⟫)) →
      ∃ m, IsOuterNormal exT t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-3) (-4) ?_
  on_goal 2 => refine key _ 0 (-3) (-2) ?_
  on_goal 3 => refine key _ (-3) 3 (-2) ?_
  on_goal 4 => refine key _ (-9) 9 (-4) ?_
  on_goal 5 => refine key _ (-3) (-1) 0 ?_
  on_goal 6 => refine key _ (-1) (-1) 0 ?_
  on_goal 7 => refine key _ 3 0 1 ?_
  on_goal 8 => refine key _ 2 0 0 ?_
  on_goal 9 => refine key _ 3 (-3) 1 ?_
  on_goal 10 => refine key _ 9 3 4 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exT, inner3] <;> norm_num)

theorem exT_numbers : IsCapWithNumbers exT 1 2 3 5 4 3 3 ∧ IsCapWithNumbers exT 2 1 3 6 1 2 (1 / 2) ∧ IsCapWithNumbers exT 3 1 2 4 1 2 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exT]

theorem exT_isLocallyRupert : IsLocallyRupert (univ.image exT) := by
  obtain ⟨n1, n2, n3⟩ := exT_numbers
  refine tricappedWithCapNotBeyondTheMiddleCornerIsLocallyRupert exT _ _ _ _ _ _ _ _ _ exT_solid n1 n2 n3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) ?_
  simp only [inner3]; norm_num [exT]

/-- An example for `TricappedWithSteepCapIsLocallyRupert`: `exT` stretched by `2` in the second coordinate. The cap `4` is higher than the corner `2` in the direction to the cap `6`. -/
noncomputable def exS : Fin 7 → ℝ³ := fun i => !₂[exT i 0, 2 * exT i 1, exT i 2]

theorem exS_solid : Solid exS := fun t ht => by
  obtain ⟨m, hm⟩ := exT_solid t ht
  have e : ∀ j, ⟪!₂[2 * m 0, m 1, 2 * m 2], exS j⟫ = 2 * ⟪m, exT j⟫ := fun j => by
    simp [exS, PiLp.inner_apply, Fin.sum_univ_three]; ring
  refine ⟨!₂[2 * m 0, m 1, 2 * m 2], fun i hi j => ?_⟩
  obtain ⟨h1, h2⟩ := hm i hi j
  rw [e, e]
  exact ⟨fun h => by rw [h1 h], fun h => mul_lt_mul_of_pos_left (h2 h) two_pos⟩

theorem exS_numbers : IsCapWithNumbers exS 1 2 3 5 4 3 3 ∧ IsCapWithNumbers exS 2 1 3 6 1 2 (1 / 2) ∧ IsCapWithNumbers exS 3 1 2 4 1 2 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exS, exT]

theorem exS_not_below : 0 < ⟪exS 6 - exS 0, exS 4 - exS 2⟫ := by
  simp only [inner3]; norm_num [exS, exT]

theorem exS_isLocallyRupert : IsLocallyRupert (univ.image exS) := by
  obtain ⟨n1, n2, n3⟩ := exS_numbers
  exact tricappedWithSteepCapIsLocallyRupert exS _ _ _ _ _ _ _ _ _ exS_solid n1 n2 n3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The hypotheses of `of_determinant` can be satisfied. -/
example : IsLocallyRupert (univ.image exS) := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame exS_solid
  obtain ⟨n1, n2, n3⟩ := exS_numbers
  obtain ⟨e1, e2, e3⟩ := numbers F.T n1
  obtain ⟨e4, e5, e6⟩ := numbers F.T.rot.swap n2
  obtain ⟨e7, e8, e9⟩ := numbers F.T.rot n3
  refine of_determinant exS_solid F ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [← e1, ← e2, ← e3, ← e4, ← e6, ← e7, ← e8, ← e9]
  all_goals try simp only [inner3]
  all_goals norm_num [exS, exT]

end Minimality.CapNotBeyondTheMiddleCorner
