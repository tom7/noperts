module

public import MinimalityExtra.TricappedMiddleRange.CaseThreeReduction
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLargeProduct
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafU1
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafM1
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafM2
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafO1
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafO2
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafO3
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafO4
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafN1
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafN2
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafN3
public import MinimalityExtra.TricappedMiddleRange.CaseThreeLeafN4
public import MinimalityExtra.TricappedMiddleRange.CaseThreeEnds

/-!
The three remaining statements of case S3 (`x ≤ 1`, `c * β < 1`), and S3 itself. For
`c * β ≥ 1`, S3 is `S3_large`; for `c * β < 1`, the inequality `rW ≥ 0` is moved along `Y` to the two ends
`Y = m` and `Y = min x 1`, with the same multipliers at both ends.

The multipliers at both ends of `Y` are `mu = (H + c) x` and, for `c ≥ H`, `lam = (x + 3 Z / 4) H + w`;
for `H ≥ c`, `lam = 0` or `lam = (x + Z) H + w` according to the sign of `rb` at the upper end.
-/

@[expose] public section

namespace MinimalityExtra.TricappedMiddleRange.CaseThree

open PosCert PosCert.PE

/-- `c ≥ H`: one pair of multipliers, whatever the sign of `rb`. -/
theorem low_ch {m H β c Z w x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 < H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w) (hmx : m ≤ x) (hcb : c * β < 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (hq : L * m = L * A - Z * D) (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m)
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gDm : 0 ≤ rD A V i β H c Z w m)
    (gx : x ≤ 1)
    (gD : rD A V i β H c Z w x < 0) (gch : 0 ≤ c - H) :
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ rW x t A V k U B β H c Z w m 0 - lam * rb x t A L V k H c Z 0 - mu * rD A V i β H c Z w x
      ∧ 0 ≤ rW x t A V k U B β H c Z w m (x - m) - lam * rb x t A L V k H c Z (x - m) - mu * rD A V i β H c Z w m := by
  have x0 : 0 ≤ x := hm.trans hmx
  have e0 : x - 0 = x := by ring
  have em : x - (x - m) = m := by ring
  have z0 : (0 : ℝ) = 1 - 1 := by norm_num
  have a1 := Su5 (δ := x - m) (p := 0) hm hH.le hβ hc.le hZ.le hw hcb.le (by linarith) z0 (by ring) eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [e0]; linarith)
    (by have : L * (x - m - 0) - Z * D + L * (0 + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - 0) - L * (0 + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH gs (by rw [e0]; linarith) gDm gch
  have a2 := Sm5 (p := x - m) hm hH.le hβ hc.le hZ.le hw hcb.le (by linarith) (by ring) eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [em]; linarith)
    (by have : L * (x - m - (x - m)) - Z * D + L * (x - m + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - (x - m)) - L * (x - m + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH gs (by linarith) (by rw [em]; exact gDm) (by linarith) gch
  rw [e0] at a1
  rw [em] at a2
  exact ⟨(x + 3 / 4 * Z) * H + w, (H + c) * x, by positivity, by positivity, by linarith, by linarith⟩

/-- `H ≥ c`, `rb ≥ 0` at the upper end. -/
theorem low_hc_pos {m H β c Z w x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 < H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w) (hmx : m ≤ x) (hcb : c * β < 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (hq : L * m = L * A - Z * D) (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m)
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gDm : 0 ≤ rD A V i β H c Z w m)
    (gx : x ≤ 1)
    (gb : 0 ≤ rb x t A L V k H c Z 0)
    (gD : rD A V i β H c Z w x < 0) (ghc : 0 ≤ H - c) (h1 : w ≤ β → β ≤ 1) :
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ rW x t A V k U B β H c Z w m 0 - lam * rb x t A L V k H c Z 0 - mu * rD A V i β H c Z w x
      ∧ 0 ≤ rW x t A V k U B β H c Z w m (x - m) - lam * rb x t A L V k H c Z (x - m) - mu * rD A V i β H c Z w m := by
  have x0 : 0 ≤ x := hm.trans hmx
  have e0 : x - 0 = x := by ring
  have em : x - (x - m) = m := by ring
  have z0 : (0 : ℝ) = 1 - 1 := by norm_num
  have a1 := Su3 (δ := x - m) (p := 0) hm hH.le hβ hc.le hZ.le hw hcb.le (by linarith) z0 (by ring) eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [e0]; linarith)
    (by have : L * (x - m - 0) - Z * D + L * (0 + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - 0) - L * (0 + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH gs (by rw [e0]; linarith) gDm gb ghc h1
  have a2 := Sm3 (p := x - m) (q := 0) hm hH.le hβ hc.le hZ.le hw hcb.le (by linarith) (by ring) z0 eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [em]; linarith)
    (by have : L * (x - m - (x - m)) - Z * D + L * (x - m + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - (x - m)) - L * (x - m + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH gs (by linarith) (by rw [em]; exact gDm) (by linarith) gb ghc h1
  rw [e0] at a1
  rw [em] at a2
  exact ⟨0, (H + c) * x, by positivity, by positivity, by linarith, by linarith⟩

/-- `H ≥ c`, `rb < 0` at the upper end. -/
theorem low_hc_neg {m H β c Z w x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 < H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w) (hmx : m ≤ x) (hcb : c * β < 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (hq : L * m = L * A - Z * D) (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m)
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gDm : 0 ≤ rD A V i β H c Z w m)
    (gx : x ≤ 1)
    (gb : rb x t A L V k H c Z 0 < 0) (gbm : 0 ≤ rb x t A L V k H c Z (x - m))
    (gD : rD A V i β H c Z w x < 0) (ghc : 0 ≤ H - c) (h1 : w ≤ β → β ≤ 1) :
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ rW x t A V k U B β H c Z w m 0 - lam * rb x t A L V k H c Z 0 - mu * rD A V i β H c Z w x
      ∧ 0 ≤ rW x t A V k U B β H c Z w m (x - m) - lam * rb x t A L V k H c Z (x - m) - mu * rD A V i β H c Z w m := by
  have x0 : 0 ≤ x := hm.trans hmx
  have e0 : x - 0 = x := by ring
  have em : x - (x - m) = m := by ring
  have z0 : (0 : ℝ) = 1 - 1 := by norm_num
  have a1 := Su4 (δ := x - m) (p := 0) hm hH.le hβ hc.le hZ.le hw hcb.le (by linarith) z0 (by ring) eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [e0]; linarith)
    (by have : L * (x - m - 0) - Z * D + L * (0 + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - 0) - L * (0 + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH gs (by rw [e0]; linarith) gDm (by linarith) gbm ghc h1
  have a2 := Sm4 (p := x - m) (q := 0) hm hH.le hβ hc.le hZ.le hw hcb.le (by linarith) (by ring) z0 eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [em]; linarith)
    (by have : L * (x - m - (x - m)) - Z * D + L * (x - m + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - (x - m)) - L * (x - m + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH gs (by linarith) (by rw [em]; exact gDm) (by linarith) (by linarith) ghc h1
  rw [e0] at a1
  rw [em] at a2
  exact ⟨(x + Z) * H + w, (H + c) * x, by positivity, by positivity, by linarith, by linarith⟩

/-- `H ≥ c`, `β ≥ 1`, `w ≤ β`, `rb ≥ 0` at the upper end. -/
theorem low_b1_pos {m H β c Z w x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 < H) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w) (hmx : m ≤ x) (hcb : c * β < 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (hq : L * m = L * A - Z * D) (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m)
    (glH : 0 ≤ c * i - w - H) (gDm : 0 ≤ rD A V i β H c Z w m)
    (gx : x ≤ 1)
    (gb : 0 ≤ rb x t A L V k H c Z 0)
    (ghc : 0 ≤ H - c) (gb1 : 0 ≤ β - 1) (hwβ : w ≤ β) :
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ rW x t A V k U B β H c Z w m 0 - lam * rb x t A L V k H c Z 0 - mu * rD A V i β H c Z w x
      ∧ 0 ≤ rW x t A V k U B β H c Z w m (x - m) - lam * rb x t A L V k H c Z (x - m) - mu * rD A V i β H c Z w m := by
  have x0 : 0 ≤ x := hm.trans hmx
  have e0 : x - 0 = x := by ring
  have em : x - (x - m) = m := by ring
  have z0 : (0 : ℝ) = 1 - 1 := by norm_num
  have a1 := Su6 (δ := x - m) (p := 0) hm hH.le hc.le hZ.le hw hcb.le (by linarith) z0 (by ring) eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [e0]; linarith)
    (by have : L * (x - m - 0) - Z * D + L * (0 + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - 0) - L * (0 + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH gDm gb ghc gb1 hwβ
  have a2 := Sm6 (p := x - m) hm hH.le hc.le hZ.le hw hcb.le (by linarith) (by ring) eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [em]; linarith)
    (by have : L * (x - m - (x - m)) - Z * D + L * (x - m + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - (x - m)) - L * (x - m + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH ghc gb1 hwβ
  exact ⟨0, 0, by positivity, le_rfl, by linarith, by linarith⟩

/-- `H ≥ c`, `β ≥ 1`, `w ≤ β`, `rb < 0` at the upper end. -/
theorem low_b1_neg {m H β c Z w x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 < H) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w) (hmx : m ≤ x) (hcb : c * β < 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (hq : L * m = L * A - Z * D) (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m)
    (glH : 0 ≤ c * i - w - H) (gDm : 0 ≤ rD A V i β H c Z w m)
    (gx : x ≤ 1)
    (gb : rb x t A L V k H c Z 0 < 0) (gbm : 0 ≤ rb x t A L V k H c Z (x - m))
    (gD : rD A V i β H c Z w x < 0) (ghc : 0 ≤ H - c) (gb1 : 0 ≤ β - 1) (hwβ : w ≤ β) :
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ rW x t A V k U B β H c Z w m 0 - lam * rb x t A L V k H c Z 0 - mu * rD A V i β H c Z w x
      ∧ 0 ≤ rW x t A V k U B β H c Z w m (x - m) - lam * rb x t A L V k H c Z (x - m) - mu * rD A V i β H c Z w m := by
  have x0 : 0 ≤ x := hm.trans hmx
  have e0 : x - 0 = x := by ring
  have em : x - (x - m) = m := by ring
  have z0 : (0 : ℝ) = 1 - 1 := by norm_num
  have a1 := Su7 (δ := x - m) (p := 0) hm hH.le hc.le hZ.le hw hcb.le (by linarith) z0 (by ring) eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [e0]; linarith)
    (by have : L * (x - m - 0) - Z * D + L * (0 + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - 0) - L * (0 + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH (by rw [e0]; linarith) gDm (by linarith) gbm ghc gb1 hwβ
  have a2 := Sm7 (p := x - m) (q := 0) hm hH.le hc.le hZ.le hw hcb.le (by linarith) (by ring) z0 eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [em]; linarith)
    (by have : L * (x - m - (x - m)) - Z * D + L * (x - m + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - (x - m)) - L * (x - m + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH (by linarith) (by linarith) ghc gb1 hwβ
  exact ⟨(x + Z) * H + w, 0, by positivity, le_rfl, by linarith, by linarith⟩

/-- If both `b`s are negative, a large multiplier serves both. -/
theorem lam_of_neg {W0 W1 b0 b1 : ℝ} (h0 : b0 < 0) (h1 : b1 < 0) :
    ∃ lam : ℝ, 0 ≤ lam ∧ 0 ≤ W0 - lam * b0 ∧ 0 ≤ W1 - lam * b1 := by
  refine ⟨max 0 (max (W0 / b0) (W1 / b1)), le_max_left _ _, ?_, ?_⟩
  · have h : W0 / b0 ≤ max 0 (max (W0 / b0) (W1 / b1)) := (le_max_left _ _).trans (le_max_right _ _)
    have := (div_le_iff_of_neg h0).1 h
    linarith
  · have h : W1 / b1 ≤ max 0 (max (W0 / b0) (W1 / b1)) := (le_max_right _ _).trans (le_max_right _ _)
    have := (div_le_iff_of_neg h1).1 h
    linarith

theorem low3s {m H β c Z w x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 < H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w) (hmx : m ≤ x) (hcb : c * β < 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (hq : L * m = L * A - Z * D) (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m)
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gDm : 0 ≤ rD A V i β H c Z w m)
    (gx : x ≤ 1) (gb : 0 ≤ rb x t A L V k H c Z 0) (gD : rD A V i β H c Z w x < 0) :
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ rW x t A V k U B β H c Z w m 0 - lam * rb x t A L V k H c Z 0 - mu * rD A V i β H c Z w x
      ∧ 0 ≤ rW x t A V k U B β H c Z w m (x - m) - lam * rb x t A L V k H c Z (x - m) - mu * rD A V i β H c Z w m := by
  rcases le_total H c with h | h
  · exact low_ch hm hH hβ hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gs gDm gx gD (by linarith)
  · by_cases h1w : w ≤ β → β ≤ 1
    · exact low_hc_pos hm hH hβ hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gs gDm gx gb gD (by linarith) h1w
    · obtain ⟨hw1, hw2⟩ := Classical.not_imp.1 h1w
      exact low_b1_pos hm hH hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gDm gx gb (by linarith) (by linarith) hw1

theorem low4s {m H β c Z w x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 < H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w) (hmx : m ≤ x) (hcb : c * β < 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (hq : L * m = L * A - Z * D) (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m)
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gDm : 0 ≤ rD A V i β H c Z w m)
    (gx : x ≤ 1) (gb : rb x t A L V k H c Z 0 < 0) (gD : rD A V i β H c Z w x < 0) :
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ rW x t A V k U B β H c Z w m 0 - lam * rb x t A L V k H c Z 0 - mu * rD A V i β H c Z w x
      ∧ 0 ≤ rW x t A V k U B β H c Z w m (x - m) - lam * rb x t A L V k H c Z (x - m) - mu * rD A V i β H c Z w m := by
  rcases le_total H c with h | h
  · exact low_ch hm hH hβ hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gs gDm gx gD (by linarith)
  rcases lt_or_ge (rb x t A L V k H c Z (x - m)) 0 with hbm | hbm
  · obtain ⟨lam, l0, l1, l2⟩ := lam_of_neg (W0 := rW x t A V k U B β H c Z w m 0) (W1 := rW x t A V k U B β H c Z w m (x - m)) gb hbm
    exact ⟨lam, 0, l0, le_rfl, by linarith, by linarith⟩
  · by_cases h1w : w ≤ β → β ≤ 1
    · exact low_hc_neg hm hH hβ hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gs gDm gx gb hbm gD (by linarith) h1w
    · obtain ⟨hw1, hw2⟩ := Classical.not_imp.1 h1w
      exact low_b1_neg hm hH hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gDm gx gb hbm gD (by linarith) (by linarith) hw1

/-- `rW ≥ 0` for `c * β < 1`, from the leaves at the two ends of `Y`. -/
theorem rW_nonneg {x p m H β c Z w B i U k V t A L D : ℝ}
    (hp : 0 ≤ p) (hm : 0 < m) (hH : 0 < H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w)
    (hcb : c * β < 1) (hx : 0 < x) (hY1 : x - p ≤ 1) (hδ : 0 ≤ x - m - p)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (hq : L * m = L * A - Z * D)
    (h3 : 0 ≤ 1 + β - t * U - m) (hs : 0 ≤ i * Z - A * (w - β)) (hl : 0 ≤ c * i - w - H)
    (hb : 0 ≤ rb x t A L V k H c Z p) (hD : 0 ≤ rD A V i β H c Z w (x - p)) :
    0 ≤ rW x t A V k U B β H c Z w m p := by
  have V0 : 0 < V := by rw [eV]; positivity
  have t0 : 0 < t := by rw [et]; positivity
  have A0 : 0 < A := by rw [eA]; positivity
  have U0 : 0 < U := by rw [eU]; positivity
  have K0 : 0 ≤ A + Z := by positivity
  have d0 : 0 ≤ 1 - c := by linarith
  have j0 : 0 ≤ 1 - c * t := by
    have h : 0 ≤ (1 + β) * (1 - c * t) := by
      have h' : t * U = (1 + β) * (c * t) := by rw [eU]; ring
      rw [h'] at h3; linarith
    exact nonneg_of_mul_nonneg_right h (by positivity)
  have m1 : m ≤ 1 := by linarith
  have q1 : ∀ p', 0 ≤ L * (x - m - p') - Z * D + L * (p' + t * H) := by
    intro p'
    have : L * (x - m - p') - Z * D + L * (p' + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
    rw [this, hq]; simp
  have q2 : ∀ p', 0 ≤ Z * D - L * (x - m - p') - L * (p' + t * H) := by
    intro p'
    have : Z * D - L * (x - m - p') - L * (p' + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
    rw [this, hq]; simp
  obtain ⟨n, hn⟩ : ∃ n, n = x - m := ⟨_, rfl⟩
  have en : x = m + n := by linarith
  have n0 : 0 ≤ n := by linarith
  have pn : p ≤ n := by linarith
  have En : 0 ≤ 1 - (x - n) := by linarith
  have z0 : (0 : ℝ) = 1 - 1 := by norm_num
  have em : m = 1 - (1 - m) := by ring
  have ex1 : x = 1 + (x - 1) := by ring
  have m1' : 0 ≤ 1 - m := by linarith
  have la0 : 0 ≤ (x + Z) * H + w := by positivity
  have xn : x - n = m := by linarith
  have nn : x - m = n := by linarith
  have x0' : x - 0 = x := by ring
  have x1' : x - (x - 1) = 1 := by ring
  have Dn : 0 ≤ rD A V i β H c Z w (x - n) :=
    hD.trans (rD_anti hH.le hβ hc.le hc1.le hw eB ei (by linarith) (by linarith))
  have Dm : 0 ≤ rD A V i β H c Z w m := by rwa [xn] at Dn
  have two : ∀ {f : ℝ}, f < 0 → 0 ≤ 1 - 1 - f := by intro f h; linarith
  have fin : ∀ {lam mu : ℝ}, 0 ≤ lam → 0 ≤ mu →
      0 ≤ rW x t A V k U B β H c Z w m p - lam * rb x t A L V k H c Z p - mu * rD A V i β H c Z w (x - p) →
      0 ≤ rW x t A V k U B β H c Z w m p := by
    intro lam mu h1 h2 h
    have a1 := mul_nonneg h1 hb
    have a2 := mul_nonneg h2 hD
    linarith
  have C : ∀ {u lam mu : ℝ}, u ≤ p → 0 ≤ lam → 0 ≤ mu →
      0 ≤ rW x t A V k U B β H c Z w m u - lam * rb x t A L V k H c Z u - mu * rD A V i β H c Z w (x - u) →
      0 ≤ rW x t A V k U B β H c Z w m n - lam * rb x t A L V k H c Z n - mu * rD A V i β H c Z w (x - n) →
      0 ≤ rW x t A V k U B β H c Z w m p := by
    intro u lam mu hu h1 h2 h3 h4
    exact fin h1 h2 (comb_nonneg hH.le hβ hc.le hc1.le K0 h1 et eA eB eU hu pn h3 h4)
  rcases le_total x 1 with hx1 | hx1
  · have E0 : 0 ≤ 1 - (x - 0) := by linarith
    have X0 : 0 ≤ 1 - x := by linarith
    rcases lt_or_ge (rD A V i β H c Z w x) 0 with hDx | hDx <;>
      rcases lt_or_ge (rb x t A L V k H c Z 0) 0 with hbx | hbx
    · obtain ⟨lam, mu, h1, h2, h3', h4'⟩ := low4s hm.le hH hβ hc hc1 hZ hw (by linarith) hcb eB ei eU ek eV et eA eL eD hq j0 h3
        hl hs Dm hx1 hbx hDx
      exact C hp h1 h2 (by rw [x0']; exact h3') (by rw [xn, ← nn]; exact h4')
    · obtain ⟨lam, mu, h1, h2, h3', h4'⟩ := low3s hm.le hH hβ hc hc1 hZ hw (by linarith) hcb eB ei eU ek eV et eA eL eD hq j0 h3
        hl hs Dm hx1 hbx hDx
      exact C hp h1 h2 (by rw [x0']; exact h3') (by rw [xn, ← nn]; exact h4')
    · have bn : 0 ≤ rb x t A L V k H c Z n := rb_upper hH.le hc1.le K0 eA hp pn hbx hb
      have a1 := Su2 hm.le hH.le hβ hc.le hZ.le hw hcb.le n0 z0 en eB ei eU ek eV et eA eL eD j0 h3 d0 E0 (q1 _) (q2 _)
        hl hs (by rw [x0']; exact hDx) (two hbx) (by rw [nn]; exact bn)
      have a2 := M2 hm.le hH.le hβ hc.le hZ.le hw n0 en z0 eB ei eU ek eV et eA eL eD j0 h3 d0 En (q1 _) (q2 _)
        hl hs X0 Dn hDx (two hbx)
      exact C hp la0 (mu := 0) le_rfl (by linarith) (by linarith)
    · have a1 := U1 hm.le hH.le hβ hc.le hZ.le hw n0 z0 en eB ei eU ek eV et eA eL eD j0 h3 d0 E0 (q1 _) (q2 _)
        hl hs (by rw [x0']; exact hDx) hbx
      have a2 := M1 hm.le hH.le hβ hc.le hZ.le hw n0 en z0 eB ei eU ek eV et eA eL eD j0 h3 d0 En (q1 _) (q2 _)
        hl hs X0 Dn hDx hbx
      exact C hp (lam := 0) (mu := 0) le_rfl le_rfl (by linarith) (by linarith)
  · have E0 : 0 ≤ 1 - (x - (x - 1)) := by linarith
    have X0 : 0 ≤ x - 1 := by linarith
    have hp' : x - 1 ≤ p := by linarith
    rcases lt_or_ge (rD A V i β H c Z w 1) 0 with hDx | hDx <;>
      rcases lt_or_ge (rb x t A L V k H c Z (x - 1)) 0 with hbx | hbx
    · have bn : 0 ≤ rb x t A L V k H c Z n := rb_upper hH.le hc1.le K0 eA hp' pn hbx hb
      have a1 := O4 hm.le hH.le hβ hc.le hZ.le hw m1' X0 em ex1 eB ei eU ek eV et eA eL eD j0 h3 d0 (q1 _) (q2 _)
        hl hs (by rw [x1']; exact two hDx) Dm (two hbx) (by rw [nn]; exact bn)
      have a2 := N4s hm.le hH.le hβ hc.le hZ.le hw n0 hcb en eB ei eU ek eV et eA eL eD j0 h3 d0 En (q1 _) (q2 _)
        hl hs X0 Dn (two hDx) (two hbx)
      exact C hp' la0 (mu := H) hH.le a1 a2
    · have a1 := O3 hm.le hH.le hβ hc.le hZ.le hw m1' X0 em ex1 eB ei eU ek eV et eA eL eD j0 h3 d0 (q1 _) (q2 _)
        hl hs (by rw [x1']; exact two hDx) hbx
      have a2 := N3 hm.le hH.le hβ hc.le hZ.le hw n0 en eB ei eU ek eV et eA eL eD j0 h3 d0 En (q1 _) (q2 _)
        hl hs X0 Dn (two hDx) hbx
      exact C hp' (lam := 0) le_rfl hH.le (by linarith) (by linarith)
    · have bn : 0 ≤ rb x t A L V k H c Z n := rb_upper hH.le hc1.le K0 eA hp' pn hbx hb
      have a1 := O2 hm.le hH.le hβ hc.le hZ.le hw m1' X0 em ex1 eB ei eU ek eV et eA eL eD j0 h3 d0 (q1 _) (q2 _)
        hl hs (by rw [x1']; exact hDx) (two hbx)
      have a2 := N2 hm.le hH.le hβ hc.le hZ.le hw n0 en eB ei eU ek eV et eA eL eD j0 h3 d0 En (q1 _) (q2 _)
        hl hs X0 Dn hDx (two hbx)
      exact C hp' la0 (mu := 0) le_rfl (by linarith) (by linarith)
    · have a1 := O1 hm.le hH.le hβ hc.le hZ.le hw m1' X0 em ex1 eB ei eU ek eV et eA eL eD j0 h3 d0 (q1 _) (q2 _)
        hl hs (by rw [x1']; exact hDx) hbx
      have a2 := N1 hm.le hH.le hβ hc.le hZ.le hw n0 en eB ei eU ek eV et eA eL eD j0 h3 d0 En (q1 _) (q2 _)
        hl hs X0 hbx
      exact C hp' (lam := 0) (mu := 0) le_rfl le_rfl (by linarith) (by linarith)

/-- The third case of the half `vbar < c`. -/
theorem S3 {Y p H β c Z w V d E B i U k x t A I L D l N N₀ R q e δ M₀ F f j₀ σ H₀ Ea K₀ Fb Cb Qb : ℝ}
    (hY : 0 < Y) (hY1 : Y < 1) (hp : 0 ≤ p) (hH : 0 < H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1)
    (hZ : 0 < Z) (hw : 0 ≤ w)
    (eV : V = Z + w) (ed : d = 1 - c) (eE : E = 1 - Y) (eB : B = 1 + H) (ei : i = B + β)
    (eU : U = c * (1 + β)) (ek : k = H + U) (ex : x = Y + p) (et : t = x + V) (eA : A = x + t * H)
    (eI : I = p + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k) (el : l = c * i - w)
    (eN : N = Y + k) (eN₀ : N₀ = d * Y + k) (eR : R = (k * V + d * (x * E + H * p)) / N₀)
    (eq : q = N * R - t * H * Y) (ee : e = t * Y - p) (eδ : δ = Z * D / L - I) (eM₀ : M₀ = Y - δ)
    (eF : F = q + A * (Y + H + c * R) + H * c * R) (ef : f = A * E + L * c * R - q)
    (ej₀ : j₀ = B + c * β) (eσ : σ = j₀ / c - V)
    (eH₀ : H₀ = t * B * (1 + β - Y) + t * U * (β - V) + B * p - q)
    (eEa : Ea = (A + Z) * (N + c * H) - c * A * (B + w))
    (eK₀ : K₀ = A + Z) (eFb : Fb = (c * i * V - d * H * Y) * K₀ + d * B * A * Z)
    (eCb : Cb = c * i * K₀ + d * A * (B + w))
    (eQb : Qb = (H * d * (i + A) * w - l * (i * Y - H * A)) * Cb - (l * (1 + β) + H * d * i) * Fb
      + H * d * A * (B * A * (c * i) + (B + w) * (c * i * V - d * H * Y + d * B * A)))
    (hHl : H ≤ l) (hd : 0 ≤ Qb) (hδ : 0 ≤ δ) (hM₀ : 0 < M₀) (h3 : M₀ + t * U ≤ 1 + β)
    (hr : A * (B + w) ≤ i * (A + Z))
    (hb : 0 ≤ A * f - Z * F)
    (h7 : M₀ * (q + H₀ - σ * δ) ≤ A * U * e) :
    0 < Ea ∧ N * (A * f - Z * F) ≤ Ea * (H₀ - σ * δ) := by
  by_cases hcb : 1 ≤ c * β
  · exact MinimalityExtra.TricappedMiddleRange.CaseThreeLarge.S3_large hY hY1.le hp hH.le hc.le hc1.le hZ.le hw eV ed eE eB eU ek ex et eA eI eL eD eN
      eN₀ eR eq eδ eM₀ eF ef ej₀ eσ eH₀ eEa hM₀.le h3 hcb
  have hcb' : c * β < 1 := not_le.mp hcb
  have V0 : 0 < V := by rw [eV]; positivity
  have d0 : 0 < d := by rw [ed]; linarith
  have B0 : 0 < B := by rw [eB]; positivity
  have U0 : 0 < U := by rw [eU]; positivity
  have k0 : 0 < k := by rw [ek]; positivity
  have x0 : 0 < x := by rw [ex]; positivity
  have t0 : 0 < t := by rw [et]; positivity
  have A0 : 0 < A := by rw [eA]; positivity
  have L0 : 0 < L := by rw [eL]; positivity
  have N0 : 0 < N₀ := by rw [eN₀]; positivity
  have hEa : 0 < Ea := by
    have h : Ea = (A + Z) * (Y + H) + c * (i * (A + Z) - A * (B + w)) := by
      rw [eEa, eN, ek, eU, ei, eB]; ring
    have h1 : 0 ≤ c * (i * (A + Z) - A * (B + w)) := mul_nonneg hc.le (by linarith)
    rw [h]; positivity
  refine ⟨hEa, ?_⟩
  have Lδ : L * δ = Z * D - L * I := by rw [eδ]; field_simp
  have hR : N₀ * R = k * V + d * (x * E + H * p) := by rw [eR]; field_simp
  have xY : x - p = Y := by rw [ex]; ring
  have hD : x - M₀ - p = δ := by rw [ex, eM₀]; ring
  have rb0 : rb x t A L V k H c Z p = N₀ * (A * f - Z * F) := by
    unfold rb
    rw [xY, ← ed, ← eE, ← eN₀, ← hR, ← eN, eF, ef, eq]; ring
  have hcσ : c * σ = B + c * β - c * V := by rw [eσ, ej₀]; field_simp
  have rW0 : rW x t A V k U B β H c Z w M₀ p = c * (H * (Ea * (H₀ - σ * δ) - N * (A * f - Z * F))
      + w * (M₀ * (q + H₀ - σ * δ) - A * U * e)) := by
    unfold rW
    have h1 : c * (t * B * (1 - Y + β) + t * U * (β - V) + B * p) - (B + c * β - c * V) * δ
        = c * (q + H₀ - σ * δ) := by rw [← hcσ, eH₀]; ring
    rw [xY, hD, h1, ← eN, ← eEa, ← eE, ← ee]
    have h2 : Ea * q + N * (A * f - Z * F)
        = N * A * (A * E - Z * (Y + H)) + c * t * H * Y * (A * (1 + w) - Z * H) := by
      rw [eF, ef, eq, eEa, eL, eV, eB]; ring
    linear_combination (c * H) * h2
  have hW : 0 ≤ rW x t A V k U B β H c Z w M₀ p := by
    have hYA : Y ≤ A := by
      have : A = Y + p + t * H := by rw [eA, ex]
      have : 0 ≤ t * H := by positivity
      linarith
    refine rW_nonneg (L := L) (D := D) (i := i) hp hM₀ hH hβ hc hc1 hZ hw hcb' x0 (by linarith) (by rw [hD]; exact hδ)
      eB ei eU ek eV et eA eL eD ?_ (by linarith) ?_ (by linarith) (by rw [rb0]; positivity)
      (by rw [xY]; exact rD_nonneg hY hYA hH hβ hc hc1 hZ hw eB ei eV eK₀ el ed eFb eCb hHl (by rw [← eQb]; exact hd))
    · rw [eM₀, mul_sub, Lδ, eI, eA, ex]; ring
    · have : i * Z - A * (w - β) = i * (A + Z) - A * (B + w) := by rw [ei]; ring
      rw [this]; linarith
  rw [rW0] at hW
  have h1 := nonneg_of_mul_nonneg_right hW hc
  have h2 : w * (M₀ * (q + H₀ - σ * δ) - A * U * e) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw (by linarith)
  have h3 : 0 ≤ H * (Ea * (H₀ - σ * δ) - N * (A * f - Z * F)) := by linarith
  have h4 := nonneg_of_mul_nonneg_right h3 hH
  linarith

end MinimalityExtra.TricappedMiddleRange.CaseThree
