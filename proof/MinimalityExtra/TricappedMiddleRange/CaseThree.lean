module

public import MinimalityExtra.TricappedMiddleRange.CaseThreeSplit
public import MinimalityExtra.TricappedMiddleRange.CaseThreeEnds

/-!
The three remaining statements of case S3 (`x ≤ 1`, `c * β < 1`), and S3 itself.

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
  have a2 := Sm5 (p := x - m) (q := 0) hm hH.le hβ hc.le hZ.le hw hcb.le (by linarith) (by ring) z0 eB ei eU ek eV et eA eL eD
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
    (hm : 0 ≤ m) (hH : 0 < H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w) (hmx : m ≤ x) (hcb : c * β < 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (hq : L * m = L * A - Z * D) (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m)
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gDm : 0 ≤ rD A V i β H c Z w m)
    (gx : x ≤ 1)
    (gb : 0 ≤ rb x t A L V k H c Z 0)
    (gD : rD A V i β H c Z w x < 0) (ghc : 0 ≤ H - c) (gb1 : 0 ≤ β - 1) (hwβ : w ≤ β) :
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ rW x t A V k U B β H c Z w m 0 - lam * rb x t A L V k H c Z 0 - mu * rD A V i β H c Z w x
      ∧ 0 ≤ rW x t A V k U B β H c Z w m (x - m) - lam * rb x t A L V k H c Z (x - m) - mu * rD A V i β H c Z w m := by
  have x0 : 0 ≤ x := hm.trans hmx
  have e0 : x - 0 = x := by ring
  have em : x - (x - m) = m := by ring
  have z0 : (0 : ℝ) = 1 - 1 := by norm_num
  have a1 := Su6 (δ := x - m) (p := 0) hm hH.le hβ hc.le hZ.le hw hcb.le (by linarith) z0 (by ring) eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [e0]; linarith)
    (by have : L * (x - m - 0) - Z * D + L * (0 + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - 0) - L * (0 + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH gs (by rw [e0]; linarith) gDm gb ghc gb1 hwβ
  have a2 := Sm6 (p := x - m) (q := 0) hm hH.le hβ hc.le hZ.le hw hcb.le (by linarith) (by ring) z0 eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [em]; linarith)
    (by have : L * (x - m - (x - m)) - Z * D + L * (x - m + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - (x - m)) - L * (x - m + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH gs (by linarith) (by rw [em]; exact gDm) (by linarith) gb ghc gb1 hwβ
  exact ⟨0, 0, by positivity, le_rfl, by linarith, by linarith⟩

/-- `H ≥ c`, `β ≥ 1`, `w ≤ β`, `rb < 0` at the upper end. -/
theorem low_b1_neg {m H β c Z w x B i U k V t A L D : ℝ}
    (hm : 0 ≤ m) (hH : 0 < H) (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w) (hmx : m ≤ x) (hcb : c * β < 1)
    (eB : B = 1 + H) (ei : i = B + β) (eU : U = c * (1 + β)) (ek : k = H + U) (eV : V = Z + w)
    (et : t = x + V) (eA : A = x + t * H) (eL : L = 1 + V) (eD : D = x + (t + 1) * k)
    (hq : L * m = L * A - Z * D) (gj : 0 ≤ 1 - c * t) (g3 : 0 ≤ 1 + β - t * U - m)
    (glH : 0 ≤ c * i - w - H) (gs : 0 ≤ i * Z - A * (w - β)) (gDm : 0 ≤ rD A V i β H c Z w m)
    (gx : x ≤ 1)
    (gb : rb x t A L V k H c Z 0 < 0) (gbm : 0 ≤ rb x t A L V k H c Z (x - m))
    (gD : rD A V i β H c Z w x < 0) (ghc : 0 ≤ H - c) (gb1 : 0 ≤ β - 1) (hwβ : w ≤ β) :
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ rW x t A V k U B β H c Z w m 0 - lam * rb x t A L V k H c Z 0 - mu * rD A V i β H c Z w x
      ∧ 0 ≤ rW x t A V k U B β H c Z w m (x - m) - lam * rb x t A L V k H c Z (x - m) - mu * rD A V i β H c Z w m := by
  have x0 : 0 ≤ x := hm.trans hmx
  have e0 : x - 0 = x := by ring
  have em : x - (x - m) = m := by ring
  have z0 : (0 : ℝ) = 1 - 1 := by norm_num
  have a1 := Su7 (δ := x - m) (p := 0) hm hH.le hβ hc.le hZ.le hw hcb.le (by linarith) z0 (by ring) eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [e0]; linarith)
    (by have : L * (x - m - 0) - Z * D + L * (0 + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - 0) - L * (0 + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH gs (by rw [e0]; linarith) gDm (by linarith) gbm ghc gb1 hwβ
  have a2 := Sm7 (p := x - m) (q := 0) hm hH.le hβ hc.le hZ.le hw hcb.le (by linarith) (by ring) z0 eB ei eU ek eV et eA eL eD
    gj g3 (by linarith) (by rw [em]; linarith)
    (by have : L * (x - m - (x - m)) - Z * D + L * (x - m + t * H) = L * A - Z * D - L * m := by rw [eA]; ring
        rw [this, hq]; simp)
    (by have : Z * D - L * (x - m - (x - m)) - L * (x - m + t * H) = L * m - (L * A - Z * D) := by rw [eA]; ring
        rw [this, hq]; simp)
    glH gs (by linarith) (by rw [em]; exact gDm) (by linarith) (by linarith) ghc gb1 hwβ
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

theorem openU2s : OpenU2s := by
  intro m H β c Z w δ p x B i U k V t A L D hm hH hβ hc hZ hw hδ hcb
  exact Su2 hm hH hβ hc hZ hw hcb.le hδ

theorem low3s : Low3s := by
  intro m H β c Z w x B i U k V t A L D hm hH hβ hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gs gDm gx gb gD
  rcases le_total H c with h | h
  · exact low_ch hm hH hβ hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gs gDm gx gD (by linarith)
  · by_cases h1w : w ≤ β → β ≤ 1
    · exact low_hc_pos hm hH hβ hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gs gDm gx gb gD (by linarith) h1w
    · obtain ⟨hw1, hw2⟩ := Classical.not_imp.1 h1w
      exact low_b1_pos hm hH hβ hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gs gDm gx gb gD (by linarith) (by linarith) hw1

theorem low4s : Low4s := by
  intro m H β c Z w x B i U k V t A L D hm hH hβ hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gs gDm gx gb gD
  rcases le_total H c with h | h
  · exact low_ch hm hH hβ hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gs gDm gx gD (by linarith)
  rcases lt_or_ge (rb x t A L V k H c Z (x - m)) 0 with hbm | hbm
  · obtain ⟨lam, l0, l1, l2⟩ := lam_of_neg (W0 := rW x t A V k U B β H c Z w m 0) (W1 := rW x t A V k U B β H c Z w m (x - m)) gb hbm
    exact ⟨lam, 0, l0, le_rfl, by linarith, by linarith⟩
  · by_cases h1w : w ≤ β → β ≤ 1
    · exact low_hc_neg hm hH hβ hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gs gDm gx gb hbm gD (by linarith) h1w
    · obtain ⟨hw1, hw2⟩ := Classical.not_imp.1 h1w
      exact low_b1_neg hm hH hβ hc hc1 hZ hw hmx hcb eB ei eU ek eV et eA eL eD hq gj g3 glH gs gDm gx gb hbm gD (by linarith) (by linarith) hw1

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
    0 < Ea ∧ N * (A * f - Z * F) ≤ Ea * (H₀ - σ * δ) :=
  S3_of_three openU2s low3s low4s hY hY1 hp hH hβ hc hc1 hZ hw eV ed eE eB ei eU ek ex et eA eI eL eD el eN eN₀ eR eq ee eδ eM₀ eF ef ej₀ eσ eH₀ eEa eK₀ eFb eCb eQb hHl hd hδ hM₀ h3 hr hb h7

end MinimalityExtra.TricappedMiddleRange.CaseThree
