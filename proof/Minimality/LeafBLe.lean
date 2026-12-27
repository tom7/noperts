module

public import Minimality.LeafBP11d
public import Minimality.LeafBEl
public import Minimality.LeafBJK

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.LeafB.P11d

/-- The `j ≤ k` closer of `P11d.Inputs` (first conjunct of the open statement), by composing
`SingleJK.scaled_premises` and `JKCore.jk_false'`. -/
theorem le_case {g X Y i j k a b c d e f p q r w s t : ℝ}
    (D : Inputs g X Y i j k a b c d e f p q r w s t) (hu : X + i = 1) (hjk : j ≤ k) : False := by
  have hX : X = 1 - i := by linarith
  subst hX
  obtain ⟨l, hl⟩ : ∃ l, l = g + i := ⟨_, rfl⟩
  have hg' : g = l - i := by linarith
  subst hg'
  have hf := D.hf
  have hC5 : 0 < e + f - (1 - d) := by linarith [D.hbe, D.he, D.hfbe]
  have hlp : 0 < l := by linarith [D.hg, D.hi]
  have hi1 : i < 1 := by linarith [D.hX]
  have hΔ0 : 0 < (l - i) * (1 - i) - i ^ 2 := by linarith only [D.hgX]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (l - i) * (1 - i) - i ^ 2 := ⟨_, rfl⟩
  rw [← hΔ] at hΔ0
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (j + l * k) / Δ := ⟨_, rfl⟩
  have hμΔ : μ * Δ = j + l * k := by rw [hμ]; field_simp
  obtain ⟨det, hdet⟩ : ∃ det, det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k
      - j ^ 2 * (1 - i) := ⟨_, rfl⟩
  have hdet0 : 0 < det := by rw [hdet]; linarith [D.hdet]
  obtain ⟨u, hu'⟩ : ∃ u, u = (1 - s) / t := ⟨_, rfl⟩
  have hut : 1 - s = t * u := by rw [hu']; field_simp [D.ht.ne']
  obtain ⟨y, hy'⟩ : ∃ y, y = f / (e + f - (1 - d)) := ⟨_, rfl⟩
  have hy : y * (e + f - (1 - d)) = f := by rw [hy']; field_simp
  obtain ⟨E, hE'⟩ : ∃ E, E = e / f := ⟨_, rfl⟩
  obtain ⟨B, hB'⟩ : ∃ B, B = (1 - d) / f := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = u / f := ⟨_, rfl⟩
  have hE : e = f * E := by rw [hE']; field_simp
  have hB : 1 - d = f * B := by rw [hB']; field_simp
  have hv : u = f * v := by rw [hv']; field_simp
  obtain ⟨M0, hM0⟩ : ∃ M0, M0 = E - B := ⟨_, rfl⟩
  have hM0p : 0 < M0 + 1 := by
    have : 0 < f * (M0 + 1) := by
      have : f * (M0 + 1) = e - (1 - d) + f := by rw [hM0, hE, hB]; ring
      rw [this]; linarith [D.hebe]
    exact pos_of_mul_pos_right this hf.le
  obtain ⟨ν, hν'⟩ : ∃ ν, ν = ((Y + k) * i + ((1 - i) + k) * j) / ((1 - i) * Y - k ^ 2) :=
    ⟨_, rfl⟩
  have hν : ν * ((1 - i) * Y - k ^ 2) = (Y + k) * i + ((1 - i) + k) * j := by
    rw [hν']; exact div_mul_cancel₀ _ D.hXY.ne'
  have hcap : 1 + (1 - (1 - d)) * ν ≤ e + f := by
    have h1 : d * ((Y + k) * i + ((1 - i) + k) * j) ≤ (e + f - 1) * ((1 - i) * Y - k ^ 2) :=
      D.cap126
    have h2 : (1 - (1 - d)) * ν * ((1 - i) * Y - k ^ 2) ≤
        (e + f - 1) * ((1 - i) * Y - k ^ 2) := by
      have : (1 - (1 - d)) * ν * ((1 - i) * Y - k ^ 2) =
          d * ((Y + k) * i + ((1 - i) + k) * j) := by rw [mul_assoc, hν]; ring
      linarith
    have := le_of_mul_le_mul_right h2 D.hXY
    linarith
  have hc0f' := JKCore.c0_ge_inv (i := i) (j := j) (k := k) (X := 1 - i) (Y := Y) (E := E)
    (B := B) (M0 := M0) (ν := ν) (e := e) (f := f) (bt := 1 - d) hf (by rw [hE]; ring)
    (by rw [hB]; ring) rfl D.hi hi1 D.hj D.hk D.hY D.hXY hν hM0 hM0p hcap
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = E + 1 - i * (M0 + 1) := ⟨_, rfl⟩
  have hc0f : 1 ≤ c0 * f := by
    rw [hc0]
    have := mul_le_mul_of_nonneg_right hc0f' hf.le
    rw [div_mul_cancel₀ _ hf.ne'] at this
    exact this
  obtain ⟨R, hR⟩ : ∃ R, R = (1 - d) ^ 2 * (l - i) + e ^ 2 * (1 - i) + f ^ 2 * Y
      + 2 * (1 - d) * e * i + 2 * (1 - d) * f * j - 2 * e * f * k := ⟨_, rfl⟩
  have hPN : (s + t) * R ≤ e + l * (1 - d) + f * (j - k) := by rw [hR]; linarith only [D.pn]
  have hTR : (1 + l) * b ≤ (l - (l + (j - k)) * y) * (b + c - (1 - a)) := by
    have h1 : (1 + l) * b * (e + f - (1 - d)) ≤
        (b + c - (1 - a)) * (l * (e + f - (1 - d)) - (l + (j - k)) * f) := by
      linarith only [D.tr]
    have h2 : (1 + l) * b * (e + f - (1 - d)) ≤
        ((l - (l + (j - k)) * y) * (b + c - (1 - a))) * (e + f - (1 - d)) := by
      have : ((l - (l + (j - k)) * y) * (b + c - (1 - a))) * (e + f - (1 - d)) =
          (b + c - (1 - a)) * (l * (e + f - (1 - d)) - (l + (j - k)) * f) := by
        linear_combination (-(b + c - (1 - a)) * (l + (j - k))) * hy
      linarith only [h1, this]
    exact le_of_mul_le_mul_right h2 hC5
  have hP := SingleJK.scaled_premises (l := l) (i := i) (j := j) (k := k) (Y := Y) (a := a)
    (b := b) (c := c) (d := d) (e := e) (f := f) (p := p) (q := q) (r := r) (s := s) (t := t)
    (w := w) (u := u) (y := y) (μ := μ) (Δ := Δ) (det := det) (E := E) (B := B) (v := v)
    (R := R) (c0 := c0) hlp D.hi D.hj D.hk (by linarith only [D.hji]) hΔ hΔ0 hμΔ hdet hdet0
    (by linarith only [D.hal]) D.hb D.hc (by linarith only [D.hbe]) D.hp D.hcal D.hebe D.hfbe D.hq1
    D.hr1 D.hs D.ht D.ht1 D.hst D.ep D.eq D.er hut D.hw0 D.hw hy
    (by rw [hΔ]; linarith only [D.cap4])
    (by linarith only [D.a20]) D.k8 (by linarith only [D.t8]) D.f2 hTR hR hPN hE hB hv hc0f
  obtain ⟨hB0, hB1, hMp, -, hVp, -, -, -, -, hQ, hkμ, h21, h19⟩ := hP
  have hkl : k < l := by
    have hy0 : 0 < y := by
      by_contra hh; push Not at hh
      have := mul_nonpos_of_nonpos_of_nonneg hh hC5.le
      linarith only [hf, hy, this]
    have hμ0 : 0 ≤ μ := le_trans D.hk hkμ
    have hcap4' : μ * c ≤ b - (1 - a) := by
      by_contra hh; push Not at hh
      have e : μ * c * Δ = c * (j + l * k) := by linear_combination c * hμΔ
      have := mul_lt_mul_of_pos_right hh hΔ0
      have h4 : c * (j + l * k) ≤ (b - (1 - a)) * Δ := by rw [hΔ]; linarith only [D.cap4]
      linarith only [e, this, h4]
    have hC4 : 0 < b + c - (1 - a) := by linarith only [hcap4', mul_nonneg hμ0 D.hc.le, D.hc]
    have hTb : b < l * (c - (1 - a)) := by
      have h1 : 0 < (l + (j - k)) * y * (b + c - (1 - a)) :=
        mul_pos (mul_pos hQ hy0) hC4
      linarith only [hTR, h1]
    have : k * c < l * c := by
      linarith [mul_le_mul_of_nonneg_right hkμ D.hc.le, D.hal, mul_pos hlp D.hal]
    exact lt_of_mul_lt_mul_right this D.hc.le
  exact JKCore.jk_false' (l := l) (i := i) (j := j) (k := k) (Y := Y) (E := E) (B := B)
    (Δ := Δ) (μ := μ) (c0 := c0) (δ := 1 - B) (M0 := M0) (D := E - l * (1 - B))
    (Q := l - (k - j)) (J := 1 + (k - j)) (e := e) (f := f) (bt := 1 - d)
    (R0 := E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
    (z := E + l * B + (j - k))
    (G0 := (1 + l) * (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
      - (E + l * B + (j - k)) ^ 2)
    (det := det) (V := (E + l * B + (j - k)) - (1 + l) * v)
    hlp D.hi D.hj hjk hB0 hB1 hkl rfl hM0 rfl rfl rfl hΔ hΔ0 hμΔ (by rw [hM0]; exact hMp)
    rfl rfl rfl hdet hdet0 (by linarith only [h21]) hc0 hf (by rw [hE]; ring) (by rw [hB]; ring)
    (by linarith only [D.cap5]) hVp
    (by rw [hM0]; exact le_of_eq_of_le (by ring) (le_of_le_of_eq h19 (by ring)))

end Minimality.LeafB.P11d
