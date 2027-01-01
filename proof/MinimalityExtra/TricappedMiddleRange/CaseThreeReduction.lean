module

public import MinimalityExtra.TricappedMiddleRange.CaseTwoPolynomial
public import MinimalityExtra.TricappedMiddleRange.CaseThreeDefinitions

/-!
Facts for the third case of the half `vbar < c`: a combination `rW - lam rb - mu rD` is concave in `p`,
monotonicity of `rD` and `rb`, and `rD ≥ 0` from the hypothesis `(d)`.
-/

@[expose] public section

namespace MinimalityExtra.TricappedMiddleRange.CaseThree

open PosCert PosCert.PE

theorem rD_affine {A V i β H c Z w y : ℝ} : rD A V i β H c Z w y
    = rD A V i β H c Z w 0 + (rD A V i β H c Z w 1 - rD A V i β H c Z w 0) * y := by
  unfold rD; ring

/-- `rD` decreases in `y`. -/
theorem rD_anti {A V i β H c Z w y z B : ℝ} (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hw : 0 ≤ w)
    (eB : B = 1 + H) (ei : i = B + β) (hl : H ≤ c * i - w) (h : z ≤ y) :
    rD A V i β H c Z w y ≤ rD A V i β H c Z w z := by
  obtain ⟨l, hl'⟩ : ∃ l, l = c * i - w := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - c := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + H + c * β + d * w := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by linarith
  have d1 : d ≤ 1 := by linarith
  have l0 : H ≤ l := by linarith
  have i0 : 0 ≤ i := by rw [ei, eB]; positivity
  have C1 : 2 * (d * H) ≤ C := by
    have h1 : C = (l - H) + w * (1 + d) + d * (1 + H) + H := by rw [hC, hl', hd, ei, eB]; ring
    have h2 : d * H ≤ H := by nlinarith
    have h3 : 0 ≤ w * (1 + d) := by positivity
    nlinarith
  have key : 0 ≤ C * (l * i + d * H * H) - (H * i + l * (1 + β)) * d * H := by
    have e : C * (l * i + d * H * H) - (H * i + l * (1 + β)) * d * H
        = (l - H) * (i * (C - d * H) + d * H * H) + H * (i * (C - 2 * (d * H)) + d * H * (C + H)) := by
      rw [ei, eB]; ring
    have h1 : 0 ≤ C - 2 * (d * H) := by linarith
    have h0 : 0 ≤ d * H := by positivity
    have h2 : 0 ≤ C - d * H := by linarith
    have h3 : 0 ≤ C := by linarith
    have h4 : 0 ≤ l - H := by linarith
    rw [e]; positivity
  have e : rD A V i β H c Z w z - rD A V i β H c Z w y
      = (C * (l * i + d * H * H) - (H * i + l * (1 + β)) * d * H) * (y - z) := by
    unfold rD; rw [hC, hl', hd]; ring
  have : 0 ≤ (C * (l * i + d * H * H) - (H * i + l * (1 + β)) * d * H) * (y - z) :=
    mul_nonneg key (by linarith)
  linarith

/-- A combination `rW - lam rb - mu rD` with `lam, mu ≥ 0` is concave in `p`. -/
theorem comb_nonneg {x t A V k U B i L β H c Z w m p u n lam mu : ℝ} (hH : 0 ≤ H) (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) (hK : 0 ≤ A + Z) (hla : 0 ≤ lam)
    (et : t = x + V) (eA : A = x + t * H) 
    (eB : B = 1 + H) (eU : U = c * (1 + β)) (h1 : u ≤ p) (h2 : p ≤ n)
    (hu : 0 ≤ rW x t A V k U B β H c Z w m u - lam * rb x t A L V k H c Z u - mu * rD A V i β H c Z w (x - u))
    (hn : 0 ≤ rW x t A V k U B β H c Z w m n - lam * rb x t A L V k H c Z n - mu * rD A V i β H c Z w (x - n)) :
    0 ≤ rW x t A V k U B β H c Z w m p - lam * rb x t A L V k H c Z p - mu * rD A V i β H c Z w (x - p) := by
  have e : ∀ p', rW x t A V k U B β H c Z w m p' - lam * rb x t A L V k H c Z p'
        - mu * rD A V i β H c Z w (x - p')
      = (-(H * (A + Z) * (1 + H + c * H + U)) - lam * (H * (1 - c) * (A + Z))) * p' ^ 2
        + ((rW x t A V k U B β H c Z w m 1 - rW x t A V k U B β H c Z w m 0
            + H * (A + Z) * (1 + H + c * H + U))
          - lam * (rb x t A L V k H c Z 1 - rb x t A L V k H c Z 0 - H * (1 - c) * (A + Z))
          + mu * (rD A V i β H c Z w 1 - rD A V i β H c Z w 0)) * p'
        + (rW x t A V k U B β H c Z w m 0 - lam * rb x t A L V k H c Z 0
          - mu * (rD A V i β H c Z w 0 + (rD A V i β H c Z w 1 - rD A V i β H c Z w 0) * x)) := by
    intro p'
    rw [MinimalityExtra.TricappedMiddleRange.CaseTwo.rb_quad (p := p') eA, MinimalityExtra.TricappedMiddleRange.CaseTwo.rW_quad (p := p') et eA eB eU,
      rD_affine (y := x - p')]
    ring
  rw [e] at hu hn ⊢
  refine MinimalityExtra.TricappedMiddleRange.CaseTwo.quad_nonneg ?_ h1 h2 hu hn
  have hU : 0 ≤ U := by rw [eU]; positivity
  have a1 : 0 ≤ H * (A + Z) * (1 + H + c * H + U) := by positivity
  have d0 : 0 ≤ 1 - c := by linarith
  have a2 : 0 ≤ lam * (H * (1 - c) * (A + Z)) := by positivity
  linarith

/-- If a convex `rb` is `≥ 0` at `p` and `< 0` at the lower end, then it is `≥ 0` at the upper end. -/
theorem rb_upper {x t A V k L H c Z p u n : ℝ} (hH : 0 ≤ H) (hc1 : c ≤ 1) (hK : 0 ≤ A + Z)
    (eA : A = x + t * H) (h1 : u ≤ p) (h2 : p ≤ n)
    (hu : rb x t A L V k H c Z u < 0) (hb : 0 ≤ rb x t A L V k H c Z p) : 0 ≤ rb x t A L V k H c Z n := by
  by_contra hcon
  have hn : rb x t A L V k H c Z n < 0 := by linarith
  obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s : ℝ, 0 < s ∧ rb x t A L V k H c Z u + s ≤ 0 ∧ rb x t A L V k H c Z n + s ≤ 0 :=
    ⟨min (-rb x t A L V k H c Z u) (-rb x t A L V k H c Z n), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (-rb x t A L V k H c Z u) (-rb x t A L V k H c Z n)],
      by linarith [min_le_right (-rb x t A L V k H c Z u) (-rb x t A L V k H c Z n)]⟩
  have e : ∀ p', -rb x t A L V k H c Z p' - s = -(H * (1 - c) * (A + Z)) * p' ^ 2
      + -(rb x t A L V k H c Z 1 - rb x t A L V k H c Z 0 - H * (1 - c) * (A + Z)) * p'
      + (-rb x t A L V k H c Z 0 - s) := by
    intro p'; rw [MinimalityExtra.TricappedMiddleRange.CaseTwo.rb_quad (p := p') eA]; ring
  have a1 : 0 ≤ -rb x t A L V k H c Z u - s := by linarith
  have a2 : 0 ≤ -rb x t A L V k H c Z n - s := by linarith
  have d0 : 0 ≤ 1 - c := by linarith
  have : 0 ≤ -rb x t A L V k H c Z p - s := by
    rw [e] at a1 a2 ⊢
    refine MinimalityExtra.TricappedMiddleRange.CaseTwo.quad_nonneg ?_ h1 h2 a1 a2
    have : 0 ≤ H * (1 - c) * (A + Z) := by positivity
    linarith
  linarith

/-- `(d)` implies its linear consequence `rD ≥ 0`. -/
theorem rD_nonneg {Y A V i β H c Z w B K₀ l d Fb Cb : ℝ} (hY : 0 < Y) (hA : Y ≤ A) (hH : 0 < H)
    (hβ : 0 ≤ β) (hc : 0 < c) (hc1 : c < 1) (hZ : 0 < Z) (hw : 0 ≤ w)
    (eB : B = 1 + H) (ei : i = B + β) (eV : V = Z + w) (eK : K₀ = A + Z) (el : l = c * i - w) (ed : d = 1 - c)
    (eF : Fb = (c * i * V - d * H * Y) * K₀ + d * B * A * Z) (eC : Cb = c * i * K₀ + d * A * (B + w))
    (hl : H ≤ l)
    (hQ : 0 ≤ (H * d * (i + A) * w - l * (i * Y - H * A)) * Cb - (l * (1 + β) + H * d * i) * Fb
      + H * d * A * (B * A * (c * i) + (B + w) * (c * i * V - d * H * Y + d * B * A))) :
    0 ≤ rD A V i β H c Z w Y := by
  have d0 : 0 < d := by rw [ed]; linarith
  have B0 : 0 < B := by rw [eB]; positivity
  have i0 : 0 < i := by rw [ei]; positivity
  have A0 : 0 < A := by linarith
  have K0 : 0 < K₀ := by rw [eK]; positivity
  have C0 : 0 < Cb := by rw [eC]; positivity
  have l0 : 0 < l := by linarith
  have b0 : 0 < H * i + l * (1 + β) := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + H + c * β + d * w := ⟨_, rfl⟩
  have C1 : 0 < C := by rw [hC]; positivity
  have e : rD A V i β H c Z w Y * Cb = C * ((H * d * (i + A) * w - l * (i * Y - H * A)) * Cb
      - (l * (1 + β) + H * d * i) * Fb
      + H * d * A * (B * A * (c * i) + (B + w) * (c * i * V - d * H * Y + d * B * A)))
      + (H * i + l * (1 + β)) * (d * Z) * (H * (Cb - d * Y * (B + w)) + c * i * w * (Z + B + w)) := by
    unfold rD; rw [hC, eF, eC, eK, el, ed, eV, ei, eB]; ring
  have h1 : 0 ≤ Cb - d * Y * (B + w) := by
    have h2 : Cb - d * Y * (B + w) = c * i * K₀ + d * (A - Y) * (B + w) := by rw [eC]; ring
    have h3 : 0 ≤ A - Y := by linarith
    rw [h2]; positivity
  have h2 := mul_nonneg C1.le hQ
  have h3 : 0 ≤ (H * i + l * (1 + β)) * (d * Z) * (H * (Cb - d * Y * (B + w)) + c * i * w * (Z + B + w)) := by
    positivity
  exact nonneg_of_mul_nonneg_left (by rw [e]; linarith) C0

end MinimalityExtra.TricappedMiddleRange.CaseThree
