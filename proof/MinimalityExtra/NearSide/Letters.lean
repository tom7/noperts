module

public import MinimalityExtra.OneWrongSignSeparatedView
public import MinimalityExtra.OneWrongSignOneView

/-!
# One wrong sign on the near side: the solid in real numbers

`exists_letters` translates a solid of this case that is not locally Rupert into real numbers. Let `I`, `J`, `K` be the edges at the tip to `x i`,
`x j`, `x k`, and measure lengths such that `I · I = 1`.

* The vertices over the base are `X = (u, 1 - v + y, 1) / (1 + y)`, `Y = (1, l, c) / (1 + H)`, `Z = (1, t o, o) / (1 + g o)` in the basis `I`, `J`, `K`.
* The normals of the three faces next to the tip are `(1, -ε, e)`, `(n₁, 1, n₃)`, `(f₁, f₂, 1)`, and `(h₁, h₂, h₃)` is the one of the cap.
* `α`, `β`, `γ` are the piercing numbers.
* `D = J · J`, `E = K · K`, `a = -I · J`, `b = -I · K`, `d = -J · K`, and `s` is the clipped number of `OneWrongSignOneView`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace OneWrongSignLetters

open TipPiercing Below AcuteBase OneWrongSign TwoShears OneWrongSignTwoViews OneWrongSignNearTests OneWrongSignSeparatedView

/-- The numbers of the shape. -/
structure Shape (u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ : ℝ) : Prop where
  u0 : 0 < u
  v0 : 0 < v
  y0 : 0 < y
  l0 : 0 < l
  c0 : 0 < c
  H0 : 0 < H
  g0 : 0 < g
  t0 : 0 < t
  o0 : 0 < o
  ε0 : 0 < ε
  v1 : v < 1
  vu : v ≤ u
  cH : c < 1 + H
  Hc : H < c
  gt : g < t
  j1 : t * o < 1 + g * o
  Q0 : 0 ≤ t * o + o - 1 - g * o
  e0 : 0 < e
  e1 : e < 1
  ij : u * l < 1 - v + y
  jk : l < c * t
  ik : u * o < 1
  n₁0 : 0 < n₁
  n₃0 : 0 < n₃
  f₁0 : 0 < f₁
  f₂0 : 0 < f₂
  iY : 1 - ε * l + e * c = 1 + H
  iZ : 1 - ε * (t * o) + e * o = 1 + g * o
  jX : n₁ * u + n₃ = v
  jZ : n₁ + t * o + n₃ * o = 1 + g * o
  kX : f₁ * u + f₂ * (1 - v + y) = y
  kY : f₁ + f₂ * l + c = 1 + H
  jY : n₁ + l + n₃ * c < 1 + H
  kZ : f₁ + f₂ * (t * o) + o < 1 + g * o
  hX : h₁ * u + h₂ * (1 - v + y) + h₃ = 1 + y
  hY : h₁ + h₂ * l + h₃ * c = 1 + H
  hZ : h₁ + h₂ * (t * o) + h₃ * o = 1 + g * o
  near : h₂ ≤ h₃
  h₂1 : h₂ < 1
  wl : 1 + H - c ≤ l
  yu : y ≤ u
  hα : α * (1 + u - v) = u
  hβ : β * (l + c - H) = l
  hγ : γ * (1 + t - g) = 1
  α0 : 0 < α
  β0 : 0 < β
  γ0 : 0 < γ
  sum : α + β + γ ≤ 1
  kj : l + c - H < c * (1 + t - g)
  base : (1 - v + y) * γ ≤ 1 - γ - α
  two : l < H → u ≤ (1 - v) * ε
  low : v * H ≤ u * l

/-- The rows: inequalities for the lengths and the angles. -/
structure Rows (u v y l c H g t o α β γ D E a b d s : ℝ) : Prop where
  D0 : 0 < D
  E0 : 0 < E
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  d0 : 0 ≤ d
  a1 : a * (1 - v) < u
  N0 : E - u * b + v * d ≤ g * (u + v * a - b) + t * (v * D + u * a + d)
  ijk : 0 ≤ (1 - α - β) * E - α - α * b + (1 - α - β) * b + β * a - β * d
  jik : 0 ≤ (1 - α - β) * E - β * D - β * d + (1 - α - β) * d + α * a - α * b
  jki : β * D ≤ 1 - β - γ + (1 - 2 * β - γ) * a + γ * (d - b)
  base₁ : (1 - v + y) * D ≤ E - u * b + v * d + u * a - y * d
  base₂ : (1 + t) * a ≤ (t * o + o - 1 - g * o) * (t * D - d)
  cut₁ : d ≤ (u - v) * D
  cut₂ : (t - g) * a + b ≤ (t * o + o - 1 - g * o) * ((t - g) * D - d)
  s0 : 0 < s
  s1 : 0 < 1 - s * a
  view : H + l * a + c * b ≤ s * (l * D + H * a - c * d)
  cross : s * (c - H) = l ∨ s * (v * D + u * a + d) ≤ u + v * a - b

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {G : Fin 3 → ℝ³} {i j k : Fin 3}

/-- The three heights of `x (3 + k)` over other corners, in letters. `A`, `B`, `-C` are the heights of `x j`, `x k`, `x i`. -/
structure Angles (x : Fin 7 → ℝ³) (i j k : Fin 3) (l c H g t o A B C : ℝ) : Prop where
  K : 0 < t * o * A - C - (1 + g * o - o) * B → ⟪Q x k - P x i, P x k⟫ < ⟪Q x k - P x i, Q x k⟫
  Y : 0 < (1 + H) * (t * o * A + o * B - C) - (1 + g * o) * (l * A + c * B - C) → ⟪Q x k - P x i, Q x j⟫ < ⟪Q x k - P x i, Q x k⟫
  T : 0 < t * o * A + o * B - C → 0 < ⟪Q x k - P x i, Q x k⟫

/-- The letters of a solid: all equations that define them. -/
structure Coordinates (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (G : Fin 3 → ℝ³) (h : ℝ³) (i j k : Fin 3)
    (u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ w α β γ D E a b d s : ℝ) : Prop where
  hu : q i i = u * q i k
  xj : q i j = 1 - v * q i k
  xk : (1 + y) * q i k = 1
  hl : q j j = l * q j i
  hc : q j k = c * q j i
  hH : 1 - q j i = H * q j i
  ho : q k k = o * q k i
  ht : q k j = t * (o * q k i)
  hg : 1 - q k i = g * (o * q k i)
  hε : ⟪G i, P x j⟫ = -ε
  he : ⟪G i, P x k⟫ = e
  hn₁ : ⟪G j, P x i⟫ = n₁
  hn₃ : ⟪G j, P x k⟫ = n₃
  hf₁ : ⟪G k, P x i⟫ = f₁
  hf₂ : ⟪G k, P x j⟫ = f₂
  w0 : 0 < w
  hwi : ⟪h, Q x i⟫ = w
  hwj : ⟪h, Q x j⟫ = w
  hwk : ⟪h, Q x k⟫ = w
  hh₁ : ⟪h, P x i⟫ = h₁ * w
  hh₂ : ⟪h, P x j⟫ = h₂ * w
  hh₃ : ⟪h, P x k⟫ = h₃ * w
  hα : piercingNumber q i = α
  hβ : piercingNumber q j = β
  hγ : piercingNumber q k = γ
  hD : ⟪P x j, P x j⟫ = D * ⟪P x i, P x i⟫
  hE : ⟪P x k, P x k⟫ = E * ⟪P x i, P x i⟫
  ha : ⟪P x i, P x j⟫ = -(a * ⟪P x i, P x i⟫)
  hb : ⟪P x i, P x k⟫ = -(b * ⟪P x i, P x i⟫)
  hd : ⟪P x j, P x k⟫ = -(d * ⟪P x i, P x i⟫)
  hs : clipped x q i j k = s

/-- The normal of the cap has the same value at the three vertices of the cap, above the tip. -/
theorem cap_height {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (a : Fin 3) : ⟪h, Q x a⟫ = ⟪h, x 3 - x 6⟫ := by
  have e : ⟪h, ![x 3, x 4, x 5] a⟫ = ⟪h, x 3⟫ := by
    fin_cases a
    · rfl
    · exact sub_eq_zero.1 ((inner_sub_right _ _ _).symm.trans (TipPiercing.inner_eq hh (by decide) (by decide)))
    · exact sub_eq_zero.1 ((inner_sub_right _ _ _).symm.trans (TipPiercing.inner_eq hh (by decide) (by decide)))
  unfold Q
  rw [inner_sub_right, inner_sub_right, e]

/-- The corner `x a` of the base is below the cap. -/
theorem base_lt {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (a : Fin 3) : ⟪h, P x a⟫ < ⟪h, x 3 - x 6⟫ := by
  have e : ⟪h, ![x 0, x 1, x 2] a - x 3⟫ < 0 := by
    fin_cases a <;> exact TipPiercing.inner_lt hh (by decide) (by decide)
  unfold P
  rw [inner_sub_right] at e ⊢
  rw [inner_sub_right]
  linarith only [e]

theorem less_tip {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) : 0 < ⟪h, x 3 - x 6⟫ := by
  have a := TipPiercing.inner_lt hh (i := 3) (j := 6) (by decide) (by decide)
  rw [inner_sub_right] at a ⊢
  linarith only [a]

/-- The letters exist. -/
theorem exists_coordinates (S : Normals x q G) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) :
    ∃ u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ w α β γ D E a b d s : ℝ, Coordinates x q G h i j k u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ w α β γ D E a b d s := by
  have N := S.nums
  have X0 := N.pos i k
  have Y0 := N.pos j i
  have Z0 := N.pos k i
  have I0 : 0 < ⟪P x i, P x i⟫ := real_inner_self_pos.2 (S.edge_ne i)
  have ex : ∀ (w z : ℝ), 0 < w → ∃ r, z = r * w := fun w z h => ⟨z / w, (div_mul_cancel₀ _ h.ne').symm⟩
  obtain ⟨u, hu⟩ := ex _ (q i i) X0
  obtain ⟨v, hv⟩ := ex _ (1 - q i j) X0
  obtain ⟨y, hy⟩ := ex _ (1 - q i k) X0
  obtain ⟨l, hl⟩ := ex _ (q j j) Y0
  obtain ⟨c, hc⟩ := ex _ (q j k) Y0
  obtain ⟨H, hH⟩ := ex _ (1 - q j i) Y0
  obtain ⟨o, ho⟩ := ex _ (q k k) Z0
  have o0 : 0 < o := pos_of_mul_pos_left (ho ▸ N.pos k k) Z0.le
  obtain ⟨g, hg⟩ := ex _ (1 - q k i) (mul_pos o0 Z0)
  obtain ⟨t, ht⟩ := ex _ (q k j) (mul_pos o0 Z0)
  obtain ⟨D, hD⟩ := ex _ ⟪P x j, P x j⟫ I0
  obtain ⟨E, hE⟩ := ex _ ⟪P x k, P x k⟫ I0
  obtain ⟨a, ha⟩ := ex _ (-⟪P x i, P x j⟫) I0
  obtain ⟨b, hb⟩ := ex _ (-⟪P x i, P x k⟫) I0
  obtain ⟨d, hd⟩ := ex _ (-⟪P x j, P x k⟫) I0
  replace ha := neg_eq_iff_eq_neg.1 ha
  replace hb := neg_eq_iff_eq_neg.1 hb
  replace hd := neg_eq_iff_eq_neg.1 hd
  obtain ⟨w, hw⟩ : ∃ w, w = ⟪h, Q x i⟫ := ⟨_, rfl⟩
  have hwj : ⟪h, Q x j⟫ = w := (cap_height hh j).trans ((cap_height hh i).symm.trans hw.symm)
  have hwk : ⟪h, Q x k⟫ = w := (cap_height hh k).trans ((cap_height hh i).symm.trans hw.symm)
  have w0 : 0 < w := by
    rw [hw, cap_height hh i]
    exact less_tip hh
  obtain ⟨h₁, hh₁⟩ := ex _ ⟪h, P x i⟫ w0
  obtain ⟨h₂, hh₂⟩ := ex _ ⟪h, P x j⟫ w0
  obtain ⟨h₃, hh₃⟩ := ex _ ⟪h, P x k⟫ w0
  exact ⟨u, v, y, l, c, H, g, t, o, -⟪G i, P x j⟫, _, _, _, _, _, h₁, h₂, h₃, w, _, _, _, D, E, a, b, d, _, hu, by linarith only [hv], by linarith only [hy], hl, hc, hH,
    ho, ht, hg, (neg_neg _).symm, rfl, rfl, rfl, rfl, rfl, w0, hw.symm, hwj, hwk, hh₁, hh₂, hh₃, rfl, rfl, rfl, hD, hE, ha, hb, hd, rfl⟩

/-- The shape in letters. -/
theorem shape (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (nij : ⟪G i, P x j⟫ < 0) (nik : 0 < ⟪G i, P x k⟫) (nji : 0 < ⟪G j, P x i⟫) (njk : 0 < ⟪G j, P x k⟫) (nki : 0 < ⟪G k, P x i⟫)
    (nkj : 0 < ⟪G k, P x j⟫) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (near : ⟪h, P x j⟫ ≤ ⟪h, P x k⟫)
    {u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ w α β γ D E a b d s : ℝ}
    (C : Coordinates x q G h i j k u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ w α β γ D E a b d s) :
    Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ := by
  obtain ⟨hu, xj, xk, hl, hc, hH, ho, ht, hg, hε, he, hn₁, hn₃, hf₁, hf₂, w0, hwi, hwj, hwk, hh₁, hh₂, hh₃, hαe, hβe, hγe, hD, hE, ha, hb, hd, hs⟩ := C
  have N := S.nums
  obtain ⟨T1, T2, -, -⟩ := tip_facts S hN hij hjk hik nki.le
  obtain ⟨cpos, csum⟩ : (∀ l, 0 < piercingNumber q l) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have X0 := N.pos i k
  have Y0 := N.pos j i
  have Z0 := N.pos k i
  have I0 : 0 < ⟪P x i, P x i⟫ := real_inner_self_pos.2 (S.edge_ne i)
  have o0 : 0 < o := pos_of_mul_pos_left (ho ▸ N.pos k k) Z0.le
  have yi : (1 + H) * q j i = 1 := by linear_combination -hH
  have zi : (1 + g * o) * q k i = 1 := by linear_combination -hg
  have cap : ∀ a : Fin 3, ⟪h, Q x a⟫ = q a i * ⟪h, P x i⟫ + q a j * ⟪h, P x j⟫ + q a k * ⟪h, P x k⟫ := fun a => by
    rw [Q_expand S a hij hjk hik, TipPiercing.comb]
  have cX := (cap i).symm.trans hwi
  have cY := (cap j).symm.trans hwj
  have cZ := (cap k).symm.trans hwk
  have riY := N.row hij hjk hik
  have riZ := N.row' hij hjk hik
  have rjX := N.row hij.symm hik hjk
  have rjZ := N.row' hij.symm hik hjk
  have rkX := N.row hik.symm hij hjk.symm
  have rkY := N.row' hik.symm hij hjk.symm
  have e1 := N.below i k hik
  have oj := N.opposite j
  have ok := N.opposite k
  rw [sum_three' _ hij hjk hik, N.diag] at oj ok
  simp only [hε, he, hn₁, hn₃, hf₁, hf₂] at riY riZ rjX rjZ rkX rkY e1 oj ok
  have hα : piercingNumber q i * (1 + u - v) = u := by
    have R := N.height' hij hjk hik
    have e : piercingNumber q i * (q i i + q i j + q i k - 1) = q i i := by
      unfold piercingNumber; rw [sum_three' _ hij hjk hik, div_mul_cancel₀ _ R.ne']
    refine mul_right_cancel₀ X0.ne' ?_
    rw [hu, xj] at e; linear_combination e
  have hβ : piercingNumber q j * (l + c - H) = l := by
    have R := N.height' hij.symm hik hjk
    have e : piercingNumber q j * (q j j + q j i + q j k - 1) = q j j := by
      unfold piercingNumber; rw [sum_three' _ hij.symm hik hjk, div_mul_cancel₀ _ R.ne']
    refine mul_right_cancel₀ Y0.ne' ?_
    rw [hl, hc] at e; linear_combination e + piercingNumber q j * hH
  have hγ : piercingNumber q k * (1 + t - g) = 1 := by
    have R := N.height' hik.symm hij hjk.symm
    have e : piercingNumber q k * (q k k + q k i + q k j - 1) = q k k := by
      unfold piercingNumber; rw [sum_three' _ hik.symm hij hjk.symm, div_mul_cancel₀ _ R.ne']
    refine mul_right_cancel₀ (mul_pos o0 Z0).ne' ?_
    rw [ho, ht] at e; linear_combination e + piercingNumber q k * hg
  have pos : ∀ {w r : ℝ}, 0 < w → 0 < w * r → 0 < r := fun w0 h => pos_of_mul_pos_right h w0.le
  have non : ∀ {w r : ℝ}, 0 < w → 0 ≤ w * r → 0 ≤ r := fun w0 h => nonneg_of_mul_nonneg_right h w0
  have v0 : 0 < v := pos X0 (by linarith only [xj, S.below i j hij])
  have l0 : 0 < l := pos Y0 (by linarith only [hl, N.pos j j])
  have c0 : 0 < c := pos Y0 (by linarith only [hc, N.pos j k])
  have H0 : 0 < H := pos Y0 (by linarith only [hH, S.below j i hij.symm])
  have oZ := mul_pos o0 Z0
  have g0 : 0 < g := pos oZ (by linarith only [hg, S.below k i hik.symm])
  have t0 : 0 < t := pos oZ (by linarith only [ht, N.pos k j])
  have Q1 := sum_ge_one S hN hjk.symm hij.symm hik.symm njk.le
  have P1 := sum_ge_one S hN hij hjk hik nji.le
  have Q0 : 0 ≤ t * o + o - 1 - g * o := non Z0 (by linarith only [Q1, ho, ht, zi])
  have vu : 0 ≤ u - v := non X0 (by linarith only [P1, hu, xj])
  obtain ⟨f', t', Cp⟩ := S.cap
  have Sk : 0 < q k i + q k j - 1 := sub_pos.2 (N.one hik.symm hij hjk.symm (sum_le Cp (not_opens hN)))
  have gt : 0 < t - g := pos oZ (by linarith only [Sk, hg, ht])
  have e2 : ∀ l n, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] n = P x l - P x n := fun l n => (sub_sub_sub_cancel_right _ _ _).symm
  have s1 : ⟪G i, P x j - P x k⟫ ≤ 0 := by rw [inner_sub_right]; linarith only [nij, nik]
  have s2 : ⟪h, P x j - P x k⟫ ≤ 0 := by rw [inner_sub_right]; linarith only [near]
  have base : q i j * γ ≤ q i k * (1 - γ - α) := by
    by_contra c
    refine hN (BaseEdgeRows.base_edge_piercing x q S.faces S.coord S.below k j i hjk.symm hij.symm hik.symm _ (e2 j k).symm
      (piercingNumber q) (fun _ => rfl) (G i) h (S.normal i) hh s1 s2 (by rw [hαe, hγe]; exact not_le.1 c))
  have low := mt (locally_near_side S hij hjk hik nij.le nik nji njk nki nkj hh near) hN
  have two : l < H → u ≤ (1 - v) * ε := fun lH => by
    by_contra c
    refine hN (locallyForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below j i k hij.symm hik hjk ?_ (G i) (S.normal i) (.inr ?_))
    · rw [hl]; linarith only [mul_pos (sub_pos.2 lH) Y0, hH]
    · change 0 < ⟪G i, (q i j + q i k - 1) • P x j + q i i • P x i⟫
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, S.one i, hε, hu, xj]
      linarith only [mul_pos (sub_pos.2 (not_le.1 c)) X0]
  rw [hαe] at hα
  rw [hβe] at hβ
  rw [hγe] at hγ
  simp only [hαe, hβe, hγe] at csum
  have α0 := hαe ▸ cpos i
  have β0 := hβe ▸ cpos j
  have γ0 := hγe ▸ cpos k
  constructor
  case u0 => exact pos X0 (by linarith only [hu, N.pos i i])
  case y0 => exact pos X0 (by linarith only [xk, S.below i k hik])
  case v1 => exact sub_pos.1 (pos X0 (by linarith only [T1, xj]))
  case cH => exact sub_pos.1 (pos Y0 (by linarith only [S.below j k hjk, hc, yi]))
  case Hc => exact sub_pos.1 (pos Y0 (by linarith only [T2, hc, hH]))
  case gt => exact sub_pos.1 gt
  case j1 => exact sub_pos.1 (pos Z0 (by linarith only [S.below k j hjk.symm, ht, zi]))
  case ij =>
    have m := minor_pos N hij
    rw [hu, hl, xj] at m
    exact sub_pos.1 (pos (mul_pos X0 Y0) (by linear_combination m - q j i * xk))
  case jk =>
    have m := minor_pos N hjk
    rw [hl, ho, hc, ht] at m
    exact sub_pos.1 (pos (mul_pos Y0 oZ) (by linear_combination m))
  case ik =>
    have m := minor_pos N hik
    rw [hu, ho] at m
    exact sub_pos.1 (pos (mul_pos X0 Z0) (by linear_combination m))
  case iY => refine mul_right_cancel₀ Y0.ne' ?_; rw [hl, hc] at riY; linear_combination riY - yi
  case iZ => refine mul_right_cancel₀ Z0.ne' ?_; rw [ho, ht] at riZ; linear_combination riZ - zi
  case jX => refine mul_right_cancel₀ X0.ne' ?_; rw [hu, xj] at rjX; linear_combination rjX
  case jZ => refine mul_right_cancel₀ Z0.ne' ?_; rw [ho, ht] at rjZ; linear_combination rjZ - zi
  case kX => refine mul_right_cancel₀ X0.ne' ?_; rw [hu, xj] at rkX; linear_combination rkX + (f₂ - 1) * xk
  case kY => refine mul_right_cancel₀ Y0.ne' ?_; rw [hl, hc] at rkY; linear_combination rkY - yi
  case jY => rw [hl, hc] at oj; exact sub_pos.1 (pos Y0 (by linear_combination oj - yi))
  case kZ => rw [ho, ht] at ok; exact sub_pos.1 (pos Z0 (by linear_combination ok - zi))
  case hX => refine mul_right_cancel₀ (mul_pos X0 w0).ne' ?_; rw [hu, xj, hh₁, hh₂, hh₃] at cX; linear_combination cX + (h₂ - 1) * w * xk
  case hY => refine mul_right_cancel₀ (mul_pos Y0 w0).ne' ?_; rw [hl, hc, hh₁, hh₂, hh₃] at cY; linear_combination cY - w * yi
  case hZ => refine mul_right_cancel₀ (mul_pos Z0 w0).ne' ?_; rw [ho, ht, hh₁, hh₂, hh₃] at cZ; linear_combination cZ - w * zi
  case h₂1 =>
    have m := (base_lt hh j).trans_eq ((cap_height hh i).symm.trans hwi)
    rw [hh₂] at m
    exact lt_of_mul_lt_mul_right (m.trans_eq (one_mul w).symm) w0.le
  case wl =>
    have m := sum_ge_one S hN hjk hik.symm hij.symm nkj.le
    rw [hl, hc] at m
    refine le_of_mul_le_mul_right (a := q j i) ?_ Y0
    linear_combination m + yi
  case yu =>
    have m := sum_ge_one S hN hik hjk.symm hij nki.le
    rw [hu] at m
    refine le_of_mul_le_mul_right (a := q i k) ?_ X0
    linear_combination m + xk
  case near => rw [hh₂, hh₃] at near; exact le_of_mul_le_mul_right near w0
  case kj =>
    have m := N.pierce' hjk.symm hij.symm hik.symm
    rw [hl, ho, hc, ht] at m
    exact sub_pos.1 (pos (mul_pos Y0 oZ) (by linear_combination m - o * q k i * yi + c * q j i * zi))
  case base =>
    rw [xj] at base
    exact sub_nonneg.1 (non X0 (by linear_combination base + γ * xk))
  case low =>
    rw [not_lt, hu, hl, xj] at low
    exact sub_nonneg.1 (non (mul_pos X0 Y0) (by linear_combination low - v * q i k * hH))
  all_goals first
    | assumption | linarith only [vu] | linarith only [nij, hε] | linarith only [nik, he] | linarith only [nji, hn₁] | linarith only [njk, hn₃] | linarith only [nki, hf₁] | linarith only [nkj, hf₂]

/-- The rows in letters. -/
theorem rows (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (nij : ⟪G i, P x j⟫ < 0) (nik : 0 < ⟪G i, P x k⟫) (nji : 0 < ⟪G j, P x i⟫) (njk : 0 < ⟪G j, P x k⟫) (nki : 0 < ⟪G k, P x i⟫)
    (nkj : 0 < ⟪G k, P x j⟫) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (near : ⟪h, P x j⟫ ≤ ⟪h, P x k⟫)
    {u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ w α β γ D E a b d s : ℝ}
    (C : Coordinates x q G h i j k u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ w α β γ D E a b d s) :
    Rows u v y l c H g t o α β γ D E a b d s := by
  obtain ⟨hu, xj, xk, hl, hc, hH, ho, ht, hg, hε, he, hn₁, hn₃, hf₁, hf₂, w0, hwi, hwj, hwk, hh₁, hh₂, hh₃, hα, hβ, hγ, hD, hE, ha, hb, hd, hs⟩ := C
  have N := S.nums
  have N0 := rowN S hN hij hjk hik nij.le nik nji njk nki nkj hh near
  obtain ⟨T1, T2, -, T4⟩ := tip_facts S hN hij hjk hik nki.le
  obtain ⟨cpos, csum⟩ : (∀ l, 0 < piercingNumber q l) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have X0 := N.pos i k
  have Y0 := N.pos j i
  have Z0 := N.pos k i
  have I0 : 0 < ⟪P x i, P x i⟫ := real_inner_self_pos.2 (S.edge_ne i)
  have J0 : 0 < ⟪P x j, P x j⟫ := real_inner_self_pos.2 (S.edge_ne j)
  have K0 : 0 < ⟪P x k, P x k⟫ := real_inner_self_pos.2 (S.edge_ne k)
  have o0 : 0 < o := pos_of_mul_pos_left (ho ▸ N.pos k k) Z0.le
  have oZ := mul_pos o0 Z0
  have yi : (1 + H) * q j i = 1 := by linear_combination -hH
  have zi : (1 + g * o) * q k i = 1 := by linear_combination -hg
  have pos : ∀ {w r : ℝ}, 0 < w → 0 < w * r → 0 < r := fun w0 h => pos_of_mul_pos_right h w0.le
  have non : ∀ {w r : ℝ}, 0 < w → 0 ≤ w * r → 0 ≤ r := fun w0 h => nonneg_of_mul_nonneg_right h w0
  have hγ' : γ * (1 + t - g) = 1 := by
    have R := N.height' hik.symm hij hjk.symm
    have e : piercingNumber q k * (q k k + q k i + q k j - 1) = q k k := by
      unfold piercingNumber; rw [sum_three' _ hik.symm hij hjk.symm, div_mul_cancel₀ _ R.ne']
    refine mul_right_cancel₀ oZ.ne' ?_
    rw [ho, ht, hγ] at e; linear_combination e + γ * hg
  have Q1 := sum_ge_one S hN hjk.symm hij.symm hik.symm njk.le
  have P1 := sum_ge_one S hN hij hjk hik nji.le
  have Q0 : 0 ≤ t * o + o - 1 - g * o := non Z0 (by linarith only [Q1, ho, ht, zi])
  have vu : 0 ≤ u - v := non X0 (by linarith only [P1, hu, xj])
  obtain ⟨f', t', Cp⟩ := S.cap
  have Sk : 0 < q k i + q k j - 1 := sub_pos.2 (N.one hik.symm hij hjk.symm (sum_le Cp (not_opens hN)))
  have gt : 0 < t - g := pos oZ (by linarith only [Sk, hg, ht])
  have hQ : q k k + q k j - 1 = (t * o + o - 1 - g * o) * q k i := by rw [ho, ht]; linear_combination zi
  have r1 := rowPV S hN (a := i) (b := j) (d := k) hij hjk hik
  have r2 := rowPV S hN (a := j) (b := i) (d := k) hij.symm hik hjk
  have r3 := rowPV S hN (a := j) (b := k) (d := i) hjk hik.symm hij.symm
  have r4 := cut_first S hN hij hjk hik nji.le (p := u - v) vu (by rw [hu, xj]; ring)
  have r5 := cut_second S hN hij hjk hik njk.le Q0 hQ
  have e2 : ∀ l n, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] n = P x l - P x n := fun l n => (sub_sub_sub_cancel_right _ _ _).symm
  have s1 : ⟪G i, P x j - P x k⟫ ≤ 0 := by rw [inner_sub_right]; linarith only [nij, nik]
  have s2 : ⟪h, P x j - P x k⟫ ≤ 0 := by rw [inner_sub_right]; linarith only [near]
  have r6 := (BaseEdgeHeights.three_heights_along x q S.faces S.coord S.below hN k j i hjk.symm hij.symm hik.symm _ (e2 j k).symm (G i) h
    (S.normal i) hh s1 s2).2.1
  have r7 := (BaseEdgeRows.two_rows x q S.faces S.coord S.below hN k j i hjk.symm hij.symm hik.symm (P x k) (P x j) (P x i) rfl rfl rfl (G i) h
    (S.normal i) hh nik s1 s2 (t * o + o - 1 - g * o) (.inl ⟨G j, S.normal j, njk.le, hQ.le⟩)).1
  change ⟪Q x i, P x j - P x k⟫ ≤ 0 at r6
  obtain ⟨c1, c2, -, c3, -⟩ := clipped_good S hN hij hjk hik nki.le N0
  have c4 := height_first S hN hij hjk hik nki.le c2
  have c5 := mt (locally_of_clipped_view S hij hjk hik nji.le nki.le nkj N0) hN
  simp only [hα, hβ, hγ, hs, not_lt, Q_expand S _ hij hjk hik, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)]
    at r1 r2 r3 r4 r5 r6 r7 c3 c4 c5 N0 csum
  have α0 := hα ▸ cpos i
  have β0 := hβ ▸ cpos j
  have γ0 := hγ ▸ cpos k
  have s0 : 0 < s := by
    rw [hs] at c1
    exact pos_of_mul_pos_left ((N.pos j j).trans_le c1) T2.le
  have mXI := mul_pos X0 I0
  have mYI := mul_pos Y0 I0
  have mZI := mul_pos oZ I0
  rw [ha] at T4
  rw [hu, xj] at T4 N0
  rw [hu, xj] at r6 c3
  rw [ho, ht] at N0 r7
  rw [hl, hc] at c3 c5
  rw [hD, hE, ha, hb, hd] at N0
  rw [hE, ha, hb, hd] at r1
  rw [hD, hE, ha, hb, hd] at r2
  rw [hD, ha, hb, hd] at r3
  rw [hD, hd] at r4
  rw [hD, ha, hb, hd] at r5
  rw [hD, hE, ha, hb, hd] at r6
  rw [hD, ha, hd] at r7
  rw [hD, ha, hb, hd] at c3
  rw [ha] at c4
  rw [hD, ha, hb, hd] at c5
  constructor
  case D0 => exact pos I0 (by linarith only [hD, J0])
  case E0 => exact pos I0 (by linarith only [hE, K0])
  case a0 => exact non I0 (by linarith only [ha, S.acute hN i j hij])
  case b0 => exact non I0 (by linarith only [hb, S.acute hN i k hik])
  case d0 => exact non I0 (by linarith only [hd, S.acute hN j k hjk])
  case a1 => exact sub_pos.1 (pos mXI (by linear_combination T4))
  case N0 => exact sub_nonneg.1 (non (mul_pos mZI X0) (by linear_combination N0 + (⟪P x i, P x i⟫ * q i k * (u + v * a - b)) * hg))
  case ijk => exact non I0 (by linear_combination r1)
  case jik => exact non I0 (by linear_combination r2)
  case jki => exact sub_nonneg.1 (non I0 (by linear_combination r3))
  case base₁ => exact sub_nonneg.1 (non mXI (by linear_combination r6 + (D + d) * ⟪P x i, P x i⟫ * xk))
  case base₂ => exact sub_nonneg.1 (non mZI (by linear_combination r7))
  case cut₁ => exact sub_nonneg.1 (non I0 (by linear_combination r4))
  case cut₂ =>
    have g1 : 0 < 1 - γ := by linarith only [csum, α0, β0]
    have e : γ / (1 - γ) * (t - g) = 1 := by
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq g1.ne']; linear_combination hγ'
    have m := mul_nonneg gt.le r5
    refine sub_nonneg.1 (non I0 ?_)
    generalize γ / (1 - γ) = z at m e
    linear_combination m - (b + (t * o + o - 1 - g * o) * d) * ⟪P x i, P x i⟫ * e
  case s0 => exact s0
  case s1 => exact pos I0 (by linear_combination c4)
  case view => exact sub_nonneg.1 (non mYI (by linear_combination c5 - (1 - s * a) * ⟪P x i, P x i⟫ * hH))
  case cross =>
    rcases lt_or_ge (u * q i k * ⟪P x i, P x i⟫ + 0) 0 with c | c
    · exact absurd c (by rw [add_zero, ← hu]; exact (mul_pos (N.pos i i) I0).le.not_gt)
    by_cases f : 0 ≤ u + v * a - b - s * (v * D + u * a + d)
    · exact .inr (sub_nonneg.1 f)
    · refine .inl (mul_right_cancel₀ Y0.ne' ?_)
      have m := mul_neg_of_pos_of_neg mXI (not_le.1 f)
      have := c3 (by linear_combination m)
      linear_combination this + s * hH

/-- The three angles in letters. -/
theorem angles (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {h : ℝ³}
    {u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ w α β γ D E a b d s : ℝ}
    (C : Coordinates x q G h i j k u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ w α β γ D E a b d s) :
    Angles x i j k l c H g t o (t * D + g * a - d) (E + g * b - t * d) (g + t * a + b) := by
  obtain ⟨hu, xj, xk, hl, hc, hH, ho, ht, hg, hε, he, hn₁, hn₃, hf₁, hf₂, w0, hwi, hwj, hwk, hh₁, hh₂, hh₃, hα, hβ, hγ, hD, hE, ha, hb, hd, hs⟩ := C
  have N := S.nums
  have X0 := N.pos i k
  have Y0 := N.pos j i
  have Z0 := N.pos k i
  have I0 : 0 < ⟪P x i, P x i⟫ := real_inner_self_pos.2 (S.edge_ne i)
  have o0 : 0 < o := pos_of_mul_pos_left (ho ▸ N.pos k k) Z0.le
  have mZI := mul_pos (mul_pos o0 Z0) I0
  have yi : (1 + H) * q j i = 1 := by linear_combination -hH
  have zi : (1 + g * o) * q k i = 1 := by linear_combination -hg
  have W : ∀ m : ℝ³, ⟪Q x k - P x i, m⟫ = (o * q k i) * (-(g * ⟪P x i, m⟫) + t * ⟪P x j, m⟫ + ⟪P x k, m⟫) := fun m => by
    rw [Q_expand S k hij hjk hik, ho, ht]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    linear_combination -⟪P x i, m⟫ * hg
  have WI : ⟪Q x k - P x i, P x i⟫ = o * q k i * ⟪P x i, P x i⟫ * -(g + t * a + b) := by
    rw [W, real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), ha, hb]; ring
  have WJ : ⟪Q x k - P x i, P x j⟫ = o * q k i * ⟪P x i, P x i⟫ * (t * D + g * a - d) := by
    rw [W, real_inner_comm (P x j) (P x k), ha, hD, hd]; ring
  have WK : ⟪Q x k - P x i, P x k⟫ = o * q k i * ⟪P x i, P x i⟫ * (E + g * b - t * d) := by
    rw [W, hb, hE, hd]; ring
  generalize t * D + g * a - d = A at WJ
  generalize E + g * b - t * d = B at WK
  generalize g + t * a + b = C at WI
  have WZ : ⟪Q x k - P x i, Q x k⟫ = o * q k i * ⟪P x i, P x i⟫ * (q k i * (t * o * A + o * B - C)) := by
    rw [Q_expand S k hij hjk hik, TipPiercing.comb, ← Q_expand S k hij hjk hik, WI, WJ, WK, ho, ht]; ring
  have WY : ⟪Q x k - P x i, Q x j⟫ = o * q k i * ⟪P x i, P x i⟫ * (q j i * (l * A + c * B - C)) := by
    rw [Q_expand S j hij hjk hik, TipPiercing.comb, WI, WJ, WK, hl, hc]; ring
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_⟩
  · rw [WZ, WK]
    refine mul_lt_mul_of_pos_left ?_ mZI
    linear_combination mul_pos Z0 f - B * zi
  · rw [WZ, WY]
    refine mul_lt_mul_of_pos_left ?_ mZI
    linear_combination mul_pos (mul_pos Z0 Y0) f + q k i * (t * o * A + o * B - C) * yi - q j i * (l * A + c * B - C) * zi
  · rw [WZ]
    exact mul_pos mZI (mul_pos Z0 f)

end OneWrongSignLetters

end MinimalityExtra
