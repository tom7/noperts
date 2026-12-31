module

public import MinimalityExtra.TieInAPairViews

/-!
# The heights of seven points that are not locally Rupert, in two kinds of views

The seven points are those of `TieInAPairViews.lean`. The solid is not locally Rupert, so no view is unimodal.

- `front`, `front_five`, `front_large`: the heights in the view `K` for `a = 1`. `no_top`, `level_row'`: the contradictions, without geometry.
- `edge_heights`: the view along the edge from `K` to `X = a J + u K`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TiePair

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry MinimalityExtra.SixVertices MinimalityExtra.ThreeLargeEntries
open MinimalityExtra.LeverPentagon (locallyRupert_of_outline)

variable {N : Nums} {P : Fin 3 → ℝ³}

/-! ## Heights -/

theorem inner_vec (r : Fin 3 → ℝ) (w : ℝ³) : ⟪vec P r, w⟫ = r 0 * ⟪P 0, w⟫ + r 1 * ⟪P 1, w⟫ + r 2 * ⟪P 2, w⟫ := by
  simp only [vec, inner_add_left, real_inner_smul_left]

theorem inner_vec' (r : Fin 3 → ℝ) (w : ℝ³) : ⟪w, vec P r⟫ = r 0 * ⟪w, P 0⟫ + r 1 * ⟪w, P 1⟫ + r 2 * ⟪w, P 2⟫ := by
  simp only [vec, inner_add_right, real_inner_smul_right]

theorem pt0 (w : ℝ³) : ⟪pt N P 0, w⟫ = ⟪P 0, w⟫ := by rw [pt, inner_vec]; simp [Nums.e]
theorem pt1 (w : ℝ³) : ⟪pt N P 1, w⟫ = ⟪P 1, w⟫ := by rw [pt, inner_vec]; simp [Nums.e]
theorem pt2 (w : ℝ³) : ⟪pt N P 2, w⟫ = ⟪P 2, w⟫ := by rw [pt, inner_vec]; simp [Nums.e]
theorem pt3 (w : ℝ³) : ⟪pt N P 3, w⟫ = N.a * ⟪P 1, w⟫ + N.u * ⟪P 2, w⟫ := by rw [pt, inner_vec]; simp [Nums.e]
theorem pt4 (w : ℝ³) : ⟪pt N P 4, w⟫ = N.b * ⟪P 0, w⟫ + N.v * ⟪P 2, w⟫ := by rw [pt, inner_vec]; simp [Nums.e]
theorem pt5 (w : ℝ³) : ⟪pt N P 5, w⟫ = N.p * ⟪P 0, w⟫ + N.q * ⟪P 1, w⟫ := by rw [pt, inner_vec]; simp [Nums.e]
theorem pt6 (w : ℝ³) : ⟪pt N P 6, w⟫ = N.c₁ * ⟪P 0, w⟫ + N.c₂ * ⟪P 1, w⟫ + N.c₃ * ⟪P 2, w⟫ := by rw [pt, inner_vec]; simp [Nums.e]

/-- The ends of one diagonal are not lower than the ends of the other one. -/
def Diag (x : Fin 7 → ℝ³) (a b c d : Fin 7) (w : ℝ³) : Prop := ⟪x b, w⟫ ≤ ⟪x a, w⟫ ∧ ⟪x d, w⟫ ≤ ⟪x a, w⟫ ∧ ⟪x b, w⟫ ≤ ⟪x c, w⟫ ∧ ⟪x d, w⟫ ≤ ⟪x c, w⟫

theorem diagonals {x : Fin 7 → ℝ³} {w : ℝ³} (hL : ¬ IsLocallyRupert (univ.image x)) {a b c d : Fin 7} (inj : Function.Injective ![a, b, c, d]) (h : HasOutline x w ![a, b, c, d]) :
    Diag x a b c d w ∨ Diag x b c d a w := by
  have T : ∀ s : Fin 4, ∃ i, i ≠ s ∧ i ≠ s + 1 ∧ ⟪x (![a, b, c, d] (i - 1)), w⟫ ≤ ⟪x (![a, b, c, d] i), w⟫ ∧ ⟪x (![a, b, c, d] (i + 1)), w⟫ ≤ ⟪x (![a, b, c, d] i), w⟫ := by
    intro s
    by_contra! k
    refine hL (locallyRupert_of_outline (by norm_num) inj h s fun i i1 i2 => ?_)
    by_contra! h'
    exact absurd h'.2 (not_le.2 (k i i1 i2 h'.1))
  have key : ∀ s i : Fin 4, i ≠ s → i ≠ s + 1 → i = s + 2 ∨ i = s + 3 := by decide
  have T' : ∀ s : Fin 4, (⟪x (![a, b, c, d] (s + 2 - 1)), w⟫ ≤ ⟪x (![a, b, c, d] (s + 2)), w⟫ ∧ ⟪x (![a, b, c, d] (s + 2 + 1)), w⟫ ≤ ⟪x (![a, b, c, d] (s + 2)), w⟫) ∨
      (⟪x (![a, b, c, d] (s + 3 - 1)), w⟫ ≤ ⟪x (![a, b, c, d] (s + 3)), w⟫ ∧ ⟪x (![a, b, c, d] (s + 3 + 1)), w⟫ ≤ ⟪x (![a, b, c, d] (s + 3)), w⟫) := fun s => by
    obtain ⟨i, i1, i2, i3⟩ := T s
    rcases key s i i1 i2 with rfl | rfl
    exacts [.inl i3, .inr i3]
  have t0 : (⟪x b, w⟫ ≤ ⟪x c, w⟫ ∧ ⟪x d, w⟫ ≤ ⟪x c, w⟫) ∨ (⟪x c, w⟫ ≤ ⟪x d, w⟫ ∧ ⟪x a, w⟫ ≤ ⟪x d, w⟫) := T' 0
  have t1 : (⟪x c, w⟫ ≤ ⟪x d, w⟫ ∧ ⟪x a, w⟫ ≤ ⟪x d, w⟫) ∨ (⟪x d, w⟫ ≤ ⟪x a, w⟫ ∧ ⟪x b, w⟫ ≤ ⟪x a, w⟫) := T' 1
  have t2 : (⟪x d, w⟫ ≤ ⟪x a, w⟫ ∧ ⟪x b, w⟫ ≤ ⟪x a, w⟫) ∨ (⟪x a, w⟫ ≤ ⟪x b, w⟫ ∧ ⟪x c, w⟫ ≤ ⟪x b, w⟫) := T' 2
  have t3 : (⟪x a, w⟫ ≤ ⟪x b, w⟫ ∧ ⟪x c, w⟫ ≤ ⟪x b, w⟫) ∨ (⟪x b, w⟫ ≤ ⟪x c, w⟫ ∧ ⟪x d, w⟫ ≤ ⟪x c, w⟫) := T' 3
  unfold Diag
  tauto

theorem diag_closed (x : Fin 7 → ℝ³) (a b c d : Fin 7) : IsClosed {w | Diag x a b c d w} := by
  have h : ∀ A B : ℝ³, IsClosed {w : ℝ³ | ⟪A, w⟫ ≤ ⟪B, w⟫} := fun A B => isClosed_le (by fun_prop) (by fun_prop)
  exact (h _ _).inter ((h _ _).inter ((h _ _).inter (h _ _)))

theorem diag_limit {x : Fin 7 → ℝ³} {a b c d : Fin 7} {V D : ℝ³} (h : ∀ᶠ τ : ℝ in 𝓝[>] 0, Diag x a b c d (V + τ • D) ∨ Diag x b c d a (V + τ • D)) : Diag x a b c d V ∨ Diag x b c d a V :=
  ((diag_closed x a b c d).union (diag_closed x b c d a)).mem_of_tendsto (tends V D) h

/-! ## The view `K` -/

theorem third_eq : vec P third = P 2 := by simp [vec, third]

theorem third_ne : ∃ i, third i ≠ 0 := ⟨2, by simp [third]⟩

theorem self_pos (hD : det3 (P 0) (P 1) (P 2) ≠ 0) : 0 < ⟪P 2, P 2⟫ :=
  real_inner_self_pos.2 (third_eq (P := P) ▸ vec_ne hD third_ne)

/-- Two pairs with the same weighted sum, where the numbers of one pair are not smaller than those of the other pair. Then all four are equal. -/
theorem flat {s t m n x y z w : ℝ} (hs : 0 < s) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (e : s + t = m + n) (E : s * x + t * y = m * z + n * w) (h1 : z ≤ x) (h2 : w ≤ x) (h3 : z ≤ y) (h4 : w ≤ y) :
    x = w ∧ y = w ∧ z = w := by
  have ez : (s + t) * z = (m + n) * z := by rw [e]
  have ew : (s + t) * w = (m + n) * w := by rw [e]
  have key : z = w := by
    rcases lt_trichotomy z w with h | h | h
    · nlinarith [mul_nonneg hs.le (sub_nonneg.2 h2), mul_nonneg ht.le (sub_nonneg.2 h4), mul_pos hm (sub_pos.2 h)]
    · exact h
    · nlinarith [mul_nonneg hs.le (sub_nonneg.2 h1), mul_nonneg ht.le (sub_nonneg.2 h3), mul_pos hn (sub_pos.2 h)]
  subst key
  refine ⟨h1.antisymm' ?_, h3.antisymm' ?_, rfl⟩
  · by_contra! h
    nlinarith [mul_pos hs (sub_pos.2 h), mul_nonneg ht.le (sub_nonneg.2 h3)]
  · by_contra! h
    nlinarith [mul_pos ht (sub_pos.2 h), mul_nonneg hs.le (sub_nonneg.2 h1)]

/-- The number that says which diagonal of `K`, `Y`, `Z`, `J` is in front in the view `K`. -/
def Nums.A (N : Nums) : ℝ := N.p * (1 - N.v) - N.b * (1 - N.q)

/-- **The outline `K`, `Y`, `Z`, `J` in the view `K`.** -/
theorem front (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (G : N.Good) (ha : N.a = 1) (b1 : 1 ≤ N.b) (hZ : N.b * (1 - N.q) < N.p) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) :
    0 < N.A ∧ Diag (pt N P) 2 4 5 1 (P 2) ∨ N.A < 0 ∧ Diag (pt N P) 4 5 1 2 (P 2) := by
  have K := self_pos hD
  have pq := G.pq
  have ev : ∀ᶠ τ : ℝ in 𝓝[>] 0, Diag (pt N P) 2 4 5 1 (P 2 + τ • vec P ![-1, 1, 0]) ∨ Diag (pt N P) 4 5 1 2 (P 2 + τ • vec P ![-1, 1, 0]) := by
    have o := outline_ev (N := N) (r := third) (d := ![-1, 1, 0]) (c := ![2, 4, 5, 1]) hD third_ne fun i => by
      fin_cases i
      exacts [ck_24 G b1 one_pos, ck_45 G ha b1 hZ (.inr (by linarith)), ck_51 G hZ ha (by linarith), ck_12 G ha (by norm_num)]
    filter_upwards [o] with τ o
    rw [third_eq] at o
    exact diagonals hL (by decide) o
  have E : ∀ w, N.b * ⟪pt N P 5, w⟫ + (N.p - N.b * (1 - N.q)) * ⟪pt N P 2, w⟫ - (N.p * ⟪pt N P 4, w⟫ + N.b * N.q * ⟪pt N P 1, w⟫) = N.A * ⟪P 2, w⟫ := fun w => by
    rw [pt5, pt4, pt2, pt1, Nums.A]; ring
  have s0 := sub_pos.2 hZ
  have bq := mul_pos G.b G.q
  have L := diag_limit ev
  rcases lt_trichotomy N.A 0 with hA | hA | hA
  · refine .inr ⟨hA, L.resolve_left fun ⟨h1, h2, h3, h4⟩ => ?_⟩
    have E := E (P 2)
    have := mul_neg_of_neg_of_pos hA K
    rcases le_total ⟪pt N P 4, P 2⟫ ⟪pt N P 1, P 2⟫ with h | h
    · nlinarith [mul_nonneg G.b.le (sub_nonneg.2 h4), mul_nonneg s0.le (sub_nonneg.2 h2), mul_nonneg G.p.le (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg G.b.le (sub_nonneg.2 h3), mul_nonneg s0.le (sub_nonneg.2 h1), mul_nonneg bq.le (sub_nonneg.2 h)]
  · exfalso
    have eq : ∀ᶠ τ : ℝ in 𝓝[>] 0, ⟪pt N P 1, P 2 + τ • vec P ![-1, 1, 0]⟫ = ⟪pt N P 2, P 2 + τ • vec P ![-1, 1, 0]⟫ ∧ ⟪pt N P 4, P 2 + τ • vec P ![-1, 1, 0]⟫ = ⟪pt N P 2, P 2 + τ • vec P ![-1, 1, 0]⟫ := by
      filter_upwards [ev] with τ h
      have E := E (P 2 + τ • vec P ![-1, 1, 0])
      rw [hA, zero_mul, sub_eq_zero] at E
      rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · obtain ⟨-, a2, a3⟩ := flat G.b s0 G.p bq (by ring) E h3 h4 h1 h2
        exact ⟨a2.symm, a3.trans a2.symm⟩
      · obtain ⟨a1, a2, -⟩ := flat G.p bq G.b s0 (by ring) E.symm h1 h2 h3 h4
        exact ⟨a2, a1⟩
    have cl : IsClosed {w : ℝ³ | ⟪pt N P 1, w⟫ = ⟪pt N P 2, w⟫ ∧ ⟪pt N P 4, w⟫ = ⟪pt N P 2, w⟫} := (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
    obtain ⟨k1, k2⟩ := cl.mem_of_tendsto (tends _ _) eq
    obtain ⟨τ, ⟨h1, h2⟩, h0⟩ := (eq.and self_mem_nhdsWithin).exists
    have h0 : 0 < τ := h0
    simp only [inner_add_right, real_inner_smul_right] at h1 h2
    have l1 : ⟪pt N P 1, vec P ![-1, 1, 0]⟫ = ⟪pt N P 2, vec P ![-1, 1, 0]⟫ := mul_left_cancel₀ h0.ne' (by linarith)
    have l2 : ⟪pt N P 4, vec P ![-1, 1, 0]⟫ = ⟪pt N P 2, vec P ![-1, 1, 0]⟫ := mul_left_cancel₀ h0.ne' (by linarith)
    simp only [pt1, pt2, pt4] at k1 k2 l1 l2
    refine vec_ne hD (r := ![-N.b, N.b, -(N.b + N.v - 1)]) ⟨1, by simpa using G.b.ne'⟩ (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    have e : ∀ w, ⟪vec P ![-N.b, N.b, -(N.b + N.v - 1)], w⟫ = N.b * (⟪P 1, w⟫ - ⟪P 2, w⟫) - (N.b * ⟪P 0, w⟫ + N.v * ⟪P 2, w⟫ - ⟪P 2, w⟫) := fun w => by
      rw [inner_vec]; simp; ring
    have e' : vec P ![-N.b, N.b, -(N.b + N.v - 1)] = N.b • vec P ![-1, 1, 0] - (N.b + N.v - 1) • P 2 := by
      simp [vec]; module
    rw [e]
    have z1 : ⟪P 1, vec P ![-N.b, N.b, -(N.b + N.v - 1)]⟫ = ⟪P 2, vec P ![-N.b, N.b, -(N.b + N.v - 1)]⟫ := by
      rw [e', inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, l1, k1]
    have z2 : N.b * ⟪P 0, vec P ![-N.b, N.b, -(N.b + N.v - 1)]⟫ + N.v * ⟪P 2, vec P ![-N.b, N.b, -(N.b + N.v - 1)]⟫ = ⟪P 2, vec P ![-N.b, N.b, -(N.b + N.v - 1)]⟫ := by
      rw [e', inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
      linear_combination N.b * l2 - (N.b + N.v - 1) * k2
    rw [z1, z2]; ring
  · refine .inl ⟨hA, L.resolve_right fun ⟨h1, h2, h3, h4⟩ => ?_⟩
    have E := E (P 2)
    have := mul_pos hA K
    rcases le_total ⟪pt N P 5, P 2⟫ ⟪pt N P 2, P 2⟫ with h | h
    · nlinarith [mul_nonneg G.p.le (sub_nonneg.2 h2), mul_nonneg bq.le (sub_nonneg.2 h4), mul_nonneg G.b.le (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg G.p.le (sub_nonneg.2 h1), mul_nonneg bq.le (sub_nonneg.2 h3), mul_nonneg s0.le (sub_nonneg.2 h)]

/-- The outline `K`, `I`, `Y`, `Z`, `X` in the view `K`. -/
theorem front_five (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (G : N.Good) (ha : N.a = 1) (b1 : 1 < N.b) (hZ : N.b * (1 - N.q) < N.p) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) (h : ⟪pt N P 4, P 2⟫ < ⟪pt N P 5, P 2⟫) :
    ⟪pt N P 3, P 2⟫ ≤ ⟪pt N P 5, P 2⟫ := by
  by_contra! h'
  have K := self_pos hD
  have pq := G.pq
  have o := outline_ev (N := N) (r := third) (d := ![1, -1, 0]) (c := ![2, 0, 4, 5, 3]) hD third_ne fun i => by
    fin_cases i
    exacts [ck_20 G b1 (by norm_num), ck_04 G b1 (by norm_num), ck_45 G ha b1.le hZ (.inl b1), ck_53 G hZ ha (by linarith), ck_32 G ha one_pos]
  rw [third_eq] at o
  have hI : ⟪pt N P 0, P 2⟫ < ⟪pt N P 2, P 2⟫ ∨ ⟪pt N P 0, P 2⟫ < ⟪pt N P 4, P 2⟫ := by
    by_contra! k
    rw [pt0, pt2, pt4] at k
    nlinarith [mul_pos G.v K, mul_nonneg (sub_pos.2 b1).le (K.le.trans k.1)]
  have hI' : ∀ᶠ τ : ℝ in 𝓝[>] 0, ⟪pt N P 0, P 2 + τ • vec P ![1, -1, 0]⟫ < ⟪pt N P 2, P 2 + τ • vec P ![1, -1, 0]⟫ ∨ ⟪pt N P 0, P 2 + τ • vec P ![1, -1, 0]⟫ < ⟪pt N P 4, P 2 + τ • vec P ![1, -1, 0]⟫ :=
    hI.elim (fun h => (lt_ev _ h).mono fun _ => .inl) fun h => (lt_ev _ h).mono fun _ => .inr
  obtain ⟨τ, ⟨⟨o, i0⟩, i1⟩, i2⟩ := (((o.and hI').and (lt_ev _ h)).and (lt_ev _ h')).exists
  refine hL (locallyRupert_of_outline (by norm_num) (by decide) o 4 fun i j1 j2 => ?_)
  fin_cases i
  · exact absurd rfl j2
  · exact i0
  · exact .inr i1
  · exact .inr i2
  · exact absurd rfl j1

/-- The outline `K`, `Y`, `Z`, `X` in the view `K`, if `q` is large. -/
theorem front_large (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (G : N.Good) (ha : N.a = 1) (b1 : 1 < N.b) (q1 : 1 < N.q) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) :
    Diag (pt N P) 2 4 5 3 (P 2) ∨ Diag (pt N P) 4 5 3 2 (P 2) := by
  have p0 := G.p
  have hZ : N.b * (1 - N.q) < N.p := by nlinarith [mul_pos G.b (sub_pos.2 q1)]
  have o := outline_ev (N := N) (r := third) (d := ![2 * N.p, N.q - 1, 0]) (c := ![2, 4, 5, 3]) hD third_ne fun i => by
    fin_cases i
    exacts [ck_24 G b1.le (by linarith), ck_45 G ha b1.le hZ (.inl b1), ck_53 G hZ ha (by nlinarith [mul_pos p0 (sub_pos.2 q1)]), ck_32 G ha (by linarith)]
  rw [third_eq] at o
  exact diag_limit (o.mono fun τ o => diagonals hL (by decide) o)

/-! ## The numbers in the view `K` -/

section Numbers

variable {b u v p q x y k : ℝ}

/-- `Z` can't be higher than `X` and `Y`, if `X` and `Y` are not higher than `K`. -/
theorem no_top (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hZ : b * (1 - q) < p) (low : p * (1 - v) + q * (1 - u) * b < b) (hY : b * x + v * k ≤ k) (hX : y + u * k ≤ k) (zy : b * x + v * k ≤ p * x + q * y) :
    ¬ y + u * k ≤ p * x + q * y := by
  intro zx
  obtain ⟨R, hR⟩ : ∃ R, R = (1 - v) * k - b * x := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (1 - u) * k - y := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by linarith
  have s0 : 0 ≤ s := by linarith
  have L := mul_lt_mul_of_pos_right low hk
  have e : b * (p * x + q * y) = k * (p * (1 - v) + q * (1 - u) * b) - p * R - b * q * s := by rw [hR, hs]; ring
  have i1 : p * R < b * s * (1 - q) := by nlinarith [mul_le_mul_of_nonneg_left zx hb.le]
  have i2 : b * q * s < (b - p) * R := by nlinarith [mul_le_mul_of_nonneg_left zy hb.le]
  have j1 : 0 < s := by
    rcases s0.lt_or_eq with h | h
    · exact h
    · rw [← h] at i1; nlinarith [mul_nonneg hp.le R0]
  have j2 : 0 < b - p := by
    by_contra! h
    nlinarith [mul_pos (mul_pos hb hq) j1, mul_nonneg (neg_nonneg.2 h) R0]
  have j3 : 0 < 1 - q := pos_of_mul_pos_right ((mul_nonneg hp.le R0).trans_lt i1) (mul_pos hb j1).le
  have j4 : R < s := by
    by_contra! h
    nlinarith [mul_nonneg (mul_pos hb j3).le (sub_nonneg.2 h), mul_nonneg R0 (sub_pos.2 hZ).le]
  nlinarith [mul_pos j2 (sub_pos.2 j4), mul_pos j1 (sub_pos.2 hZ)]

/-- `Y` and `Z` have the same height. -/
theorem level_row' (hb : 0 < b) (hq : 0 < q) (hk : 0 < k) (hZ : b * (1 - q) < p) (low : p * (1 - v) + q * (1 - u) * b < b) (hY : b * x + v * k ≤ k) (hX : y + u * k ≤ k) (zy : b * x + v * k = p * x + q * y) (zj : y ≤ p * x + q * y) :
    p * v ≤ (1 - u) * (p - b * (1 - q)) := by
  obtain ⟨R, hR⟩ : ∃ R, R = (1 - v) * k - b * x := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (1 - u) * k - y := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by linarith
  have s0 : 0 ≤ s := by linarith
  have L := mul_lt_mul_of_pos_right low hk
  have e : b * (p * x + q * y) = k * (p * (1 - v) + q * (1 - u) * b) - p * R - b * q * s := by rw [hR, hs]; ring
  have e' : b * (p * x + q * y) = b * k - b * R := by rw [← zy, hR]; ring
  have i2 : b * q * s < (b - p) * R := by nlinarith
  have j2 : 0 < b - p := by
    by_contra! h
    nlinarith [mul_nonneg (mul_pos hb hq).le s0, mul_nonneg (neg_nonneg.2 h) R0]
  have r1 : R ≤ u * k + s := by linarith
  have := mul_le_mul_of_nonneg_left r1 j2.le
  refine le_of_mul_le_mul_right ?_ hk
  nlinarith [mul_nonneg s0 (sub_pos.2 hZ).le]

end Numbers

/-! ## The edge from `K` to `X` -/

theorem exists_ne {lo hi m n : ℝ} (h : lo < hi) (hm : 0 < m) : ∃ ρ, lo < ρ ∧ ρ ≤ hi ∧ ρ * m ≠ n := by
  by_cases k : hi * m = n
  · refine ⟨(lo + hi) / 2, by linarith, by linarith, fun e => ?_⟩
    have := mul_right_cancel₀ hm.ne' (e.trans k.symm)
    linarith
  · exact ⟨hi, h, le_rfl, k⟩

/-- **The view along the edge from `K` to `X`.** If the solid is not locally Rupert, then `Z` is a corner of the outline, and `Y` is lower than its two neighbors. If `K` has the same height as the origin, a tilt decides. -/
theorem edge_heights (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (G : N.Good) (a1 : 1 ≤ N.a) (b1 : 1 ≤ N.b) (u1 : N.u ≤ 1) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) {t : ℝ} (t0 : 0 < t) (t1 : 1 - N.v < t * N.b)
    (hK : 0 < ⟪P 2, vec P (edge N)⟫ ∨ ⟪P 2, vec P (edge N)⟫ = 0 ∧ 1 < N.a ∧ t * ⟪P 2, P 2⟫ < ⟪P 2, P 0⟫) :
    Far N ∧ ⟪pt N P 4, vec P (edge N)⟫ ≤ ⟪pt N P 5, vec P (edge N)⟫ ∧ ⟪pt N P 4, vec P (edge N)⟫ ≤ ⟪pt N P 3, vec P (edge N)⟫ := by
  have G' := G
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  have w := sub_nonneg.2 u1
  have k2 : 0 < 1 - N.c₁ - N.c₂ := by linarith
  have ne : ∃ i, edge N i ≠ 0 := ⟨1, by simpa [edge] using a.ne'⟩
  -- the tilt
  obtain ⟨ρ, l1, l2, l3⟩ := exists_ne (lo := max 0 ((1 - N.v) / N.b)) (hi := t) (n := N.c₃) (max_lt t0 ((div_lt_iff₀ b).2 t1)) k2
  have ρ0 : 0 < ρ := (le_max_left _ _).trans_lt l1
  have ρ1 : 1 - N.v < ρ * N.b := (div_lt_iff₀ b).1 ((le_max_right _ _).trans_lt l1)
  have tip : TipIn N ρ ∨ TipOut N ρ := by
    unfold TipIn TipOut Lex
    rcases lt_trichotomy ((1 - N.u) * (N.c₁ + N.c₂ - 1) + N.a * N.c₃) 0 with h | h | h
    · right; left; linarith
    · rcases l3.lt_or_gt with h' | h'
      · left; right; exact ⟨h, by linarith⟩
      · right; right; exact ⟨by linarith, by linarith⟩
    · left; left; exact h
  -- the heights at the edge
  obtain ⟨V, hV⟩ : ∃ V, V = vec P (edge N) := ⟨_, rfl⟩
  obtain ⟨D, hD'⟩ : ∃ D, D = vec P (tilt ρ) := ⟨_, rfl⟩
  have vv : 0 < N.a * ⟪P 1, V⟫ + (N.u - 1) * ⟪P 2, V⟫ := by
    have := real_inner_self_pos.2 (vec_ne hD ne)
    rw [inner_vec, ← hV] at this
    simpa [edge] using this
  rw [← hV] at hK ⊢
  have g2 : 0 ≤ ⟪P 2, V⟫ := hK.elim le_of_lt fun h => h.1.ge
  have g1 : 0 < ⟪P 1, V⟫ := pos_of_mul_pos_right (a := N.a) (by nlinarith [mul_nonneg w g2]) a.le
  have h13 : ⟪pt N P 1, V⟫ < ⟪pt N P 3, V⟫ := by
    rw [pt1, pt3]
    rcases hK with h | ⟨h, h', -⟩
    · nlinarith [mul_pos u h, mul_nonneg (sub_nonneg.2 a1) g1.le]
    · rw [h]; nlinarith [mul_pos (sub_pos.2 h') g1]
  have h0 : ⟪P 0, V⟫ ≤ 0 → ⟪pt N P 0, V⟫ < ⟪pt N P 1, V⟫ ∧ ⟪pt N P 0, V⟫ < ⟪pt N P 6, V⟫ := fun h => by
    rw [pt0, pt1, pt6]
    exact ⟨h.trans_lt g1, by nlinarith [mul_nonneg (show 0 ≤ 1 - N.c₁ by linarith) (neg_nonneg.2 h), mul_pos c2 g1, mul_nonneg c3.le g2]⟩
  have h04 : 0 < ⟪P 0, V⟫ → ∀ᶠ τ : ℝ in 𝓝[>] 0, ⟪pt N P 0, V + τ • D⟫ < ⟪pt N P 4, V + τ • D⟫ := fun h => by
    rcases hK with k | ⟨k, -, k'⟩
    · refine lt_ev D ?_
      rw [pt0, pt4]
      nlinarith [mul_pos v k, mul_nonneg (sub_nonneg.2 b1) h.le]
    · by_cases e : ⟪pt N P 0, V⟫ < ⟪pt N P 4, V⟫
      · exact lt_ev D e
      · have e' : N.b = 1 := by
          refine b1.antisymm' ?_
          by_contra! b'
          rw [pt0, pt4, k] at e
          exact e (by nlinarith [mul_pos (sub_pos.2 b') h])
        have dk : 0 < ⟪P 2, D⟫ := by
          have e2 : ⟪P 2, vec P (tilt ρ)⟫ = 1 * ⟪P 2, P 0⟫ + 0 * ⟪P 2, P 1⟫ + -ρ * ⟪P 2, P 2⟫ := inner_vec' _ _
          rw [hD', e2]
          nlinarith [mul_le_mul_of_nonneg_right l2 (self_pos hD).le]
        refine lt_ev' ?_ ?_ <;> rw [pt0, pt4, e']
        · rw [k]; ring
        · nlinarith [mul_pos v dk]
  have h05 : Far N → 0 ≤ ⟪P 0, V⟫ → ⟪pt N P 0, V⟫ < ⟪pt N P 5, V⟫ := fun f h => by
    unfold Far at f
    have p1 : 0 < N.p - 1 := by
      by_contra! h'
      nlinarith [mul_nonneg (mul_pos a v).le (neg_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 b1) w) q.le]
    rw [pt0, pt5]
    nlinarith [mul_nonneg p1.le h, mul_pos q g1]
  have h6 : TipOut N ρ → ⟪pt N P 6, V⟫ < ⟪pt N P 0, V⟫ ∨ ⟪pt N P 6, V⟫ < ⟪pt N P 1, V⟫ := fun t => by
    have t' : 0 ≤ (1 - N.u) * (1 - N.c₁ - N.c₂) - N.a * N.c₃ := t.elim le_of_lt fun h => h.1.ge
    by_contra! k
    rw [pt0, pt1, pt6] at k
    have e : N.c₁ * ⟪P 0, V⟫ + (1 - N.c₁) * ⟪P 1, V⟫ ≤ N.c₁ * ⟪P 0, V⟫ + N.c₂ * ⟪P 1, V⟫ + N.c₃ * ⟪P 2, V⟫ := by
      nlinarith [mul_le_mul_of_nonneg_left k.1 c1.le, mul_le_mul_of_nonneg_left k.2 (show 0 ≤ 1 - N.c₁ by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left e a.le, mul_nonneg t' g2, mul_pos k2 vv]
  have s13 := side_13 (ρ := ρ) G' a1 u1
  have s34 := side_34 G' a1 b1 u1 ρ1
  have OL {k : ℕ} {c : Fin (k + 1) → Fin 7} (h : ∀ i, Side N (edge N) (tilt ρ) (c i) (c (i + 1))) : ∀ᶠ τ : ℝ in 𝓝[>] 0, HasOutline (pt N P) (V + τ • D) c := by
    rw [hV, hD']; exact outline_ev hD ne h
  have E13 := lt_ev D h13
  by_contra hF
  rw [not_and, not_and_or, not_le, not_le] at hF
  by_cases f : Far N
  · have s45 := side_45 (ρ := ρ) G' a1 b1 u1 f
    have s50 := side_50 G' b1 u1 ρ0 f
    have hF := hF f
    have E0 : ∀ᶠ τ : ℝ in 𝓝[>] 0, (⟪pt N P 0, V + τ • D⟫ < ⟪pt N P 1, V + τ • D⟫ ∧ ⟪pt N P 0, V + τ • D⟫ < ⟪pt N P 6, V + τ • D⟫) ∨ ⟪pt N P 0, V + τ • D⟫ < ⟪pt N P 5, V + τ • D⟫ := by
      rcases le_or_gt ⟪P 0, V⟫ 0 with h | h
      · filter_upwards [lt_ev D (h0 h).1, lt_ev D (h0 h).2] with τ a b using .inl ⟨a, b⟩
      · filter_upwards [lt_ev D (h05 f h.le)] with τ a using .inr a
    rcases tip with t | t
    · have o := OL (c := ![0, 1, 3, 4, 5]) fun i => by
        fin_cases i
        exacts [side_01 G' a1 b1 u1 ρ0 t, s13, s34, s45, s50]
      rcases hF with hF | hF
      · obtain ⟨τ, ⟨⟨o, e1⟩, e0⟩, e2⟩ := (((o.and E13).and E0).and (lt_ev D hF)).exists
        refine hL (locallyRupert_of_outline (by norm_num) (by decide) o 2 fun i j1 j2 => ?_)
        fin_cases i
        exacts [e0.symm.imp id fun h => h.1, .inr e1, absurd rfl j1, absurd rfl j2, .inl e2]
      · obtain ⟨τ, ⟨⟨o, e1⟩, e0⟩, e2⟩ := (((o.and E13).and E0).and (lt_ev D hF)).exists
        refine hL (locallyRupert_of_outline (by norm_num) (by decide) o 3 fun i j1 j2 => ?_)
        fin_cases i
        exacts [e0.symm.imp id fun h => h.1, .inr e1, .inr e2, absurd rfl j1, absurd rfl j2]
    · have o := OL (c := ![0, 6, 1, 3, 4, 5]) fun i => by
        fin_cases i
        exacts [side_06 G' a1 b1 u1 t, side_61 G' a1 b1 u1 t, s13, s34, s45, s50]
      have E6 : ∀ᶠ τ : ℝ in 𝓝[>] 0, ⟪pt N P 6, V + τ • D⟫ < ⟪pt N P 0, V + τ • D⟫ ∨ ⟪pt N P 6, V + τ • D⟫ < ⟪pt N P 1, V + τ • D⟫ :=
        (h6 t).elim (fun h => (lt_ev D h).mono fun _ => .inl) fun h => (lt_ev D h).mono fun _ => .inr
      rcases hF with hF | hF
      · obtain ⟨τ, ⟨⟨⟨o, e1⟩, e0⟩, e2⟩, e6⟩ := ((((o.and E13).and E0).and (lt_ev D hF)).and E6).exists
        refine hL (locallyRupert_of_outline (by norm_num) (by decide) o 3 fun i j1 j2 => ?_)
        fin_cases i
        exacts [e0.symm.imp id fun h => h.2, e6, .inr e1, absurd rfl j1, absurd rfl j2, .inl e2]
      · obtain ⟨τ, ⟨⟨⟨o, e1⟩, e0⟩, e2⟩, e6⟩ := ((((o.and E13).and E0).and (lt_ev D hF)).and E6).exists
        refine hL (locallyRupert_of_outline (by norm_num) (by decide) o 4 fun i j1 j2 => ?_)
        fin_cases i
        exacts [e0.symm.imp id fun h => h.2, e6, .inr e1, .inr e2, absurd rfl j1, absurd rfl j2]
  · have s40 := side_40 G' b1 u1 ρ0 f
    have E0 : ∀ᶠ τ : ℝ in 𝓝[>] 0, (⟪pt N P 0, V + τ • D⟫ < ⟪pt N P 1, V + τ • D⟫ ∧ ⟪pt N P 0, V + τ • D⟫ < ⟪pt N P 6, V + τ • D⟫) ∨ ⟪pt N P 0, V + τ • D⟫ < ⟪pt N P 4, V + τ • D⟫ := by
      rcases le_or_gt ⟪P 0, V⟫ 0 with h | h
      · filter_upwards [lt_ev D (h0 h).1, lt_ev D (h0 h).2] with τ a b using .inl ⟨a, b⟩
      · filter_upwards [h04 h] with τ a using .inr a
    rcases tip with t | t
    · have o := OL (c := ![0, 1, 3, 4]) fun i => by
        fin_cases i
        exacts [side_01 G' a1 b1 u1 ρ0 t, s13, s34, s40]
      obtain ⟨τ, ⟨o, e1⟩, e0⟩ := ((o.and E13).and E0).exists
      refine hL (locallyRupert_of_outline (by norm_num) (by decide) o 2 fun i j1 j2 => ?_)
      fin_cases i
      exacts [e0.symm.imp id fun h => h.1, .inr e1, absurd rfl j1, absurd rfl j2]
    · have o := OL (c := ![0, 6, 1, 3, 4]) fun i => by
        fin_cases i
        exacts [side_06 G' a1 b1 u1 t, side_61 G' a1 b1 u1 t, s13, s34, s40]
      have E6 : ∀ᶠ τ : ℝ in 𝓝[>] 0, ⟪pt N P 6, V + τ • D⟫ < ⟪pt N P 0, V + τ • D⟫ ∨ ⟪pt N P 6, V + τ • D⟫ < ⟪pt N P 1, V + τ • D⟫ :=
        (h6 t).elim (fun h => (lt_ev D h).mono fun _ => .inl) fun h => (lt_ev D h).mono fun _ => .inr
      obtain ⟨τ, ⟨⟨o, e1⟩, e0⟩, e6⟩ := (((o.and E13).and E0).and E6).exists
      refine hL (locallyRupert_of_outline (by norm_num) (by decide) o 3 fun i j1 j2 => ?_)
      fin_cases i
      exacts [e0.symm.imp id fun h => h.2, e6, .inr e1, absurd rfl j1, absurd rfl j2]

end MinimalityExtra.TiePair
