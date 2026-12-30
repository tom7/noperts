module

public import MinimalityExtra.PentagonalBipyramid.SweepFromTheProductInequality
public import MinimalityExtra.PentagonalBipyramid.ProductInequalityAtTheFirstEnd
public import MinimalityExtra.PentagonalBipyramid.ProductInequalityAtTheSecondEnd
public import MinimalityExtra.PentagonalBipyramid.ParallelFaceTies
public import MinimalityExtra.PentagonalBipyramid.NarrowVertex

/-!
# A narrow vertex with two faces that are not seen

Proofs of `BipyramidWithANarrowVertexAndTwoUnseenFacesIsLocallyRupert` and `BipyramidThatIsNotRupertIsInOneOfTwoRegions`.

- `isLocallyRupert_of_product_bound`: a lower bound on a quotient of the shape implies the product inequality.
- `fails_at_an_end`: otherwise the inequality of the stopped wall fails at one of the two ends `y = 0`, `y = (b s0 - m) / H`.
- `isLocallyRupert_of_first_end`, `isLocallyRupert_of_hidden_faces_below`: the two ends.
- `isLocallyRupert_of_tie`: the tie `m = a`, `f = 1`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open ProductBound (Letters)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

/-- **`m = a`, `f = 1`.** -/
theorem isLocallyRupert_of_tie (R : N.Ring x U V) (L : N.Label) (A : N.AltA) (ck : N.c + N.k < 1)
    (K : N.b * (1 - N.i) - N.d * (N.a - 1) ≤ 0) (T : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k))
    (eq : N.m = N.a) (f1 : N.f = 1) : Loc x := by
  obtain ⟨front, far, -, narrow⟩ := id A
  have mb : N.m < N.b := by
    have h : 0 < N.J * (N.b - N.m) := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right h L.J0.le)
  rcases le_or_gt (N.b * N.s0) N.m with r | r
  · exact isLocallyRupert_of_behind R L ck front mb r
  rcases lt_or_ge (N.b * N.s0) (N.H + N.m) with S0 | S0
  · exact isLocallyRupert_of_tie_below R L eq f1 ck K T r S0
  · exact isLocallyRupert_of_parallel_side R L (apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck).le narrow K T S0

variable {a b m i d f J c k H s0 s1 : ℝ}

/-- **The product bound.** Under the hypotheses of `remaining_cases`, without the tie `m = a`, `f = 1` and with `b s0 < H + m`: if `E2 > 0` implies
`H z M > c`, `J z f > c s` and `(9/16) c0 E ≥ 1`, then every image of the solid is locally Rupert. -/
theorem isLocallyRupert_of_product_bound (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1) (front : (1 - b) * k + m * (1 - J - c) < 0)
    (far : 1 - c - k + J * (m - b) < 0) (narrow : b * (J + c + k - 1) < c * (a - 1 + b - m)) (ck : c + k < 1)
    (K : b * (1 - i) - d * (a - 1) ≤ 0) (am : m ≤ a) (T : J * (f - d) ≤ (1 - i) * (1 - c - k)) (tie : ¬ (m = a ∧ f = 1))
    (S0 : b * s0 < H + m)
    (v : Letters) (hv : v = letters ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩)
    (C : 0 < v.E2 → v.c < v.H * v.z * v.M ∧ v.c * v.s < v.J * v.z * v.f ∧ 1 ≤ 9 / 16 * v.c0 * v.E) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j)) := by
  obtain ⟨U, V, R, L⟩ := exists_ring h
  by_contra hx
  obtain ⟨r, n, W1, open'⟩ := (remaining_cases R L ⟨front, far, S0.le, narrow⟩ ck K am T hx).resolve_left tie
  obtain ⟨fim, E2⟩ := open'.resolve_left (ne_of_lt S0)
  have g : 1 < f + i * (a - m) := lt_of_not_ge fun g => tie (tie_of_le L.b0 L.di am n g)
  have E2' : 0 < (letters ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩).E2 := E2
  have B := letters_base L (s0_lt_one_of_faces R L) (apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck) L.H1 r
  have sum : i + f < 1 + d := by
    have s01 := s0_lt_one_of_faces R L
    have e : J * (f - d) - (1 - i) * (1 - c - k) = J * (1 - H) - (1 - s0) * (J * d - (1 - i) * c) := by
      linear_combination J * L.e2 + (1 - i) * L.e1
    have h1 := mul_nonneg (sub_pos.2 s01).le (mul_nonneg (sub_pos.2 L.i1).le L.c0.le)
    have h2 : J * (1 - H) ≤ J * (d * (1 - s0)) := by linarith
    have h3 := le_of_mul_le_mul_left h2 L.J0
    have := mul_pos (sub_pos.2 L.i1) (sub_pos.2 L.H1)
    have e2 : i * H - d * s0 + f = 1 := L.e2
    linarith
  have claim : (letters ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩).Claim (letters ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩).A := by
    have B' := B
    have E2'' := E2'
    rw [← hv] at E2'' B' ⊢
    obtain ⟨Hz, Jz, bound⟩ := C E2''
    have xH : v.x ≤ v.H := by
      subst hv; change b * s0 - m ≤ H; linarith
    have fim' : v.f < v.i * v.m := by
      subst hv; rw [letters_f L.e2]; exact fim
    exact B'.claim_of_bound xH fim' E2'' Hz Jz bound
  refine hx (isLocallyRupert_of_claim R L am ck K sum n (fun e : m = a => ?_) r S0 fim (B.pos_of_wall E2').2.1.le
    (sub_nonpos.1 W1) claim)
  have : i * (a - m) = 0 := by rw [e, sub_self, mul_zero]
  linarith

/-- **The two inequalities.** In the same case, if the solid is not locally Rupert, then the inequality of the stopped wall fails at `y = 0` or at
`y = (b s0 - m) / H`, and the test with two views on a line does not apply. -/
theorem fails_at_an_end (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1) (front : (1 - b) * k + m * (1 - J - c) < 0)
    (far : 1 - c - k + J * (m - b) < 0) (narrow : b * (J + c + k - 1) < c * (a - 1 + b - m)) (ck : c + k < 1)
    (K : b * (1 - i) - d * (a - 1) ≤ 0) (am : m ≤ a) (T : J * (f - d) ≤ (1 - i) * (1 - c - k)) (tie : ¬ (m = a ∧ f = 1))
    (S0 : b * s0 < H + m) (hx : ¬ ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j)))
    {Rv : ℝ} (hR : Rv * (1 - J) = c * s1 + k) :
    (∃ y : ℝ, (y = 0 ∨ y = (b * s0 - m) / H) ∧ (1 - k) * s1 * ((b - m) * (1 - i) + (d - f) * y) ≤
        ((H * (J * d + i * c) - c) * (1 - s0) - (1 - H) * ((J * d + i * c) * s0 + J)) * max (Rv * y) (s1 * (b - m))) ∧
      ¬ (1 + m ≤ b ∧ d * (1 - (b * s0 - m)) ≤ b * i * (1 - H)) := by
  obtain ⟨U, V, R, L⟩ := exists_ring h
  obtain ⟨r, n, -, open'⟩ := (remaining_cases R L ⟨front, far, S0.le, narrow⟩ ck K am T hx).resolve_left tie
  obtain ⟨fim, E2⟩ := open'.resolve_left (ne_of_lt S0)
  have B := letters_base L (s0_lt_one_of_faces R L) (apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck) L.H1 r
  have La : 0 ≤ H * (J * d + i * c) - c := (B.pos_of_wall E2).2.1.le
  have g : 1 < f + i * (a - m) := lt_of_not_ge fun g => tie (tie_of_le L.b0 L.di am n g)
  have sum : i + f < 1 + d := by
    have s01 : s0 < 1 := s0_lt_one_of_faces R L
    have H1 : H < 1 := L.H1
    have J0 : 0 < J := L.J0
    have i1 : i < 1 := L.iJ.trans L.J1
    have c0 : 0 < c := L.c0
    have e1 : J * H + c * s0 + k = 1 := L.e1
    have e2 : i * H - d * s0 + f = 1 := L.e2
    have e : J * (f - d) - (1 - i) * (1 - c - k) = J * (1 - H) - (1 - s0) * (J * d - (1 - i) * c) := by
      linear_combination J * e2 + (1 - i) * e1
    have h1 := mul_nonneg (sub_pos.2 s01).le (mul_nonneg (sub_pos.2 i1).le c0.le)
    have h2 : J * (1 - H) ≤ J * (d * (1 - s0)) := by linarith
    have h3 := le_of_mul_le_mul_left h2 J0
    have := mul_pos (sub_pos.2 i1) (sub_pos.2 H1)
    linarith
  have strict : m < a ∨ b * (1 - f) < d * (a - m) := by
    rcases am.lt_or_eq with q | q
    · exact .inl q
    refine .inr (n.lt_of_ne fun e => tie ⟨q, ?_⟩)
    have e' : b * (1 - f) = 0 := by rw [e, q, sub_self, mul_zero]
    have b0 : 0 < b := L.b0
    have := (mul_eq_zero.1 e').resolve_left b0.ne'
    linarith
  constructor
  · by_contra! W
    exact hx (isLocallyRupert_of_stopped_wall R L am ck K front sum n strict r S0 fim La hR W)
  · rintro ⟨b1, g'⟩
    exact hx (isLocallyRupert_of_far R L am ck far narrow r S0.le b1 g')

/-- **The first end**, `La ≥ J f` (the inequality of the stopped wall fails at `y = 0`): every image of the solid is locally Rupert. -/
theorem isLocallyRupert_of_first_end (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1)
    (front : (1 - b) * k + m * (1 - J - c) < 0) (far : 1 - c - k + J * (m - b) < 0) (narrow : b * (J + c + k - 1) < c * (a - 1 + b - m))
    (ck : c + k < 1) (K : b * (1 - i) - d * (a - 1) ≤ 0) (am : m ≤ a) (T : J * (f - d) ≤ (1 - i) * (1 - c - k))
    (tie : ¬ (m = a ∧ f = 1)) (S0 : b * s0 < H + m) (v : Letters) (hv : v = letters ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩)
    (start : v.J * v.f ≤ v.La) : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j)) := by
  obtain ⟨U, V, R, L⟩ := exists_ring h
  by_contra hx
  have alt : Nums.AltA ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ := ⟨front, far, S0.le, narrow⟩
  obtain ⟨r, -, W1, open'⟩ := (remaining_cases R L alt ck K am T hx).resolve_left tie
  obtain ⟨fim, -⟩ := open'.resolve_left (ne_of_lt S0)
  have Jk : J + k < 1 := (noTwo R L hx).Jk alt
  have J1 : J < 1 := L.J1
  obtain ⟨-, far'⟩ := fails_at_an_end h front far narrow ck K am T tie S0 hx (Rv := (c * s1 + k) / (1 - J))
    (div_mul_cancel₀ _ (sub_pos.2 J1).ne')
  have B := letters_base L (s0_lt_one_of_faces R L) (apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck) L.H1 r
  rw [← hv] at B
  have eb : v.b = b := by rw [hv]; exact letters_b (L.s10.trans L.s01).ne'
  have ek : v.k = k := by rw [hv]; exact letters_k L.e1
  have ef : v.f = f := by rw [hv]; exact letters_f L.e2
  have es1 : v.s1 = s1 := by
    have D0 : 0 < v.D := B.D0
    unfold Letters.s1
    rw [div_eq_iff D0.ne', ef, ek]; subst hv; exact L.es.symm
  have eJ : v.J = J := by rw [hv]; rfl
  have em : v.m = m := by rw [hv]; rfl
  have ex : v.x = b * s0 - m := by rw [hv]; rfl
  have eH : v.H = H := by rw [hv]; rfl
  have ec : v.c = c := by rw [hv]; rfl
  have ei : v.i = i := by rw [hv]; rfl
  have ed : v.d = d := by rw [hv]; rfl
  have es : v.s = s0 := by rw [hv]; rfl
  have xH : v.x ≤ v.H := by rw [ex, eH]; linarith
  have H2 : v.c * v.z < v.J * v.H := by
    have e1 : J * H + c * s0 + k = 1 := L.e1
    unfold Letters.z; rw [ec, es, eJ, eH]; linarith
  have H3 : v.S0 * v.w ≤ v.c * v.m * v.x := by
    unfold Letters.S0 Letters.w
    rw [ec, em, ex, eH, eb, ek]
    have W1' : b * (1 - k) * (H + m - b * s0) - c * m * H ≤ 0 := W1
    linear_combination W1'
  have H4 : v.f < v.i * v.m := by rw [ef, ei, em]; exact fim
  have JK : v.J + v.k < 1 := by rw [eJ, ek]; exact Jk
  have bs1 : v.b * v.s1 < v.m := by rw [eb, es1, em]; exact L.mb
  have H7 : ¬ (1 + v.m ≤ v.b ∧ v.d * (1 - v.x) ≤ v.b * v.i * v.h) := by
    unfold Letters.h; rw [em, eb, ed, ex, ei, eH]; exact far'
  have bound := B.start_bound xH H2 H3 H4 start JK bs1 H7
  refine hx (isLocallyRupert_of_product_bound h front far narrow ck K am T tie S0 v hv fun _ => ?_)
  obtain ⟨-, Jz, Hz⟩ := B.pos_of_start start
  refine ⟨Hz, Jz, ?_⟩
  have h1 : 1 ≤ v.c0 := (one_le_div (mul_pos B.J0 B.f0)).2 start
  have := mul_le_mul h1 bound (by norm_num) (zero_le_one.trans h1)
  linarith

/-- **The main case.** The faces `045` and `046` are hidden, the vertex is narrow, `c + k < 1`, and `b s0 < H + m` without the tie `m = a`, `f = 1`. -/
theorem isLocallyRupert_of_hidden_faces_below (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1)
    (front : (1 - b) * k + m * (1 - J - c) < 0) (far : 1 - c - k + J * (m - b) < 0) (narrow : b * (J + c + k - 1) < c * (a - 1 + b - m))
    (ck : c + k < 1) (K : b * (1 - i) - d * (a - 1) ≤ 0) (am : m ≤ a) (T : J * (f - d) ≤ (1 - i) * (1 - c - k))
    (tie : ¬ (m = a ∧ f = 1)) (S0 : b * s0 < H + m) : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j)) := by
  obtain ⟨U, V, R, L⟩ := exists_ring h
  by_contra hx
  obtain ⟨v, hv⟩ : ∃ v : Letters, v = letters ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ := ⟨_, rfl⟩
  have alt : Nums.AltA ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ := ⟨front, far, S0.le, narrow⟩
  obtain ⟨r, -, W1, open'⟩ := (remaining_cases R L alt ck K am T hx).resolve_left tie
  obtain ⟨fim, E2⟩ := open'.resolve_left (ne_of_lt S0)
  have Jk : J + k < 1 := (noTwo R L hx).Jk alt
  have J1 : J < 1 := L.J1
  have J1' : (1 - J) ≠ 0 := (sub_pos.2 J1).ne'
  obtain ⟨⟨y, hy, wall⟩, far'⟩ := fails_at_an_end h front far narrow ck K am T tie S0 hx (Rv := (c * s1 + k) / (1 - J))
    (div_mul_cancel₀ _ J1')
  have B := letters_base L (s0_lt_one_of_faces R L) (apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck) L.H1 r
  rw [← hv] at B
  have eb : v.b = b := by rw [hv]; exact letters_b (L.s10.trans L.s01).ne'
  have ek : v.k = k := by rw [hv]; exact letters_k L.e1
  have ef : v.f = f := by rw [hv]; exact letters_f L.e2
  have es1 : v.s1 = s1 := by
    have D0 : 0 < v.D := B.D0
    unfold Letters.s1
    rw [div_eq_iff D0.ne', ef, ek]; subst hv; exact L.es.symm
  have eJ : v.J = J := by rw [hv]; rfl
  have em : v.m = m := by rw [hv]; rfl
  have ex : v.x = b * s0 - m := by rw [hv]; rfl
  have eH : v.H = H := by rw [hv]; rfl
  have ec : v.c = c := by rw [hv]; rfl
  have ei : v.i = i := by rw [hv]; rfl
  have ed : v.d = d := by rw [hv]; rfl
  have es : v.s = s0 := by rw [hv]; rfl
  have eE : v.E2 = (H * (J * d + i * c) - c) * (1 - s0) - (1 - H) * ((J * d + i * c) * s0 + J) := by rw [hv]; rfl
  have eR : v.R = (c * s1 + k) / (1 - J) := by
    have e : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := L.es
    have i1 : (1 - i) ≠ 0 := (sub_pos.2 (L.iJ.trans L.J1)).ne'
    unfold Letters.R; rw [ef, ei, ed, es1, div_eq_div_iff i1 J1']; linear_combination -e
  have xH : v.x ≤ v.H := by rw [ex, eH]; linarith
  have H2 : v.c * v.z < v.J * v.H := by
    have e1 : J * H + c * s0 + k = 1 := L.e1
    unfold Letters.z; rw [ec, es, eJ, eH]; linarith
  have H3 : v.S0 * v.w ≤ v.c * v.m * v.x := by
    unfold Letters.S0 Letters.w
    rw [ec, em, ex, eH, eb, ek]
    have W1' : b * (1 - k) * (H + m - b * s0) - c * m * H ≤ 0 := W1
    linear_combination W1'
  have H4 : v.f < v.i * v.m := by rw [ef, ei, em]; exact fim
  have E : 0 < v.E2 := by rw [eE]; exact E2
  have JK : v.J + v.k < 1 := by rw [eJ, ek]; exact Jk
  have bs1 : v.b * v.s1 < v.m := by rw [eb, es1, em]; exact L.mb
  have s1pos : 0 < v.s1 := by rw [es1]; exact L.s10
  have H7 : ¬ (1 + v.m ≤ v.b ∧ v.d * (1 - v.x) ≤ v.b * v.i * v.h) := by
    unfold Letters.h; rw [em, eb, ed, ex, ei, eH]; exact far'
  have W : v.Wall y := by
    unfold Letters.Wall
    rw [ek, es1, eb, em, ei, ed, ef, eE, eR]; exact wall
  rcases hy with rfl | hy
  · -- `y = 0`: then `La ≥ J f`
    have bm : 0 < v.b - v.m := by
      have h1 := B.bm
      have h2 : 0 < v.x * (1 + v.z * v.T) := mul_pos B.x0 (by have := mul_pos B.z0 B.T_pos; linarith)
      rw [← h1] at h2
      exact pos_of_mul_pos_left h2 B.s0.le
    have start : v.J * v.f ≤ v.La := by
      unfold Letters.Wall at W
      have s1b := mul_pos s1pos bm
      rw [mul_zero, mul_zero, add_zero, max_eq_right s1b.le] at W
      have h1 : (1 - v.k) * (1 - v.i) ≤ v.E2 := by
        refine le_of_mul_le_mul_right ?_ s1b
        linear_combination W
      have := (Letters.Base.identity_E2 (v := v)).2
      linarith
    exact hx (isLocallyRupert_of_first_end h front far narrow ck K am T tie S0 v hv start)
  · have e : y = v.x / v.H := by rw [ex, eH]; exact hy
    rw [e] at W
    obtain ⟨Hz, Jz, last⟩ := B.of_wall xH H2 H3 H4 E JK bs1 s1pos H7 W
    rcases last with start | bound
    · exact hx (isLocallyRupert_of_first_end h front far narrow ck K am T tie S0 v hv start)
    · exact hx (isLocallyRupert_of_product_bound h front far narrow ck K am T tie S0 v hv fun _ => ⟨Hz, Jz, bound⟩)

end MinimalityExtra.PentagonalBipyramid

namespace MinimalityExtra

open PentagonalBipyramid

theorem bipyramidWithANarrowVertexAndTwoUnseenFacesIsLocallyRupert : BipyramidWithANarrowVertexAndTwoUnseenFacesIsLocallyRupert := by
  intro x a b m i d f J c k H s0 s1 h narrow K T cases
  obtain ⟨U, V, R, L⟩ := exists_ring h
  have K' : b * (1 - i) - d * (a - 1) ≤ 0 := sub_nonpos.2 K
  rcases cases with ⟨H0, S⟩ | ⟨side, am, ⟨H0, km⟩ | ⟨front, far, ck⟩⟩
  · exact isLocallyRupert_of_parallel_side R L H0 narrow K' T S
  · exact J_farSide R L side (by change b * (J + k - 1) < c * (a - 1 - m); linarith) km am T H0
  by_cases tie : m = a ∧ f = 1
  · exact isLocallyRupert_of_tie R L ⟨front, far, side, narrow⟩ ck K' T tie.1 tie.2
  rcases side.lt_or_eq with S0 | S0
  · exact isLocallyRupert_of_hidden_faces_below h front far narrow ck K' am T tie S0
  · exact isLocallyRupert_of_parallel_side R L (apexHeight_pos L.J0 L.c0 (s0_lt_one_of_faces R L) L.e1 ck).le narrow K' T S0.ge

theorem bipyramidThatIsNotRupertIsInOneOfTwoRegions : BipyramidThatIsNotRupertIsInOneOfTwoRegions := by
  intro W hW hR
  obtain ⟨x, hx, a, b, m, i, d, f, J, c, k, H, s0, s1, h, mb, r⟩ := bipyramidThatIsNotRupertIsInOneOfThreeRegions W hW hR
  refine ⟨x, hx, a, b, m, i, d, f, J, c, k, H, s0, s1, h, mb, ?_⟩
  have no : (∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))) → False :=
    fun l => hR (hx ▸ (l (LinearEquiv.refl ℝ ℝ³)).isRupert)
  rcases r with ⟨A, K, -, km, am, T, s⟩ | ⟨⟨B1, B2, B3⟩, -⟩ | C
  · have l := bipyramidWithANarrowVertexAndTwoUnseenFacesIsLocallyRupert x a b m i d f J c k H s0 s1 h A.2.2.2 K T
    have H0 : 0 < H := lt_of_not_ge fun H0 => no (l (.inr ⟨A.2.2.1, am, .inl ⟨H0, km⟩⟩))
    have S0 : b * s0 < H + m := lt_of_not_ge fun S => no (l (.inl ⟨H0.le, S⟩))
    have ck : 1 ≤ c + k := le_of_not_gt fun ck => no (l (.inr ⟨A.2.2.1, am, .inr ⟨A.1, A.2.1, ck⟩⟩))
    exact .inl ⟨A, K, H0, S0, ck, km, am, T, s⟩
  · exact (no (bipyramidWithANarrowVertexAndTwoFacesNotHiddenIsLocallyRupert x a b m i d f J c k H s0 s1 h B1 B2 B3)).elim
  · exact .inr C

end MinimalityExtra
