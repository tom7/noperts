module

public import MinimalityExtra.TricappedCapDirectionRows
public import MinimalityExtra.LinearMotion
public import MinimalityExtra.CapNotBeyondTheMiddleCorner
public import MinimalityExtra.TricappedInequalities.Statements1

@[expose] public section

/-!
# The seven inequalities of a tricapped tetrahedron with one outer face parallel to a hub edge

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, with the numbers of `IsCapWithNumbers`.
Here `d₂ = 1`: The outer face at the cap `6`, across from the corner `2`, is parallel to the edge `02`. Also `1 ≤ d₁`, `1 < d₃`, `b₁₂ < d₁`,
`b₁₃ < d₁` and `b₂₃ < 1`. Let `a = l - w`, `b = m - w`, where `l, m, w` are the corners `1, 2, 3` seen from the hub `0`.

If the solid is not locally Rupert, then the six numbers `s = 1 / b₂₁`, `t = d₃ / b₃₁`, `h = d₃ / b₃₂`, `p = b₁₂ / d₁`,
`q = b₁₃ / d₁`, `r = b₂₃` satisfy `Ranges`, and the vectors `a, b, w` satisfy the seven inequalities `SevenRows`.
-/

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedRows

namespace Minimality.ParallelFace

/-! ### The statements -/

/-- The ranges of the six numbers. -/
structure Ranges (s t h p q r : ℝ) : Prop where
  s0 : 0 < s
  sp : s < p
  p1 : p < 1
  t0 : 0 < t
  tq : t < q
  q1 : q < 1
  h0 : 0 < h
  hr : h < r
  r1 : r < 1
  st : 1 ≤ s + t

/-- The seven inequalities for the three vectors. The number `k` enters the last one. -/
structure SevenRows (s t h p q r k : ℝ) (a b w : ℝ³) : Prop where
  A : 0 ≤ ⟪w, a - s • b⟫
  B : 0 ≤ ⟪a + w, b - (1 - h) • a⟫
  E : 0 ≤ ⟪a - s • b - s • w, r • a + q • b + (r + q - q * r) • w⟫
  F : 0 ≤ ⟪a - s • b + (1 - s + s * r) • w, r • a + b + w⟫
  G : 0 ≤ ⟪h • a + t • b + (h + t - t * h) • w, b - a⟫
  C : 0 ≤ ⟪b, a - p • b - (p + q - 1) • w⟫
  H : 0 ≤ ⟪b + w, (h + t) • (-a + p • b + (p + q - 1) • w) - k • (h • a + t • b + (h + t - t * h) • w)⟫

/-- The ranges are satisfiable. -/
example : Ranges (1 / 2) (3 / 5) (3 / 8) (3 / 4) (3 / 4) (1 / 2) := by
  constructor <;> norm_num

/-! ### The point of the view through the hub -/

variable {L : Letters}

/-- The view through the hub in the direction `a l + c m - w`, for `1 ≤ a ≤ 1 / q` and `1 ≤ c ≤ 1 / r`: the cap on `013` is
not below the hub and not below the corner `3`. -/
theorem hubCorner (S : Shape L) (R : Rows30 L) {a c : ℝ} (a1 : 1 ≤ a) (aq : L.q * a ≤ 1) (c1 : 1 ≤ c)
    (cr : L.r * c ≤ 1) : 0 ≤ L.dot L.uM (a, c, -1) ∧ L.mu * L.dot vw (a, c, -1) ≤ L.dot L.uM (a, c, -1) := by
  have P := S.pos
  have T := S.ratios
  have q0 : 0 < L.q := T.t0.trans T.tq
  have r0 : 0 < L.r := T.h0.trans T.hr
  have e13 : L.b13 = L.q * L.d1 := by
    unfold Letters.q; rw [div_mul_cancel₀ _ P.d1.ne']
  have e23 : L.b23 = L.r * L.d2 := by
    unfold Letters.r; rw [div_mul_cancel₀ _ P.d2.ne']
  have e31 : L.d3 = L.t * L.b31 := by
    unfold Letters.t; rw [div_mul_cancel₀ _ P.b31.ne']
  have e32 : L.d3 = L.η * L.b32 := by
    unfold Letters.η; rw [div_mul_cancel₀ _ P.b32.ne']
  -- an inner point of the range
  obtain ⟨a2, a2l, a2q⟩ : ∃ a2 : ℝ, 1 < a2 ∧ L.q * a2 < 1 := by
    have : 1 < 1 / L.q := by rw [lt_div_iff₀ q0]; linarith [T.q1]
    obtain ⟨y, y1, y2⟩ := exists_between this
    exact ⟨y, y1, by rw [mul_comm]; exact (lt_div_iff₀ q0).1 y2⟩
  obtain ⟨c2, c2l, c2r⟩ : ∃ c2 : ℝ, 1 < c2 ∧ L.r * c2 < 1 := by
    have : 1 < 1 / L.r := by rw [lt_div_iff₀ r0]; linarith [T.r1]
    obtain ⟨y, y1, y2⟩ := exists_between this
    exact ⟨y, y1, by rw [mul_comm]; exact (lt_div_iff₀ r0).1 y2⟩
  have key : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      let z : ℝ × ℝ × ℝ := (a + θ * (a2 - a), c + θ * (c2 - c), -1)
      0 ≤ L.dot L.uM z / L.mu ∧ L.dot vw z ≤ L.dot L.uM z / L.mu := by
    intro θ θ0 θ1 z
    set a' := a + θ * (a2 - a) with ha'
    set c' := c + θ * (c2 - c) with hc'
    have mix : ∀ f g : ℝ, 0 ≤ f → 0 < g → 0 < (1 - θ) * f + θ * g := fun f g hf hg =>
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 θ1) hf) (mul_pos θ0 hg)
    have A1 : 1 < a' := by
      have := mix (a - 1) (a2 - 1) (sub_nonneg.2 a1) (sub_pos.2 a2l)
      rw [ha']; linear_combination this
    have C1 : 1 < c' := by
      have := mix (c - 1) (c2 - 1) (sub_nonneg.2 c1) (sub_pos.2 c2l)
      rw [hc']; linear_combination this
    have Aq : L.q * a' < 1 := by
      have := mix (1 - L.q * a) (1 - L.q * a2) (sub_nonneg.2 aq) (sub_pos.2 a2q)
      rw [ha']; linear_combination this
    have Cr : L.r * c' < 1 := by
      have := mix (1 - L.r * c) (1 - L.r * c2) (sub_nonneg.2 cr) (sub_pos.2 c2r)
      rw [hc']; linear_combination this
    have h1 : a' < L.d1 * (a' + c' - 1) := by
      have := le_mul_of_one_le_left (show 0 ≤ a' + c' - 1 by linarith) S.d1
      linarith
    have h2 : c' < L.d2 * (a' + c' - 1) := by
      have := le_mul_of_one_le_left (show 0 ≤ a' + c' - 1 by linarith) S.d2
      linarith
    have h3 : L.b13 * a' < L.d1 := by
      have := mul_lt_mul_of_pos_right Aq P.d1
      rw [e13]; linear_combination this
    have h4 : L.b23 * c' < L.d2 := by
      have := mul_lt_mul_of_pos_right Cr P.d2
      rw [e23]; linear_combination this
    have h5 : L.d3 * a' < L.b31 := by
      have : L.t * a' < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right T.tq.le (by linarith)) Aq
      have := mul_lt_mul_of_pos_right this P.b31
      rw [e31]; linear_combination this
    have h6 : L.d3 * c' < L.b32 := by
      have : L.η * c' < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right T.hr.le (by linarith)) Cr
      have := mul_lt_mul_of_pos_right this P.b32
      rw [e32]; linear_combination this
    have k := R.p123.hubQuad a' c' (by linarith) (by linarith) h1 h2 h3 h4 h5 h6
    dsimp only at k
    rw [h_three, h_six P] at k
    exact ⟨k.2.1, k.2.2.2⟩
  have lin : ∀ (f : ℝ × ℝ × ℝ) (θ : ℝ), L.dot f (a + θ * (a2 - a), c + θ * (c2 - c), -1) =
      L.dot f (a, c, -1) + θ * (L.dot f (a2, c2, -1) - L.dot f (a, c, -1)) := by
    intro f θ; simp only [Letters.dot]; ring
  have g1 : 0 ≤ L.dot L.uM (a, c, -1) / L.mu :=
    lim0 (b := (L.dot L.uM (a2, c2, -1) - L.dot L.uM (a, c, -1)) / L.mu) fun θ x y => by
      have := (key θ x y).1
      rw [lin] at this
      linear_combination this
  have g2 : 0 ≤ L.dot L.uM (a, c, -1) / L.mu - L.dot vw (a, c, -1) :=
    lim0 (b := (L.dot L.uM (a2, c2, -1) - L.dot L.uM (a, c, -1)) / L.mu - (L.dot vw (a2, c2, -1) - L.dot vw (a, c, -1)))
      fun θ x y => by
        have := (key θ x y).2
        rw [lin, lin] at this
        linear_combination this
  refine ⟨?_, ?_⟩
  · have := mul_nonneg g1 P.mu.le
    rwa [div_mul_cancel₀ _ P.mu.ne'] at this
  · rw [mul_comm]
    exact (le_div_iff₀ P.mu).1 (sub_nonneg.1 g2)

/-! ### The rows of the solid -/

/-- The inner product of two vectors given by their coefficients on the edges at the hub. -/
theorem inner_edges {x : Fin 7 → ℝ³} (M : Model x L) (u v : ℝ × ℝ × ℝ) :
    ⟪u.1 • (x 1 - x 0) + u.2.1 • (x 2 - x 0) + u.2.2 • (x 3 - x 0), v.1 • (x 1 - x 0) + v.2.1 • (x 2 - x 0) + v.2.2 • (x 3 - x 0)⟫ =
      L.dot u v := by
  simp only [Letters.dot, M.g11, M.g22, M.g33, M.g12, M.g13, M.g23, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (x 1 - x 0) (x 2 - x 0), real_inner_comm (x 1 - x 0) (x 3 - x 0),
    real_inner_comm (x 2 - x 0) (x 3 - x 0)]
  ring

/-- **The seven inequalities of a solid which is not locally Rupert.** -/
theorem sevenRows_of_not_locallyRupert (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 1 b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c1 : 1 ≤ d₁) (c3 : 1 < d₃) (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁) (h23 : b₂₃ < 1)
    (hN : ¬ IsLocallyRupert (univ.image x)) :
    let s := 1 / b₂₁
    let t := d₃ / b₃₁
    let h := d₃ / b₃₂
    let p := b₁₂ / d₁
    let q := b₁₃ / d₁
    let r := b₂₃
    let a := (x 1 - x 0) - (x 3 - x 0)
    let b := (x 2 - x 0) - (x 3 - x 0)
    let w := x 3 - x 0
    Ranges s t h p q r ∧ a - b ≠ 0 ∧ b + w ≠ 0 ∧
      SevenRows s t h p q r (p + min q (t / h)) a b w := by
  intro s t h p q r a b w
  obtain ⟨L, hL⟩ : ∃ L : Letters, L = ⟨d₁, b₁₂, b₁₃, 1, b₂₁, b₂₃, d₃, b₃₁, b₃₂, ⟪x 1 - x 0, x 1 - x 0⟫, ⟪x 2 - x 0, x 2 - x 0⟫,
      ⟪x 3 - x 0, x 3 - x 0⟫, ⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 1 - x 0, x 3 - x 0⟫, ⟪x 2 - x 0, x 3 - x 0⟫⟩ := ⟨_, rfl⟩
  have M : Model x L := by
    subst hL; exact ⟨hS.injective, hS, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e1 : L.d1 = d₁ := by rw [hL]
  have e2 : L.d2 = 1 := by rw [hL]
  have es : L.s = s := by rw [hL]; rfl
  have et : L.t = t := by rw [hL]; rfl
  have eh : L.η = h := by rw [hL]; rfl
  have ep : L.p = p := by rw [hL]; rfl
  have eq : L.q = q := by rw [hL]; rfl
  have er : L.r = r := by rw [hL]; simp [Letters.r, r]
  -- it suffices to use the shape, the positivity of the inner products and the rows
  have key : (Shape L → Gram L → Rows30 L → False) → False := fun k => by
    refine hN (isLocallyRupert_of_shape k M ?_ ?_ ?_ ?_ ?_ ?_) <;> subst hL
    exacts [c1, le_rfl, c3, h12, h13, h23]
  by_contra bad
  refine key fun S G R => bad ?_
  have P := S.pos
  have T := S.ratios
  have rg : Ranges s t h p q r :=
    ⟨es ▸ T.s0, es ▸ ep ▸ T.sp, ep ▸ T.p1, et ▸ T.t0, et ▸ eq ▸ T.tq, eq ▸ T.q1, eh ▸ T.h0, eh ▸ er ▸ T.hr, er ▸ T.r1,
      es ▸ et ▸ T.st⟩
  have t0 := rg.t0
  have h0 := rg.h0
  have d10 : 0 < d₁ := zero_lt_one.trans_le c1
  -- a face that is not too far from the hub
  have steep : 1 < d₁ → t / h ≤ q + 1 / d₁ - 1 := by
    intro d11
    have k : (d₁ - b₁₃) * b₃₁ + d₁ * b₃₂ ≤ b₃₁ := by
      by_contra hc
      exact hN (tricappedWithSteepCapLocally x d₁ b₁₂ b₁₃ 1 b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 h12 h13 h23 d11 le_rfl c3.le
        (not_le.1 hc))
    have b31 : 0 < b₃₁ := by have := P.b31; rwa [hL] at this
    have b32 : 0 < b₃₂ := by have := P.b32; rwa [hL] at this
    have d30 : 0 < d₃ := zero_lt_one.trans c3
    have e : t / h = b₃₂ / b₃₁ := by simp only [t, h]; field_simp
    have e' : q + 1 / d₁ - 1 = (b₁₃ + 1 - d₁) / d₁ := by simp only [q]; field_simp
    rw [e, e', div_le_div_iff₀ b31 d10]
    linarith
  -- the vectors
  have vec : ∀ u v : ℝ × ℝ × ℝ, ∀ y z : ℝ³, y = u.1 • (x 1 - x 0) + u.2.1 • (x 2 - x 0) + u.2.2 • (x 3 - x 0) →
      z = v.1 • (x 1 - x 0) + v.2.1 • (x 2 - x 0) + v.2.2 • (x 3 - x 0) → ⟪y, z⟫ = L.dot u v := by
    intro u v y z hy hz; rw [hy, hz]; exact inner_edges M u v
  have indep : LinearIndependent ℝ ![a, b, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val] at hg
    by_contra hc
    have pos := G (g 0) (g 1) (g 2 - g 0 - g 1) (fun ⟨i, j, k⟩ => hc fun n => by
      have : g 2 = 0 := by rw [i, j] at k; simpa using k
      fin_cases n <;> assumption)
    have z := vec (g 0, g 1, g 2 - g 0 - g 1) (g 0, g 1, g 2 - g 0 - g 1) 0 0
      (by rw [← hg]; simp only [a, b, w]; module) (by rw [← hg]; simp only [a, b, w]; module)
    rw [inner_zero_left] at z
    simp only [Letters.dot] at z
    linarith
  -- the rows
  have qs := quadW S R le_rfl T.sp.le
  have ql := quadL S R
  have cL : 0 ≤ L.dot L.uL vy := by
    have k := R.p132.capAgainstBase (show L.d3 ≤ L.b32 from S.h32.le)
    rw [h_swap, show perm132 5 = 5 by decide, h_five P] at k
    have := mul_nonneg k P.lam.le
    rwa [div_mul_cancel₀ _ P.lam.ne'] at this
  have cW : 0 ≤ L.dot L.uW (-1, 1, 0) := by
    have k := R.p321.capAgainstBase (show L.d2 ≤ L.b21 from S.h21.le)
    rw [h_swap, show perm132 5 = 5 by decide, h_rot, h_rot, show perm231 (perm231 5) = 4 by decide, h_four P] at k
    have := mul_nonneg k P.om.le
    rwa [div_mul_cancel₀ _ P.om.ne'] at this
  have q0 : 0 < q := rg.t0.trans rg.tq
  have r0 : 0 < r := rg.h0.trans rg.hr
  have emu : L.mu = 1 + s * r := by
    rw [mu_eq P, Letters.c, es, er, e2]; ring
  have iq : 1 ≤ 1 / q := by rw [le_div_iff₀ q0]; linarith [rg.q1]
  have ir : 1 < 1 / r := by rw [lt_div_iff₀ r0]; linarith [rg.r1]
  have qq : q * (1 / q) = 1 := mul_one_div_cancel q0.ne'
  have rr : r * (1 / r) = 1 := mul_one_div_cancel r0.ne'
  have hE := (hubCorner S R (a := 1 / q) (c := 1 / r) iq (by rw [eq]; exact qq.le) ir.le (by rw [er]; exact rr.le)).2
  have hF := (hubCorner S R (a := 1) (c := 1 / r) le_rfl (by rw [eq]; linarith [rg.q1]) ir.le (by rw [er]; exact rr.le)).1
  -- the two caps in the other order
  have RR : L.dot L.uW (0, 1, 0) / L.om ≤ L.dot L.uL (0, 1, 0) / L.lam := by
    have k : ⟪x 2 - x 0, x 4⟫ ≤ ⟪x 2 - x 0, x 5⟫ := by
      by_contra hc
      have N := M.swap
      refine hN ?_
      have ic : univ.image (x ∘ perm132) = univ.image x := by
        rw [← Finset.image_image, Finset.image_univ_equiv]
      rw [← ic]
      refine tricappedWithCapsInOtherOrderLocally (x ∘ perm132) _ _ _ _ _ _ _ _ _ N.solid N.k1 N.k2 N.k3 ?_ ?_
        (Or.inr ?_) (not_le.1 hc)
      · exact S.h13.le
      · exact e2.le
      · exact S.h13
    have u : U x 0 1 0 = x 2 - x 0 := by simp [U]
    rw [← h_four P, ← h_five P, ← M.height, ← M.height, u, inner_sub_right, inner_sub_right]
    linarith
  have mm : L.dot L.uW (0, 1, 0) * L.lam ≤ L.dot L.uL (0, 1, 0) * L.om := (div_le_div_iff₀ P.om P.lam).1 RR
  -- the corner `2` against the cap `4`
  have g11 : 0 < L.g11 := by
    have := G 1 0 0 (by simp)
    linarith
  have mW : 0 < L.dot L.uW (0, 1, 0) := by
    have ek : L.k = t / h := by
      have := P.d3.ne'
      have := P.b31.ne'
      have := P.b32.ne'
      rw [← et, ← eh]; unfold Letters.k Letters.t Letters.η; field_simp
    have l1 : h * L.dot L.uW (1, 0, 0) = h * L.g11 + t * L.g12 - t * h * L.g13 := by
      have : h * (t / h) = t := mul_div_cancel₀ _ h0.ne'
      simp only [Letters.dot, Letters.uW, ek, et]
      linear_combination L.g12 * this
    have B : 0 ≤ L.g12 - (1 - h) * L.g11 - h * L.g13 := by
      have := ql.1
      simp only [Letters.dot, eh] at this
      linear_combination this
    have T0 : 0 < h + t - t * h := by
      have := mul_pos rg.t0 (show 0 < 1 - h by linarith [rg.hr, rg.r1])
      linarith
    have lW : 0 < h * L.dot L.uW (1, 0, 0) := by
      have := mul_nonneg t0.le B
      have := mul_pos T0 g11
      rw [l1]; linarith
    have d : L.dot L.uW (0, 1, 0) - L.dot L.uW (1, 0, 0) = L.dot L.uW (-1, 1, 0) := by
      simp only [Letters.dot]; ring
    have := pos_of_mul_pos_right lW h0.le
    linarith
  -- the comparison of the two caps
  set k := p + min q (t / h) with hk
  have k0 : 0 ≤ k := by
    have := lt_min q0 (div_pos t0 h0)
    rw [hk]; linarith [rg.s0, rg.sp]
  have elam : L.lam = 1 / d₁ + p + q - 1 := by
    have d0 := d10.ne'
    rw [← ep, ← eq, ← e1] at *
    unfold Letters.lam Letters.D1 Letters.p Letters.q
    field_simp
    ring
  have klam : k ≤ L.lam := by
    rw [elam]
    rcases c1.lt_or_eq with d11 | d11
    · have := steep d11
      have := min_le_right q (t / h)
      rw [hk]; linarith
    · have := min_le_left q (t / h)
      rw [hk, ← d11, div_one]; linarith
  have om : L.om * h ≤ h + t := by
    have d30 : 0 < d₃ := zero_lt_one.trans c3
    have e : L.om * h = h + t - t * h + t * h / d₃ := by
      have := P.b31.ne'
      have := P.b32.ne'
      have := d30.ne'
      rw [← et, ← eh]
      have e3 : d₃ = L.d3 := by rw [hL]
      rw [e3]
      unfold Letters.om Letters.D3 Letters.t Letters.η
      have := P.d3.ne'
      field_simp
      ring
    have : t * h / d₃ ≤ t * h := div_le_self (mul_pos t0 h0).le c3.le
    linarith
  have mU : 0 < L.dot L.uL (0, 1, 0) := pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos mW P.lam) mm) P.om.le
  have hH : 0 ≤ (h + t) * L.dot L.uL (0, 1, 0) - k * (h * L.dot L.uW (0, 1, 0)) := by
    have i1 := mul_le_mul_of_nonneg_right klam (mul_pos h0 mW).le
    have i2 := mul_le_mul_of_nonneg_left mm h0.le
    have i3 := mul_le_mul_of_nonneg_left om mU.le
    linarith
  have nz : ∀ g : Fin 3 → ℝ, g 1 ≠ 0 → g 0 • a + g 1 • b + g 2 • w ≠ 0 := fun g g1 e =>
    g1 (Fintype.linearIndependent_iff.1 indep g (by simpa [Fin.sum_univ_three] using e) 1)
  have ab : a - b ≠ 0 := fun e => nz ![1, -1, 0] (by simp) (by simp only [Matrix.cons_val]; rw [← e]; module)
  have bw : b + w ≠ 0 := fun e => nz ![0, 1, 1] (by simp) (by simp only [Matrix.cons_val]; rw [← e]; module)
  refine ⟨rg, ab, bw, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vec (0, 0, 1) (1, -s, -(1 - s)) w (a - s • b) (by simp only [w]; module) (by simp only [a, b]; module), ← es]
    exact qs.1
  · rw [vec (1, 0, 0) (-(1 - h), 1, -h) (a + w) (b - (1 - h) • a) (by simp only [a, w]; module) (by simp only [a, b]; module), ← eh]
    exact ql.1
  · have z : L.dot (1, -s, -1) (r, q, -(q * r)) = q * r * (L.dot L.uM (1 / q, 1 / r, -1) - L.mu * L.dot vw (1 / q, 1 / r, -1)) := by
      have := q0.ne'
      have := r0.ne'
      rw [emu]
      simp only [Letters.dot, Letters.uM, vw, es, er]
      field_simp
      ring
    rw [vec (1, -s, -1) (r, q, -(q * r)) (a - s • b - s • w) (r • a + q • b + (r + q - q * r) • w) (by simp only [a, b, w]; module)
      (by simp only [a, b, w]; module), z]
    exact mul_nonneg (mul_pos q0 r0).le (sub_nonneg.2 hE)
  · have z : L.dot (1, -s, s * r) (r, 1, -r) = r * L.dot L.uM (1, 1 / r, -1) := by
      have := r0.ne'
      simp only [Letters.dot, Letters.uM, es, er]
      field_simp
    rw [vec (1, -s, s * r) (r, 1, -r) (a - s • b + (1 - s + s * r) • w) (r • a + b + w) (by simp only [a, b, w]; module)
      (by simp only [a, b, w]; module), z]
    exact mul_nonneg r0.le hF
  · have z : L.dot (h, t, -(t * h)) (-1, 1, 0) = h * L.dot L.uW (-1, 1, 0) := by
      have : h * (t / h) = t := mul_div_cancel₀ _ h0.ne'
      have ek : L.k = t / h := by
        have := P.d3.ne'
        have := P.b31.ne'
        have := P.b32.ne'
        rw [← et, ← eh]; unfold Letters.k Letters.t Letters.η; field_simp
      simp only [Letters.dot, Letters.uW, ek, et]
      linear_combination (L.g12 - L.g22) * this
    rw [vec (h, t, -(t * h)) (-1, 1, 0) (h • a + t • b + (h + t - t * h) • w) (b - a) (by simp only [a, b, w]; module)
      (by simp only [a, b]; module), z]
    exact mul_nonneg h0.le cW
  · have z : L.dot (0, 1, -1) (1, -p, -q) = L.dot L.uL vy := by
      simp only [Letters.dot, Letters.uL, vy, ep, eq]; ring
    rw [vec (0, 1, -1) (1, -p, -q) b (a - p • b - (p + q - 1) • w) (by simp only [b]; module) (by simp only [a, b, w]; module), z]
    exact cL
  · have z : L.dot (0, 1, 0) ((h + t) * -1 - k * h, (h + t) * p - k * t, (h + t) * q - k * -(t * h)) =
        (h + t) * L.dot L.uL (0, 1, 0) - k * (h * L.dot L.uW (0, 1, 0)) := by
      have : h * (t / h) = t := mul_div_cancel₀ _ h0.ne'
      have ek : L.k = t / h := by
        have := P.d3.ne'
        have := P.b31.ne'
        have := P.b32.ne'
        rw [← et, ← eh]; unfold Letters.k Letters.t Letters.η; field_simp
      simp only [Letters.dot, Letters.uL, Letters.uW, ek, ep, eq, et]
      linear_combination (k * L.g22) * this
    rw [vec (0, 1, 0) ((h + t) * -1 - k * h, (h + t) * p - k * t, (h + t) * q - k * -(t * h)) (b + w)
      ((h + t) • (-a + p • b + (p + q - 1) • w) - k • (h • a + t • b + (h + t - t * h) • w)) (by simp only [b, w]; module)
      (by simp only [a, b, w]; module), z]
    exact hH

end Minimality.ParallelFace
