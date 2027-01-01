module

public import MinimalityExtra.VisibleFace
public import MinimalityExtra.SmallDiagonalNumbers
public import MinimalityExtra.CappedOctahedron.Statements2
public import MinimalityExtra.CappedOctahedron.Statements3

/-!
# One coefficient larger than one, and a small diagonal coefficient

The solid is `tipAndTwoTriangles p q` with right angles at the tip. The letters are those of `MinimalityExtra.OneLargeCoefficient`: `(d, x, y) = q i`, `(p, e, z) = q j`, `(r, s, h) = q k`. Here `d * (s + h) ≤ (r - 1) * (x + y - 1)`.

- `pierce_right`: the view through two piercing points, with the piercing numbers.
- `quad_both`: the view with the outline `p j`, `p k`, `A j`, `A k`, in the direction with the coordinates `c i`, `1 - c i - c k`, `c k`. Both cases for the higher diagonal.
- `small`: from the solid to the numbers of `MinimalityExtra.SmallDiagonalNumbers`.
- `exists_point`: the number `u`, for the view from `u • p j` to `p i`.
- `smallDiagonal`: the result.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.OneLargeCoefficient

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry

/-- A number `u` that is slightly larger than `o`. -/
theorem exists_point {o N m n : ℝ} (o1 : o < 1) (oN : o < N) (h : o * m < n) : ∃ u, o < u ∧ u < 1 ∧ u < N ∧ u * m < n := by
  have c := lt_min o1 oN
  rcases le_or_gt m 0 with m0 | m0
  · obtain ⟨u, u1, u2⟩ := exists_between c
    exact ⟨u, u1, (lt_min_iff.1 u2).1, (lt_min_iff.1 u2).2, by linarith [mul_nonneg (sub_pos.2 u1).le (neg_nonneg.2 m0)]⟩
  · obtain ⟨u, u1, u2⟩ := exists_between (lt_min c ((lt_div_iff₀ m0).2 h))
    obtain ⟨u3, u4⟩ := lt_min_iff.1 u2
    exact ⟨u, u1, (lt_min_iff.1 u3).1, (lt_min_iff.1 u3).2, (lt_div_iff₀ m0).1 u4⟩

section Solid

variable {q n : Fin 3 → Fin 3 → ℝ} {p : Fin 3 → ℝ³} {c h : Fin 3 → ℝ} {i j k : Fin 3} {w t : ℝ}

/-- The view through two piercing points, for right angles, with the piercing numbers. -/
theorem pierce_right (hp : LinearIndependent ℝ p) (S : Shape q n c) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (g1 : q j i ≤ 1) (g2 : q i j ≤ 1) :
    c i * ⟪p i, p i⟫ ≤ (1 - c i - c j) * ⟪p k, p k⟫ := by
  have Ri := Shape.R_pos S i
  have Rj := Shape.R_pos S j
  have di := S.diag i
  have dj := S.diag j
  have si : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have sj : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have k := (pierce_row hp S hij hjk hik (fun h => hN h.self) (u := c i • p i + c j • p j + (1 - c i - c j) • p k) (by linarith [mul_pos (S.c_pos i) Rj]) (by linarith [mul_pos (S.c_pos j) Ri]) rfl).1.1
  obtain ⟨h1, -, h3⟩ := right_three hr hij hjk hik (c i) (c j) (1 - c i - c j)
  rwa [h1, h3] at k

/-- The view with the outline `p j`, `p k`, `A j`, `A k`, in the direction with the coordinates `c i`, `1 - c i - c k`, `c k`, for right angles. -/
theorem quad_both (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (y1 : q i k ≤ 1) (low : q i i * (q k j + q k k) ≤ (q k i - 1) * (q i j + q i k - 1)) :
    q j i * c i * ⟪p i, p i⟫ + q j j * (1 - c i - c k) * ⟪p j, p j⟫ + q j k * c k * ⟪p k, p k⟫ ≤ c k * ⟪p k, p k⟫ ∨
      q j i * (q k k + q k j - 1) ≤ q k i * (q j k + q j j - 1) ∧
        q k i * c i * ⟪p i, p i⟫ + q k j * (1 - c i - c k) * ⟪p j, p j⟫ + q k k * c k * ⟪p k, p k⟫ ≤ (1 - c i - c k) * ⟪p j, p j⟫ ∧
        q k i * c i * ⟪p i, p i⟫ + q k j * (1 - c i - c k) * ⟪p j, p j⟫ + q k k * c k * ⟪p k, p k⟫ ≤ q j i * c i * ⟪p i, p i⟫ + q j j * (1 - c i - c k) * ⟪p j, p j⟫ + q j k * c k * ⟪p k, p k⟫ := by
  have hs := sum_le hp S hij hjk hik fun h => hN h.self
  have ci := S.c_pos i
  have ck := S.c_pos k
  have Ri := Shape.R_pos S i
  have Rk := Shape.R_pos S k
  have di := S.diag i
  have dk := S.diag k
  have si : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have sk : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik (c i) (1 - c i - c k) (c k)
  have er : ∑ l, r l = 1 := by rw [sum_three hij hjk hik r, ri, rj, rk]; ring
  have eF : ∀ F : Fin 3 → ℝ, ∑ l, F l * r l = c k * F k + c i * F i + (1 - c k - c i) * F j := fun F => by rw [sum_three hij hjk hik fun l => F l * r l, ri, rj, rk]; ring
  -- the values on this direction of a form that is `1` at `A i`
  have g1 := sub_pos.2 (S.off k i hik.symm)
  have g2 : 0 < q i j - (1 - c k - c i) * (∑ m, q i m - 1) := by linarith [mul_pos ck Ri]
  have pos : ∀ F : Fin 3 → ℝ, ∑ m, F m * q i m = 1 → 0 < (1 - F k) * (q i k - c k * (∑ m, q i m - 1)) + (1 - F j) * (q i j - (1 - c k - c i) * (∑ m, q i m - 1)) → 0 < ∑ l, F l * r l := fun F hF hp => by
    rw [eF]
    exact pos_of_mul_pos_right ((plane_value S hik.symm hij hjk.symm hF).symm ▸ hp) Ri.le
  have k1 := pos (n j) (S.face j i hij.symm).2 (by rw [S.one, sub_self, zero_mul, add_zero]; exact mul_pos (sub_pos.2 (S.face j k hjk).1) g1)
  have k2 := pos (n k) (S.face k i hik.symm).2 (by rw [S.one, sub_self, zero_mul, zero_add]; exact mul_pos (sub_pos.2 (S.face k j hjk.symm).1) g2)
  have k3 := pos h (hh i).2 (add_pos (mul_pos (sub_pos.2 (hh k).1) g1) (mul_pos (sub_pos.2 (hh j).1) g2))
  -- the face at `p i`
  have a1 : c i * (∑ m, q k m - 1) ≤ q k i - 1 := by
    refine le_of_mul_le_mul_right ?_ Ri
    have : c i * (∑ m, q k m - 1) * (∑ m, q i m - 1) = q i i * (∑ m, q k m - 1) := by rw [← di]; ring
    rw [this, si, sk]; linarith
  have k0 : ∑ l, n i l * r l ≤ 0 := by
    have e0 := (S.face i k hik).2
    rw [sum_three hij hjk hik fun m => n i m * q k m, S.one] at e0
    have : (∑ m, q k m - 1) * ∑ l, n i l * r l = -((q k i - 1 - c i * (∑ m, q k m - 1)) * (1 - n i j)) := by
      rw [eF, S.one]; rw [sk] at dk ⊢; linear_combination (n i k - n i j) * dk + e0
    refine nonpos_of_mul_nonpos_right (a := ∑ m, q k m - 1) ?_ Rk
    rw [this]
    exact neg_nonpos.2 (mul_nonneg (sub_nonneg.2 a1) (sub_pos.2 (S.face i j hij).1).le)
  have V : View n c h i j k r := by
    refine ⟨by rw [ri]; exact ci.le, by rw [ri, er, mul_one], ?_, by rw [rk, er, mul_one], k0, k1.le, k2.le, k3⟩
    rw [rj, er]; linarith
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ l, r l • p l := ⟨_, rfl⟩
  have eu : u = c i • p i + (1 - c i - c k) • p j + c k • p k := by rw [hu, sum_vec hij hjk hik fun l => r l • p l, ri, rj, rk]
  obtain ⟨-, h2, h3⟩ := right_three hr hij hjk hik (c i) (1 - c i - c k) (c k)
  rw [← eu] at h2 h3
  have A : ∀ l, ⟪∑ m, q l m • p m, u⟫ = q l i * c i * ⟪p i, p i⟫ + q l j * (1 - c i - c k) * ⟪p j, p j⟫ + q l k * c k * ⟪p k, p k⟫ := fun l => by
    rw [sum_vec hij hjk hik fun m => q l m • p m, eu, value hr hij hjk hik]
  obtain ⟨v1, v2⟩ := view_row hp S hh hij hjk hik (fun h => hN h.self) V (by rw [ri]; exact ci) hu
  rcases le_total (q k i * (q j k + q j j - 1)) (q j i * (q k k + q k j - 1)) with D | D
  · left
    have := (v1 D).1.2
    rwa [A, h3] at this
  · obtain ⟨⟨-, a⟩, -, b⟩ := v2 D
    rw [A, h2] at a
    rw [A, A] at b
    exact .inr ⟨D, a, b⟩

/-- **From the solid to the numbers.** -/
theorem small (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → 1 ≤ q l l + q l m) (low : q i i * (q k j + q k k) ≤ (q k i - 1) * (q i j + q i k - 1))
    (hw : ⟪p i, p i⟫ = w * ⟪p j, p j⟫) (ht : ⟪p k, p k⟫ = t * ⟪p j, p j⟫) :
    Small (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) w t (c i) (c j) (c k) := by
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  have xij := B i j hij (.inl hik)
  have xik := B i k hik (.inl hik)
  have xji := B j i hij.symm (.inl hjk)
  have xjk := B j k hjk (.inl hjk)
  have xkj := B k j hjk.symm (.inr hij.symm)
  have hs := sum_le hp S hij hjk hik fun h => hN h.self
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  have Ri := Shape.R_pos S i
  have Rj := Shape.R_pos S j
  have di := S.diag i
  have dj := S.diag j
  have dk := S.diag k
  have off := S.off j k hjk
  have si : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have sj : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have sk : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
  rw [si] at di Ri
  rw [sj] at dj Rj
  rw [sk] at dk off
  have X0 : 0 < q i j + q i k - 1 := by linarith [mul_lt_mul_of_pos_right (by linarith : c i < 1) Ri]
  have r1 : 1 < q k i := sub_pos.1 (pos_of_mul_pos_left ((mul_pos (S.pos i i) (add_pos (S.pos k j) (S.pos k k))).trans_le low) X0.le)
  have alt' : ∀ l m, l ≠ m → 1 ≤ q l l + q l m := fun l m hlm => by
    by_cases e : l = k ∧ m = i
    · rw [e.1, e.2]; linarith [S.pos k k]
    · exact alt l m hlm (not_and_or.1 e)
  have P10 := pierce_right hp S hr hN hjk hik.symm hij.symm xkj.le xjk.le
  have P20 := pierce_right hp S hr hN hjk.symm hij.symm hik.symm xjk.le xkj.le
  have P12 := pierce_right hp S hr hN hij.symm hik hjk xij.le xji.le
  have D := (heights hp S hh hr hN hij hjk hik r1.le B alt' (guard hp S hh hr hN hij hjk hik r1.le B alt')).2
  rw [hw] at P10 P20
  rw [ht] at P20 P12
  rw [hw, ht] at D
  exact {
    d0 := S.pos i i, p0 := S.pos j i, e0 := S.pos j j, s0 := S.pos k j, h0 := S.pos k k, w0 := pos_of_mul_pos_left (hw ▸ real_inner_self_pos.2 (hp.ne_zero i)) Wj.le, t0 := pos_of_mul_pos_left (ht ▸ real_inner_self_pos.2 (hp.ne_zero k)) Wj.le,
    r1 := r1, x1 := xij, y1 := xik, p1 := xji, z1 := xjk, s1 := xkj,
    da := by linarith [alt i j hij (.inl hik)], db := by linarith [alt i k hik (.inl hik)], ep := by linarith [alt j i hij.symm (.inl hjk)], ez := by linarith [alt j k hjk (.inl hjk)], hv := by linarith [alt k j hjk.symm (.inr hij.symm)],
    X0 := X0, Y0 := by linarith [mul_lt_mul_of_pos_right (by linarith : c j < 1) Rj], m01 := minor S hij, m12 := minor S hjk, skj := by linarith,
    G0 := ci, k0 := cj, Q0 := ck, eG := by linarith, ek := by linarith, eQ := by linarith, sum := hs, low := low,
    P10 := le_of_mul_le_mul_right (by linarith) Wj, P20 := le_of_mul_le_mul_right (by linarith) Wj, P12 := le_of_mul_le_mul_right (by linarith) Wj, view := le_of_mul_le_mul_right (by linarith) Wj }

/-- **A large coefficient and a small diagonal coefficient.** -/
theorem smallDiagonal (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → 1 ≤ q l l + q l m) (low : q i i * (q k j + q k k) ≤ (q k i - 1) * (q i j + q i k - 1)) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hN
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  obtain ⟨w, hw⟩ : ∃ w, ⟪p i, p i⟫ = w * ⟪p j, p j⟫ := ⟨_, (div_mul_cancel₀ _ Wj.ne').symm⟩
  obtain ⟨t, ht⟩ : ∃ t, ⟪p k, p k⟫ = t * ⟪p j, p j⟫ := ⟨_, (div_mul_cancel₀ _ Wj.ne').symm⟩
  have F := small hp S hh hr hN hij hjk hik B alt low hw ht
  have fe : ∀ a b, a ≠ b → n a i * q b i + n a j * q b j + n a k * q b k = 1 := fun a b hab => by
    rw [← sum_three hij hjk hik fun m => n a m * q b m]; exact (S.face a b hab).2
  have oj := S.one j
  have ok := S.one k
  have ji : q i i * n j i + q i j + q i k * n j k = 1 := by linarith [fe j i hij.symm, congrArg (· * q i j) oj]
  have jk : q k i * n j i + q k j + q k k * n j k = 1 := by linarith [fe j k hjk, congrArg (· * q k j) oj]
  have ki : q i i * n k i + q i j * n k j + q i k = 1 := by linarith [fe k i hik.symm, congrArg (· * q i k) ok]
  have kj : q j i * n k i + q j j * n k j + q j k = 1 := by linarith [fe k j hjk.symm, congrArg (· * q j k) ok]
  have below : q k i * n k i + q k j * n k j + q k k < 1 := by
    have := S.below k
    rw [sum_three hij hjk hik fun m => n k m * q k m, ok] at this
    linarith
  -- the segment from `p j` to `A k` is the higher one
  have Q := quad_both hp S hh hr hN hij hjk hik (B i k hik (.inl hik)).le low
  rw [hw, ht] at Q
  obtain ⟨o, b1, b2⟩ := Q.resolve_left fun a => (F.reverse ki kj below).not_ge (le_of_mul_le_mul_right (by linarith) Wj)
  have O : Ordinary (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) w t (c i) (c k) := ⟨le_of_mul_le_mul_right (by linarith) Wj, le_of_mul_le_mul_right (by linarith) Wj⟩
  have x0 := F.x0
  -- the view from `u • p j` to `p i`
  have C2 : q i j * n k i ≤ w * q i i * n k j := by
    by_contra! C
    obtain ⟨m, hm⟩ : ∃ m, w * q i i = m * q i j := ⟨w * q i i / q i j, (div_mul_cancel₀ _ x0.ne').symm⟩
    have m1 : m < 1 := by
      refine lt_of_mul_lt_mul_right (a := q i j) ?_ x0.le
      linarith [F.om_quarter O]
    have m2 : m < n j i := by
      have D := sub_pos.2 (minor S hik)
      refine lt_of_mul_lt_mul_right (a := q i j) (lt_of_mul_lt_mul_right (a := q i k * q k i - q i i * q k k) ?_ D.le) x0.le
      have e : n j i * (q i k * q k i - q i i * q k k) = (1 - q k j) * q i k - (1 - q i j) * q k k := by linear_combination q i k * jk - q k k * ji
      have := F.first O
      rw [hm] at this
      linarith [congrArg (· * q i j) e]
    have m3 : m * n k j < n k i := by
      refine lt_of_mul_lt_mul_left (a := q i j) ?_ x0.le
      rw [hm] at C; linarith
    obtain ⟨u, u1, u2, u3, u4⟩ := exists_point m1 m2 m3
    have m0 : 0 < m := pos_of_mul_pos_left (hm ▸ mul_pos F.w0 F.d0) x0.le
    have u0 := m0.trans u1
    refine close_right hp S hh hr hN hik.symm hij hjk.symm u0 u2.le ?_ (fun e => absurd e u2.ne) u4 ?_ (.inl u3)
    · linarith [mul_pos u0 F.d0, F.X0]
    · rw [hw]
      have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right u1 x0) Wj
      rw [← hm] at this
      linarith
  obtain ⟨nn, six⟩ := F.hidden O ki kj C2
  -- the view from `p i` to `p j`
  have C1 : h j ≤ h i := by
    by_contra! C
    refine close_right hp S hh hr hN hjk.symm hij.symm hik.symm one_pos le_rfl ?_ (fun _ => ?_) (by rwa [one_mul]) ?_ (.inr ⟨F.z1, ?_, by rwa [one_mul]⟩)
    · linarith [F.ep, F.z0]
    · linarith [F.s0, F.r1]
    · rw [hw]; linarith [mul_lt_mul_of_pos_right F.wp Wj]
    · rw [hw]; linarith [mul_lt_mul_of_pos_right (F.wr O) Wj]
  have he : ∀ a, h i * q a i + h j * q a j + h k * q a k = 1 := fun a => by
    rw [← sum_three hij hjk hik fun m => h m * q a m]; exact (hh a).2
  have seven : (q j k - q i k) * (q k i + q k j - 1) + (q i k - q k k) * (q j j + q j i - 1) ≤ (q j k - q k k) * (q i i - (1 - q i j)) := by
    have id : (q i i * (q j j * q k k - q j k * q k j) - q i j * (q j i * q k k - q j k * q k i) + q i k * (q j i * q k j - q j j * q k i)) * (h j - h i) =
        (q j k - q i k) * (q k i + q k j - 1) + (q i k - q k k) * (q j j + q j i - 1) - (q j k - q k k) * (q i i - (1 - q i j)) := by
      linear_combination (-((q j j * q k k - q j k * q k j) + (q j i * q k k - q j k * q k i))) * he i + ((q i j * q k k - q i k * q k j) + (q i i * q k k - q i k * q k i)) * he j - ((q i j * q j k - q i k * q j j) + (q i i * q j k - q i k * q j i)) * he k
    linarith [mul_nonneg (det_pos S hh hij hjk hik).le (sub_nonneg.2 C1)]
  -- the view from `p k` to `A j`
  have v := vertex_right hp S hh hr hN hij.symm hik hjk F.z1 (by linarith [F.guard ji jk (S.face j k hjk).1 (minor S hik) (by linarith)]) (by rw [hw, ht]; linarith [mul_pos (F.product O seven six) Wj])
  rw [hw, ht] at v
  linarith [mul_pos (F.second O) Wj]

end Solid

/-! ## The statement -/

section Statement

theorem _root_.MinimalityExtra.largeCoefficientAndSmallDiagonalLocally : LargeCoefficientAndSmallDiagonalLocally := by
  intro p q b c H i j k hp S hH hr hij hjk hik B alt low
  exact smallDiagonal hp (shape_of S) hH hr hij hjk hik B alt low

/-- One coefficient is `3 / 2`. -/
noncomputable def tall : Fin 3 → Fin 3 → ℝ := ![![1 / 4, 3 / 4, 3 / 4], ![3 / 4, 1 / 4, 3 / 4], ![3 / 2, 3 / 4, 1 / 4]]

theorem tall_faces : HasFacesAroundTheTip tall ![![1, -(7 / 8), 5 / 8], ![2 / 17, 1, 5 / 17], ![1 / 4, 1 / 4, 1]] ![1 / 3, 1 / 3, 1 / 6] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> first
  | (intro l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [tall, Fin.sum_univ_three])
  | (intro l; fin_cases i <;> fin_cases l <;> norm_num [tall])
  | (fin_cases i <;> norm_num [tall, Fin.sum_univ_three])

/-- An example for `largeCoefficientAndSmallDiagonalLocally`: With right angles at the tip, the solid for the matrix `tall` is locally Rupert for all lengths of the three edges. -/
theorem tall_isLocallyRupert {p : Fin 3 → ℝ³} (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p tall) := by
  have hH : ∀ l, (![8 / 23, 8 / 23, 20 / 23] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![8 / 23, 8 / 23, 20 / 23] : Fin 3 → ℝ) m * tall l m = 1 := fun l => by
    fin_cases l <;> norm_num [tall, Fin.sum_univ_three]
  refine largeCoefficientAndSmallDiagonalLocally p tall _ _ _ 0 1 2 hp tall_faces hH hr (by decide) (by decide) (by decide) ?_ ?_ (by norm_num [tall])
  · intro l m h h'; fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | (norm_num [tall]; done) | (norm_num at h')
  · intro l m h _; fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | norm_num [tall]

end Statement

end MinimalityExtra.OneLargeCoefficient
