module

public import Minimality.EdgePair
public import Minimality.OctAxis
public import Minimality.Type24
public import Minimality.UniformTilt

@[expose] public section

/-!
# Type 24 near the cube corner: the cap-edge crossings and the planar quad (§17)

`FEWER-FACES-PROOFS.md` §17 and its addendum, the statements that hold at every metric (here: the
inner product of `ℝ³`, i.e. at `K`'s own metric).

* **Lemma C (Theorem 17.10, the cap-edge dichotomy).**  At the view `u = x_x − x_1` along a cap
  edge, the closing `K_1` has the rim `(1, y, R, w)`; the depth of a point with oblique
  coordinates `(X_x, X_y, X_w)` at `1` is `⟪x 1, u⟫ + X_x ‖u‖² + X_y ⟪e_y, u⟫ + X_w ⟪e_w, u⟫`.
  Along the far path, each step keeps the sign of `ΔX_x` while
  `|ΔX_y ⟪e_y, u⟫ + ΔX_w ⟪e_w, u⟫| < ‖u‖² |ΔX_x|` (`capStep_pos`, `capStep_neg`), which holds when
  both cosines at `1` are below `δ` and `δ (L_y |ΔX_y| + L_w |ΔX_w|) ≤ L_x |ΔX_x|` for every step
  (`capStep_of_cos`: `δ_x` is the largest such `δ`).  If the far path has no interior local
  minimum of `X_x` (17.9's `(H-cap)`), the depths along it rise and then fall (`exists_arch`), and
  the cycle is unimodal as soon as `1` is not a local maximum, i.e. `⟪e_y, u⟫ > 0` or
  `⟪e_w, u⟫ > 0` (`isCyclicUnimodal_of_arch`).  The frame form is `capEdge_unimodal`, the Rupert
  form (Theorem 8.9 with Theorem 7.3, the axis vertex a double over `1`) `isRupert_capEdge`.
  For type 24, with the rim data `CapRim` (`isRupert_capEdge_frame`): `isRupert_type24_E2`,
  `isRupert_type24_E6` and the dichotomy
  `isRupert_type24_capEdge` (`E_2` or `E_6` certifies `K` unless all three inner products at `1`
  are `≤ 0`).  17.9's `(H-cap)` from "3 is the middle corner" and the planar quad
  (`noInteriorMin_of_mid3`, `Type24.hcap2`, `Type24.hcap6`).
* **Lemma Q and Remark Q′ (17.4, 17.19).**  If `c = y + s (a − y) + t (b − y)` with `s, t > 0`,
  `s + t > 1` (the planar quad `(y, a, c, b)` with `c` opposite `y`), the diagonals of the 4-cycle
  `(y, a, c, b)` are never weakly depth-separated, unless all four depths are equal
  (`planarQuad_fails4`); so with distinct depths the cycle is unimodal at every view
  (`planarQuad_unimodal`), and any crossing test with this rim certifies `K`
  (`isRupert_planarQuad`, through the 4-corner wrapper `isRupert_quadView`).
* **Lemma 17.15 (Proposition 8.8 for two faces without a common vertex).**  `isRupert_of_chords`
  needs no face structure; the determinant form is `isRupert_disjointFaces`.

`Fails4` is the closed failure condition of a 4-corner rim (two interleaved pairs weakly
depth-separated); `DepthSep` (strict) implies it.

Not formalized: the geometric half of 17.9 (that `K_1`'s rim is `(1, y, R, w)` with `R ⊂ {3, 4,
5}` and `3` in the middle when `|R| = 3`; taken as hypotheses), the third cap edge, Theorem 17.12's
neighbourhoods `N_I` beyond the cap edges.
-/

namespace Minimality

open Finset
open scoped RealInnerProductSpace

/-! ### Sequences that rise and then fall -/

/-! ### Lemma C: one step of the far path -/

theorem inner_frame (o u ey ew v : ℝ³) (X Y W : ℝ) :
    ⟪o + X • u + Y • ey + W • ew, v⟫ = ⟪o, v⟫ + X * ⟪u, v⟫ + Y * ⟪ey, v⟫ + W * ⟪ew, v⟫ := by
  simp only [inner_add_left, real_inner_smul_left]

/-! ### Lemma C: the frame form -/

/-! ### Lemma C for type 24 -/

namespace Type24

variable {x : Fin 7 → ℝ³}

theorem oblX2_comb {v a b : Fin 7} {s t : ℝ} (h : x v = x 0 + s • (x a - x 0) + t • (x b - x 0)) :
    oblX2 x v = (1 - s - t) * oblX2 x 0 + s * oblX2 x a + t * oblX2 x b := by
  simp only [oblX2, h]
  have e : vol3 (x 0 - x 1) (x 0 + s • (x a - x 0) + t • (x b - x 0) - x 1) (x 6 - x 1) =
      (1 - s - t) * vol3 (x 0 - x 1) (x 0 - x 1) (x 6 - x 1) +
        s * vol3 (x 0 - x 1) (x a - x 1) (x 6 - x 1) +
        t * vol3 (x 0 - x 1) (x b - x 1) (x 6 - x 1) := by
    simp only [vol3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]; ring

theorem oblX6_comb {v a b : Fin 7} {s t : ℝ} (h : x v = x 0 + s • (x a - x 0) + t • (x b - x 0)) :
    oblX6 x v = (1 - s - t) * oblX6 x 0 + s * oblX6 x a + t * oblX6 x b := by
  simp only [oblX6, h]
  have e : vol3 (x 0 - x 1) (x 2 - x 1) (x 0 + s • (x a - x 0) + t • (x b - x 0) - x 1) =
      (1 - s - t) * vol3 (x 0 - x 1) (x 2 - x 1) (x 0 - x 1) +
        s * vol3 (x 0 - x 1) (x 2 - x 1) (x a - x 1) +
        t * vol3 (x 0 - x 1) (x 2 - x 1) (x b - x 1) := by
    simp only [vol3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]; ring

theorem oblX2_zero : oblX2 x 0 = 0 := by
  simp only [oblX2, vol3]; ring_nf

theorem oblX2_six : oblX2 x 6 = 0 := by
  simp only [oblX2, vol3]; ring_nf

theorem oblX6_zero : oblX6 x 0 = 0 := by
  simp only [oblX6, vol3]; ring_nf

theorem oblX6_two : oblX6 x 2 = 0 := by
  simp only [oblX6, vol3]; ring_nf

end Type24

/-- A point inside the far angle of a planar quad is above the lower of the two neighbours:
`s a + t b > min a b` for `s, t > 0`, `s + t > 1`, `a, b > 0` (17.4, 17.9). -/
theorem comb_not_below {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (ha : 0 < a)
    (hb : 0 < b) : ¬ (s * a + t * b < a ∧ s * a + t * b < b) := by
  rintro ⟨h1, h2⟩
  rcases le_total a b with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h ht.le, mul_pos (sub_pos.mpr hst) ha]
  · nlinarith [mul_le_mul_of_nonneg_left h hs.le, mul_pos (sub_pos.mpr hst) hb]

/-- `(H-cap)` from `3` in the middle (the arithmetic half of Lemma 17.9).  The far path of a
cap-edge crossing runs from `ay` to `aw` (`cx = 0` at both) through vertices among `3, 4, 5`
(`cx > 0`), the corner with both neighbours on the path is `3`, and `3` lies in the plane of
`0, 4, 5` opposite `0` (`cx 3 = s cx 4 + t cx 5`, `s, t > 0`, `s + t > 1`).  Then `cx` has no
interior local minimum along the path. -/
theorem noInteriorMin_of_mid3 {k : ℕ} [NeZero k] (hk : 3 ≤ k) {r : ZMod k → Fin 7}
    (hrinj : Function.Injective r) {cx : Fin 7 → ℝ} {ay aw : Fin 7}
    (hends : (r 1 = ay ∧ r ((k - 1 : ℕ) : ZMod k) = aw) ∨
      (r 1 = aw ∧ r ((k - 1 : ℕ) : ZMod k) = ay))
    (hy : cx ay = 0) (hw : cx aw = 0)
    (hpath : ∀ n : ℕ, 2 ≤ n → n + 2 ≤ k → r n = 3 ∨ r n = 4 ∨ r n = 5)
    (hpos : ∀ v, v = 3 ∨ v = 4 ∨ v = 5 → 0 < cx v)
    (hmid : ∀ n : ℕ, 3 ≤ n → n + 3 ≤ k → r n = 3)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (h3 : cx 3 = s * cx 4 + t * cx 5) :
    ∀ n : ℕ, 1 ≤ n → n + 3 ≤ k →
      ¬ (cx (r (n + 1)) < cx (r n) ∧ cx (r (n + 1)) < cx (r (n + 2))) := by
  intro n h1 h2 ⟨c1, c2⟩
  have hn1 : (((n + 1 : ℕ) : ZMod k)) = (n : ZMod k) + 1 := by push_cast; ring
  have hn2 : (((n + 2 : ℕ) : ZMod k)) = (n : ZMod k) + 2 := by push_cast; ring
  have hmidpos : 0 < cx (r (n + 1)) := by
    have := hpath (n + 1) (by omega) (by omega)
    rw [hn1] at this
    exact hpos _ this
  have hend0 : cx (r 1) = 0 := by rcases hends with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption
  have hendk : cx (r ((k - 1 : ℕ) : ZMod k)) = 0 := by
    rcases hends with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> assumption
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- `n = 1`: the left neighbour is an end
    have : n = 1 := by omega
    subst this
    have e : cx (r ((1 : ℕ) : ZMod k)) = 0 := by rw [Nat.cast_one]; exact hend0
    linarith
  rcases Nat.lt_or_ge (n + 3) k with hk' | hk'
  · -- the middle corner is `3`, its neighbours are `4` and `5`
    have m3 := hmid (n + 1) (by omega) (by omega)
    rw [hn1] at m3
    have a := hpath n hn (by omega)
    have b := hpath (n + 2) (by omega) (by omega)
    rw [hn2] at b
    have na : r n ≠ 3 := by
      rw [← m3]; intro e
      have := hrinj e
      exact zmod_ne_add_one (by omega) _ this
    have nb : r ((n : ZMod k) + 2) ≠ 3 := by
      rw [← m3]; intro e
      have := hrinj e
      have h' : (n : ZMod k) + 1 + 1 = (n : ZMod k) + 2 := by ring
      rw [← h'] at this
      exact (zmod_ne_add_one (by omega) _) this.symm
    have nab : r n ≠ r ((n : ZMod k) + 2) := by
      intro e
      have := hrinj e
      have h' := zmod_add_ne (k := k) (a := 0) (b := 2) (by omega) (by omega) (by omega)
        (n : ZMod k)
      simp only [Nat.cast_zero, add_zero, Nat.cast_ofNat] at h'
      exact h' this
    rw [m3, h3] at c1 c2
    have p4 := hpos 4 (by simp)
    have p5 := hpos 5 (by simp)
    have key := comb_not_below hs ht hst p4 p5
    rcases a with a | a | a
    · exact na a
    · rcases b with b | b | b
      · exact nb b
      · exact nab (a.trans b.symm)
      · rw [a] at c1; rw [b] at c2; exact key ⟨c1, c2⟩
    · rcases b with b | b | b
      · exact nb b
      · rw [a] at c1; rw [b] at c2; exact key ⟨c2, c1⟩
      · exact nab (a.trans b.symm)
  · -- `n + 3 = k`: the right neighbour is an end
    have : n + 2 = k - 1 := by omega
    have e : (n : ZMod k) + 2 = ((k - 1 : ℕ) : ZMod k) := by rw [← this, hn2]
    rw [e, hendk] at c2; linarith

/-- The oblique coordinates at `1` in the frame of the cap edge `12`. -/
theorem Type24.rep2 {x : Fin 7 → ℝ³} (T : Type24 x) (v : Fin 7) :
    x v = x 1 + oblX2 x v • (x 2 - x 1) + oblX0 x v • (x 0 - x 1) + oblX6 x v • (x 6 - x 1) := by
  conv_lhs => rw [T.rep v]
  abel

/-- The oblique coordinates at `1` in the frame of the cap edge `16`. -/
theorem Type24.rep6 {x : Fin 7 → ℝ³} (T : Type24 x) (v : Fin 7) :
    x v = x 1 + oblX6 x v • (x 6 - x 1) + oblX2 x v • (x 2 - x 1) + oblX0 x v • (x 0 - x 1) := by
  conv_lhs => rw [T.rep v]
  abel

/-- `(H-cap)` for `E_2` from Lemma 17.9: the far path from `0` to `6` passes through vertices
among `3, 4, 5`, its corner with both neighbours on the path is `3`, and `3` lies in the plane
of `0, 4, 5` opposite `0` (the quadrilateral face `0345`). -/
theorem Type24.hcap2 {x : Fin 7 → ℝ³} (T : Type24 x) {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    {r : ZMod k → Fin 7} (hrinj : Function.Injective r)
    (hends : (r 1 = 0 ∧ r ((k - 1 : ℕ) : ZMod k) = 6) ∨ (r 1 = 6 ∧ r ((k - 1 : ℕ) : ZMod k) = 0))
    (hpath : ∀ n : ℕ, 2 ≤ n → n + 2 ≤ k → r n = 3 ∨ r n = 4 ∨ r n = 5)
    (hmid : ∀ n : ℕ, 3 ≤ n → n + 3 ≤ k → r n = 3)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hq : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ∀ n : ℕ, 1 ≤ n → n + 3 ≤ k →
      ¬ (oblX2 x (r (n + 1)) < oblX2 x (r n) ∧ oblX2 x (r (n + 1)) < oblX2 x (r (n + 2))) := by
  refine noInteriorMin_of_mid3 hk hrinj hends Type24.oblX2_zero Type24.oblX2_six hpath ?_ hmid hs
    ht hst ?_
  · rintro v (rfl | rfl | rfl) <;> exact T.X2_pos (by decide)
  · rw [Type24.oblX2_comb hq, Type24.oblX2_zero]; ring

/-! ### Lemma Q and Remark Q′: the planar quad (17.4, 17.19) -/

/-- The closed failure condition of a 4-corner rim `(y, a, c, b)` at `u`: the diagonals
`{d₀, d₁} = {y, c}` and `{e₀, e₁} = {a, b}` are weakly depth-separated. -/
def Fails4 (d₀ d₁ e₀ e₁ u : ℝ³) : Prop :=
  max ⟪d₀, u⟫ ⟪d₁, u⟫ ≤ min ⟪e₀, u⟫ ⟪e₁, u⟫ ∨ max ⟪e₀, u⟫ ⟪e₁, u⟫ ≤ min ⟪d₀, u⟫ ⟪d₁, u⟫

theorem DepthSep.fails4 {d₀ d₁ e₀ e₁ u : ℝ³} (h : DepthSep d₀ d₁ e₀ e₁ u) :
    Fails4 d₀ d₁ e₀ e₁ u := by
  rcases h with h | h
  · exact Or.inl h.le
  · exact Or.inr h.le

/-- **Lemma Q / Remark Q′ (17.4, 17.19), every metric.**  If `c = y + s (a − y) + t (b − y)` with
`s, t > 0` and `s + t > 1` (`y, a, c, b` a planar quad, `c` opposite `y`), the diagonals of the
4-cycle `(y, a, c, b)` are weakly depth-separated at a view `u` only when all four depths are
equal. -/
theorem planarQuad_fails4 {y a c b u : ℝ³} {s t : ℝ} (hc : c = y + s • (a - y) + t • (b - y))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hF : Fails4 y c a b u) :
    ⟪c, u⟫ = ⟪y, u⟫ ∧ ⟪a, u⟫ = ⟪y, u⟫ ∧ ⟪b, u⟫ = ⟪y, u⟫ := by
  have hz : ⟪c, u⟫ = ⟪y, u⟫ + s * (⟪a, u⟫ - ⟪y, u⟫) + t * (⟪b, u⟫ - ⟪y, u⟫) := by
    rw [hc]; simp only [inner_add_left, real_inner_smul_left, inner_sub_left]
  set A := ⟪a, u⟫ - ⟪y, u⟫ with hA
  set B := ⟪b, u⟫ - ⟪y, u⟫ with hB
  have hst' : 0 < s + t - 1 := by linarith
  rcases hF with h | h
  · rw [max_le_iff, le_min_iff, le_min_iff] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hA0 : 0 ≤ A := by linarith
    have hB0 : 0 ≤ B := by linarith
    have hsA : s * A + t * B ≤ A := by linarith
    have hsB : s * A + t * B ≤ B := by linarith
    have hA' : A = 0 ∧ B = 0 := by
      rcases le_total A B with hAB | hAB
      · have k1 := mul_le_mul_of_nonneg_left hAB ht.le
        have k2 : (s + t - 1) * A ≤ 0 := by nlinarith
        have k3 : A = 0 := le_antisymm (by
          by_contra hn; push Not at hn; nlinarith [mul_pos hst' hn]) hA0
        refine ⟨k3, ?_⟩
        rw [k3, mul_zero, zero_add] at hsA
        exact le_antisymm (by by_contra hn; push Not at hn; nlinarith [mul_pos ht hn]) hB0
      · have k1 := mul_le_mul_of_nonneg_left hAB hs.le
        have k3 : B = 0 := le_antisymm (by
          by_contra hn; push Not at hn; nlinarith [mul_pos hst' hn]) hB0
        refine ⟨?_, k3⟩
        rw [k3, mul_zero, add_zero] at hsB
        exact le_antisymm (by by_contra hn; push Not at hn; nlinarith [mul_pos hs hn]) hA0
    obtain ⟨e1, e2⟩ := hA'
    refine ⟨?_, by linarith, by linarith⟩
    rw [hz, e1, e2]; ring
  · rw [max_le_iff, le_min_iff, le_min_iff] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hA0 : A ≤ 0 := by linarith
    have hB0 : B ≤ 0 := by linarith
    have hsA : A ≤ s * A + t * B := by linarith
    have hsB : B ≤ s * A + t * B := by linarith
    have hA' : A = 0 ∧ B = 0 := by
      rcases le_total A B with hAB | hAB
      · have k1 := mul_le_mul_of_nonneg_left hAB hs.le
        have k3 : B = 0 := le_antisymm hB0 (by
          by_contra hn; push Not at hn; nlinarith [mul_pos hst' (neg_pos.mpr hn)])
        refine ⟨?_, k3⟩
        rw [k3, mul_zero, add_zero] at hsA
        exact le_antisymm hA0 (by
          by_contra hn; push Not at hn; nlinarith [mul_pos hs (neg_pos.mpr hn)])
      · have k1 := mul_le_mul_of_nonneg_left hAB ht.le
        have k3 : A = 0 := le_antisymm hA0 (by
          by_contra hn; push Not at hn; nlinarith [mul_pos hst' (neg_pos.mpr hn)])
        refine ⟨k3, ?_⟩
        rw [k3, mul_zero, zero_add] at hsB
        exact le_antisymm hB0 (by
          by_contra hn; push Not at hn; nlinarith [mul_pos ht (neg_pos.mpr hn)])
    obtain ⟨e1, e2⟩ := hA'
    refine ⟨?_, by linarith, by linarith⟩
    rw [hz, e1, e2]; ring

/-- **A 4-corner test, certified** (Proposition 8.8 / Theorem 8.9 / Lemma 17.15 with Theorem 7.3
and Lemma 16.27′): at the view `u` the rim `(y, a, c, b)` is a strictly convex counterclockwise
quadrilateral (`q₁`–`q₄`), every point of `V` other than the corners, the middles `M` and the
doubles `D` is strictly inside, the depths are distinct and the diagonals are not
depth-separated.  The middles lie over sides of the rim at a nonzero depth offset, the doubles
over its corners.  Without a horizontal double normal of the rim at `u`, `V` is Rupert. -/
theorem isRupert_quadView (V M D Wn : Finset ℝ³) {u y a c b : ℝ³} (hu : u ≠ 0)
    (hyV : y ∈ V) (haV : a ∈ V) (hbV : b ∈ V) (hcV : c ∈ V)
    (hyM : y ∉ M) (haM : a ∉ M) (hbM : b ∉ M) (hcM : c ∉ M)
    (q₁ : 0 < det3 (a - y) (c - y) u) (q₂ : 0 < det3 (c - a) (b - a) u)
    (q₃ : 0 < det3 (b - c) (y - c) u) (q₄ : 0 < det3 (y - b) (a - b) u)
    (hrest : ∀ z ∈ V, z ∉ M → z ∉ D → z ≠ y → z ≠ a → z ≠ c → z ≠ b → EdgeHidden u y a c b z)
    (hz : [⟪y, u⟫, ⟪a, u⟫, ⟪c, u⟫, ⟪b, u⟫].Nodup) (hsep : ¬ DepthSep y c a b u)
    (hM : ∀ m ∈ M, ∃ i : ZMod 4, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      m = quad y a c b i + s • (quad y a c b (i + 1) - quad y a c b i) + δ • u)
    (hD : ∀ d ∈ D, ∃ i : ZMod 4, ∃ h : ℝ, h ≠ 0 ∧ d = quad y a c b i - h • u)
    (hnd : NoHDNAt Wn u) (hW : y ∈ Wn ∧ a ∈ Wn ∧ c ∈ Wn ∧ b ∈ Wn) : IsRupert V := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hz
  obtain ⟨⟨z1, z2, z3⟩, ⟨z4, z5⟩, z6, -⟩ := hz
  have hov := overlap4_of_not_depthSep hsep z1 z2 z3 z4 z5 z6
  have i2 : det3 (a - y) (b - y) u = det3 (y - b) (a - b) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i4 : det3 (c - a) (y - a) u = det3 (a - y) (c - y) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i6 : det3 (b - c) (a - c) u = det3 (c - a) (b - a) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i8 : det3 (y - b) (c - b) u = det3 (b - c) (y - c) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  obtain ⟨a0, a1, a2, a3⟩ := zmod4_add_one
  refine isRupert_of_edgeView_uniform V M D Wn u hu (k := 4) (by norm_num)
    (quad y a c b) ?_ ?_ ?_ ?_ ?_ hnd ?_ hM hD
  · intro i; rcases zmod4_cases i with rfl | rfl | rfl | rfl
    exacts [hyV, haV, hcV, hbV]
  · intro i; rcases zmod4_cases i with rfl | rfl | rfl | rfl
    exacts [hyM, haM, hcM, hbM]
  · intro i j hi hj
    rcases zmod4_pairs i j hi hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [a0, a1, a2, a3, quad_0, quad_1, quad_2, quad_3]
    exacts [q₁, by rw [i2]; exact q₄, q₂, by rw [i4]; exact q₁, q₃, by rw [i6]; exact q₂, q₄,
      by rw [i8]; exact q₃]
  · intro z hz hzM hzD hzx i
    obtain ⟨r1, r2, r3, r4⟩ := hrest z hz hzM hzD (hzx 0) (hzx 1) (hzx 2) (hzx 3)
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
      simp only [a0, a1, a2, a3, quad_0, quad_1, quad_2, quad_3]
    exacts [r1, r2, r3, r4]
  · rw [quad_inner]
    refine isCyclicUnimodal_of_NWS4 (quad_injective z1 z2 z3 z4 z5 z6) ?_
    simp only [NWS4, quad_0, quad_1, quad_2, quad_3]
    exact ⟨hov.1, hov.2.1⟩
  · intro i; rcases zmod4_cases i with rfl | rfl | rfl | rfl
    exacts [hW.1, hW.2.1, hW.2.2.1, hW.2.2.2]

/-! ### Lemma 17.15: Proposition 8.8 for two faces without a common vertex -/

end Minimality

end
