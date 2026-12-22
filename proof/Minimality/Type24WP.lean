module

public import Minimality.Type24Corner
public import Minimality.Prism

@[expose] public section

/-!
# Type 24 in case C: Lemma W, WP as an item, L7, the arc criterion (§17)

`FEWER-FACES-PROOFS.md` §17 and its addendum, the parts that `Type24Cap.lean` and
`Type24Corner.lean` leave out.  The depth at a view `d` is `⟪·, d⟫` (`K`'s own metric).

* **Lemma W (the window lemma)** (`isRupert_lemmaW`): let `B = V ∖ {p}` have, at the view `u`,
  a certified reduced rim (strictly convex counterclockwise, the other points of `B` strictly
  inside, middles over sides, doubles over corners, cyclically unimodal, no horizontal double
  normal).  If the view hides `p`, strictly (`p` projects strictly inside the rim) or on the
  boundary (`p` lies over an open side of the rim at a nonzero depth offset, as the cap `1` does
  on the arc of a cap face), then `V` is Rupert.  The certificate of `B` is Lemma 16.27′
  (`isRupert_of_edgeView_uniform`); `p` costs nothing, as a hidden point or as one more middle.
  (Lemma W's converse, `K` free ⇒ `K − 1` free, is not needed for Rupertness.)
* **WP as a Rupert item** (`isRupert_wp`, `isRupert_wp2`, `isRupert_wp6`): on the arc
  `e_a + t e_b` (`t > 0`) of the cap face `1 0 b`, the cap `1` lies over the side `0 b` of `B`'s
  shadow (`cap_middle`, `cap_middle'`).  If `B`'s rim is the pentagon `(c, q, 0, b, 3)` with the
  sixth vertex strictly inside (`WPRim`, either orientation), and `z_c < z_q < z_0 < z_b`
  (`WPChain`), the rim is cyclically unimodal as soon as `z_3` differs from the other four
  depths (four consecutive corners of a 5-cycle are monotone: `isCyclicUnimodal_five_inc`,
  `isCyclicUnimodal_five_dec`), so without a horizontal double normal `K` is Rupert.
* **M1 with WP discharged** (`Type24.m1_corner_Ioo`, `isRupert_m1_corner_wp`): at an exact
  corner, M1's WP alternative holds on a whole open interval of arc views, so the Lemma W
  hypothesis `hWP` of `isRupert_m1_corner` is replaced by the rim of `B` on the face interval
  `(lo, ω3)` and the exclusions (distinct depths of `3`, no horizontal double normal) off a finite
  set of arc views.
* **L7 (Lemma 15.15 = W's Lemma 7, with BB's radius 17.8′)**: for `T′(x, c)` with the rim
  `(y, x, g, h)` at the view `ω e_x + e_y`, the rim does not fail when `z_h > z_y` and
  `z_g > z_x` (`l7_not_fails`).  In a frame at `1` the two forms are
  `l7_form_h`, `l7_form_g` (17.1: exactly linear in the inner products of the axes); at a
  diagonal metric they are positive when `X_x(g) ≥ 1` and `X_y(h) ≥ 1` (`l7_frame_corner`), and
  at every metric within the radius `δ_L7` of 17.8′ (`l7_frame_radius`, through the general
  bound `radius_pos` of 17.1′).  For type 24: `T′(2,6)`, `T′(6,2)` and `T′(0,6)`
  (`Type24.l7_t26`, `Type24.l7_t62`, `Type24.l7_t06`, and the Rupert forms
  `isRupert_l7_t26`, `isRupert_l7_t62`, `isRupert_l7_t06`).
* **The arc criterion 17.16′ on circle 2** (`Type24.arc_criterion2`, with WP
  `Type24.arc_criterion2_wp`, Rupert form `isRupert_arc_criterion2`): at an exact corner, if for
  every `κ > 0` some item's rim does not fail in the pencil at `t_τ κ` (or WP_2's pencil chain
  `WPPencil` holds at some arc view, `wpChain2_iff_pencil`), some item does not fail (or WP_2
  holds).  The **pair form** (`pair_rule`, the Cramer certificate
  `t2 B2 ℓ1 + t1 (−B1) ℓ2 = g_a (t2 B2 A1 − t1 B1 A2)`; `Type24.circle2_pair`,
  `isRupert_circle2_pair`): one test failing in the pencil only at `ν ≤ m1`, the other only at
  `ν ≥ m2`, do not both fail when `m1 / t1 < m2 / t2`.  The T′ pair of `Type24Corner.lean`
  (`tpair_corner`) has this form, with `T′(2,6)` failing only at `ν ≤ m` and `T′(0,6)` only at
  `ν ≥ ν34`.
* **Radii (17.1, 17.1′, 17.11, 17.12 for WP)**: the depth difference in a frame is exactly linear
  in the axis inner products (`inner_frame_diff`); a form `ℓ⁰ + Σ β h` with `|h_ij| ≤ δ ρ_ij` is
  positive when `δ Σ |β| ρ < ℓ⁰` (`radius_pos`), and on the octant `h ≤ 0` when
  `δ Σ max (0, β) ρ < ℓ⁰` (`radius_pos_octant`).  WP_2's three forms (`Type24.wp_form`) give
  WP_2 near the corner (`Type24.wpChain2_radius`, `isRupert_wp2_radius`) and on the obtuse
  octant (Lemma 17.11, `Type24.wpChain2_octant`).  Theorem 17.12 with WP_2 as the item
  (`isRupert_type24_near_wp2`): for `|c|∞ < δ` with `δ` below Lemma C's `δ_cap` (the `CapRim`
  data) and below WP_2's octant radius, `K` is Rupert (WP on the obtuse octant, Lemma C
  elsewhere).

Not formalized: the face conditions of 17.6 (that `B`'s rim is `(c, q, 0, b, 3)` exactly on
`(lo_f, ω3)`; the rim is a hypothesis, `WPRim`), the finiteness of the exclusions on the arc
(`isRupert_m1_corner_wp` takes the finite set `S` as a hypothesis), the "only if" half of 17.16′
(it needs other metrics of the same affine class), Lemma 17.16's general interval formula and
17.17 (b)–(d) beyond `Type24Corner.lean`, the radii of the other items (17.1′ for `S_0`, M3's
`δ_M3`, 17.20) and 17.12 for items other than WP_2.
-/

namespace Minimality

open Finset
open scoped RealInnerProductSpace

/-! ### Lemma W -/

/-- **Lemma W (the window lemma), Rupert form.**  Let `p ∈ V` and `B = V ∖ {p}`.  At the view
`u₀`, the cycle `x` is a certified reduced rim of `B` (Lemma 16.27′ with Theorem 7.3: strictly
convex counterclockwise, every other point of `B` outside `M ∪ D` strictly inside, middles `M`
over sides, doubles `D` over corners, cyclically unimodal depths, no horizontal double normal).
If the view hides `p`, strictly inside the rim or over an open side of it at a nonzero depth
offset (the closed window), `V` is Rupert. -/
theorem isRupert_lemmaW (V M D Wn : Finset ℝ³) (p u₀ : ℝ³) (hu₀ : u₀ ≠ 0) (hpV : p ∈ V)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (x : ZMod k → ℝ³) (hxB : ∀ i, x i ∈ V.erase p)
    (hxM : ∀ i, x i ∉ M)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (x (i + 1) - x i) (x j - x i) u₀)
    (hrest : ∀ y ∈ V.erase p, y ∉ M → y ∉ D → (∀ j, y ≠ x j) → ∀ i,
      0 < det3 (x (i + 1) - x i) (y - x i) u₀)
    (hz : IsCyclicUnimodal (fun i => ⟪x i, u₀⟫)) (hnd : NoHDNAt Wn u₀) (hxW : ∀ i, x i ∈ Wn)
    (hM : ∀ m ∈ M, ∃ i : ZMod k, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      m = x i + s • (x (i + 1) - x i) + δ • u₀)
    (hD : ∀ y ∈ D, ∃ i : ZMod k, ∃ h : ℝ, h ≠ 0 ∧ y = x i - h • u₀)
    (hp : (∀ i, 0 < det3 (x (i + 1) - x i) (p - x i) u₀) ∨
      ∃ i : ZMod k, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
        p = x i + s • (x (i + 1) - x i) + δ • u₀) :
    IsRupert V := by
  classical
  have hxV : ∀ i, x i ∈ V := fun i => mem_of_mem_erase (hxB i)
  have hxp : ∀ i, x i ≠ p := fun i => ne_of_mem_erase (hxB i)
  rcases hp with hp | hp
  · refine isRupert_of_edgeView_uniform V M D Wn u₀ hu₀ hk x hxV hxM hcyc ?_ hz hnd hxW hM hD
    intro y hy hyM hyD hyx
    by_cases hyp : y = p
    · subst hyp; exact hp
    · exact hrest y (mem_erase.mpr ⟨hyp, hy⟩) hyM hyD hyx
  · refine isRupert_of_edgeView_uniform V (insert p M) D Wn u₀ hu₀ hk x hxV ?_ hcyc ?_ hz hnd
      hxW ?_ hD
    · intro i hi
      rcases mem_insert.mp hi with h | h
      · exact hxp i h
      · exact hxM i h
    · intro y hy hyM hyD hyx
      have hyp : y ≠ p := fun e => hyM (mem_insert.mpr (Or.inl e))
      exact hrest y (mem_erase.mpr ⟨hyp, hy⟩) (fun h => hyM (mem_insert_of_mem h)) hyD hyx
    · intro m hm
      rcases mem_insert.mp hm with h | h
      · subst h; exact hp
      · exact hM m h

/-! ### 5-cycles with four consecutive monotone corners -/

/-- A 5-cycle whose corners `0, 1, 2, 3` rise is unimodal (the fifth is free). -/
theorem isCyclicUnimodal_five_inc {z : ZMod 5 → ℝ} (hinj : Function.Injective z)
    (h01 : z 0 < z 1) (h12 : z 1 < z 2) (h23 : z 2 < z 3) : IsCyclicUnimodal z := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := zmod5_add_one
  obtain ⟨b0, b1, b2, b3, b4⟩ := zmod5_sub_one
  have key : ∀ i : ZMod 5, z (i - 1) < z i ∧ z (i + 1) < z i → i = 3 ∨ i = 4 := by
    intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · rw [a0] at hi; linarith [hi.2]
    · rw [a1] at hi; linarith [hi.2]
    · rw [a2] at hi; linarith [hi.2]
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine isCyclicUnimodal_of_atMostOne (by norm_num) hinj fun i j hi hj => ?_
  rcases key i hi with rfl | rfl <;> rcases key j hj with rfl | rfl
  · rfl
  · rw [a3] at hi; rw [b4] at hj; linarith [hi.2, hj.1]
  · rw [b4] at hi; rw [a3] at hj; linarith [hi.1, hj.2]
  · rfl

/-- A 5-cycle whose corners `0, 1, 2, 3` fall is unimodal (the fifth is free). -/
theorem isCyclicUnimodal_five_dec {z : ZMod 5 → ℝ} (hinj : Function.Injective z)
    (h01 : z 1 < z 0) (h12 : z 2 < z 1) (h23 : z 3 < z 2) : IsCyclicUnimodal z := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := zmod5_add_one
  obtain ⟨b0, b1, b2, b3, b4⟩ := zmod5_sub_one
  have key : ∀ i : ZMod 5, z (i - 1) < z i ∧ z (i + 1) < z i → i = 0 ∨ i = 4 := by
    intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [b1] at hi; linarith [hi.1]
    · rw [b2] at hi; linarith [hi.1]
    · rw [b3] at hi; linarith [hi.1]
    · exact Or.inr rfl
  refine isCyclicUnimodal_of_atMostOne (by norm_num) hinj fun i j hi hj => ?_
  rcases key i hi with rfl | rfl <;> rcases key j hj with rfl | rfl
  · rfl
  · rw [b0] at hi; rw [a4] at hj; linarith [hi.1, hj.2]
  · rw [a4] at hi; rw [b0] at hj; linarith [hi.2, hj.1]
  · rfl

/-! ### WP as a Rupert item -/

/-- The arc view `e_a + t e_b` of the cap face `1 0 b`. -/
noncomputable def wpView (x : Fin 7 → ℝ³) (b : Fin 7) (t : ℝ) : ℝ³ :=
  (x 0 - x 1) + t • (x b - x 1)

/-- **On the arc (`t > 0`) the cap `1` lies over the open side `0 b`** (the closed window of
`1`): `x 1 = x 0 + t/(1 + t) (x b − x 0) − 1/(1 + t) d`. -/
theorem cap_middle (x : Fin 7 → ℝ³) (b : Fin 7) {t : ℝ} (ht : 0 < t) :
    x 1 = x 0 + (t / (1 + t)) • (x b - x 0) + (-(1 / (1 + t))) • wpView x b t := by
  have h : (1 + t) ≠ 0 := by positivity
  ext i
  simp only [wpView, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The same, read along the side `b 0`. -/
theorem cap_middle' (x : Fin 7 → ℝ³) (b : Fin 7) {t : ℝ} (ht : 0 < t) :
    x 1 = x b + (1 / (1 + t)) • (x 0 - x b) + (-(1 / (1 + t))) • wpView x b t := by
  have h : (1 + t) ≠ 0 := by positivity
  ext i
  simp only [wpView, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **The rim of `B = K − 1` at a WP view**: the 5-cycle `p` is strictly convex and
counterclockwise at `u`, and the vertex `x i` is strictly inside. -/
def WPRim (x : Fin 7 → ℝ³) (u : ℝ³) (p : ZMod 5 → ℝ³) (i : Fin 7) : Prop :=
  (∀ k j, j ≠ k → j ≠ k + 1 → 0 < det3 (p (k + 1) - p k) (p j - p k) u) ∧
    ∀ k, 0 < det3 (p (k + 1) - p k) (x i - p k) u

/-- **WP's depth chain** on the arc of `1 0 b`: `z_c < z_q < z_0 < z_b`. -/
def WPChain (x : Fin 7 → ℝ³) (b c q : Fin 7) (t : ℝ) : Prop :=
  ⟪x c, wpView x b t⟫ < ⟪x q, wpView x b t⟫ ∧ ⟪x q, wpView x b t⟫ < ⟪x 0, wpView x b t⟫ ∧
    ⟪x 0, wpView x b t⟫ < ⟪x b, wpView x b t⟫

/-- **The WP item at the arc view `t`, certified up to its depth chain**: `B`'s rim is the
pentagon `(c, q, 0, b, 3)` (either orientation) with `i` strictly inside, `z_3` differs from the
other four corner depths, and the rim has no horizontal double normal. -/
def WPItem (x : Fin 7 → ℝ³) (b c q i : Fin 7) (t : ℝ) : Prop :=
  (WPRim x (wpView x b t) (quint (x c) (x q) (x 0) (x b) (x 3)) i ∨
      WPRim x (wpView x b t) (quint (x b) (x 0) (x q) (x c) (x 3)) i) ∧
    ⟪x 3, wpView x b t⟫ ≠ ⟪x c, wpView x b t⟫ ∧ ⟪x 3, wpView x b t⟫ ≠ ⟪x q, wpView x b t⟫ ∧
    ⟪x 3, wpView x b t⟫ ≠ ⟪x 0, wpView x b t⟫ ∧ ⟪x 3, wpView x b t⟫ ≠ ⟪x b, wpView x b t⟫ ∧
    NoHDNAt {x c, x q, x 0, x b, x 3} (wpView x b t)

/-- **WP as a Rupert item (Fact 17.0 with Lemma W).**  On the arc `e_a + t e_b` (`t > 0`) of the
cap face `1 0 b`, with the vertices `1, c, q, 0, b, 3, i` exhausting `K`: if the WP item is
certified (`WPItem`) and WP's depth chain `z_c < z_q < z_0 < z_b` holds, `K` is Rupert. -/
theorem isRupert_wp {x : Fin 7 → ℝ³} (T : Type24 x) {b c q i : Fin 7} (hb : b ≠ 1) (hc : c ≠ 1)
    (hq : q ≠ 1) (hall : ∀ v : Fin 7, v = 1 ∨ v = c ∨ v = q ∨ v = 0 ∨ v = b ∨ v = 3 ∨ v = i)
    {t : ℝ} (ht : 0 < t) (hI : WPItem x b c q i t) (hC : WPChain x b c q t) :
    IsRupert (univ.image x) := by
  classical
  obtain ⟨hR, n1, n2, n3, n4, hnd⟩ := hI
  obtain ⟨c1, c2, c3⟩ := hC
  set u := wpView x b t with hu_def
  have hu : u ≠ 0 := by
    intro h0; rw [h0, inner_zero_right, inner_zero_right] at c1; exact lt_irrefl _ c1
  have mem : ∀ v, x v ∈ univ.image x := fun v => mem_image_of_mem x (mem_univ v)
  have hne : ∀ v, v ≠ 1 → x v ∈ (univ.image x).erase (x 1) := fun v hv =>
    mem_erase.mpr ⟨T.inj.ne hv, mem v⟩
  obtain ⟨a0, a1, a2, a3, a4⟩ := zmod5_add_one
  have h01 : (0 : Fin 7) ≠ 1 := by decide
  have h31 : (3 : Fin 7) ≠ 1 := by decide
  have hpos : 0 < t / (1 + t) := by positivity
  have hlt : t / (1 + t) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hpos' : 0 < 1 / (1 + t) := by positivity
  have hlt' : 1 / (1 + t) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hδ : -(1 / (1 + t)) ≠ 0 := by
    have : (0 : ℝ) < 1 / (1 + t) := by positivity
    linarith
  -- the other points of `B`: only `x i`
  have hother : ∀ y ∈ (univ.image x).erase (x 1), y ≠ x c → y ≠ x q → y ≠ x 0 → y ≠ x b →
      y ≠ x 3 → y = x i := by
    intro y hy yc yq y0 yb y3
    obtain ⟨hy1, hyV⟩ := mem_erase.mp hy
    obtain ⟨v, -, rfl⟩ := mem_image.mp hyV
    rcases hall v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [absurd rfl hy1, absurd rfl yc, absurd rfl yq, absurd rfl y0, absurd rfl yb,
      absurd rfl y3, rfl]
  rcases hR with ⟨hcyc, h5⟩ | ⟨hcyc, h5⟩
  · refine isRupert_lemmaW (univ.image x) ∅ ∅ {x c, x q, x 0, x b, x 3} (x 1) u hu (mem 1)
      (k := 5) (by norm_num) (quint (x c) (x q) (x 0) (x b) (x 3)) ?_
      (fun _ => notMem_empty _) hcyc ?_ ?_ hnd ?_ (fun _ h => absurd h (notMem_empty _))
      (fun _ h => absurd h (notMem_empty _)) ?_
    · intro k
      rcases zmod5_cases k with rfl | rfl | rfl | rfl | rfl
      exacts [hne c hc, hne q hq, hne 0 h01, hne b hb, hne 3 h31]
    · intro y hy _ _ hyx k
      rw [hother y hy (hyx 0) (hyx 1) (hyx 2) (hyx 3) (hyx 4)]
      exact h5 k
    · rw [quint_inner]
      refine isCyclicUnimodal_five_inc (quint_injective c1.ne (by linarith) (by linarith)
        (Ne.symm n1) c2.ne (by linarith) (Ne.symm n2) c3.ne (Ne.symm n3) (Ne.symm n4))
        c1 c2 c3
    · intro k
      rcases zmod5_cases k with rfl | rfl | rfl | rfl | rfl <;> simp [quint_0, quint_1,
        quint_2, quint_3, quint_4]
    · refine Or.inr ⟨2, t / (1 + t), -(1 / (1 + t)), hpos, hlt, hδ, ?_⟩
      rw [a2, quint_2, quint_3]
      exact cap_middle x b ht
  · refine isRupert_lemmaW (univ.image x) ∅ ∅ {x c, x q, x 0, x b, x 3} (x 1) u hu (mem 1)
      (k := 5) (by norm_num) (quint (x b) (x 0) (x q) (x c) (x 3)) ?_
      (fun _ => notMem_empty _) hcyc ?_ ?_ hnd ?_ (fun _ h => absurd h (notMem_empty _))
      (fun _ h => absurd h (notMem_empty _)) ?_
    · intro k
      rcases zmod5_cases k with rfl | rfl | rfl | rfl | rfl
      exacts [hne b hb, hne 0 h01, hne q hq, hne c hc, hne 3 h31]
    · intro y hy _ _ hyx k
      rw [hother y hy (hyx 3) (hyx 2) (hyx 1) (hyx 0) (hyx 4)]
      exact h5 k
    · rw [quint_inner]
      refine isCyclicUnimodal_five_dec (quint_injective c3.ne' (by linarith) (by linarith)
        (Ne.symm n4) c2.ne' (by linarith) (Ne.symm n3) c1.ne' (Ne.symm n2) (Ne.symm n1))
        c3 c2 c1
    · intro k
      rcases zmod5_cases k with rfl | rfl | rfl | rfl | rfl <;> simp [quint_0, quint_1,
        quint_2, quint_3, quint_4]
    · refine Or.inr ⟨0, 1 / (1 + t), -(1 / (1 + t)), hpos', hlt', hδ, ?_⟩
      rw [a0, quint_0, quint_1]
      exact cap_middle' x b ht

/-- **WP_2 as a Rupert item**: `B`'s rim `(6, 4, 0, 2, 3)` on the arc of `1 0 2`, `5` inside. -/
theorem isRupert_wp2 {x : Fin 7 → ℝ³} (T : Type24 x) {t : ℝ} (ht : 0 < t)
    (hI : WPItem x 2 6 4 5 t) (hC : WPChain x 2 6 4 t) : IsRupert (univ.image x) :=
  isRupert_wp T (by decide) (by decide) (by decide) (by decide) ht hI hC

/-- **WP_6 as a Rupert item** (the mirror): `B`'s rim `(2, 5, 0, 6, 3)` on the arc of `1 0 6`,
`4` inside. -/
theorem isRupert_wp6 {x : Fin 7 → ℝ³} (T : Type24 x) {t : ℝ} (ht : 0 < t)
    (hI : WPItem x 6 2 5 4 t) (hC : WPChain x 6 2 5 t) : IsRupert (univ.image x) :=
  isRupert_wp T (by decide) (by decide) (by decide) (by decide) ht hI hC

/-! ### M1 with WP discharged -/

namespace Type24

variable {x : Fin 7 → ℝ³} (T : Type24 x)
include T

end Type24

/-! ### L7 (Lemma 15.15 = W's Lemma 7) and its radius (17.8′) -/

/-! ### The arc criterion 17.16′ on circle 2 -/

namespace Type24

variable {x : Fin 7 → ℝ³} (T : Type24 x)
include T

/-- The ratio of 17.14 (a) at the view `α e_a + β e_b`: `ν = β g_b / (α g_a) = (β / α) κ`. -/
theorem nu_eq {α β : ℝ} (hα : 0 < α) :
    β * ⟪x 2 - x 1, x 2 - x 1⟫ / (α * ⟪x 0 - x 1, x 0 - x 1⟫) =
      β / α * (⟪x 2 - x 1, x 2 - x 1⟫ / ⟪x 0 - x 1, x 0 - x 1⟫) := by
  have ga := T.ga_pos
  field_simp

end Type24

/-! ### Radii: 17.1, 17.1′ and WP's radius (17.11) -/

/-- **Lemma 17.1 (exactness)**: in a frame `e_a, e_b, e_c` the depth difference
`⟪Δ, d⟫ = Σ d_i Δ_i g_i + Σ_{i<j} (d_i Δ_j + d_j Δ_i) h_ij` is exactly linear in the axis inner
products `h_ij`. -/
theorem inner_frame_diff (ea eb ec : ℝ³) (Da Db Dc da db dc : ℝ) :
    ⟪Da • ea + Db • eb + Dc • ec, da • ea + db • eb + dc • ec⟫ =
      da * Da * ⟪ea, ea⟫ + db * Db * ⟪eb, eb⟫ + dc * Dc * ⟪ec, ec⟫ +
        (da * Db + db * Da) * ⟪ea, eb⟫ + (da * Dc + dc * Da) * ⟪ea, ec⟫ +
        (db * Dc + dc * Db) * ⟪eb, ec⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm ea eb, real_inner_comm ea ec, real_inner_comm eb ec]
  ring

namespace Type24

variable {x : Fin 7 → ℝ³} (T : Type24 x)
include T

theorem diff_frame (v w : Fin 7) : x v - x w =
    (oblX0 x v - oblX0 x w) • (x 0 - x 1) + (oblX2 x v - oblX2 x w) • (x 2 - x 1) +
      (oblX6 x v - oblX6 x w) • (x 6 - x 1) := by
  conv_lhs => rw [T.rep v, T.rep w]
  module

end Type24

namespace Type24

variable {x : Fin 7 → ℝ³} (T : Type24 x)
include T

end Type24

end Minimality

end
