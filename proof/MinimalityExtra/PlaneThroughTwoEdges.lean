module

public import MinimalityExtra.TricappedSideTurn

/-!
# The plane through the apexes and one vertex of a pentagonal bipyramid

Proof of `PlaneThroughTwoEdgesAtSmallAnglesIsLocallyRupert`. All lemmas are symmetric in the two apexes `p` and `q`.

- `Bip.next`, `Bip.shape`: in a generic view with the sides `p 0` and `0 q`, the visible faces at `p` are the first ones of the faces `01p`, `12p`, `23p`, `34p`, and the same for `q`.
- `Bip.unimodal`: such a view is unimodal, if the other part of the outline goes from `q` to `p` in the right direction.
- `between`, `once_sign`: the heights of the pentagon above and below the plane.
- `Bip.down`: if the solid is not locally Rupert, then a tilt gives an edge `jk` of the pentagon where `jkp` is not hidden and `jkq` is not visible. The other tilt gives the opposite.
- `Bip.point`: an edge that is a point on the screen.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.PlaneThroughTwoEdges

open Minimality.TricappedViews (on off off' gram inner3 le)
open Minimality.SideWall (Turn Edge Low exists_tilt same_sign cycle4 cycle5 cycle6 cycle7)
open Minimality (det3_expand)

/-! ### Sides of the outline -/

theorem flip {x : Fin 7 → ℝ³} {s : ℝ} {a b c : Fin 7} (h : Turn x s a b c) : Turn x (-s) b a c := fun d hd => by
  have := h d (by simp only [mem_insert, mem_singleton] at hd ⊢; tauto)
  refine lt_of_lt_of_eq this ?_
  simp only [det3_expand, PiLp.sub_apply]; ring

/-- All other vertices are on the same side of a side of the outline. -/
theorem left {x : Fin 7 → ℝ³} (hx : Function.Injective x) {s : ℝ} {w : ℝ³} {a b : Fin 7} (ab : a ≠ b) (h : Edge x s w a b) (c : Fin 7) (ca : c ≠ a) (cb : c ≠ b) :
    0 < s * Minimality.det3 (x b - x a) (x c - x a) w := by
  obtain ⟨F, G, t, t', hF, hG, ⟨h1, h2, h3, h4, h5⟩, hu, hu', h6⟩ := h
  have g := gram F G (x b - x a) (x b - x a) (x c - x a) w
  rw [on hF b a h2 h1, on hG b a h4 h3] at g
  have e : MinimalityExtra.det3 F G (x b - x a) = Minimality.det3 F G (x b - x a) := by simp only [MinimalityExtra.det3, det3_expand]
  rw [e] at h6
  have E := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne ab.symm))
  have k : 0 < ⟪F, x c - x a⟫ * ⟪G, w⟫ - ⟪F, w⟫ * ⟪G, x c - x a⟫ := by
    have p1 := mul_nonneg_of_nonpos_of_nonpos (le hF c a h1) hu'.le
    have p2 := mul_nonneg hu.le (neg_nonneg.2 (le hG c a h3))
    by_cases hc : c ∈ t
    · have := mul_pos hu (neg_pos.2 (off hG c a (fun h => (h5 c hc h).elim ca cb) h3)); linarith
    · have := mul_pos_of_neg_of_neg (off hF c a hc h1) hu'; linarith
  have k1 := mul_pos E k
  have k2 : 0 < (s * Minimality.det3 (x b - x a) (x c - x a) w) * (Minimality.det3 F G (x b - x a) * Minimality.det3 F G (x b - x a)) := by
    have := mul_pos h6 (show 0 < Minimality.det3 F G (x b - x a) * Minimality.det3 (x b - x a) (x c - x a) w by rw [g]; linarith)
    linarith
  exact pos_of_mul_pos_left k2 (mul_self_nonneg _)

/-- The outline does not leave a corner twice. -/
theorem once {x : Fin 7 → ℝ³} (hx : Function.Injective x) {s : ℝ} {w : ℝ³} {a b c : Fin 7} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (h : Edge x s w a b) (h' : Edge x s w a c) : False := by
  have h1 := left hx ab h c ac.symm bc.symm
  have h2 := left hx ac h' b ab.symm bc
  have e : Minimality.det3 (x b - x a) (x c - x a) w = -Minimality.det3 (x c - x a) (x b - x a) w := by simp only [det3_expand]; ring
  rw [e] at h1; linarith

/-! ### The solid -/

/-- The bipyramid. `p` and `q` are the apexes, `A` and `B` are the outer normals of the faces at `p` and at `q`, and all faces have the same sense of rotation. -/
structure Bip (x : Fin 7 → ℝ³) (s : ℝ) (p q : Fin 7) (A B : Fin 5 → ℝ³) : Prop where
  hx : Function.Injective x
  s0 : s ≠ 0
  hpq : p = 5 ∧ q = 6 ∨ p = 6 ∧ q = 5
  a0 : IsOuterNormal x {0, 1, p} (A 0)
  a1 : IsOuterNormal x {1, 2, p} (A 1)
  a2 : IsOuterNormal x {2, 3, p} (A 2)
  a3 : IsOuterNormal x {3, 4, p} (A 3)
  a4 : IsOuterNormal x {0, 4, p} (A 4)
  b0 : IsOuterNormal x {0, 1, q} (B 0)
  b1 : IsOuterNormal x {1, 2, q} (B 1)
  b2 : IsOuterNormal x {2, 3, q} (B 2)
  b3 : IsOuterNormal x {3, 4, q} (B 3)
  b4 : IsOuterNormal x {0, 4, q} (B 4)
  s0p : Turn x s 0 1 p
  s1p : Turn x s 1 2 p
  s2p : Turn x s 2 3 p
  s3p : Turn x s 3 4 p
  s4p : Turn x s 4 0 p
  s0q : Turn x s 1 0 q
  s1q : Turn x s 2 1 q
  s2q : Turn x s 3 2 q
  s3q : Turn x s 4 3 q
  s4q : Turn x s 0 4 q

variable {x : Fin 7 → ℝ³} {s : ℝ} {p q : Fin 7} {A B : Fin 5 → ℝ³} {u v w : ℝ³}

theorem Bip.swap (H : Bip x s p q A B) : Bip x (-s) q p B A :=
  ⟨H.hx, neg_ne_zero.2 H.s0, H.hpq.symm.imp And.symm And.symm, H.b0, H.b1, H.b2, H.b3, H.b4, H.a0, H.a1, H.a2, H.a3, H.a4,
    flip H.s0q, flip H.s1q, flip H.s2q, flip H.s3q, flip H.s4q, flip H.s0p, flip H.s1p, flip H.s2p, flip H.s3p, flip H.s4p⟩

/-- A view that is not in the plane of a face. The faces at the edges from `0` to `p` and `q` are visible on one side and hidden on the other one. -/
structure Good (w : ℝ³) (A B : Fin 5 → ℝ³) : Prop where
  a0 : 0 < ⟪A 0, w⟫
  a4 : ⟪A 4, w⟫ < 0
  b0 : 0 < ⟪B 0, w⟫
  b4 : ⟪B 4, w⟫ < 0
  hA : ∀ i, ⟪A i, w⟫ ≠ 0
  hB : ∀ i, ⟪B i, w⟫ ≠ 0

theorem Good.swap (G : Good w A B) : Good w B A := ⟨G.b0, G.b4, G.a0, G.a4, G.hB, G.hA⟩

theorem Good.ne_zero (G : Good w A B) : w ≠ 0 := by rintro rfl; have := G.a0; simp at this

/-! ### Edges of the outline -/

theorem Bip.edge_p0 (H : Bip x s p q A B) (h : 0 < ⟪A 0, w⟫) (h' : ⟪A 4, w⟫ < 0) : Edge x s w p 0 := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;> exact H.s0p.rot.rot.edge H.hx 4 H.a0 H.a4 h h'

theorem Bip.edge_0q (H : Bip x s p q A B) (h : 0 < ⟪B 0, w⟫) (h' : ⟪B 4, w⟫ < 0) : Edge x s w 0 q := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;> exact H.s0q.rot.edge H.hx 4 H.b0 H.b4 h h'

theorem Bip.edge_p (H : Bip x s p q A B) :
    (0 < ⟪A 0, w⟫ → ⟪A 1, w⟫ < 0 → Edge x s w 1 p) ∧ (0 < ⟪A 1, w⟫ → ⟪A 2, w⟫ < 0 → Edge x s w 2 p) ∧
    (0 < ⟪A 2, w⟫ → ⟪A 3, w⟫ < 0 → Edge x s w 3 p) ∧ (0 < ⟪A 3, w⟫ → ⟪A 4, w⟫ < 0 → Edge x s w 4 p) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;>
  exact ⟨fun a b => H.s0p.rot.edge H.hx 2 H.a0 H.a1 a b, fun a b => H.s1p.rot.edge H.hx 3 H.a1 H.a2 a b, fun a b => H.s2p.rot.edge H.hx 4 H.a2 H.a3 a b,
    fun a b => H.s3p.rot.edge H.hx 0 H.a3 H.a4 a b⟩

theorem Bip.edge_q (H : Bip x s p q A B) :
    (0 < ⟪B 0, w⟫ → ⟪B 1, w⟫ < 0 → Edge x s w q 1) ∧ (0 < ⟪B 1, w⟫ → ⟪B 2, w⟫ < 0 → Edge x s w q 2) ∧
    (0 < ⟪B 2, w⟫ → ⟪B 3, w⟫ < 0 → Edge x s w q 3) ∧ (0 < ⟪B 3, w⟫ → ⟪B 4, w⟫ < 0 → Edge x s w q 4) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;>
  exact ⟨fun a b => H.s0q.rot.rot.edge H.hx 2 H.b0 H.b1 a b, fun a b => H.s1q.rot.rot.edge H.hx 3 H.b1 H.b2 a b, fun a b => H.s2q.rot.rot.edge H.hx 4 H.b2 H.b3 a b,
    fun a b => H.s3q.rot.rot.edge H.hx 0 H.b3 H.b4 a b⟩

theorem Bip.edge_ring (H : Bip x s p q A B) :
    (0 < ⟪B 1, w⟫ → ⟪A 1, w⟫ < 0 → Edge x s w 2 1) ∧ (0 < ⟪B 2, w⟫ → ⟪A 2, w⟫ < 0 → Edge x s w 3 2) ∧ (0 < ⟪B 3, w⟫ → ⟪A 3, w⟫ < 0 → Edge x s w 4 3) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq
  · exact ⟨fun a b => H.s1q.edge H.hx 5 H.b1 H.a1 a b, fun a b => H.s2q.edge H.hx 5 H.b2 H.a2 a b, fun a b => H.s3q.edge H.hx 5 H.b3 H.a3 a b⟩
  · exact ⟨fun a b => H.s1q.edge H.hx 6 H.b1 H.a1 a b, fun a b => H.s2q.edge H.hx 6 H.b2 H.a2 a b, fun a b => H.s3q.edge H.hx 6 H.b3 H.a3 a b⟩

/-- If a face at `p` is hidden, then the next one is hidden, too. -/
theorem Bip.next (H : Bip x s p q A B) (G : Good w A B) : (⟪A 1, w⟫ < 0 → ⟪A 2, w⟫ < 0) ∧ (⟪A 2, w⟫ < 0 → ⟪A 3, w⟫ < 0) := by
  have e := H.edge_p0 G.a0 G.a4
  have hx := H.hx
  have hA := G.hA
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq
  · exact ⟨fun h => (lt_or_gt_of_ne (hA 2)).resolve_right fun h' => once hx (by decide) (by decide) (by decide) e (H.s2p.rot.rot.edge hx 1 H.a2 H.a1 h' h),
      fun h => (lt_or_gt_of_ne (hA 3)).resolve_right fun h' => once hx (by decide) (by decide) (by decide) e (H.s3p.rot.rot.edge hx 2 H.a3 H.a2 h' h)⟩
  · exact ⟨fun h => (lt_or_gt_of_ne (hA 2)).resolve_right fun h' => once hx (by decide) (by decide) (by decide) e (H.s2p.rot.rot.edge hx 1 H.a2 H.a1 h' h),
      fun h => (lt_or_gt_of_ne (hA 3)).resolve_right fun h' => once hx (by decide) (by decide) (by decide) e (H.s3p.rot.rot.edge hx 2 H.a3 H.a2 h' h)⟩

/-- The visible faces at `p` come first. -/
theorem Bip.shape (H : Bip x s p q A B) (G : Good w A B) :
    (⟪A 1, w⟫ < 0 ∧ ⟪A 2, w⟫ < 0 ∧ ⟪A 3, w⟫ < 0) ∨ (0 < ⟪A 1, w⟫ ∧ ⟪A 2, w⟫ < 0 ∧ ⟪A 3, w⟫ < 0) ∨ (0 < ⟪A 1, w⟫ ∧ 0 < ⟪A 2, w⟫ ∧ ⟪A 3, w⟫ < 0) ∨
      (0 < ⟪A 1, w⟫ ∧ 0 < ⟪A 2, w⟫ ∧ 0 < ⟪A 3, w⟫) := by
  obtain ⟨n1, n2⟩ := H.next G
  rcases lt_or_gt_of_ne (G.hA 1) with h1 | h1
  · exact .inl ⟨h1, n1 h1, n2 (n1 h1)⟩
  rcases lt_or_gt_of_ne (G.hA 2) with h2 | h2
  · exact .inr (.inl ⟨h1, h2, n2 h2⟩)
  rcases lt_or_gt_of_ne (G.hA 3) with h3 | h3
  · exact .inr (.inr (.inl ⟨h1, h2, h3⟩))
  · exact .inr (.inr (.inr ⟨h1, h2, h3⟩))

/-! ### Unimodality -/

/-- The outline is the quadrilateral `p 0 q j`. -/
theorem Bip.quad (H : Bip x s p q A B) (w0 : w ≠ 0) {j : Fin 7} (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) (e1 : Edge x s w p 0) (e2 : Edge x s w 0 q) (e3 : Edge x s w q j) (e4 : Edge x s w j p)
    (h : (Low x w p 0 q ∧ Low x w 0 q j ∧ Low x w j p 0) ∨ (Low x w p 0 q ∧ Low x w 0 q j ∧ Low x w q j p) ∨ (Low x w p 0 q ∧ Low x w q j p ∧ Low x w j p 0) ∨
      (Low x w 0 q j ∧ Low x w q j p ∧ Low x w j p 0)) : IsLocallyRupert (univ.image x) := by
  have hn : Function.Injective ![j, p, 0, q] ∧ Function.Injective ![p, 0, q, j] ∧ Function.Injective ![q, j, p, 0] ∧ Function.Injective ![0, q, j, p] := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;> rcases hj with rfl | rfl | rfl | rfl <;> decide
  rcases h with ⟨l1, l2, l3⟩ | ⟨l1, l2, l3⟩ | ⟨l1, l2, l3⟩ | ⟨l1, l2, l3⟩
  · exact cycle4 H.hx H.s0 w0 e4 e1 e2 e3 l3 l1 l2 hn.1
  · exact cycle4 H.hx H.s0 w0 e1 e2 e3 e4 l1 l2 l3 hn.2.1
  · exact cycle4 H.hx H.s0 w0 e3 e4 e1 e2 l2 l3 l1 hn.2.2.1
  · exact cycle4 H.hx H.s0 w0 e2 e3 e4 e1 l1 l2 l3 hn.2.2.2

/-- One of the outlines from `q` to `p` that go down in the pentagon. The apex `p` is higher than `0`, and `q` is lower. -/
theorem Bip.unimodal (H : Bip x s p q A B) (G : Good w A B) (hd : ∀ i j : Fin 7, i ≠ j → ⟪x i, w⟫ ≠ ⟪x j, w⟫) (h0 : ⟪x 0, w⟫ < ⟪x p, w⟫) (hq : ⟪x q, w⟫ < ⟪x 0, w⟫)
    (h1 : ⟪x p, w⟫ < ⟪x 1, w⟫) (h4 : ⟪x 4, w⟫ < ⟪x q, w⟫)
    (h23 : (⟪x p, w⟫ < ⟪x 2, w⟫ ∧ (⟪x 1, w⟫ < ⟪x 2, w⟫ ∨ ⟪x 3, w⟫ < ⟪x 2, w⟫)) ∨ (⟪x 3, w⟫ < ⟪x q, w⟫ ∧ (⟪x 3, w⟫ < ⟪x 2, w⟫ ∨ ⟪x 3, w⟫ < ⟪x 4, w⟫))) :
    IsLocallyRupert (univ.image x) ∨ (0 < ⟪A 1, w⟫ ∧ ⟪B 1, w⟫ < 0) ∨ (0 < ⟪A 2, w⟫ ∧ ⟪B 2, w⟫ < 0) ∨ (0 < ⟪A 3, w⟫ ∧ ⟪B 3, w⟫ < 0) := by
  have w0 := G.ne_zero
  have hx := H.hx
  have s0 := H.s0
  have ep := H.edge_p0 G.a0 G.a4
  have eq := H.edge_0q G.b0 G.b4
  obtain ⟨p1, p2, p3, p4⟩ := H.edge_p (w := w)
  obtain ⟨q1, q2, q3, q4⟩ := H.edge_q (w := w)
  obtain ⟨r1, r2, r3⟩ := H.edge_ring (w := w)
  have d12 := hd 1 2 (by decide)
  have d23 := hd 2 3 (by decide)
  have d2p : ⟪x 2, w⟫ ≠ ⟪x p, w⟫ := hd 2 p (by rcases H.hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)
  have d3p : ⟪x 3, w⟫ ≠ ⟪x p, w⟫ := hd 3 p (by rcases H.hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)
  have l0 : Low x w p 0 q := .inl h0
  have lq : ∀ c, Low x w 0 q c := fun c => .inl hq
  have l4 : ∀ c, Low x w q 4 c := fun c => .inl h4
  have lp : Low x w 1 p 0 := .inl h1
  -- all lists of corners have different entries
  have n5 : ∀ a b : Fin 7, a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 → b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 → a ≠ b →
      Function.Injective ![a, b, p, 0, q] ∧ Function.Injective ![b, p, 0, q, a] ∧ Function.Injective ![p, 0, q, a, b] := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;> decide
  rcases H.shape G with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases H.swap.shape G.swap with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
  -- the other direction
  all_goals first
    | exact .inr (.inl (And.intro a1 b1))
    | exact .inr (.inr (.inl (And.intro a2 b2)))
    | exact .inr (.inr (.inr (And.intro a3 b3)))
    | left
  · -- `1`
    exact H.quad w0 (.inl rfl) ep eq (q1 G.b0 b1) (p1 G.a0 a1) (.inl ⟨l0, lq _, lp⟩)
  · -- `2 1`
    have e1 := q2 b1 b2
    have e2 := r1 b1 a1
    have e3 := p1 G.a0 a1
    obtain ⟨n1, n2, n3⟩ := n5 2 1 (by decide) (by decide) (by decide)
    rcases lt_or_gt_of_ne d12 with h | h
    · exact cycle5 hx s0 w0 e2 e3 ep eq e1 (.inl h) lp l0 (lq _) n1
    · exact cycle5 hx s0 w0 e3 ep eq e1 e2 lp l0 (lq _) (.inr h) n2
  · -- `3 2 1`
    have e1 := q3 b2 b3
    have e2 := r2 b2 a2
    have e3 := r1 b1 a1
    have e4 := p1 G.a0 a1
    obtain ⟨n1, n2, n3⟩ : Function.Injective ![1, p, 0, q, 3, 2] ∧ Function.Injective ![2, 1, p, 0, q, 3] ∧ Function.Injective ![3, 2, 1, p, 0, q] := by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;> decide
    rcases lt_or_gt_of_ne d12 with h | h <;> rcases lt_or_gt_of_ne d23 with h' | h'
    · exact cycle6 hx s0 w0 e2 e3 e4 ep eq e1 (.inl h') (.inl h) lp l0 (lq _) n3
    · exact cycle6 hx s0 w0 e3 e4 ep eq e1 e2 (.inl h) lp l0 (lq _) (.inr h') n2
    · refine cycle6 hx s0 w0 e4 ep eq e1 e2 e3 lp l0 (lq _) (.inl ?_) (.inr h) n1
      rcases h23 with ⟨-, k | k⟩ | ⟨k, -⟩
      exacts [absurd k h.not_gt, absurd k h'.not_gt, k]
    · exact cycle6 hx s0 w0 e4 ep eq e1 e2 e3 lp l0 (lq _) (.inr h') (.inr h) n1
  · -- `4 3 2 1`
    have e1 := q4 b3 G.b4
    have e2 := r3 b3 a3
    have e3 := r2 b2 a2
    have e4 := r1 b1 a1
    have e5 := p1 G.a0 a1
    obtain ⟨n1, n2, n3⟩ : Function.Injective ![1, p, 0, q, 4, 3, 2] ∧ Function.Injective ![2, 1, p, 0, q, 4, 3] ∧ Function.Injective ![3, 2, 1, p, 0, q, 4] := by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;> decide
    rcases lt_or_gt_of_ne d12 with h | h <;> rcases lt_or_gt_of_ne d23 with h' | h'
    · exact cycle7 hx s0 w0 e3 e4 e5 ep eq e1 e2 (.inl h') (.inl h) lp l0 (lq _) (l4 _) n3
    · exact cycle7 hx s0 w0 e4 e5 ep eq e1 e2 e3 (.inl h) lp l0 (lq _) (l4 _) (.inr h') n2
    · refine cycle7 hx s0 w0 e5 ep eq e1 e2 e3 e4 lp l0 (lq _) (l4 _) (.inl ?_) (.inr h) n1
      rcases h23 with ⟨-, k | k⟩ | ⟨-, k | k⟩
      exacts [absurd k h.not_gt, absurd k h'.not_gt, absurd k h'.not_gt, k]
    · exact cycle7 hx s0 w0 e5 ep eq e1 e2 e3 e4 lp l0 (lq _) (l4 _) (.inr h') (.inr h) n1
  · -- `2`
    refine H.quad w0 (.inr (.inl rfl)) ep eq (q2 b1 b2) (p2 a1 a2) ?_
    rcases lt_or_gt_of_ne d2p with h | h
    · exact .inr (.inl ⟨l0, lq _, .inr h⟩)
    · exact .inl ⟨l0, lq _, .inl h⟩
  · -- `3 2`
    have e1 := q3 b2 b3
    have e2 := r2 b2 a2
    have e3 := p2 a1 a2
    obtain ⟨n1, n2, n3⟩ := n5 3 2 (by decide) (by decide) (by decide)
    rcases lt_or_gt_of_ne d2p with h | h
    · refine cycle5 hx s0 w0 ep eq e1 e2 e3 l0 (lq _) (.inl ?_) (.inr h) n3
      rcases h23 with ⟨k, -⟩ | ⟨k, -⟩
      exacts [absurd k h.not_gt, k]
    · rcases lt_or_gt_of_ne d23 with h' | h'
      · exact cycle5 hx s0 w0 e2 e3 ep eq e1 (.inl h') (.inl h) l0 (lq _) n1
      · exact cycle5 hx s0 w0 e3 ep eq e1 e2 (.inl h) l0 (lq _) (.inr h') n2
  · -- `4 3 2`
    have e1 := q4 b3 G.b4
    have e2 := r3 b3 a3
    have e3 := r2 b2 a2
    have e4 := p2 a1 a2
    obtain ⟨n1, n2, n3⟩ : Function.Injective ![p, 0, q, 4, 3, 2] ∧ Function.Injective ![2, p, 0, q, 4, 3] ∧ Function.Injective ![3, 2, p, 0, q, 4] := by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;> decide
    rcases lt_or_gt_of_ne d2p with h | h
    · refine cycle6 hx s0 w0 ep eq e1 e2 e3 e4 l0 (lq _) (l4 _) ?_ (.inr h) n1
      rcases h23 with ⟨k, -⟩ | ⟨-, k⟩
      exacts [absurd k h.not_gt, k.symm]
    · rcases lt_or_gt_of_ne d23 with h' | h'
      · exact cycle6 hx s0 w0 e3 e4 ep eq e1 e2 (.inl h') (.inl h) l0 (lq _) (l4 _) n3
      · exact cycle6 hx s0 w0 e4 ep eq e1 e2 e3 (.inl h) l0 (lq _) (l4 _) (.inr h') n2
  · -- `3`
    refine H.quad w0 (.inr (.inr (.inl rfl))) ep eq (q3 b2 b3) (p3 a2 a3) ?_
    rcases lt_or_gt_of_ne d3p with h | h
    · exact .inr (.inl ⟨l0, lq _, .inr h⟩)
    · exact .inl ⟨l0, lq _, .inl h⟩
  · -- `4 3`
    have e1 := q4 b3 G.b4
    have e2 := r3 b3 a3
    have e3 := p3 a2 a3
    obtain ⟨n1, n2, n3⟩ := n5 4 3 (by decide) (by decide) (by decide)
    rcases lt_or_gt_of_ne d3p with h | h
    · exact cycle5 hx s0 w0 ep eq e1 e2 e3 l0 (lq _) (l4 _) (.inr h) n3
    · exact cycle5 hx s0 w0 e3 ep eq e1 e2 (.inl h) l0 (lq _) (l4 _) n2
  · -- `4`
    exact H.quad w0 (.inr (.inr (.inr rfl))) ep eq (q4 b3 G.b4) (p4 a3 G.a4) (.inr (.inl ⟨l0, lq _, .inl h4⟩))

/-! ### The view perpendicular to the plane -/

/-- The view. -/
structure At (x : Fin 7 → ℝ³) (u : ℝ³) (p q : Fin 7) (A B : Fin 5 → ℝ³) : Prop where
  a0 : 0 < ⟪A 0, u⟫
  a4 : ⟪A 4, u⟫ < 0
  b0 : 0 < ⟪B 0, u⟫
  b4 : ⟪B 4, u⟫ < 0
  hp : ⟪x p - x 0, u⟫ = 0
  hq : ⟪x q - x 0, u⟫ = 0
  h1 : 0 < ⟪x 1 - x 0, u⟫
  h4 : ⟪x 4 - x 0, u⟫ < 0
  h23 : (0 < ⟪x 2 - x 0, u⟫ ∧ (0 < ⟪x 2 - x 1, u⟫ ∨ 0 < ⟪x 2 - x 3, u⟫)) ∨ (⟪x 3 - x 0, u⟫ < 0 ∧ (0 < ⟪x 2 - x 3, u⟫ ∨ 0 < ⟪x 4 - x 3, u⟫))

theorem At.swap (h : At x u p q A B) : At x u q p B A := ⟨h.b0, h.b4, h.a0, h.a4, h.hq, h.hp, h.h1, h.h4, h.h23⟩

theorem vis {n Y P Q : ℝ³} (h1 : ⟪n, Y⟫ = 0) (h2 : ⟪n, P⟫ = 0) (h3 : ⟪n, Q⟫ < 0) (c : 0 < ⟪MinimalityExtra.cross Y P, MinimalityExtra.cross Q P⟫) :
    0 < Minimality.det3 P Q Y * ⟪n, Minimality.cross P Q⟫ := by
  have e : ⟪MinimalityExtra.cross Y P, MinimalityExtra.cross Q P⟫ * ⟪n, Q⟫ = -(Minimality.det3 P Q Y * ⟪n, Minimality.cross P Q⟫) - ⟪n, Y⟫ * ⟪Minimality.cross P Q, MinimalityExtra.cross Q P⟫ -
      ⟪n, P⟫ * ⟪Minimality.cross Q Y, MinimalityExtra.cross Q P⟫ := by
    simp [det3_expand, inner3, MinimalityExtra.cross, Minimality.cross]; ring
  rw [h1, h2] at e
  linarith [mul_neg_of_pos_of_neg c h3]

/-- A vertex between two others. -/
theorem between (o p q a b c : ℝ³) :
    (Minimality.det3 (b - a) (p - a) (c - a) + Minimality.det3 (a - b) (q - b) (c - b)) * Minimality.det3 (p - o) (q - o) (b - o) =
      Minimality.det3 (c - b) (p - b) (q - b) * Minimality.det3 (p - o) (q - o) (b - a) + Minimality.det3 (b - a) (p - a) (q - a) * Minimality.det3 (p - o) (q - o) (b - c) := by
  simp only [det3_expand, PiLp.sub_apply]; ring

/-- `b` is above the plane. Then it is higher than `a` or `c`. -/
theorem between_pos {o p q a b c : ℝ³} {s : ℝ} (h1 : 0 < s * -Minimality.det3 (b - a) (p - a) (c - a)) (h2 : 0 < s * -Minimality.det3 (a - b) (q - b) (c - b))
    (h3 : 0 < s * -Minimality.det3 (c - b) (p - b) (q - b)) (h4 : 0 < s * -Minimality.det3 (b - a) (p - a) (q - a)) (h : 0 < -s * Minimality.det3 (p - o) (q - o) (b - o)) :
    0 < -s * Minimality.det3 (p - o) (q - o) (b - a) ∨ 0 < -s * Minimality.det3 (p - o) (q - o) (b - c) := by
  by_contra! k
  have e := between o p q a b c
  have k1 := mul_pos (add_pos h1 h2) h
  have k2 := mul_nonneg h3.le (neg_nonneg.2 k.1)
  have k3 := mul_nonneg h4.le (neg_nonneg.2 k.2)
  have : (s * -Minimality.det3 (b - a) (p - a) (c - a) + s * -Minimality.det3 (a - b) (q - b) (c - b)) * (-s * Minimality.det3 (p - o) (q - o) (b - o)) =
    -((s * -Minimality.det3 (c - b) (p - b) (q - b)) * -(-s * Minimality.det3 (p - o) (q - o) (b - a)) + (s * -Minimality.det3 (b - a) (p - a) (q - a)) * -(-s * Minimality.det3 (p - o) (q - o) (b - c))) := by
    linear_combination s ^ 2 * e
  linarith

theorem between_neg {o p q a b c : ℝ³} {s : ℝ} (h1 : 0 < s * -Minimality.det3 (b - a) (p - a) (c - a)) (h2 : 0 < s * -Minimality.det3 (a - b) (q - b) (c - b))
    (h3 : 0 < s * -Minimality.det3 (c - b) (p - b) (q - b)) (h4 : 0 < s * -Minimality.det3 (b - a) (p - a) (q - a)) (h : -s * Minimality.det3 (p - o) (q - o) (b - o) < 0) :
    -s * Minimality.det3 (p - o) (q - o) (b - a) < 0 ∨ -s * Minimality.det3 (p - o) (q - o) (b - c) < 0 := by
  by_contra! k
  have e := between o p q a b c
  have k1 := mul_pos (add_pos h1 h2) (neg_pos.2 h)
  have k2 := mul_nonneg h3.le k.1
  have k3 := mul_nonneg h4.le k.2
  have : (s * -Minimality.det3 (b - a) (p - a) (c - a) + s * -Minimality.det3 (a - b) (q - b) (c - b)) * -(-s * Minimality.det3 (p - o) (q - o) (b - o)) =
    -((s * -Minimality.det3 (c - b) (p - b) (q - b)) * (-s * Minimality.det3 (p - o) (q - o) (b - a)) + (s * -Minimality.det3 (b - a) (p - a) (q - a)) * (-s * Minimality.det3 (p - o) (q - o) (b - c))) := by
    linear_combination (-s ^ 2) * e
  linarith

/-- The heights change their sign only once. -/
theorem once_sign {n o p q b c : ℝ³} {s : ℝ} (hp : ⟪n, p - o⟫ = 0) (hq : ⟪n, q - o⟫ < 0) (hb : ⟪n, b - o⟫ < 0) (hc : ⟪n, c - o⟫ < 0) (h : 0 < s * -Minimality.det3 (c - b) (p - b) (o - b)) :
    0 < -s * Minimality.det3 (p - o) (q - o) (b - o) ∨ -s * Minimality.det3 (p - o) (q - o) (c - o) < 0 := by
  by_contra! k
  have e : Minimality.det3 (p - o) (q - o) (b - o) * ⟪n, c - o⟫ - Minimality.det3 (p - o) (q - o) (c - o) * ⟪n, b - o⟫ + Minimality.det3 (c - b) (p - b) (o - b) * -⟪n, q - o⟫ -
      Minimality.det3 (q - o) (b - o) (c - o) * ⟪n, p - o⟫ = 0 := by
    simp only [det3_expand, inner3, PiLp.sub_apply]; ring
  rw [hp] at e
  have k1 := mul_nonneg_of_nonpos_of_nonpos k.1 hc.le
  have k2 := mul_nonneg k.2 (neg_pos.2 hb).le
  have k3 := mul_pos h (neg_pos.2 hq)
  have : (-s * Minimality.det3 (p - o) (q - o) (b - o)) * ⟪n, c - o⟫ + (-s * Minimality.det3 (p - o) (q - o) (c - o)) * -⟪n, b - o⟫ + (s * -Minimality.det3 (c - b) (p - b) (o - b)) * -⟪n, q - o⟫ = 0 := by
    linear_combination -s * e
  linarith

theorem Bip.at (H : Bip x s 5 6 A B)
    (hc : ∀ k ∈ ({1, 4} : Finset (Fin 7)), 0 < ⟪MinimalityExtra.cross (x k - x 0) (x 5 - x 0), MinimalityExtra.cross (x 6 - x 0) (x 5 - x 0)⟫ ∧
      0 < ⟪MinimalityExtra.cross (x k - x 0) (x 6 - x 0), MinimalityExtra.cross (x 5 - x 0) (x 6 - x 0)⟫) :
    At x ((-s) • Minimality.cross (x 5 - x 0) (x 6 - x 0)) 5 6 A B := by
  obtain ⟨c1, c1'⟩ := hc 1 (by decide)
  obtain ⟨c4, c4'⟩ := hc 4 (by decide)
  have K : ∀ y : ℝ³, ⟪y, (-s) • Minimality.cross (x 5 - x 0) (x 6 - x 0)⟫ = -s * Minimality.det3 (x 5 - x 0) (x 6 - x 0) y := fun y => by
    rw [real_inner_smul_right, real_inner_comm]; rfl
  have k1 : 0 < -s * Minimality.det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) := by
    refine lt_of_lt_of_eq (H.s0p 6 (by decide)) ?_
    simp only [det3_expand]; ring
  have k4 : -s * Minimality.det3 (x 5 - x 0) (x 6 - x 0) (x 4 - x 0) < 0 := by
    refine neg_pos.1 (lt_of_lt_of_eq (H.s4p.rot 6 (by decide)) ?_)
    simp only [det3_expand]; ring
  have sw : ∀ n y : ℝ³, Minimality.det3 (x 6 - x 0) (x 5 - x 0) y * ⟪n, Minimality.cross (x 6 - x 0) (x 5 - x 0)⟫ = Minimality.det3 (x 5 - x 0) (x 6 - x 0) y * ⟪n, Minimality.cross (x 5 - x 0) (x 6 - x 0)⟫ :=
    fun n y => by simp [det3_expand, inner3, Minimality.cross]; ring
  have pos : ∀ {d n : ℝ}, 0 < d * n → 0 < -s * d → 0 < -s * n := fun {d n} h h' => by
    have := mul_pos h h'
    exact pos_of_mul_pos_left (b := d * d) (by linarith) (mul_self_nonneg d)
  have neg : ∀ {d n : ℝ}, 0 < d * n → -s * d < 0 → -s * n < 0 := fun {d n} h h' => by
    have := mul_pos h (neg_pos.2 h')
    exact neg_pos.1 (pos_of_mul_pos_left (b := d * d) (by linarith) (mul_self_nonneg d))
  have v0 := vis (on H.a0 1 0) (on H.a0 5 0) (off H.a0 6 0) c1
  have v4 := vis (on H.a4 4 0) (on H.a4 5 0) (off H.a4 6 0) c4
  have v0' := vis (on H.b0 1 0) (on H.b0 6 0) (off H.b0 5 0) c1'
  have v4' := vis (on H.b4 4 0) (on H.b4 6 0) (off H.b4 5 0) c4'
  rw [sw] at v0' v4'
  have sg := once_sign (on H.a0 5 0) (off H.a0 6 0) (off H.a0 2 0) (off H.a0 3 0) (H.s2p 0 (by decide))
  have up := between_pos (o := x 0) (H.s1p 3 (by decide)) (H.s1q 3 (by decide)) (H.s2p 6 (by decide)) (H.s1p 6 (by decide))
  have dn := between_neg (o := x 0) (H.s2p 4 (by decide)) (H.s2q 4 (by decide)) (H.s3p 6 (by decide)) (H.s2p 6 (by decide))
  have rv : ∀ a b : ℝ³, -s * Minimality.det3 (x 5 - x 0) (x 6 - x 0) (a - b) = -(-s * Minimality.det3 (x 5 - x 0) (x 6 - x 0) (b - a)) := fun a b => by
    simp only [det3_expand, PiLp.sub_apply]; ring
  constructor
  · rw [real_inner_smul_right]; exact pos v0 k1
  · rw [real_inner_smul_right]; exact neg v4 k4
  · rw [real_inner_smul_right]; exact pos v0' k1
  · rw [real_inner_smul_right]; exact neg v4' k4
  · rw [K]; simp only [det3_expand]; ring
  · rw [K]; simp only [det3_expand]; ring
  · rw [K]; exact k1
  · rw [K]; exact k4
  · simp only [K]
    refine sg.imp (fun h => ⟨h, up h⟩) fun h => ⟨h, (dn h).imp (fun h => ?_) fun h => ?_⟩
    · rw [rv]; exact neg_pos.2 h
    · rw [rv]; exact neg_pos.2 h

/-! ### Tilted views -/

theorem tilt {ι : Type*} [Fintype ι] (y : ι → ℝ³) (u v : ℝ³) : ∃ w : ℝ³, ∀ i, (y i ≠ 0 → ⟪y i, w⟫ ≠ 0) ∧ (0 < ⟪y i, u⟫ ∨ ⟪y i, u⟫ = 0 ∧ 0 < ⟪y i, v⟫ → 0 < ⟪y i, w⟫) ∧
    (⟪y i, u⟫ < 0 ∨ ⟪y i, u⟫ = 0 ∧ ⟪y i, v⟫ < 0 → ⟪y i, w⟫ < 0) := by
  classical
  obtain ⟨w, hw⟩ := exists_tilt (univ.image y ∪ univ.image fun i => -y i) u v
  refine ⟨w, fun i => ⟨(hw (y i) (by simp)).1, (hw (y i) (by simp)).2, fun h => ?_⟩⟩
  have := (hw (-y i) (by simp)).2 (by simpa only [inner_neg_left, neg_pos, neg_eq_zero] using h)
  rwa [inner_neg_left, neg_pos] at this

/-- `w` is next to `u`, tilted toward `v`. -/
structure Tilt (x : Fin 7 → ℝ³) (A B : Fin 5 → ℝ³) (u v w : ℝ³) : Prop where
  A0 : ∀ i, ⟪A i, w⟫ ≠ 0
  B0 : ∀ i, ⟪B i, w⟫ ≠ 0
  Ap : ∀ i, 0 < ⟪A i, u⟫ ∨ ⟪A i, u⟫ = 0 ∧ 0 < ⟪A i, v⟫ → 0 < ⟪A i, w⟫
  An : ∀ i, ⟪A i, u⟫ < 0 ∨ ⟪A i, u⟫ = 0 ∧ ⟪A i, v⟫ < 0 → ⟪A i, w⟫ < 0
  Bp : ∀ i, 0 < ⟪B i, u⟫ ∨ ⟪B i, u⟫ = 0 ∧ 0 < ⟪B i, v⟫ → 0 < ⟪B i, w⟫
  Bn : ∀ i, ⟪B i, u⟫ < 0 ∨ ⟪B i, u⟫ = 0 ∧ ⟪B i, v⟫ < 0 → ⟪B i, w⟫ < 0
  x0 : ∀ i j, i ≠ j → ⟪x i, w⟫ ≠ ⟪x j, w⟫
  xp : ∀ i j, 0 < ⟪x i - x j, u⟫ ∨ ⟪x i - x j, u⟫ = 0 ∧ 0 < ⟪x i - x j, v⟫ → ⟪x j, w⟫ < ⟪x i, w⟫

theorem Bip.ne_zero (H : Bip x s p q A B) : ∀ i, A i ≠ 0 := by
  have h : ∀ {t : Finset (Fin 7)} {m : ℝ³}, IsOuterNormal x t m → q ∉ t → p ∈ t → m ≠ 0 := fun h hi hj e => by
    have := off h q p hi hj; rw [e, inner_zero_left] at this; exact lt_irrefl _ this
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;> intro i <;> fin_cases i
  exacts [h H.a0 (by decide) (by decide), h H.a1 (by decide) (by decide), h H.a2 (by decide) (by decide), h H.a3 (by decide) (by decide), h H.a4 (by decide) (by decide),
    h H.a0 (by decide) (by decide), h H.a1 (by decide) (by decide), h H.a2 (by decide) (by decide), h H.a3 (by decide) (by decide), h H.a4 (by decide) (by decide)]

theorem Bip.tilt (H : Bip x s p q A B) (u v : ℝ³) : ∃ w, Tilt x A B u v w := by
  obtain ⟨w, hw⟩ := PlaneThroughTwoEdges.tilt (Sum.elim A (Sum.elim B fun i : Fin 7 × Fin 7 => x i.1 - x i.2)) u v
  refine ⟨w, fun i => (hw (.inl i)).1 (H.ne_zero i), fun i => (hw (.inr (.inl i))).1 (H.swap.ne_zero i), fun i => (hw (.inl i)).2.1, fun i => (hw (.inl i)).2.2,
    fun i => (hw (.inr (.inl i))).2.1, fun i => (hw (.inr (.inl i))).2.2, fun i j hij => ?_, fun i j h => ?_⟩
  · have := (hw (.inr (.inr (i, j)))).1 (sub_ne_zero.2 (H.hx.ne hij))
    change ⟪x i - x j, w⟫ ≠ 0 at this
    rwa [inner_sub_left, sub_ne_zero] at this
  · have := (hw (.inr (.inr (i, j)))).2.1 h
    change 0 < ⟪x i - x j, w⟫ at this
    rwa [inner_sub_left, sub_pos] at this

theorem Tilt.good (T : Tilt x A B u v w) (K : At x u p q A B) : Good w A B :=
  ⟨T.Ap _ (.inl K.a0), T.An _ (.inl K.a4), T.Bp _ (.inl K.b0), T.Bn _ (.inl K.b4), T.A0, T.B0⟩

/-- `Bip.next` at the view `u` itself. -/
theorem Bip.after (H : Bip x s p q A B) (K : At x u p q A B) :
    (⟪A 1, u⟫ ≤ 0 → ⟪A 2, u⟫ < 0) ∧ (⟪A 1, u⟫ ≤ 0 → ⟪A 3, u⟫ < 0) ∧ (⟪A 2, u⟫ ≤ 0 → ⟪A 3, u⟫ < 0) := by
  have key : ∀ i j : Fin 5, ∀ v : ℝ³, ⟪A i, v⟫ < 0 → 0 < ⟪A j, v⟫ → (∀ w, Good w A B → ⟪A i, w⟫ < 0 → ⟪A j, w⟫ < 0) → ⟪A i, u⟫ ≤ 0 → ⟪A j, u⟫ < 0 := by
    intro i j v h1 h2 h h3
    by_contra! h4
    obtain ⟨w, T⟩ := H.tilt u v
    exact lt_asymm (h w (T.good K) (T.An i (h3.lt_or_eq.imp id fun e => ⟨e, h1⟩))) (T.Ap j (h4.lt_or_eq.imp id fun e => ⟨e.symm, h2⟩))
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;>
  exact ⟨key 1 2 (x 3 - x 1) (off H.a1 3 1) (off' H.a2 3 1) fun w G => (H.next G).1,
    key 1 3 (x 4 - x 1) (off H.a1 4 1) (off' H.a3 4 1) fun w G h => (H.next G).2 ((H.next G).1 h),
    key 2 3 (x 4 - x 2) (off H.a2 4 2) (off' H.a3 4 2) fun w G => (H.next G).2⟩

/-- Tilt the view such that `p` is higher than `0`, and `q` is lower. -/
theorem Bip.down (H : Bip x s p q A B) (K : At x u p q A B) (hL : ¬ IsLocallyRupert (univ.image x)) (hv : 0 < ⟪x p - x 0, v⟫) (hv' : 0 < ⟪x 0 - x q, v⟫) :
    (0 ≤ ⟪A 1, u⟫ ∧ ⟪B 1, u⟫ ≤ 0) ∨ (0 ≤ ⟪A 2, u⟫ ∧ ⟪B 2, u⟫ ≤ 0) ∨ (0 ≤ ⟪A 3, u⟫ ∧ ⟪B 3, u⟫ ≤ 0) := by
  obtain ⟨w, T⟩ := H.tilt u v
  have kp := K.hp
  have kq := K.hq
  have k1 := K.h1
  have k4 := K.h4
  have k := K.h23
  have q0 : ⟪x 0 - x q, u⟫ = 0 := by rw [← neg_sub, inner_neg_left, kq, neg_zero]
  simp only [inner_sub_left] at kp kq k1 k4 k
  have lt : ∀ i j, ⟪x j, u⟫ < ⟪x i, u⟫ → ⟪x j, w⟫ < ⟪x i, w⟫ := fun i j h => T.xp i j (.inl (by rw [inner_sub_left]; linarith))
  have a : ∀ i, 0 < ⟪A i, w⟫ → 0 ≤ ⟪A i, u⟫ := fun i h => by by_contra! h'; exact lt_asymm h (T.An i (.inl h'))
  have b : ∀ i, ⟪B i, w⟫ < 0 → ⟪B i, u⟫ ≤ 0 := fun i h => by by_contra! h'; exact lt_asymm h (T.Bp i (.inl h'))
  have := (H.unimodal (T.good K) T.x0 (T.xp _ _ (.inr ⟨K.hp, hv⟩)) (T.xp _ _ (.inr ⟨q0, hv'⟩)) (lt _ _ (by linarith)) (lt _ _ (by linarith)) (k.imp
    (fun h => ⟨lt _ _ (by linarith), h.2.imp (fun h => lt _ _ (by linarith)) fun h => lt _ _ (by linarith)⟩)
    fun h => ⟨lt _ _ (by linarith), h.2.imp (fun h => lt _ _ (by linarith)) fun h => lt _ _ (by linarith)⟩)).resolve_left hL
  exact this.imp (fun h => ⟨a _ h.1, b _ h.2⟩) (Or.imp (fun h => ⟨a _ h.1, b _ h.2⟩) fun h => ⟨a _ h.1, b _ h.2⟩)

/-! ### An edge of the pentagon is a point on the screen -/

/-- The face `m` at `p` contains the edge from `j` to `k`. -/
def Is (m : Fin 5) (j k : Fin 7) : Prop := (m = 1 ∧ j = 1 ∧ k = 2) ∨ (m = 2 ∧ j = 2 ∧ k = 3) ∨ (m = 3 ∧ j = 3 ∧ k = 4)

theorem Bip.normal (H : Bip x s p q A B) {m : Fin 5} {j k : Fin 7} (hjk : Is m j k) : ⟪A m, x p - x j⟫ = 0 ∧ ⟪A m, x q - x j⟫ < 0 ∧ ⟪A m, x k - x j⟫ = 0 := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.hpq <;> obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := hjk
  exacts [⟨on H.a1 _ _, off H.a1 _ _, on H.a1 _ _⟩, ⟨on H.a2 _ _, off H.a2 _ _, on H.a2 _ _⟩, ⟨on H.a3 _ _, off H.a3 _ _, on H.a3 _ _⟩,
    ⟨on H.a1 _ _, off H.a1 _ _, on H.a1 _ _⟩, ⟨on H.a2 _ _, off H.a2 _ _, on H.a2 _ _⟩, ⟨on H.a3 _ _, off H.a3 _ _, on H.a3 _ _⟩]

/-- The faces before and after a face that is perpendicular to the screen. -/
theorem Bip.sides (H : Bip x s p q A B) (K : At x u p q A B) {m : Fin 5} {j k : Fin 7} (hjk : Is m j k) (hA : ⟪A m, u⟫ = 0) : 0 < ⟪A (m - 1), u⟫ ∧ ⟪A (m + 1), u⟫ < 0 := by
  obtain ⟨k1, k2, k3⟩ := H.after K
  obtain ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ := hjk
  · exact ⟨K.a0, k1 hA.le⟩
  · exact ⟨by by_contra! h; exact (k1 h).ne hA, k3 hA.le⟩
  · exact ⟨by by_contra! h; exact (k3 h).ne hA, K.a4⟩

/-- The edge from `j` to `k` is a point of the screen, and the angle at `p` is acute. -/
theorem Bip.point (H : Bip x s p q A B) (K : At x u p q A B) {m : Fin 5} {j k : Fin 7} (hjk : Is m j k)
    (hA : ⟪A m, u⟫ = 0) (hB : ⟪B m, u⟫ = 0) (ac : 0 < ⟪x 0 - x p, x j - x p⟫) : IsLocallyRupert (univ.image x) := by
  -- the tilt
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 0 < ⟪x p - x 0, (x p - x j) + δ • (x q - x j)⟫ := by
    have c : Continuous fun δ : ℝ => ⟪x p - x 0, (x p - x j) + δ • (x q - x j)⟫ := by fun_prop
    have h0 : 0 < ⟪x p - x 0, (x p - x j) + (0 : ℝ) • (x q - x j)⟫ := by
      rw [zero_smul, add_zero, ← neg_sub (x 0), ← neg_sub (x j), inner_neg_neg]; exact ac
    obtain ⟨δ, h, h'⟩ := (((c.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds h0)).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
    exact ⟨δ, h', h⟩
  set v := (x p - x j) + δ • (x q - x j) with hv
  obtain ⟨m1, m2, -⟩ := H.normal hjk
  obtain ⟨n1, n2, -⟩ := H.swap.normal hjk
  have vA : ⟪A m, v⟫ < 0 := by
    rw [hv, inner_add_right, real_inner_smul_right, m1, zero_add]; exact mul_neg_of_pos_of_neg δ0 m2
  have vB : ⟪B m, v⟫ < 0 := by
    rw [hv, inner_add_right, real_inner_smul_right, n1, mul_zero, add_zero]; exact n2
  obtain ⟨A1, A2⟩ := H.sides K hjk hA
  obtain ⟨B1, B2⟩ := H.swap.sides K.swap hjk hB
  have kp := K.hp
  have kq := K.hq
  simp only [inner_sub_left] at kp kq
  have ed : ∀ {w : ℝ³}, (0 < ⟪A (m - 1), w⟫ → ⟪A m, w⟫ < 0 → 0 < ⟪B (m - 1), w⟫ → ⟪B m, w⟫ < 0 → Edge x s w q j ∧ Edge x s w j p) ∧
      (0 < ⟪A m, w⟫ → ⟪A (m + 1), w⟫ < 0 → 0 < ⟪B m, w⟫ → ⟪B (m + 1), w⟫ < 0 → Edge x s w q k ∧ Edge x s w k p) := by
    intro w
    obtain ⟨p1, p2, p3, p4⟩ := H.edge_p (w := w)
    obtain ⟨q1, q2, q3, q4⟩ := H.edge_q (w := w)
    obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := hjk
    · exact ⟨fun a b c d => ⟨q1 c d, p1 a b⟩, fun a b c d => ⟨q2 c d, p2 a b⟩⟩
    · exact ⟨fun a b c d => ⟨q2 c d, p2 a b⟩, fun a b c d => ⟨q3 c d, p3 a b⟩⟩
    · exact ⟨fun a b c d => ⟨q3 c d, p3 a b⟩, fun a b c d => ⟨q4 c d, p4 a b⟩⟩
  have jk : 0 < ⟪x j - x 0, u⟫ ∨ ⟪x k - x 0, u⟫ < 0 := by
    obtain ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ := hjk
    exacts [.inl K.h1, K.h23.imp And.left And.left, .inr K.h4]
  have hj : (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) ∧ (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) := by
    obtain ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ := hjk <;> decide
  rcases jk with h | h
  · obtain ⟨w, T⟩ := H.tilt u v
    have G := T.good K
    obtain ⟨e1, e2⟩ := ed.1 (T.Ap _ (.inl A1)) (T.An _ (.inr ⟨hA, vA⟩)) (T.Bp _ (.inl B1)) (T.Bn _ (.inr ⟨hB, vB⟩))
    have h0 := T.xp p 0 (.inr ⟨K.hp, hδ⟩)
    rw [inner_sub_left] at h
    have h1 := T.xp j p (.inl (by rw [inner_sub_left]; linarith))
    have h2 := T.xp j q (.inl (by rw [inner_sub_left]; linarith))
    exact H.quad G.ne_zero hj.1 (H.edge_p0 G.a0 G.a4) (H.edge_0q G.b0 G.b4) e1 e2 (.inl ⟨.inl h0, .inr h2, .inl h1⟩)
  · obtain ⟨w, T⟩ := H.tilt u (-v)
    have G := T.good K
    obtain ⟨e1, e2⟩ := ed.2 (T.Ap _ (.inr ⟨hA, by rw [inner_neg_right]; linarith⟩)) (T.An _ (.inl A2)) (T.Bp _ (.inr ⟨hB, by rw [inner_neg_right]; linarith⟩)) (T.Bn _ (.inl B2))
    have h0 := T.xp 0 p (.inr ⟨by rw [inner_sub_left]; linarith, by rw [inner_neg_right, ← inner_neg_left, neg_sub]; exact hδ⟩)
    rw [inner_sub_left] at h
    have h1 := T.xp p k (.inl (by rw [inner_sub_left]; linarith))
    have hn : (0 : Fin 7) ≠ q := by obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := H.hpq <;> decide
    refine H.quad G.ne_zero hj.2 (H.edge_p0 G.a0 G.a4) (H.edge_0q G.b0 G.b4) e1 e2 ?_
    rcases lt_or_gt_of_ne (T.x0 0 q hn) with h2 | h2
    · exact .inr (.inr (.inl ⟨.inr h2, .inr h1, .inr h0⟩))
    · exact .inr (.inr (.inr ⟨.inl h2, .inr h1, .inr h0⟩))

/-- If both faces at an edge are perpendicular to the screen, then the edge is, too. -/
theorem perpendicular {F G E P a b : ℝ³} (u0 : u ≠ 0) (hF : ⟪F, u⟫ = 0) (hG : ⟪G, u⟫ = 0) (fE : ⟪F, E⟫ = 0) (gE : ⟪G, E⟫ = 0) (fa : ⟪F, a⟫ = 0) (ga : ⟪G, a⟫ < 0) (fb : ⟪F, b⟫ < 0)
    (hP : ⟪P, u⟫ = 0) : ⟪E, P⟫ = 0 := by
  have e : ∀ u' : ℝ³, ⟪u, u'⟫ * ⟪E, P⟫ = ⟪E, u'⟫ * ⟪P, u⟫ + Minimality.det3 u E (Minimality.cross u' P) := fun u' => by
    simp [det3_expand, inner3, Minimality.cross]; ring
  have e1 := e u
  have g := gram F G (Minimality.cross a b) u E (Minimality.cross u P)
  have g2 : Minimality.det3 F G (Minimality.cross a b) = ⟪F, a⟫ * ⟪G, b⟫ - ⟪F, b⟫ * ⟪G, a⟫ := by
    simp [det3_expand, inner3, Minimality.cross]; ring
  rw [hF, hG, fE, gE, g2, fa] at g
  have d : Minimality.det3 u E (Minimality.cross u P) = 0 := by
    refine (mul_eq_zero.1 (show (0 * ⟪G, b⟫ - ⟪F, b⟫ * ⟪G, a⟫) * Minimality.det3 u E (Minimality.cross u P) = 0 by rw [g]; ring)).resolve_left ?_
    have := mul_pos_of_neg_of_neg fb ga
    intro h; linarith
  rw [d, hP, mul_zero, add_zero] at e1
  exact (mul_eq_zero.1 e1).resolve_left (real_inner_self_pos.2 u0).ne'

/-! ### The theorem -/

/-- The bipyramid from its faces. -/
theorem exists_bip (h : ∀ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) :
    ∃ s A B, Bip x s 5 6 A B := by
  have hx : Function.Injective x := by
    have key : ∀ i j : Fin 7, i ≠ j → ∃ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))), i ∈ t ∧ j ∉ t := by
      decide
    intro i j e
    by_contra hij
    obtain ⟨t, ht, hi, hj⟩ := key i j hij
    obtain ⟨m, hm⟩ := h t ht
    have := (hm i hi j).2 hj
    rw [e] at this
    exact lt_irrefl _ this
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h
  obtain ⟨⟨A0, a0⟩, ⟨A1, a1⟩, ⟨A2, a2⟩, ⟨A3, a3⟩, ⟨A4, a4⟩, ⟨B0, b0⟩, ⟨B1, b1⟩, ⟨B2, b2⟩, ⟨B3, b3⟩, B4, b4⟩ := h
  set s := -Minimality.det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) with hs
  have s0 : s ≠ 0 := by
    refine neg_ne_zero.2 fun h0 => ?_
    have g := gram A0 B0 A4 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0)
    rw [h0, on a0 1 0, on a0 5 0, on b0 1 0] at g
    linarith [mul_neg_of_neg_of_pos (off a0 6 0) (mul_pos_of_neg_of_neg (off b0 5 0) (off a4 1 0))]
  have o0 : Turn x s 0 1 5 := fun d hd =>
    same_sign (on a0 1 0) (on a0 5 0) (off a0 6 0) (off a0 d 0 (by revert d; decide)) (mul_self_pos.2 s0)
  have o1 := (o0.rot.next 2 a1).rot
  have o2 := (o1.rot.next 3 a2).rot
  have o3 := (o2.rot.next 4 a3).rot
  have o4 := (o3.rot.next 0 a4).rot
  exact ⟨s, ![A0, A1, A2, A3, A4], ![B0, B1, B2, B3, B4], hx, s0, .inl ⟨rfl, rfl⟩, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, o0, o1, o2, o3, o4,
    o0.next 6 b0, o1.next 6 b1, o2.next 6 b2, o3.next 6 b3, o4.next 6 b4⟩

theorem _root_.MinimalityExtra.planeThroughTwoEdgesAtSmallAnglesIsLocallyRupert : PlaneThroughTwoEdgesAtSmallAnglesIsLocallyRupert := by
  intro x h hc he
  by_contra hL
  obtain ⟨s, A, B, H⟩ := exists_bip h
  have K := H.at hc
  set u := (-s) • Minimality.cross (x 5 - x 0) (x 6 - x 0) with hu
  have u0 : u ≠ 0 := by intro e; have := K.a0; rw [e, inner_zero_right] at this; exact lt_irrefl _ this
  have W0 : Minimality.cross (x 5 - x 0) (x 6 - x 0) ≠ 0 := by intro e; exact u0 (by rw [hu, e, smul_zero])
  -- the tilt
  obtain ⟨v, v1, v2⟩ : ∃ v : ℝ³, 0 < ⟪x 5 - x 0, v⟫ ∧ ⟪x 6 - x 0, v⟫ < 0 := by
    have W := real_inner_self_pos.2 W0
    have e : ∀ P Q R : ℝ³, ⟪Minimality.cross P Q, R⟫ = ⟪P, Minimality.cross (P + Q) R⟫ ∧ ⟪Minimality.cross P Q, R⟫ = -⟪Q, Minimality.cross (P + Q) R⟫ := fun P Q R => by
      constructor <;> simp [inner3, Minimality.cross] <;> ring
    exact ⟨_, lt_of_lt_of_eq W (e _ _ _).1, neg_pos.1 (lt_of_lt_of_eq W (e _ _ _).2)⟩
  have D := H.down K hL v1 (by rw [← neg_sub, inner_neg_left]; linarith)
  have D' := H.swap.down (v := -v) K.swap hL (by rw [inner_neg_right]; linarith) (by rw [← neg_sub, inner_neg_neg]; exact v1)
  obtain ⟨a1, a2, a3⟩ := H.after K
  obtain ⟨b1, b2, b3⟩ := H.swap.after K.swap
  have fin : ∀ {m : Fin 5} {j k : Fin 7}, Is m j k → 0 ≤ ⟪A m, u⟫ ∧ ⟪B m, u⟫ ≤ 0 → 0 ≤ ⟪B m, u⟫ ∧ ⟪A m, u⟫ ≤ 0 → False := by
    intro m j k hjk h h'
    have hA := le_antisymm h'.2 h.1
    have hB := le_antisymm h.2 h'.1
    obtain ⟨m1, m2, m3⟩ := H.normal hjk
    obtain ⟨n1, n2, n3⟩ := H.swap.normal hjk
    have e : (j, k) ∈ ({(1, 2), (2, 3), (3, 4)} : Finset (Fin 7 × Fin 7)) := by
      obtain ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ := hjk <;> decide
    rcases he _ e (perpendicular u0 hA hB m3 n3 m1 n2 m2 K.hp) (perpendicular u0 hA hB m3 n3 m1 n2 m2 K.hq) with ac | ac
    · exact hL (H.point K hjk hA hB ac)
    · exact hL (H.swap.point K.swap hjk hB hA ac)
  rcases D with h | h | h <;> rcases D' with h' | h' | h'
  · exact fin (.inl ⟨rfl, rfl, rfl⟩) h h'
  · exact absurd (b1 h.2) h'.1.not_gt
  · exact absurd (b2 h.2) h'.1.not_gt
  · exact absurd (a1 h'.2) h.1.not_gt
  · exact fin (.inr (.inl ⟨rfl, rfl, rfl⟩)) h h'
  · exact absurd (b3 h.2) h'.1.not_gt
  · exact absurd (a2 h'.2) h.1.not_gt
  · exact absurd (a3 h'.2) h.1.not_gt
  · exact fin (.inr (.inr ⟨rfl, rfl, rfl⟩)) h h'

/-! ### An example -/

theorem outer_of {y : Fin 7 → ℝ³} {t : Finset (Fin 7)} {m : ℝ³} (h : ℝ) (hs : ∀ j, (j ∈ t → ⟪m, y j⟫ = h) ∧ (j ∉ t → ⟪m, y j⟫ < h)) : IsOuterNormal y t m :=
  fun i hi j => ⟨fun hj => ((hs j).1 hj).trans ((hs i).1 hi).symm, fun hj => ((hs j).2 hj).trans_eq ((hs i).1 hi).symm⟩

/-- A bipyramid that satisfies the hypotheses. The pentagon is not flat. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[10, 0, 0], !₂[3, 9, 1], !₂[-8, 6, 0], !₂[-7, -5, 2], !₂[2, -9, -1], !₂[0, 0, 10], !₂[0, 0, -10]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  refine planeThroughTwoEdgesAtSmallAnglesIsLocallyRupert ex ?_ ?_ ?_
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨⟨!₂[3, 2, 3], outer_of 30 ?_⟩, ⟨!₂[-6, 17, 15], outer_of 150 ?_⟩, ⟨!₂[-49, 3, 41], outer_of 410 ?_⟩, ⟨!₂[-17, -93, 73], outer_of 730 ?_⟩, ⟨!₂[1, -1, 1], outer_of 10 ?_⟩, ⟨!₂[9, 8, -9], outer_of 90 ?_⟩, ⟨!₂[-12, 59, -45], outer_of 450 ?_⟩, ⟨!₂[-61, -13, -41], outer_of 410 ?_⟩, ⟨!₂[-63, -87, -73], outer_of 730 ?_⟩, !₂[9, -7, -9], outer_of 90 ?_⟩ <;> face
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [ex, MinimalityExtra.cross, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [ex, PiLp.inner_apply, Fin.sum_univ_three] at h <;> norm_num at h

end MinimalityExtra.PlaneThroughTwoEdges
