module

public import MinimalityExtra.CappedOctahedron.Statements8
public import MinimalityExtra.FreePentagon
public import MinimalityExtra.ThreefoldNormalForm

/-!
# A free pentagon view of an octahedron with a capped face

The solid has the tip `x 6`, the base `x 0`, `x 1`, `x 2` of the cap, and the vertices `x 3`, `x 4`, `x 5` opposite to them. For the
order `i`, `j`, `k` of the base let `B l` be `x 0`, `x 1`, `x 2` and `A l` be `x 3`, `x 4`, `x 5`. In a view where three of the faces are
seen from the front, the shadow is the pentagon `x 6`, `B k`, `A i`, `A j`, `B i`. `FreePentagon.hasInwardMotion_of_pentagon` applies if the
angle of the solid between the edges to `B i` and `B k` is at least 90 degrees.
-/

@[expose] public section


namespace Minimality.CappedPentagon

open scoped RealInnerProductSpace
open Finset Minimality.CubeType MinimalityExtra

variable {x : Fin 7 → ℝ³} {F G : Finset (Fin 7)} {m p u d v w : ℝ³} {a b c s n : Fin 7}

theorem cramer (md : ⟪m, d⟫ = 0) (pd : ⟪p, d⟫ = 0) (mw : ⟪m, w⟫ = 0) :
    ⟪m, u⟫ * ⟪p, w⟫ * det3 d v u = det3 d w u * (⟪m, u⟫ * ⟪p, v⟫ - ⟪m, v⟫ * ⟪p, u⟫) := by
  have e : ∀ y z : ℝ³, ⟪y, z⟫ = y 0 * z 0 + y 1 * z 1 + y 2 * z 2 := fun y z => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, mul_comm]
  have h1 : ⟪m, u⟫ * det3 w v u * ⟪p, d⟫ = 0 := by rw [pd, mul_zero]
  have h2 : ⟪p, u⟫ * det3 d v u * ⟪m, w⟫ = 0 := by rw [mw, mul_zero]
  have h3 : ⟪p, u⟫ * det3 w v u * ⟪m, d⟫ = 0 := by rw [md, mul_zero]
  simp only [e, det3_expand] at h1 h2 h3 ⊢
  linear_combination h1 + h2 - h3

/-- An edge between a face that is seen from the front and a face that is not. -/
theorem side (md : ⟪m, d⟫ = 0) (pd : ⟪p, d⟫ = 0) (mw : ⟪m, w⟫ = 0) (pw : ⟪p, w⟫ < 0) (mu : 0 < ⟪m, u⟫) (pu : ⟪p, u⟫ < 0)
    (D : 0 < det3 d w u) (mv : ⟪m, v⟫ ≤ 0) (pv : ⟪p, v⟫ ≤ 0) (st : ⟪m, v⟫ < 0 ∨ ⟪p, v⟫ < 0) : 0 < det3 d v u := by
  have e := cramer (u := u) (v := v) md pd mw
  have h : ⟪m, u⟫ * ⟪p, v⟫ - ⟪m, v⟫ * ⟪p, u⟫ < 0 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos mu.le pv
    have h2 := mul_nonneg_of_nonpos_of_nonpos mv pu.le
    rcases st with s | s
    · have := mul_pos_of_neg_of_neg s pu
      linarith
    · have := mul_neg_of_pos_of_neg mu s
      linarith
  refine pos_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg D h) (mul_neg_of_pos_of_neg mu pw).le

/-- An edge between two faces that are seen from the front. -/
theorem flip (md : ⟪m, d⟫ = 0) (pd : ⟪p, d⟫ = 0) (mw : ⟪m, w⟫ = 0) (pw : ⟪p, w⟫ < 0) (mu : 0 < ⟪m, u⟫) (pu : 0 < ⟪p, u⟫)
    (D : 0 < det3 d w u) (mv : ⟪m, v⟫ < 0) (pv : ⟪p, v⟫ = 0) : det3 d v u < 0 := by
  have e := cramer (u := u) (v := v) md pd mw
  rw [pv, mul_zero, zero_sub] at e
  have h : 0 < -(⟪m, v⟫ * ⟪p, u⟫) := neg_pos.2 (mul_neg_of_neg_of_pos mv pu)
  exact neg_of_mul_pos_right (e ▸ mul_pos D h) (mul_neg_of_pos_of_neg mu pw).le

theorem on_face (h : IsOuterNormal x F m) (hs : s ∈ F) (hn : n ∈ F) : ⟪m, x n - x s⟫ = 0 := by
  rw [inner_sub_right, (h s hs n).1 hn, sub_self]

theorem off_face (h : IsOuterNormal x F m) (hs : s ∈ F) (hn : n ∉ F) : ⟪m, x n - x s⟫ < 0 := by
  rw [inner_sub_right, sub_neg]; exact (h s hs n).2 hn

theorem le_face (h : IsOuterNormal x F m) (hs : s ∈ F) : ⟪m, x n - x s⟫ ≤ 0 := by
  by_cases hn : n ∈ F
  · exact (on_face h hs hn).le
  · exact (off_face h hs hn).le

/-- A side of the outline: the edge from `a` to `b`, with the third vertex `c` of the face in front. -/
theorem edge (hm : IsOuterNormal x F m) (hp : IsOuterNormal x G p) (mu : 0 < ⟪m, u⟫) (pu : ⟪p, u⟫ < 0)
    (ha : a ∈ F ∧ a ∈ G) (hb : b ∈ F ∧ b ∈ G) (hc : c ∈ F ∧ c ∉ G) (hI : ∀ n, n ∈ F → n ∈ G → n = a ∨ n = b)
    (D : 0 < det3 (x b - x a) (x c - x a) u) :
    ∀ y ∈ univ.image x, y ≠ x a → y ≠ x b → 0 < det3 (x b - x a) (y - x a) u := by
  intro y hy ya yb
  obtain ⟨n, -, rfl⟩ := mem_image.1 hy
  refine side (on_face hm ha.1 hb.1) (on_face hp ha.2 hb.2) (on_face hm ha.1 hc.1) (off_face hp ha.2 hc.2) mu pu D
    (le_face hm ha.1) (le_face hp ha.2) ?_
  by_cases hF : n ∈ F
  · refine .inr (off_face hp ha.2 fun hG => ?_)
    rcases hI n hF hG with rfl | rfl
    exacts [ya rfl, yb rfl]
  · exact .inl (off_face hm ha.1 hF)

/-- The case where the view sees the triangle `x t`, `x bi`, `x bk` in the positive sense. -/
theorem oriented {t bi bj bk ai aj ak : Fin 7} {m1 m2 m3 p1 p2 p3 p4 p5 : ℝ³} (nd : [t, bi, bj, bk, ai, aj, ak].Nodup)
    (f1 : IsOuterNormal x {t, bi, bk} m1) (f2 : IsOuterNormal x {bi, bk, aj} m2) (f3 : IsOuterNormal x {bk, ai, aj} m3)
    (g1 : IsOuterNormal x {t, bj, bk} p1) (g2 : IsOuterNormal x {bj, bk, ai} p2) (g3 : IsOuterNormal x {ai, aj, ak} p3)
    (g4 : IsOuterNormal x {bi, aj, ak} p4) (g5 : IsOuterNormal x {t, bi, bj} p5)
    (s1 : 0 < ⟪m1, u⟫) (s2 : 0 < ⟪m2, u⟫) (s3 : 0 < ⟪m3, u⟫) (r1 : ⟪p1, u⟫ < 0) (r2 : ⟪p2, u⟫ < 0) (r3 : ⟪p3, u⟫ < 0)
    (r4 : ⟪p4, u⟫ < 0) (r5 : ⟪p5, u⟫ < 0) (D0 : 0 < det3 (x bk - x t) (x bi - x t) u)
    (y1 : |det3 (x bk - x t) (x ai - x t) u| < |det3 (x bk - x t) (x aj - x t) u|)
    (y2 : |det3 (x bk - x t) (x aj - x t) u| < |det3 (x bk - x t) (x bi - x t) u|)
    (z0 : ⟪x t, u⟫ < ⟪x bi, u⟫) (z1 : ⟪x bi, u⟫ < ⟪x bk, u⟫) (z2 : ⟪x bi, u⟫ < ⟪x ai, u⟫) (z3 : ⟪x bi, u⟫ < ⟪x aj, u⟫)
    (hang : ⟪x bk - x t, x bi - x t⟫ ≤ 0) : IsLocallyRupert (univ.image x) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at nd
  obtain ⟨⟨tbi, tbj, tbk, tai, taj, tak⟩, ⟨bibj, bibk, biai, biaj, biak⟩, ⟨bjbk, bjai, bjaj, bjak⟩, ⟨bkai, bkaj, bkak⟩,
    ⟨aiaj, aiak⟩, ajak⟩ := nd
  have E2 : 0 < det3 (x bi - x aj) (x bk - x aj) u := by
    have h := flip (u := u) (d := x bi - x bk) (v := x aj - x bk) (w := x t - x bk) (m := m1) (p := m2)
      (on_face f1 (by simp) (by simp)) (on_face f2 (by simp) (by simp)) (on_face f1 (by simp) (by simp))
      (off_face f2 (by simp) (by simp [tbi, tbk, taj])) s1 s2
      (D0.trans_eq (by simp only [det3_expand, PiLp.sub_apply]; ring))
      (off_face f1 (by simp) (by simp [Ne.symm taj, Ne.symm biaj, Ne.symm bkaj])) (on_face f2 (by simp) (by simp))
    exact (neg_pos.2 h).trans_eq (by simp only [det3_expand, PiLp.sub_apply]; ring)
  have E3 : 0 < det3 (x ai - x bk) (x aj - x bk) u := by
    have h := flip (u := u) (d := x aj - x bk) (v := x ai - x bk) (w := x bi - x bk) (m := m2) (p := m3)
      (on_face f2 (by simp) (by simp)) (on_face f3 (by simp) (by simp)) (on_face f2 (by simp) (by simp))
      (off_face f3 (by simp) (by simp [bibk, biai, biaj])) s2 s3
      (E2.trans_eq (by simp only [det3_expand, PiLp.sub_apply]; ring))
      (off_face f2 (by simp) (by simp [Ne.symm biai, Ne.symm bkai, aiaj])) (on_face f3 (by simp) (by simp))
    exact (neg_pos.2 h).trans_eq (by simp only [det3_expand, PiLp.sub_apply]; ring)
  have o0 := edge (a := t) (b := bk) (c := bi) f1 g1 s1 r1 (by simp) (by simp) (by simp [Ne.symm tbi, bibj, bibk])
    (fun n h h' => by
      simp only [mem_insert, mem_singleton] at h h' ⊢
      rcases h with rfl | rfl | rfl
      exacts [.inl rfl, absurd h' (by simp [Ne.symm tbi, bibj, bibk]), .inr rfl]) D0
  have o1 := edge (a := bk) (b := ai) (c := aj) f3 g2 s3 r2 (by simp) (by simp) (by simp [Ne.symm bjaj, Ne.symm bkaj, Ne.symm aiaj])
    (fun n h h' => by
      simp only [mem_insert, mem_singleton] at h h' ⊢
      rcases h with rfl | rfl | rfl
      exacts [.inl rfl, .inr rfl, absurd h' (by simp [Ne.symm bjaj, Ne.symm bkaj, Ne.symm aiaj])]) E3
  have o2 := edge (a := ai) (b := aj) (c := bk) f3 g3 s3 r3 (by simp) (by simp) (by simp [bkai, bkaj, bkak])
    (fun n h h' => by
      simp only [mem_insert, mem_singleton] at h h' ⊢
      rcases h with rfl | rfl | rfl
      exacts [absurd h' (by simp [bkai, bkaj, bkak]), .inl rfl, .inr rfl])
    (E3.trans_eq (by simp only [det3_expand, PiLp.sub_apply]; ring))
  have o3 := edge (a := aj) (b := bi) (c := bk) f2 g4 s2 r4 (by simp) (by simp) (by simp [Ne.symm bibk, bkaj, bkak])
    (fun n h h' => by
      simp only [mem_insert, mem_singleton] at h h' ⊢
      rcases h with rfl | rfl | rfl
      exacts [.inr rfl, absurd h' (by simp [Ne.symm bibk, bkaj, bkak]), .inl rfl]) E2
  have o4 := edge (a := bi) (b := t) (c := bk) f1 g5 s1 r5 (by simp) (by simp) (by simp [Ne.symm tbk, Ne.symm bibk, Ne.symm bjbk])
    (fun n h h' => by
      simp only [mem_insert, mem_singleton] at h h' ⊢
      rcases h with rfl | rfl | rfl
      exacts [.inr rfl, .inl rfl, absurd h' (by simp [Ne.symm tbk, Ne.symm bibk, Ne.symm bjbk])])
    (D0.trans_eq (by simp only [det3_expand, PiLp.sub_apply]; ring))
  have mx : ∀ n, x n ∈ univ.image x := fun n => mem_image_of_mem _ (mem_univ _)
  have ne : ∀ (F : Finset (Fin 7)) (m : ℝ³), IsOuterNormal x F m → ∀ a ∈ F, ∀ b ∉ F, x b ≠ x a := fun F m h a ha b hb e => by
    have := off_face h ha hb
    rw [e, sub_self, inner_zero_right] at this
    exact lt_irrefl _ this
  have A : ∀ n, x n ≠ x t → x n ≠ x bk → 0 < det3 (x bk - x t) (x n - x t) u := fun n => o0 _ (mx n)
  have ait : x ai ≠ x t := ne _ _ f1 t (by simp) ai (by simp [Ne.symm tai, Ne.symm biai, Ne.symm bkai])
  have aik : x ai ≠ x bk := ne _ _ f1 bk (by simp) ai (by simp [Ne.symm tai, Ne.symm biai, Ne.symm bkai])
  have ajt : x aj ≠ x t := ne _ _ f1 t (by simp) aj (by simp [Ne.symm taj, Ne.symm biaj, Ne.symm bkaj])
  have ajk : x aj ≠ x bk := ne _ _ f1 bk (by simp) aj (by simp [Ne.symm taj, Ne.symm biaj, Ne.symm bkaj])
  rw [abs_of_pos (A _ ait aik), abs_of_pos (A _ ajt ajk)] at y1
  rw [abs_of_pos (A _ ajt ajk), abs_of_pos D0] at y2
  exact (Minimality.FreePentagon.hasInwardMotion_of_pentagon (mx t) (mx bk) (mx ai) (mx aj) (mx bi) o0 o1 o2 o3 o4
    (A _ ait aik) y1 y2 z0 z1 z2 z3 hang).isLocallyRupert

/-- The same for both senses: the second one is the first one for the solid reflected in the origin. -/
theorem unoriented {t bi bj bk ai aj ak : Fin 7} {m1 m2 m3 p1 p2 p3 p4 p5 : ℝ³} (nd : [t, bi, bj, bk, ai, aj, ak].Nodup)
    (f1 : IsOuterNormal x {t, bi, bk} m1) (f2 : IsOuterNormal x {bi, bk, aj} m2) (f3 : IsOuterNormal x {bk, ai, aj} m3)
    (g1 : IsOuterNormal x {t, bj, bk} p1) (g2 : IsOuterNormal x {bj, bk, ai} p2) (g3 : IsOuterNormal x {ai, aj, ak} p3)
    (g4 : IsOuterNormal x {bi, aj, ak} p4) (g5 : IsOuterNormal x {t, bi, bj} p5)
    (s1 : 0 < ⟪m1, u⟫) (s2 : 0 < ⟪m2, u⟫) (s3 : 0 < ⟪m3, u⟫) (r1 : ⟪p1, u⟫ < 0) (r2 : ⟪p2, u⟫ < 0) (r3 : ⟪p3, u⟫ < 0)
    (r4 : ⟪p4, u⟫ < 0) (r5 : ⟪p5, u⟫ < 0)
    (y1 : |det3 (x bk - x t) (x ai - x t) u| < |det3 (x bk - x t) (x aj - x t) u|)
    (y2 : |det3 (x bk - x t) (x aj - x t) u| < |det3 (x bk - x t) (x bi - x t) u|)
    (z0 : ⟪x t, u⟫ < ⟪x bi, u⟫) (z1 : ⟪x bi, u⟫ < ⟪x bk, u⟫) (z2 : ⟪x bi, u⟫ < ⟪x ai, u⟫) (z3 : ⟪x bi, u⟫ < ⟪x aj, u⟫)
    (hang : ⟪x bk - x t, x bi - x t⟫ ≤ 0) : IsLocallyRupert (univ.image x) := by
  rcases lt_trichotomy (det3 (x bk - x t) (x bi - x t) u) 0 with h | h | h
  · have flipd : ∀ a b c : ℝ³, det3 (-a) (-b) (-c) = -det3 a b c := fun a b c => by
      simp only [det3_expand, PiLp.neg_apply]; ring
    have sub : ∀ a b : ℝ³, -a - -b = -(a - b) := fun a b => by abel
    have hn : ∀ (F : Finset (Fin 7)) (m : ℝ³), IsOuterNormal x F m → IsOuterNormal (fun n => -x n) F (-m) :=
      fun F m h i hi j => by simpa only [inner_neg_neg] using h i hi j
    have key : IsLocallyRupert (univ.image fun n => -x n) :=
      oriented (u := -u) nd (hn _ _ f1) (hn _ _ f2) (hn _ _ f3) (hn _ _ g1) (hn _ _ g2) (hn _ _ g3) (hn _ _ g4) (hn _ _ g5)
        (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg])
        (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg]) (by rwa [inner_neg_neg])
        (by rw [sub, sub, flipd]; exact neg_pos.2 h) (by simpa only [sub, flipd, abs_neg]) (by simpa only [sub, flipd, abs_neg])
        (by simpa only [inner_neg_neg]) (by simpa only [inner_neg_neg]) (by simpa only [inner_neg_neg])
        (by simpa only [inner_neg_neg]) (by rwa [sub, sub, inner_neg_neg])
    have := MinimalityExtra.ThreefoldNormalForm.isLocallyRupert_image_isometry (LinearIsometryEquiv.neg ℝ) one_ne_zero 0 key
    rw [image_image] at this
    simpa [Function.comp_def] using this
  · rw [h, abs_zero] at y2
    exact absurd y2 (not_lt.2 (abs_nonneg _))
  · exact oriented nd f1 f2 f3 g1 g2 g3 g4 g5 s1 s2 s3 r1 r2 r3 r4 r5 h y1 y2 z0 z1 z2 z3 hang

end Minimality.CappedPentagon

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset Minimality.CappedPentagon

theorem cappedOctahedronFreePentagonLocally : CappedOctahedronFreePentagonLocally := by
  intro x u i j k hij hjk hik b a hf hg y1 y2 z0 z1 z2 z3 hang
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hf hg
  obtain ⟨⟨m1, f1, s1⟩, ⟨m2, f2, s2⟩, ⟨m3, f3, s3⟩⟩ := hf
  obtain ⟨⟨p1, g1, r1⟩, ⟨p2, g2, r2⟩, ⟨p3, g3, r3⟩, ⟨p4, g4, r4⟩, ⟨p5, g5, r5⟩⟩ := hg
  have nd : [6, b i, b j, b k, a i, a j, a k].Nodup :=
    (show ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      [(6 : Fin 7), ![0, 1, 2] i, ![0, 1, 2] j, ![0, 1, 2] k, ![3, 4, 5] i, ![3, 4, 5] j, ![3, 4, 5] k].Nodup by decide) i j k hij hjk hik
  have e : ∀ a b c : EuclideanSpace ℝ (Fin 3), MinimalityExtra.det3 a b c = Minimality.det3 a b c := fun a b c => by
    simp only [MinimalityExtra.det3, Minimality.det3_expand]
  simp only [e] at y1 y2
  exact unoriented nd f1 f2 f3 g1 g2 g3 g4 g5 s1 s2 s3 r1 r2 r3 r4 r5 y1 y2 z0 z1 z2 z3 hang

end MinimalityExtra

end
