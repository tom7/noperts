module

public import MinimalityExtra
public import MinimalityExtra.SignCert
public import MinimalityExtra.LevelLine

/-!
# Certificates with level lines

The clauses of `Minimality.SignCert`, with a further kind of view. Look along `n p × n q`, tilted a little. If the level of a corner `T` of
the outline meets the outline only in `T` and in the opposite edge, then the solid has an inward motion
(`MinimalityExtra.LevelLine.hasInwardMotion_of_rim`). Here "opposite" is a condition on two turns, from the edge to the two edges at `T`.

At the view along `n p × n q` itself, the turns are products of three directions, and each is the difference of two products of determinants
of three normals (`turnTerms`). The edge between the faces `p` and `q` is seen as a point there. If it is one of the three edges, then the
turn depends on the ratio of the tilts for the two faces, and this ratio is free (`exists_tilt`).

The heights of all vertices are compared with the height of `T`, so there are new signs: those of `⟪n i × n j, p y - p x⟫` for two vertices
`x`, `y`. They satisfy three-term relations (`gph`), and the heights are in an order (`ord`).
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.CubeType Minimality.SAT.Checker

namespace Minimality.SignCert

/-! ### The limit form of the theorem on level lines -/

theorem eventually_pos_of_lex {x y : ℝ} (h : Lex x y) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < x + ε * y := by
  rcases h with h | ⟨rfl, h⟩
  · have hc : ContinuousAt (fun ε : ℝ => x + ε * y) 0 := by fun_prop
    exact (hc.eventually_const_lt (by simpa using h)).filter_mono nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa using mul_pos hε h

theorem eventually_nonpos_of_lex {x y : ℝ} (h : x < 0 ∨ x = 0 ∧ y ≤ 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + ε * y ≤ 0 := by
  rcases h with h | ⟨rfl, h⟩
  · filter_upwards [eventually_pos_of_lex (x := -x) (y := -y) (Or.inl (by linarith))] with ε hε
    linarith
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa using mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε) h

theorem det3_eq (a b c : ℝ³) : MinimalityExtra.det3 a b c = det3 a b c := by
  simp only [MinimalityExtra.det3, det3_expand]

theorem det3_smul_smul (r s : ℝ) (a b c : ℝ³) : det3 (r • a) (s • b) c = r * s * det3 a b c := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

variable {T : CombType} {p n : ℕ → ℝ³} {c : ℕ → ℝ}

/-- The direction of the edge number `t` of the rim. -/
noncomputable def rimDir (T : CombType) (n : ℕ → ℝ³) (ds : List ℕ) (t : ℕ) : ℝ³ :=
  cross (n (T.dart (ds.getD t 0)).2.2.1) (n (T.dart (ds.getD t 0)).2.2.2)

/-- The corner number `t` of the rim. -/
noncomputable def rimPt (T : CombType) (p : ℕ → ℝ³) (ds : List ℕ) (t : ℕ) : ℝ³ := p (T.dart (ds.getD t 0)).1

/-- **A level line at a view `u`, tilted toward `v`.** The level of the corner 0 of the rim meets the edge number `a`, and the corner 0 is
farthest from this edge: at `u`, or on equality after the tilt. -/
theorem levelRim_sound (R : Realizes T p n c) (hT : T.ok = true) (hor : ∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart d))
    {ds : List ℕ} {a : ℕ} {σ : ℝ} {u v : ℝ³} (h1a : 1 ≤ a) (hak : a + 1 < ds.length)
    (hc : chain T (start T ds) ds (start T ds) = true) (hnd : (ds.map fun d => (T.dart d).1).Nodup)
    (hside : ∀ d ∈ ds, Lex ⟪n (T.dart d).2.2.1, u⟫ ⟪n (T.dart d).2.2.1, v⟫ ∧
      Lex (-⟪n (T.dart d).2.2.2, u⟫) (-⟪n (T.dart d).2.2.2, v⟫))
    (hl : ∀ i, 1 ≤ i → i ≤ a → σ * ⟪u, rimPt T p ds i - rimPt T p ds 0⟫ < 0)
    (hr : ∀ i, a < i → i < ds.length → 0 < σ * ⟪u, rimPt T p ds i - rimPt T p ds 0⟫)
    (ht1 : det3 (rimDir T n ds a) (rimDir T n ds 0) u < 0 ∨
      det3 (rimDir T n ds a) (rimDir T n ds 0) u = 0 ∧ det3 (rimDir T n ds a) (rimDir T n ds 0) v ≤ 0)
    (ht2 : 0 < det3 (rimDir T n ds a) (rimDir T n ds (ds.length - 1)) u ∨
      det3 (rimDir T n ds a) (rimDir T n ds (ds.length - 1)) u = 0 ∧
        0 ≤ det3 (rimDir T n ds a) (rimDir T n ds (ds.length - 1)) v) :
    HasInwardMotion (Realizes.points T p) := by
  classical
  have get := chain_get T ds _ _ hc
  have facts : ∀ t < ds.length, EdgeFacts T (T.dart (ds.getD t 0)) := fun t ht => dart_facts hT (get t ht).1
  let y : ℕ → ℝ³ := fun t => rimPt T p ds (t % ds.length)
  have y0 : ∀ t < ds.length, y t = rimPt T p ds t := fun t ht => by simp only [y, Nat.mod_eq_of_lt ht]
  have yk : y ds.length = y 0 := by simp [y]
  have next : ∀ t < ds.length, p (T.dart (ds.getD t 0)).2.1 = y (t + 1) := by
    intro t ht
    rw [(get t ht).2]
    split_ifs with q
    · rw [y0 _ q]; rfl
    · rw [show t + 1 = ds.length by omega, yk, y0 0 (by omega)]; rfl
  have rim : ∀ t < ds.length, RimStep (Realizes.points T p) u v (n (T.dart (ds.getD t 0)).2.2.1)
      (n (T.dart (ds.getD t 0)).2.2.2) (y t) (y (t + 1)) := fun t ht => by
    have m : ds.getD t 0 ∈ ds := by rw [getD_getElem _ _ ht]; exact List.getElem_mem ht
    have := R.step (facts t ht) (hor _ (get t ht).1)
    rw [next t ht] at this
    rw [y0 t ht]
    exact ⟨this, (hside _ m).1, (hside _ m).2⟩
  have dir : ∀ t < ds.length, ∃ l : ℝ, 0 < l ∧ y (t + 1) - y t = l • rimDir T n ds t := fun t ht => (rim t ht).dir
  have hinj : ∀ i < ds.length, ∀ j < ds.length, y i = y j → i = j := by
    intro i hi j hj he
    by_contra hij
    rw [y0 i hi, y0 j hj] at he
    have hv : (T.dart (ds.getD i 0)).1 ≠ (T.dart (ds.getD j 0)).1 := by
      intro e
      rw [getD_getElem _ _ hi, getD_getElem _ _ hj] at e
      exact hij ((hnd.getElem_inj_iff (hi := by simpa using hi) (hj := by simpa using hj)).1 (by simpa using e))
    have Fa := facts i hi
    have Fb := facts j hj
    have on : ∀ f < T.faces, T.on f (T.dart (ds.getD i 0)).1 = true → T.on f (T.dart (ds.getD j 0)).1 = true := by
      intro f hf h1
      by_contra h2
      exact R.point_ne hf Fa.x Fb.x (by rw [h1]; exact fun h => h2 h.symm) he
    rcases Fa.eq _ Fb.x (on _ Fa.f Fa.fx) (on _ Fa.g Fa.gx) with q | q
    · exact hv q.symm
    · obtain ⟨k, hk, hne⟩ := Fa.ne
      exact R.point_ne hk Fa.x Fa.y hne (by rw [← q]; exact he)
  -- the conditions after a small tilt
  have ev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ range ds.length, ∀ z ∈ Realizes.points T p, z ≠ y i → z ≠ y (i + 1) →
      0 < det3 (y (i + 1) - y i) (z - y i) (u + ε • v) := by
    refine (eventually_all_finset _).2 fun i hi => (eventually_all_finset _).2 fun z hz => ?_
    by_cases h1 : z = y i
    · exact Eventually.of_forall fun _ h => absurd h1 h
    by_cases h2 : z = y (i + 1)
    · exact Eventually.of_forall fun _ _ h => absurd h2 h
    have := (rim i (mem_range.1 hi)).lexPos hz h1 h2 0
    have z0 : ∀ a b : ℝ³, det3 a b 0 = 0 := fun a b => inner_zero_right _
    rw [z0] at this
    have : Lex _ _ := this.imp id fun h => ⟨h.1, h.2.resolve_right fun h => lt_irrefl _ h.2⟩
    filter_upwards [eventually_pos_of_lex this] with ε hε _ _
    rwa [det3_add_smul]
  have ev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ range ds.length, 1 ≤ i → i ≤ a → σ * ⟪u + ε • v, y i - y 0⟫ < 0 := by
    refine (eventually_all_finset _).2 fun i hi => ?_
    by_cases h : 1 ≤ i ∧ i ≤ a
    · have := hl i h.1 h.2
      rw [← y0 i (mem_range.1 hi), ← y0 0 (by omega)] at this
      filter_upwards [eventually_pos_of_lex (y := -(σ * ⟪v, y i - y 0⟫)) (Or.inl (neg_pos.2 this))] with ε hε _ _
      rw [inner_add_left, real_inner_smul_left]; linarith only [hε]
    · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  have ev3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ range ds.length, a < i → 0 < σ * ⟪u + ε • v, y i - y 0⟫ := by
    refine (eventually_all_finset _).2 fun i hi => ?_
    by_cases h : a < i
    · have := hr i h (mem_range.1 hi)
      rw [← y0 i (mem_range.1 hi), ← y0 0 (by omega)] at this
      filter_upwards [eventually_pos_of_lex (y := σ * ⟪v, y i - y 0⟫) (Or.inl this)] with ε hε _
      rw [inner_add_left, real_inner_smul_left]; linarith
    · exact Eventually.of_forall fun _ h1 => absurd h1 h
  have ev4 := eventually_nonpos_of_lex ht1
  have ev5 := eventually_nonpos_of_lex (x := -det3 (rimDir T n ds a) (rimDir T n ds (ds.length - 1)) u)
    (y := -det3 (rimDir T n ds a) (rimDir T n ds (ds.length - 1)) v)
    (ht2.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith [h.2]⟩)
  obtain ⟨ε, e1, e2, e3, e4, e5⟩ := (ev1.and (ev2.and (ev3.and (ev4.and ev5)))).exists
  obtain ⟨la, pa, da⟩ := dir a (by omega)
  obtain ⟨l0, p0, d0⟩ := dir 0 (by omega)
  obtain ⟨l1, p1, d1⟩ := dir (ds.length - 1) (by omega)
  rw [show ds.length - 1 + 1 = ds.length by omega, yk] at d1
  refine LevelLine.hasInwardMotion_of_rim (V := Realizes.points T p) (u := u + ε • v) (σ := σ) h1a hak yk
    (fun i hi => (rim i hi).left) hinj (fun i hi z hz a1 a2 => by rw [det3_eq]; exact e1 i (mem_range.2 hi) z hz a1 a2)
    (fun i h1 h2 => e2 i (mem_range.2 (by omega)) h1 h2) (fun i h1 h2 => e3 i (mem_range.2 h2) h1) ?_ ?_
  · rw [det3_eq, da, show (1 : ℕ) = 0 + 1 from rfl, d0, det3_smul_smul, det3_add_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos pa p0).le e4
  · rw [det3_eq, da, show y (ds.length - 1) - y 0 = (-l1) • rimDir T n ds (ds.length - 1) by rw [neg_smul, ← d1]; abel, det3_smul_smul, det3_add_smul]
    have := mul_nonpos_of_nonneg_of_nonpos (mul_pos pa p1).le e5
    linarith

/-! ### The ratio of the two tilts -/

theorem exists_tilt_one {a b : ℝ} (h : a < 0 ∨ b < 0) : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ β * a + α * b ≤ 0 := by
  have key : ∀ x y : ℝ, x < 0 → (|y| + 1) * x + -x * y ≤ 0 := fun x y hx => by nlinarith [le_abs_self y]
  rcases h with h | h
  · exact ⟨-a, |b| + 1, by linarith, by positivity, key a b h⟩
  · exact ⟨|a| + 1, -b, by positivity, by linarith, by linarith [key b a h]⟩

theorem exists_tilt_two {a b a' b' : ℝ} (hC : a * b' ≤ b * a') (h : 0 < a ∧ b' < 0 ∨ 0 < b ∧ b' < 0 ∨ 0 < a ∧ a' < 0) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 0 ≤ β * a + α * b ∧ β * a' + α * b' ≤ 0 := by
  have key : ∀ x y x' y' : ℝ, 0 < y → y' < 0 → ∃ α : ℝ, 0 < α ∧ 0 ≤ x + α * y ∧ x' + α * y' ≤ 0 := by
    intro x y x' y' hy hy'
    have h1 : 0 < -y' := by linarith
    refine ⟨|x| / y + |x'| / -y' + 1, by positivity, ?_, ?_⟩
    · have e : |x| / y * y = |x| := div_mul_cancel₀ _ hy.ne'
      have : 0 ≤ (|x'| / -y' + 1) * y := by positivity
      linarith [neg_abs_le x]
    · have e : |x'| / -y' * -y' = |x'| := div_mul_cancel₀ _ h1.ne'
      have : 0 ≤ (|x| / y + 1) * -y' := by positivity
      linarith [le_abs_self x']
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_or_gt 0 b with hb | hb
    · refine ⟨|a'| + 1, -b', by positivity, by linarith, by nlinarith [abs_nonneg a'], by nlinarith [le_abs_self a']⟩
    rcases le_or_gt a' 0 with ha | ha
    · exact ⟨a, |b| + 1, h1, by positivity, by nlinarith [neg_abs_le b], by nlinarith [abs_nonneg b]⟩
    · exact ⟨a, -b, h1, by linarith, by linarith, by linarith⟩
  · obtain ⟨α, h3, h4, h5⟩ := key a b a' b' h1 h2
    exact ⟨α, 1, h3, one_pos, by linarith, by linarith⟩
  · obtain ⟨β, h3, h4, h5⟩ := key b a b' a' h1 h2
    exact ⟨1, β, one_pos, h3, by linarith, by linarith⟩

/-! ### The new signs -/

/-- The variables from here on stand for `⟪n i × n j, p y - p x⟫`. -/
def hbase (B : ℕ) : ℕ := B * B * B + B * B * (B * B) + B * B * (B * B) * B

/-- The variable of the pair `c` of faces and the vertices `x`, `y`. -/
def hvar (B V c x y : ℕ) : ℕ := hbase B + ((c * V + x) * V + y)

/-- The literal `⟪n i × n j, p y - p x⟫ > 0`. -/
def hl (B V i j x y : ℕ) : ℕ :=
  bif Nat.ble i j then bif Nat.ble x y then 2 * hvar B V (i * B + j) x y else 2 * hvar B V (i * B + j) y x + 1
  else bif Nat.ble x y then 2 * hvar B V (j * B + i) x y + 1 else 2 * hvar B V (j * B + i) y x

/-- The number whose sign is the variable `v`. -/
noncomputable def valh (B V : ℕ) (n p : ℕ → ℝ³) (v : ℕ) : ℝ :=
  if v < hbase B then val B n v
  else ⟪pcross B n ((v - hbase B) / V / V), p ((v - hbase B) % V) - p ((v - hbase B) / V % V)⟫

/-- The number that is positive if the literal `l` holds. -/
noncomputable def evh (B V : ℕ) (n p : ℕ → ℝ³) (l : ℕ) : ℝ := if l % 2 = 0 then valh B V n p (l / 2) else -valh B V n p (l / 2)

section
variable {B V : ℕ}

theorem evh_ng (a : ℕ) : evh B V n p (ng a) = -evh B V n p a := by
  unfold ng evh
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · have e : Nat.beq (a % 2) 0 = true := by rw [h]; rfl
    rw [e, Bool.cond_true, ite_eq_left h, ite_eq_right (by omega), show (a + 1) / 2 = a / 2 by omega]
  · have e : Nat.beq (a % 2) 0 = false := by rw [h]; rfl
    rw [e, Bool.cond_false, ite_eq_right (by omega : ¬ a % 2 = 0), ite_eq_left (by omega), show (a - 1) / 2 = a / 2 by omega, neg_neg]

theorem evh_of_lt {l : ℕ} (h : l / 2 < hbase B) : evh B V n p l = ev B n l := by simp only [evh, ev, valh, ite_eq_left h]

theorem valh_hvar {c x y : ℕ} (hx : x < V) (hy : y < V) : valh B V n p (hvar B V c x y) = ⟪pcross B n c, p y - p x⟫ := by
  rw [valh, hvar, ite_eq_right (by omega), Nat.add_sub_cancel_left, (digit hy).1, (digit hy).2, (digit hx).1, (digit hx).2]

theorem evh_hl {i j x y : ℕ} (hi : i < B) (hj : j < B) (hx : x < V) (hy : y < V) :
    evh B V n p (hl B V i j x y) = det3 (n i) (n j) (p y - p x) := by
  have e0 : ∀ a : ℕ, 2 * a % 2 = 0 := fun a => by omega
  have e1 : ∀ a : ℕ, ¬ (2 * a + 1) % 2 = 0 := fun a => by omega
  have e2 : ∀ a : ℕ, 2 * a / 2 = a := fun a => by omega
  have e3 : ∀ a : ℕ, (2 * a + 1) / 2 = a := fun a => by omega
  have sw : det3 (n i) (n j) (p y - p x) = -⟪cross (n i) (n j), p x - p y⟫ := by rw [← inner_neg_right, neg_sub]; rfl
  unfold hl evh
  cases Nat.ble i j <;> cases Nat.ble x y <;>
    simp only [Bool.cond_true, Bool.cond_false, e0, e1, e2, e3, ite_true, ite_false, valh_hvar hx hy, valh_hvar hy hx, pcross_code hi, pcross_code hj]
  · rw [sw, cross_swap (n i), inner_neg_left, neg_neg]
  · rw [cross_swap (n j), inner_neg_left, neg_neg]; rfl
  · rw [sw]
  · rfl

theorem sorted_lt {a b c B : ℕ} (ha : a < B) (hb : b < B) (hc : c < B) : (a * B + b) * B + c < B * B * B :=
  digit_lt hc (digit_lt hb ha)

theorem tl_lt {i j k : ℕ} (hi : i < B) (hj : j < B) (hk : k < B) : tl B i j k / 2 < hbase B := by
  have h1 := sorted_lt hi hj hk
  have h2 := sorted_lt hi hk hj
  have h3 := sorted_lt hk hi hj
  have h4 := sorted_lt hj hi hk
  have h5 := sorted_lt hj hk hi
  have h6 := sorted_lt hk hj hi
  have : tl B i j k / 2 < B * B * B := by
    unfold tl tcode
    cases Nat.ble i j <;> cases Nat.ble i k <;> cases Nat.ble j k <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  unfold hbase; omega

theorem ql_lt {i j k l : ℕ} (hi : i < B) (hj : j < B) (hk : k < B) (hl : l < B) : ql B i j k l / 2 < hbase B := by
  have q : ∀ {a b s : ℕ}, a < B * B → b < B * B → s ≤ 1 → qcode B a b s / 2 < hbase B := by
    intro a b s ha hb hs
    have h1 := digit_lt hb ha
    have h2 := digit_lt ha hb
    unfold qcode hbase
    cases Nat.ble a b <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  have a1 := digit_lt hj hi
  have a2 := digit_lt hi hj
  have a3 := digit_lt hl hk
  have a4 := digit_lt hk hl
  unfold ql
  cases Nat.ble i j <;> cases Nat.ble k l <;> simp only [Bool.cond_true, Bool.cond_false] <;> exact q ‹_› ‹_› (by omega)

theorem evh_tl {i j k : ℕ} (hi : i < B) (hj : j < B) (hk : k < B) : evh B V n p (tl B i j k) = det3 (n i) (n j) (n k) := by
  rw [evh_of_lt (tl_lt hi hj hk), ev_tl hi hj hk]

theorem evh_ql {i j k l : ℕ} (hi : i < B) (hj : j < B) (hk : k < B) (hl : l < B) :
    evh B V n p (ql B i j k l) = ⟪cross (n i) (n j), cross (n k) (n l)⟫ := by
  rw [evh_of_lt (ql_lt hi hj hk hl), ev_ql hi hj hk hl]

/-- `ev?` for the new signs. -/
noncomputable def evh? (B V : ℕ) (n p : ℕ → ℝ³) : Option ℕ → ℝ
  | none => 0
  | some a => evh B V n p a

theorem evh?_ng (a : Option ℕ) : evh? B V n p (a.map ng) = -evh? B V n p a := by
  cases a <;> simp [evh?, evh_ng]

theorem evh_tl? {i j k : ℕ} (hi : i < B) (hj : j < B) (hk : k < B) : evh? B V n p (tl? B i j k) = det3 (n i) (n j) (n k) := by
  rw [← ev_tl? hi hj hk]
  unfold tl?
  cases Nat.beq k i || Nat.beq k j
  · exact evh_of_lt (tl_lt hi hj hk)
  · rfl

/-- The value of a relation. -/
noncomputable def totalh (B V : ℕ) (n p : ℕ → ℝ³) (r : List (Option ℕ × ℕ)) : ℝ :=
  (r.map fun t => evh? B V n p t.1 * evh B V n p t.2).sum

theorem mulh? (a b : Option ℕ) : evh? B V n p (mul? a b).1 * evh B V n p (mul? a b).2 = evh? B V n p a * evh? B V n p b := by
  cases a <;> cases b <;> simp [mul?, evh?]

theorem relClause_soundh (want : Bool) (r : List (Option ℕ × ℕ)) (m : ℕ) (h : ∀ l ∈ relClause want r m, evh B V n p l < 0) :
    0 ≤ (bif want then totalh B V n p r else -totalh B V n p r) ∧
      (relClause want r m ≠ [] → 0 < (bif want then totalh B V n p r else -totalh B V n p r)) := by
  induction r generalizing m with
  | nil => cases want <;> simp [relClause, totalh]
  | cons t r ih =>
    obtain ⟨a | a, b⟩ := t
    · simpa [relClause, totalh, evh?] using ih (m / 2) h
    · have e : totalh B V n p ((some a, b) :: r) = evh B V n p a * evh B V n p b + totalh B V n p r := rfl
      have e' : relClause want ((some a, b) :: r) m = bif Nat.beq (m % 2) 1 then
          ng a :: (bif want then ng b else b) :: relClause want r (m / 2)
        else a :: (bif want then b else ng b) :: relClause want r (m / 2) := rfl
      have : 0 < (bif want then totalh B V n p ((some a, b) :: r) else -totalh B V n p ((some a, b) :: r)) := by
        rw [e'] at h
        rw [e]
        cases hb : Nat.beq (m % 2) 1 <;> rw [hb] at h <;> cases want <;>
          simp only [Bool.cond_true, Bool.cond_false, List.mem_cons, forall_eq_or_imp, evh_ng] at h ⊢ <;>
          obtain ⟨h1, h2, h3⟩ := h <;> have i1 := (ih (m / 2) h3).1 <;> simp only [Bool.cond_true, Bool.cond_false] at i1 <;>
          nlinarith only [h1, h2, i1]
      exact ⟨this.le, fun _ => this⟩

end

/-! ### The new clauses -/

/-- A reason for a clause. -/
inductive LevelRule where
  | base (r : Rule)
  /-- the heights of three vertices -/
  | ord (p q x y z : ℕ)
  /-- the three-term relation for the segment from `v` to `w` -/
  | gph (x i j k v w m : ℕ)
  /-- a rim with the visible faces on the first side. The corners 1 to `len` are on one side of the level of the corner 0 (below it if `s`),
  the others on the other side. The Booleans `sp`, `sq` say whether the faces `p` and `q` are visible. The number `how` is 1, 2 or 3 if the
  edge between `p` and `q` is the first edge, the last edge, or the edge number `len`; `t₁` and `t₂` are the reasons for the two turns. -/
  | zs (p q : ℕ) (ds : List ℕ) (len : ℕ) (s sp sq : Bool) (how t₁ t₂ : ℕ)

/-- The literal that the vertex `y` is higher than `x`. -/
def rl (T : CombType) (p q x y : ℕ) : ℕ :=
  match T.edges.find? fun e => (Nat.beq e.1 x && Nat.beq e.2.1 y) || (Nat.beq e.1 y && Nat.beq e.2.1 x) with
  | none => hl T.faces T.verts p q x y
  | some e => bif Nat.beq e.1 x then ql T.faces p q e.2.2.1 e.2.2.2 else ql T.faces p q e.2.2.2 e.2.2.1

/-- Three ways to write the turn from the edge `d` to the edge `e`, seen along `n p × n q`. -/
def turnTerms (B p q : ℕ) (d e : ℕ × ℕ) : ℕ → List (Option ℕ × ℕ)
  | 0 => [mul? (tl? B p q e.1) (tl? B d.1 d.2 e.2), mul? ((tl? B p q e.2).map ng) (tl? B d.1 d.2 e.1)]
  | 1 => [mul? (tl? B p q d.2) (tl? B e.1 e.2 d.1), mul? ((tl? B p q d.1).map ng) (tl? B e.1 e.2 d.2)]
  | _ => [mul? (tl? B d.1 d.2 p) (tl? B e.1 e.2 q), mul? ((tl? B d.1 d.2 q).map ng) (tl? B e.1 e.2 p)]

/-- The literals that exclude that the turn has the sign `want`. -/
def turnCl (B p q : ℕ) (want : Bool) (d e : ℕ × ℕ) (t : ℕ) : List ℕ := relClause want (turnTerms B p q d e (t / 4)) (t % 4)

/-- The literal that excludes that `det (n d.1, n d.2, n x)` has the sign `want`. -/
def signCl (B : ℕ) (want : Bool) (d : ℕ × ℕ) (x : ℕ) : List ℕ :=
  match tl? B d.1 d.2 x with
  | none => []
  | some a => [bif want then ng a else a]

/-- The faces at the edge number `t` of a rim. -/
def rimEdge (T : CombType) (ds : List ℕ) (t : ℕ) : ℕ × ℕ := (T.dart (ds.getD t 0)).2.2

/-- The literals for the two turns. -/
def turnsCl (T : CombType) (p q : ℕ) (ds : List ℕ) (len how t₁ t₂ : ℕ) : List ℕ × List ℕ :=
  match how with
  | 0 => (turnCl T.faces p q false (rimEdge T ds len) (rimEdge T ds 0) t₁,
      turnCl T.faces p q true (rimEdge T ds len) (rimEdge T ds (ds.length - 1)) t₂)
  | 1 => (signCl T.faces false (rimEdge T ds len) (bif Nat.beq t₁ 0 then p else q),
      turnCl T.faces p q true (rimEdge T ds len) (rimEdge T ds (ds.length - 1)) t₂)
  | 2 => (turnCl T.faces p q false (rimEdge T ds len) (rimEdge T ds 0) t₁,
      signCl T.faces true (rimEdge T ds len) (bif Nat.beq t₂ 0 then p else q))
  | _ => (signCl T.faces true (rimEdge T ds 0) (bif Nat.beq t₁ 1 then q else p),
      signCl T.faces false (rimEdge T ds (ds.length - 1)) (bif Nat.beq t₁ 2 then p else q))

/-- The clause of a rule. -/
def LevelRule.clause (T : CombType) : LevelRule → List ℕ
  | base r => r.clause T
  | ord p q x y z => [ng (rl T p q x y), ng (rl T p q y z), ng (rl T p q z x)]
  | gph x i j k v w m => relClause (Nat.ble 8 m) [(some (hl T.faces T.verts x i v w), tl T.faces x j k),
      (some (ng (hl T.faces T.verts x j v w)), tl T.faces x i k), (some (hl T.faces T.verts x k v w), tl T.faces x i j)] m
  | zs p q ds len s _ _ how t₁ t₂ => (ds.flatMap fun d => sideLit T.faces p q (T.dart d).2.2.1 true ++
      sideLit T.faces p q (T.dart d).2.2.2 false) ++
      ((List.range (ds.length - 1)).map fun i => bif Nat.ble (i + 1) len == s then rl T p q (T.dart (ds.getD 0 0)).1 (T.dart (ds.getD (i + 1) 0)).1
        else ng (rl T p q (T.dart (ds.getD 0 0)).1 (T.dart (ds.getD (i + 1) 0)).1)) ++
      ((turnsCl T p q ds len how t₁ t₂).1 ++ (turnsCl T p q ds len how t₁ t₂).2)

/-- The edge between the faces `p` and `q`. -/
def isPQ (p q : ℕ) (d : ℕ × ℕ) : Bool := (Nat.beq d.1 p && Nat.beq d.2 q) || (Nat.beq d.1 q && Nat.beq d.2 p)

/-- The conditions for the use of a rule. -/
def LevelRule.ok (T : CombType) : LevelRule → Bool
  | base r => r.ok T && (r.clause T).all fun l => Nat.blt (l / 2) (hbase T.faces)
  | ord p q x y z => ([p, q].all fun a => Nat.blt a T.faces) && [x, y, z].all fun a => Nat.blt a T.verts
  | gph x i j k v w _ => ([x, i, j, k].all fun a => Nat.blt a T.faces) && [v, w].all fun a => Nat.blt a T.verts
  | zs p q ds len _ sp sq how t₁ t₂ => ([p, q].all fun a => Nat.blt a T.faces) && Nat.ble 1 len && Nat.blt (len + 1) ds.length &&
      chain T (start T ds) ds (start T ds) && decide (ds.map fun d => (T.dart d).1).Nodup &&
      (ds.all fun d => sideOK p q (T.dart d).2.2.1 sp sq true && sideOK p q (T.dart d).2.2.2 sp sq false) &&
      (match how with
        | 0 => true
        | 1 => isPQ p q (rimEdge T ds 0)
        | 2 => isPQ p q (rimEdge T ds (ds.length - 1))
        | _ => isPQ p q (rimEdge T ds len)) &&
      !(turnsCl T p q ds len how t₁ t₂).1.isEmpty && !(turnsCl T p q ds len how t₁ t₂).2.isEmpty

/-! ### The new clauses hold -/

theorem rl_spec (R : Realizes T p n c) (hT : T.ok = true) (hor : ∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart d))
    {i j x y : ℕ} (hi : i < T.faces) (hj : j < T.faces) (hx : x < T.verts) (hy : y < T.verts) :
    ∃ l : ℝ, 0 < l ∧ ⟪cross (n i) (n j), p y - p x⟫ = l * evh T.faces T.verts n p (rl T i j x y) := by
  unfold rl
  cases h : T.edges.find? fun e => (Nat.beq e.1 x && Nat.beq e.2.1 y) || (Nat.beq e.1 y && Nat.beq e.2.1 x) with
  | none => exact ⟨1, one_pos, by simp only [evh_hl hi hj hx hy, one_mul]; rfl⟩
  | some e =>
    have h1 := List.find?_some h
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some h)
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h1
    have hd : ∀ s, s = 2 * t ∨ s = 2 * t + 1 → EdgeFacts T (T.dart s) ∧ 0 < along p n (T.dart s) := fun s hs =>
      ⟨dart_facts hT (by omega), hor s (by omega)⟩
    have e0 : T.dart (2 * t) = T.edges[t] := by
      have : Nat.beq (2 * t % 2) 0 = true := by rw [Nat.mul_mod_right]; rfl
      rw [CombType.dart, this, Bool.cond_true, Nat.mul_div_cancel_left _ two_pos, getD_getElem _ _ ht]
    have e1 : T.dart (2 * t + 1) = (T.edges[t].2.1, T.edges[t].1, T.edges[t].2.2.2, T.edges[t].2.2.1) := by
      have : Nat.beq ((2 * t + 1) % 2) 0 = false := by rw [show (2 * t + 1) % 2 = 1 by omega]; rfl
      rw [CombType.dart, this, Bool.cond_false, show (2 * t + 1) / 2 = t by omega, getD_getElem _ _ ht]
    have fwd : T.edges[t].1 = x → T.edges[t].2.1 = y → ∃ l : ℝ, 0 < l ∧ ⟪cross (n i) (n j), p y - p x⟫ =
        l * evh T.faces T.verts n p (ql T.faces i j T.edges[t].2.2.1 T.edges[t].2.2.2) := by
      rintro rfl rfl
      obtain ⟨F, o⟩ := hd _ (Or.inl rfl)
      rw [e0] at F o
      obtain ⟨l, hl, e⟩ := R.rise F o (cross (n i) (n j))
      exact ⟨l, hl, by rw [evh_ql hi hj F.f F.g, real_inner_comm, e, real_inner_comm]; rfl⟩
    have bwd : T.edges[t].1 = y → T.edges[t].2.1 = x → ∃ l : ℝ, 0 < l ∧ ⟪cross (n i) (n j), p y - p x⟫ =
        l * evh T.faces T.verts n p (ql T.faces i j T.edges[t].2.2.2 T.edges[t].2.2.1) := by
      rintro rfl rfl
      obtain ⟨F, o⟩ := hd _ (Or.inr rfl)
      rw [e1] at F o
      obtain ⟨l, hl, e⟩ := R.rise F o (cross (n i) (n j))
      exact ⟨l, hl, by rw [evh_ql hi hj F.f F.g, real_inner_comm, e, real_inner_comm]; rfl⟩
    by_cases hxx : T.edges[t].1 = x
    · have : Nat.beq T.edges[t].1 x = true := by rw [hxx, Nat.beq_refl]
      simp only [this, Bool.cond_true]
      rcases h1 with h1 | h1
      · exact fwd h1.1 h1.2
      · exact fwd hxx (h1.2.trans (hxx.symm.trans h1.1))
    · simp only [beq_ne hxx, Bool.cond_false]
      rcases h1 with h1 | h1
      · exact absurd h1.1 hxx
      · exact bwd h1.1 h1.2

theorem turn_total {B V i j : ℕ} (hi : i < B) (hj : j < B) {d e : ℕ × ℕ} (d1 : d.1 < B) (d2 : d.2 < B) (e1 : e.1 < B) (e2 : e.2 < B)
    (t : ℕ) : totalh B V n p (turnTerms B i j d e t) =
      det3 (cross (n d.1) (n d.2)) (cross (n e.1) (n e.2)) (cross (n i) (n j)) := by
  unfold turnTerms
  split <;>
  · simp only [totalh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mulh?, evh?_ng, evh_tl?, hi, hj, d1, d2, e1, e2]
    simp only [det3_expand, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

theorem turnCl_sound {B V i j : ℕ} (hi : i < B) (hj : j < B) {d e : ℕ × ℕ} (d1 : d.1 < B) (d2 : d.2 < B) (e1 : e.1 < B) (e2 : e.2 < B)
    {want : Bool} {t : ℕ} (hne : turnCl B i j want d e t ≠ []) (h : ∀ l ∈ turnCl B i j want d e t, evh B V n p l < 0) :
    0 < (bif want then det3 (cross (n d.1) (n d.2)) (cross (n e.1) (n e.2)) (cross (n i) (n j))
      else -det3 (cross (n d.1) (n d.2)) (cross (n e.1) (n e.2)) (cross (n i) (n j))) := by
  have := (relClause_soundh want _ _ h).2 hne
  rwa [turn_total hi hj d1 d2 e1 e2] at this

theorem signCl_sound {B V x : ℕ} (hx : x < B) {d : ℕ × ℕ} (d1 : d.1 < B) (d2 : d.2 < B)
    {want : Bool} (hne : signCl B want d x ≠ []) (h : ∀ l ∈ signCl B want d x, evh B V n p l < 0) :
    0 < (bif want then ⟪n x, cross (n d.1) (n d.2)⟫ else -⟪n x, cross (n d.1) (n d.2)⟫) := by
  rw [inner_cross, ← evh_tl? (V := V) (p := p) d1 d2 hx]
  unfold signCl at hne h
  cases e : tl? B d.1 d.2 x with
  | none => rw [e] at hne; exact absurd rfl hne
  | some a =>
    rw [e] at h
    have := h _ List.mem_cons_self
    cases want <;> simp only [Bool.cond_true, Bool.cond_false, evh_ng, evh?] at this ⊢ <;> linarith only [this]

theorem sideLit_lex' {B i j f : ℕ} {si sj : Bool} (hi : i < B) (hj : j < B) (hf : f < B) (s : Bool) {v : ℝ³}
    (hiv : 0 < if si then ⟪n i, v⟫ else -⟪n i, v⟫) (hjv : 0 < if sj then ⟪n j, v⟫ else -⟪n j, v⟫)
    (hok : sideOK i j f si sj s = true) (hl : ∀ l ∈ sideLit B i j f s, ev B n l < 0) :
    Lex (if s then ⟪n f, cross (n i) (n j)⟫ else -⟪n f, cross (n i) (n j)⟫) (if s then ⟪n f, v⟫ else -⟪n f, v⟫) := by
  simp only [sideOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
  by_cases h1 : f = i
  · subst h1
    have : si = s := hok.1.resolve_left (by simp)
    subst this
    exact Or.inr ⟨by rw [inner_cross, CubeType.det3_self_left]; simp, hiv⟩
  by_cases h2 : f = j
  · subst h2
    have : sj = s := hok.2.resolve_left (by simp)
    subst this
    exact Or.inr ⟨by rw [inner_cross, CubeType.det3_self_right]; simp, hjv⟩
  left
  unfold sideLit at hl
  rw [beq_ne h1, beq_ne h2, Bool.or_false, Bool.cond_false] at hl
  have := hl _ List.mem_cons_self
  rw [inner_cross]
  cases s <;> simp only [Bool.cond_true, Bool.cond_false, ev_ng, ev_tl hi hj hf] at this <;> simpa using this

/-- A turn that involves the edge between the faces `i` and `j`: zero along `n i × n j`, and known after the tilt. -/
theorem turn_pq {i j : ℕ} {si sj : Bool} {d : ℕ × ℕ} (hd : isPQ i j d = true) (h1 : sideOK i j d.1 si sj true = true)
    (h2 : sideOK i j d.2 si sj false = true) {α β : ℝ} {v : ℝ³} (hiv : ⟪n i, v⟫ = if si then α else -α)
    (hjv : ⟪n j, v⟫ = if sj then β else -β) (x : ℝ³) :
    det3 x (cross (n d.1) (n d.2)) (cross (n i) (n j)) = 0 ∧
      det3 x (cross (n d.1) (n d.2)) v = β * ⟪n i, x⟫ + α * ⟪n j, x⟫ := by
  have k : ∀ a b w : ℝ³, det3 x (cross a b) w = ⟪a, x⟫ * -⟪b, w⟫ + ⟪b, x⟫ * ⟪a, w⟫ := fun a b w => by
    simp only [det3_expand, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  simp only [sideOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h1 h2
  simp only [isPQ, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hd
  rw [k, k]
  rcases hd with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at h1 ⊢; rw [e2] at h2 ⊢
    have a1 := h1.1.resolve_left (by simp)
    have a2 := h2.2.resolve_left (by simp)
    rw [hiv, hjv, a1, a2, inner_cross, inner_cross, CubeType.det3_self_left, CubeType.det3_self_right]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    constructor <;> ring
  · rw [e1] at h1 ⊢; rw [e2] at h2 ⊢
    have a1 := h1.2.resolve_left (by simp)
    have a2 := h2.1.resolve_left (by simp)
    rw [hiv, hjv, a1, a2, inner_cross, inner_cross, CubeType.det3_self_left, CubeType.det3_self_right]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    constructor <;> ring

/-- The ratio of the tilts can be chosen such that both turns are right. -/
theorem exists_tilt {i j : ℕ} (hi : i < T.faces) (hj : j < T.faces) {ds : List ℕ} {len how t₁ t₂ : ℕ} {si sj : Bool} {V : ℕ}
    (F : ∀ t < ds.length, (rimEdge T ds t).1 < T.faces ∧ (rimEdge T ds t).2 < T.faces) (hlen : len + 1 < ds.length)
    (hside : ∀ t < ds.length, sideOK i j (rimEdge T ds t).1 si sj true = true ∧ sideOK i j (rimEdge T ds t).2 si sj false = true)
    (hhow : (match how with
        | 0 => true
        | 1 => isPQ i j (rimEdge T ds 0)
        | 2 => isPQ i j (rimEdge T ds (ds.length - 1))
        | _ => isPQ i j (rimEdge T ds len)) = true)
    (n1 : (turnsCl T i j ds len how t₁ t₂).1 ≠ []) (n2 : (turnsCl T i j ds len how t₁ t₂).2 ≠ [])
    (h1 : ∀ l ∈ (turnsCl T i j ds len how t₁ t₂).1, evh T.faces V n p l < 0)
    (h2 : ∀ l ∈ (turnsCl T i j ds len how t₁ t₂).2, evh T.faces V n p l < 0)
    (hC : det3 (rimDir T n ds 0) (rimDir T n ds (ds.length - 1)) (cross (n i) (n j)) ≤ 0) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ v : ℝ³, (⟪n i, v⟫ = if si then α else -α) → (⟪n j, v⟫ = if sj then β else -β) →
      (det3 (rimDir T n ds len) (rimDir T n ds 0) (cross (n i) (n j)) < 0 ∨
        det3 (rimDir T n ds len) (rimDir T n ds 0) (cross (n i) (n j)) = 0 ∧ det3 (rimDir T n ds len) (rimDir T n ds 0) v ≤ 0) ∧
      (0 < det3 (rimDir T n ds len) (rimDir T n ds (ds.length - 1)) (cross (n i) (n j)) ∨
        det3 (rimDir T n ds len) (rimDir T n ds (ds.length - 1)) (cross (n i) (n j)) = 0 ∧
          0 ≤ det3 (rimDir T n ds len) (rimDir T n ds (ds.length - 1)) v) := by
  obtain ⟨a1, a2⟩ := F len (by omega)
  obtain ⟨b1, b2⟩ := F 0 (by omega)
  obtain ⟨c1, c2⟩ := F (ds.length - 1) (by omega)
  have x : ∀ b : Bool, (bif b then i else j) < T.faces := fun b => by cases b; exacts [hj, hi]
  have x' : ∀ b : Bool, (bif b then j else i) < T.faces := fun b => by cases b; exacts [hi, hj]
  unfold turnsCl at n1 n2 h1 h2
  rcases how with _ | _ | _ | how
  · have k1 := turnCl_sound hi hj a1 a2 b1 b2 n1 h1
    have k2 := turnCl_sound hi hj a1 a2 c1 c2 n2 h2
    exact ⟨1, 1, one_pos, one_pos, fun v _ _ => ⟨Or.inl (neg_pos.1 k1), Or.inl k2⟩⟩
  · have k1 := signCl_sound (x _) a1 a2 n1 h1
    have k2 := turnCl_sound hi hj a1 a2 c1 c2 n2 h2
    obtain ⟨α, β, h3, h4, h5⟩ := exists_tilt_one (a := ⟪n i, rimDir T n ds len⟫) (b := ⟪n j, rimDir T n ds len⟫) (by
      cases e : Nat.beq t₁ 0 <;> rw [e] at k1
      · exact Or.inr (neg_pos.1 k1)
      · exact Or.inl (neg_pos.1 k1))
    refine ⟨α, β, h3, h4, fun v v1 v2 => ⟨Or.inr ?_, Or.inl k2⟩⟩
    obtain ⟨q1, q2⟩ := turn_pq hhow (hside 0 (by omega)).1 (hside 0 (by omega)).2 v1 v2 (rimDir T n ds len)
    exact ⟨q1, q2.trans_le h5⟩
  · have k1 := turnCl_sound hi hj a1 a2 b1 b2 n1 h1
    have k2 := signCl_sound (x _) a1 a2 n2 h2
    obtain ⟨α, β, h3, h4, h5⟩ := exists_tilt_one (a := -⟪n i, rimDir T n ds len⟫) (b := -⟪n j, rimDir T n ds len⟫) (by
      cases e : Nat.beq t₂ 0 <;> rw [e] at k2
      · exact Or.inr (neg_neg_iff_pos.2 k2)
      · exact Or.inl (neg_neg_iff_pos.2 k2))
    refine ⟨α, β, h3, h4, fun v v1 v2 => ⟨Or.inl (neg_pos.1 k1), Or.inr ?_⟩⟩
    obtain ⟨q1, q2⟩ := turn_pq hhow (hside _ (by omega)).1 (hside _ (by omega)).2 v1 v2 (rimDir T n ds len)
    exact ⟨q1, by rw [show det3 (rimDir T n ds len) (rimDir T n ds (ds.length - 1)) v = _ from q2]; linarith only [h5]⟩
  · have k1 := signCl_sound (x' _) b1 b2 n1 h1
    have k2 := signCl_sound (x _) c1 c2 n2 h2
    have C : ⟪n i, rimDir T n ds 0⟫ * ⟪n j, rimDir T n ds (ds.length - 1)⟫ ≤
        ⟪n j, rimDir T n ds 0⟫ * ⟪n i, rimDir T n ds (ds.length - 1)⟫ := by
      have : det3 (rimDir T n ds 0) (rimDir T n ds (ds.length - 1)) (cross (n i) (n j)) =
          ⟪n i, rimDir T n ds 0⟫ * ⟪n j, rimDir T n ds (ds.length - 1)⟫ -
            ⟪n j, rimDir T n ds 0⟫ * ⟪n i, rimDir T n ds (ds.length - 1)⟫ := by
        simp only [det3_expand, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
      linarith only [hC, this]
    obtain ⟨α, β, h3, h4, h5, h6⟩ := exists_tilt_two C (by
      by_cases e2 : t₁ = 2
      · subst e2
        exact Or.inr (Or.inr ⟨k1, neg_pos.1 k2⟩)
      · rw [beq_ne e2] at k2
        cases e : Nat.beq t₁ 1 <;> rw [e] at k1
        · exact Or.inl ⟨k1, neg_pos.1 k2⟩
        · exact Or.inr (Or.inl ⟨k1, neg_pos.1 k2⟩))
    refine ⟨α, β, h3, h4, fun v v1 v2 => ?_⟩
    have S := hside len (by omega)
    obtain ⟨q1, q2⟩ := turn_pq hhow S.1 S.2 v1 v2 (rimDir T n ds 0)
    obtain ⟨q3, q4⟩ := turn_pq hhow S.1 S.2 v1 v2 (rimDir T n ds (ds.length - 1))
    change det3 _ (rimDir T n ds len) _ = _ at q1 q2 q3 q4
    have sw : ∀ a b c : ℝ³, det3 a b c = -det3 b a c := fun a b c => by simp only [det3_expand]; ring
    rw [sw (rimDir T n ds len) (rimDir T n ds 0), sw (rimDir T n ds len) (rimDir T n ds 0) v,
      sw (rimDir T n ds len) (rimDir T n ds (ds.length - 1)), sw (rimDir T n ds len) (rimDir T n ds (ds.length - 1)) v, q1, q2, q3, q4]
    exact ⟨Or.inr ⟨neg_zero, by linarith only [h5]⟩, Or.inr ⟨neg_zero, by linarith only [h6]⟩⟩

/-- A level line at a view next to `n i × n j`. -/
theorem zs_sound (R : Realizes T p n c) (hT : T.ok = true) (hor : ∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart d))
    {i j : ℕ} {ds : List ℕ} {len : ℕ} {s si sj : Bool} {how t₁ t₂ : ℕ} (hok : (LevelRule.zs i j ds len s si sj how t₁ t₂).ok T = true)
    (h : ∀ l ∈ (LevelRule.zs i j ds len s si sj how t₁ t₂).clause T, evh T.faces T.verts n p l < 0) :
    HasInwardMotion (Realizes.points T p) := by
  simp only [LevelRule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, h1⟩, hlen⟩, hc⟩, hnd⟩, hside⟩, hhow⟩, n1⟩, n2⟩ := hok
  have hi := lt_of_blt hi
  have hj := lt_of_blt hj
  have h1 := Nat.le_of_ble_eq_true h1
  have hlen := lt_of_blt hlen
  have get := chain_get T ds _ _ hc
  simp only [LevelRule.clause, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at h
  have facts : ∀ t < ds.length, EdgeFacts T (T.dart (ds.getD t 0)) := fun t ht => dart_facts hT (get t ht).1
  have mem : ∀ t < ds.length, ds.getD t 0 ∈ ds := fun t ht => by rw [getD_getElem _ _ ht]; exact List.getElem_mem ht
  -- the heights
  have hgt : ∀ t, 1 ≤ t → t < ds.length → 0 < (if (Nat.ble t len == s) = true then -⟪cross (n i) (n j), rimPt T p ds t - rimPt T p ds 0⟫
      else ⟪cross (n i) (n j), rimPt T p ds t - rimPt T p ds 0⟫) := by
    intro t ht1 ht
    obtain ⟨l, hl, e⟩ := rl_spec R hT hor hi hj (facts 0 (by omega)).x (facts t ht).x
    have := h _ (Or.inl (Or.inr ⟨t - 1, by omega, rfl⟩))
    rw [Nat.sub_add_cancel ht1] at this
    change 0 < if _ then -⟪_, p _ - p _⟫ else ⟪_, p _ - p _⟫
    rw [e]
    cases hb : (Nat.ble t len == s) <;> rw [hb] at this
    · rw [Bool.cond_false, evh_ng] at this
      simpa using mul_pos hl (neg_neg_iff_pos.1 this)
    · rw [Bool.cond_true] at this
      simpa using mul_neg_of_pos_of_neg hl this
  have hu0 : cross (n i) (n j) ≠ 0 := by
    intro h0
    have := hgt 1 le_rfl (by omega)
    rw [h0, inner_zero_left] at this
    split_ifs at this <;> simp at this
  have side0 : ∀ d ∈ ds, ∀ v : ℝ³, (0 < if si then ⟪n i, v⟫ else -⟪n i, v⟫) → (0 < if sj then ⟪n j, v⟫ else -⟪n j, v⟫) →
      Lex ⟪n (T.dart d).2.2.1, cross (n i) (n j)⟫ ⟪n (T.dart d).2.2.1, v⟫ ∧
      Lex (-⟪n (T.dart d).2.2.2, cross (n i) (n j)⟫) (-⟪n (T.dart d).2.2.2, v⟫) := by
    intro d hd v v1 v2
    obtain ⟨t, ht, e⟩ := List.getElem_of_mem hd
    have G := facts t ht
    rw [getD_getElem _ _ ht, e] at G
    have low : ∀ f < T.faces, ∀ b, ∀ l ∈ sideLit T.faces i j f b, evh T.faces T.verts n p l = ev T.faces n l := by
      intro f hf b l hl
      refine evh_of_lt ?_
      have := tl_lt hi hj hf
      unfold sideLit at hl
      cases h1 : Nat.beq f i || Nat.beq f j <;> rw [h1] at hl
      · cases b <;> simp only [Bool.cond_false, Bool.cond_true, List.mem_singleton] at hl <;> subst hl
        · exact this
        · unfold ng; cases hb : Nat.beq (tl T.faces i j f % 2) 0
          · simp only [Bool.cond_false]; omega
          · have := Nat.eq_of_beq_eq_true hb
            simp only [Bool.cond_true]; omega
      · simp at hl
    have S := hside d hd
    constructor
    · simpa using sideLit_lex' hi hj G.f true v1 v2 S.1 fun l hl => by
        rw [← low _ G.f _ l hl]; exact h l (Or.inl (Or.inl ⟨_, hd, Or.inl hl⟩))
    · simpa using sideLit_lex' hi hj G.g false v1 v2 S.2 fun l hl => by
        rw [← low _ G.g _ l hl]; exact h l (Or.inl (Or.inl ⟨_, hd, Or.inr hl⟩))
  have exv := MinimalityExtra.PlaneView.exists_inner_eq (a := n i) (b := n j) (n := cross (n i) (n j)) (real_inner_self_pos.2 hu0).ne'
  have sg : ∀ {b : Bool} {x a : ℝ}, 0 < a → (x = if b then a else -a) → 0 < if b then x else -x := by
    intro b x a ha e; cases b <;> simp_all
  -- the outline is convex at the corner 0
  have hC : det3 (rimDir T n ds 0) (rimDir T n ds (ds.length - 1)) (cross (n i) (n j)) ≤ 0 := by
    obtain ⟨v, v1, v2⟩ := exv (if si then 1 else -1) (if sj then 1 else -1)
    have S := side0 _ (mem 0 (by omega)) v (sg one_pos v1) (sg one_pos v2)
    have s1 : 0 ≤ ⟪n (T.dart (ds.getD 0 0)).2.2.1, cross (n i) (n j)⟫ := S.1.elim le_of_lt fun h => h.1.ge
    have s2 : 0 ≤ -⟪n (T.dart (ds.getD 0 0)).2.2.2, cross (n i) (n j)⟫ := S.2.elim le_of_lt fun h => h.1.ge
    have G := facts 0 (by omega)
    have G' := facts (ds.length - 1) (by omega)
    obtain ⟨l, hl, e⟩ := (R.step G' (hor _ (get _ (by omega)).1)).dir
    have e' : p (T.dart (ds.getD (ds.length - 1) 0)).2.1 = p (T.dart (ds.getD 0 0)).1 := by
      rw [(get (ds.length - 1) (by omega)).2, ite_eq_right (by omega)]; rfl
    rw [e'] at e
    have z1 := R.sub_le G.f G.x G'.x G.fx
    have z2 := R.sub_le G.g G.x G'.x G.gx
    rw [← neg_sub, e, inner_neg_right, real_inner_smul_right] at z1 z2
    have y1 : 0 ≤ ⟪n (T.dart (ds.getD 0 0)).2.2.1, rimDir T n ds (ds.length - 1)⟫ :=
      nonneg_of_mul_nonneg_right (neg_nonpos.1 z1) hl
    have y2 : 0 ≤ ⟪n (T.dart (ds.getD 0 0)).2.2.2, rimDir T n ds (ds.length - 1)⟫ :=
      nonneg_of_mul_nonneg_right (neg_nonpos.1 z2) hl
    rw [rimDir, det3_cross_left]
    linarith only [mul_nonneg y1 s2, mul_nonneg y2 s1]
  obtain ⟨α, β, hα, hβ, tilt⟩ := exists_tilt (V := T.verts) (p := p) hi hj (fun t ht => ⟨(facts t ht).f, (facts t ht).g⟩) hlen
    (fun t ht => hside _ (mem t ht)) hhow n1 n2 (fun l hl => h l (Or.inr (Or.inl hl))) (fun l hl => h l (Or.inr (Or.inr hl))) hC
  obtain ⟨v, v1, v2⟩ := exv (if si then α else -α) (if sj then β else -β)
  obtain ⟨t1, t2⟩ := tilt v v1 v2
  refine levelRim_sound R hT hor (σ := if s then 1 else -1) h1 hlen hc hnd (fun d hd => side0 d hd v (sg hα v1) (sg hβ v2))
    (fun t a1 a2 => ?_) (fun t a1 a2 => ?_) t1 t2
  · have := hgt t a1 (by omega)
    rw [show Nat.ble t len = true from Nat.ble_eq_true_of_le a2] at this
    cases s <;> simp at this ⊢ <;> linarith only [this]
  · have := hgt t (by omega) a2
    have e : Nat.ble t len = false := by
      cases e : Nat.ble t len
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) (by omega)
    rw [e] at this
    cases s <;> simp at this ⊢ <;> linarith only [this]

/-- If all literals of a clause fail, the solid has an inward motion. -/
theorem levelRule_sound (R : Realizes T p n c) (hT : T.ok = true) (hor : ∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart d))
    (r : LevelRule) (hok : r.ok T = true) (h : ∀ l ∈ r.clause T, evh T.faces T.verts n p l < 0) :
    HasInwardMotion (Realizes.points T p) := by
  cases r with
  | base r =>
    simp only [LevelRule.ok, Bool.and_eq_true, List.all_eq_true] at hok
    exact rule_sound R hT hor r hok.1 fun l hl => by
      rw [← evh_of_lt (V := T.verts) (p := p) (lt_of_blt (hok.2 l hl))]; exact h l hl
  | zs i j ds len s si sj how t₁ t₂ => exact zs_sound R hT hor hok h
  | ord i j x y z =>
    exfalso
    simp only [LevelRule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hok
    simp only [LevelRule.clause, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, evh_ng] at h
    obtain ⟨a1, b1, e1⟩ := rl_spec R hT hor (lt_of_blt h1) (lt_of_blt h2) (lt_of_blt h3) (lt_of_blt h4)
    obtain ⟨a2, b2, e2⟩ := rl_spec R hT hor (lt_of_blt h1) (lt_of_blt h2) (lt_of_blt h4) (lt_of_blt h5)
    obtain ⟨a3, b3, e3⟩ := rl_spec R hT hor (lt_of_blt h1) (lt_of_blt h2) (lt_of_blt h5) (lt_of_blt h3)
    have k1 := mul_pos b1 (neg_neg_iff_pos.1 h.1)
    have k2 := mul_pos b2 (neg_neg_iff_pos.1 h.2.1)
    have k3 := mul_pos b3 (neg_neg_iff_pos.1 h.2.2)
    rw [← e1, inner_sub_right] at k1
    rw [← e2, inner_sub_right] at k2
    rw [← e3, inner_sub_right] at k3
    linarith
  | gph x i j k v w m =>
    exfalso
    simp only [LevelRule.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := hok
    have := (relClause_soundh _ _ _ h).2 (relClause_ne _ _ _ _ _)
    have e : totalh T.faces T.verts n p [(some (hl T.faces T.verts x i v w), tl T.faces x j k),
        (some (ng (hl T.faces T.verts x j v w)), tl T.faces x i k), (some (hl T.faces T.verts x k v w), tl T.faces x i j)] = 0 := by
      simp only [totalh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evh?, evh_ng, evh_hl, evh_tl, lt_of_blt, h1, h2, h3, h4,
        h5, h6]
      linear_combination gpMixed (p w - p v) (n x) (n i) (n j) (n k)
    rw [e] at this
    cases Nat.ble 8 m <;> simp at this

/-! ### Certificates -/

theorem valh_neg (B V v : ℕ) : valh B V (fun f => -n f) (fun x => -p x) v ≠ 0 ↔ valh B V n p v ≠ 0 := by
  unfold valh
  split_ifs
  · exact val_neg B v
  · have e : ∀ a, pcross B (fun f => -n f) a = pcross B n a := fun a => by
      unfold pcross; ext i; fin_cases i <;> simp [cross]
    rw [e, show ∀ a b : ℝ³, -a - -b = -(a - b) from fun a b => by abel, inner_neg_right, neg_ne_zero]

/-- **A certificate with level lines.** As `isLocallyRupert_of_cert`. -/
theorem isLocallyRupert_of_levelCert (R : Realizes T p n c) (hT : T.ok = true) (rules : List LevelRule)
    (hok : ∀ r ∈ rules, r.ok T = true) (hun : ∀ ρ : ℕ → Bool, ¬ ∀ cl ∈ rules.map (LevelRule.clause T), SatCl ρ cl)
    (hne : ∀ r ∈ rules, ∀ l ∈ r.clause T, valh T.faces T.verts n p (l / 2) ≠ 0) : IsLocallyRupert (Realizes.points T p) := by
  have main : ∀ (p n : ℕ → ℝ³), Realizes T p n c → (∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart d)) →
      (∀ r ∈ rules, ∀ l ∈ r.clause T, valh T.faces T.verts n p (l / 2) ≠ 0) → IsLocallyRupert (Realizes.points T p) := by
    intro p n R hor hne
    have h := hun fun v => decide (0 < valh T.faces T.verts n p v)
    push Not at h
    obtain ⟨cl, hcl, hs⟩ := h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hcl
    refine (levelRule_sound R hT hor r (hok r hr) fun l hl => ?_).isLocallyRupert
    have h1 := hne r hr l hl
    have h2 : ¬ Sat (fun v => decide (0 < valh T.faces T.verts n p v)) l := fun h => hs ⟨l, hl, h⟩
    unfold Sat at h2
    unfold evh
    rcases Nat.mod_two_eq_zero_or_one l with e | e
    · rw [ite_eq_left e]
      simp only [e, beq_self_eq_true, beq_iff_eq, Bool.true_eq, decide_eq_true_eq, not_lt] at h2
      exact lt_of_le_of_ne h2 h1
    · rw [ite_eq_right (by omega)]
      simp only [e, beq_iff_eq, not_lt, ne_eq, one_ne_zero, not_false_eq_true, beq_eq_false_iff_ne.2,
        Bool.false_eq, decide_eq_false_iff_not] at h2
      linarith
  have sgn : ∀ d, d / 2 < T.edges.length → 0 < along p n (T.dart 0) * along p n (T.dart d) := by
    intro d hd
    have := R.along_sign hT _ hd
    rwa [along_dart (2 * (d / 2)), Nat.mul_div_cancel_left _ two_pos, ← along_dart d] at this
  rcases lt_or_ge 0 (along p n (T.dart 0)) with h0 | h0
  · exact main p n R (fun d hd => pos_of_mul_pos_right (sgn d hd) h0.le) hne
  · refine Minimality.Frame.isLocallyRupert_neg _ ?_
    have e : (Realizes.points T p).image Neg.neg = Realizes.points T fun v => -p v := by
      rw [Realizes.points, image_image]; rfl
    rw [e]
    refine main _ _ R.neg (fun d hd => ?_) fun r hr l hl => (valh_neg _ _ _).2 (hne r hr l hl)
    have e : ∀ x : ℕ × ℕ × ℕ × ℕ, along (fun v => -p v) (fun f => -n f) x = -along p n x := fun x => by
      simp only [along, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.neg_apply,
        PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [e]
    have := sgn d hd
    by_contra hc
    exact absurd (mul_nonpos_of_nonpos_of_nonneg h0 (by linarith)) this.not_ge

/-- The variable `v` stands for a number that is not zero in general position without level vertices. -/
def genericVarh (B V v : ℕ) : Bool :=
  bif Nat.blt v (hbase B) then genericVar false B v
  else pairOK B ((v - hbase B) / V / V) && Nat.blt ((v - hbase B) / V % V) ((v - hbase B) % V) && Nat.blt ((v - hbase B) % V) V

/-- The check of a certificate, apart from the unsatisfiability. -/
def levelCertOK (T : CombType) (rules : List LevelRule) : Bool :=
  rules.all fun r => r.ok T && (r.clause T).all fun l => genericVarh T.faces T.verts (l / 2)

/-- **A certificate closes a combinatorial type, with level lines.** -/
theorem unlevelSolids_of_cert {F V : ℕ} (I : Fin F → Finset (Fin V)) (T : CombType) (rules : List LevelRule)
    (hI : T.hasFaces I) (h3 : 3 ≤ F) (hT : T.ok = true) (hok : levelCertOK T rules = true)
    (hun : ∀ ρ : ℕ → Bool, ¬ ∀ cl ∈ rules.map (LevelRule.clause T), SatCl ρ cl) : UnlevelSolidsAreLocallyRupert I := by
  intro p a hS ⟨g1, g2⟩ g3
  obtain ⟨rfl, rfl, hI⟩ := hI
  choose N hN using fun f => Minimality.exists_normal_of_affine (a f)
  let q : ℕ → ℝ³ := fun v => if h : v < T.verts then p ⟨v, h⟩ else 0
  let n : ℕ → ℝ³ := fun f => if h : f < T.faces then N ⟨f, h⟩ else 0
  let c : ℕ → ℝ := fun f => if h : f < T.faces then -a ⟨f, h⟩ 0 else 0
  have hin : ∀ f y, ⟪N f, y⟫ = a f y + -a f 0 := fun f y => by
    have := hN f y 0; rw [sub_zero] at this; linarith
  have hli : ∀ f y, (a f).linear y = ⟪N f, y⟫ := fun f y => by
    have := (a f).linear_apply_vsub y 0
    simp only [vsub_eq_sub, sub_zero] at this
    rw [this, hN, sub_zero]
  have R : Realizes T q n c := by
    constructor
    all_goals
      intro f hf v hv h
      have e := hI ⟨f, hf⟩ ⟨v, hv⟩
      simp only [h] at e
      simp only [q, n, c, hf, hv, dite_eq_left, hin]
    · linarith [(hS ⟨f, hf⟩ ⟨v, hv⟩).1 (of_decide_eq_true e.symm)]
    · linarith [(hS ⟨f, hf⟩ ⟨v, hv⟩).2 (of_decide_eq_false e.symm)]
  have hd : ∀ i j k, i < T.faces → j < T.faces → k < T.faces → i ≠ j → i ≠ k → j ≠ k → det3 (n i) (n j) (n k) ≠ 0 := by
    intro i j k hi hj hk h1 h2 h3
    simp only [n, hi, hj, hk, dite_eq_left]
    exact det3_ne_zero_of_forms (hli _) (hli _) (hli _) (g1 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ (by simpa using h1) (by simpa using h2) (by simpa using h3))
  have hx : ∀ i j, i < T.faces → j < T.faces → i ≠ j → cross (n i) (n j) ≠ 0 := by
    intro i j hi hj h
    obtain ⟨m, hm, m1, m2⟩ : ∃ m < T.faces, m ≠ i ∧ m ≠ j := by
      by_cases q0 : 0 ≠ i ∧ 0 ≠ j
      · exact ⟨0, by omega, q0⟩
      by_cases q1 : 1 ≠ i ∧ 1 ≠ j
      · exact ⟨1, by omega, q1⟩
      · exact ⟨2, by omega, by omega, by omega⟩
    exact cross_ne_zero (hd i j m hi hj hm h m1.symm m2.symm)
  have o1 : ∀ i (hi : i < T.faces) x, (a ⟨i, hi⟩).linear x = ⟪n i, x⟫ := fun i hi x => by
    rw [hli]; simp only [n, hi, dite_eq_left]
  have z1 : ∀ i j (hi : i < T.faces), (a ⟨i, hi⟩).linear (cross (n i) (n j)) = 0 := fun i j hi => by
    rw [o1, inner_cross, CubeType.det3_self_left]
  have z2 : ∀ i j (hj : j < T.faces), (a ⟨j, hj⟩).linear (cross (n i) (n j)) = 0 := fun i j hj => by
    rw [o1, inner_cross, CubeType.det3_self_right]
  have hgen : ∀ v, genericVarh T.faces T.verts v = true → valh T.faces T.verts n q v ≠ 0 := fun v hv => by
    unfold genericVarh at hv
    unfold valh
    by_cases hb : v < hbase T.faces
    · rw [ite_eq_left hb]
      rw [show Nat.blt v (hbase T.faces) = true by simpa [Nat.blt] using hb, Bool.cond_true] at hv
      refine val_ne h3 hd (fun i j k l hi hj hk hl hij hkl hne => ?_) (fun h => absurd h (by simp)) hv
      refine g2 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ (by simpa using hij.ne) (by simpa using hkl.ne) (fun e => ?_) _ _
        (hx i j hi hj hij.ne) (hx k l hk hl hkl.ne) (z1 i j hi) (z2 i j hj) (z1 k l hk) (z2 k l hl)
      have a1 : (⟨i, hi⟩ : Fin T.faces) ∈ ({⟨k, hk⟩, ⟨l, hl⟩} : Finset (Fin T.faces)) := e ▸ by simp
      have a2 : (⟨j, hj⟩ : Fin T.faces) ∈ ({⟨k, hk⟩, ⟨l, hl⟩} : Finset (Fin T.faces)) := e ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq] at a1 a2
      apply hne
      ext <;> simp only <;> omega
    · rw [ite_eq_right hb]
      have : Nat.blt v (hbase T.faces) = false := by
        cases h : Nat.blt v (hbase T.faces)
        · rfl
        · exact absurd (lt_of_blt h) hb
      rw [this, Bool.cond_false] at hv
      simp only [pairOK, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨h1, h2⟩, h4⟩, h5⟩ := hv
      have h1 := lt_of_blt h1
      have h2 := lt_of_blt h2
      have h4 := lt_of_blt h4
      have h5 := lt_of_blt h5
      have h6 := h4.trans h5
      have h7 : (v - hbase T.faces) / T.verts / T.verts % T.faces < T.faces := Nat.mod_lt _ (by omega)
      have := g3 ⟨_, h1⟩ ⟨_, h7⟩ (by simpa using h2.ne) ⟨_, h5⟩ ⟨_, h6⟩ (by simpa using h4.ne') _ (hx _ _ h1 h7 h2.ne) (z1 _ _ h1) (z2 _ _ h7)
      simpa only [pcross, q, h5, h6, dite_eq_left] using this
  have e : univ.image p = Realizes.points T q := by
    ext x
    simp only [Realizes.points, mem_image, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨v, v.2, by simp only [q, v.2, dite_eq_left]⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, by simp only [q, hv, dite_eq_left]⟩
  rw [e]
  simp only [levelCertOK, List.all_eq_true, Bool.and_eq_true] at hok
  exact isLocallyRupert_of_levelCert R hT rules (fun r hr => (hok r hr).1) hun fun r hr l hl => hgen _ ((hok r hr).2 l hl)

end Minimality.SignCert
