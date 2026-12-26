module

public import MathlibSubset
public import SeptopertFamilyWithin.Cut
public import SeptopertFamilyWithin.Opens

/-!
# The checker is correct

`opens_of_check`: a tree that passes the test. `strong_of_tested`: if a box passes the test, every solid of the 49 cubes with parameters in the box is opened by every displacement in the half space
`0 ≤ x 0` that is not longer than 2400, with room for the terms of higher order.
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube DoubleDescription

/-! ## Boxes -/

/-- The three coordinates. -/
def I3.co (c : I3) : Fin 3 → ℤ := ![c.x, c.y, c.z]

/-- The solid with the parameters `p`. -/
noncomputable def solid (p : Fin 3 → ℝ) : Fin 7 → ℝ³ := fam (-94063800 + 17512 * p 0) (32765100 + 1029 * p 0 + 15463 * p 1)
  (70396800 + 9724 * p 0 - 14470 * p 1 + 13044 * p 2) (4778800 - 5437 * p 0 - 7481 * p 1 - 14137 * p 2) (-51420700 - 18421 * p 0 - 1495 * p 1 + 15230 * p 2)

/-- `p` is in the box. -/
def Box.In (b : Box) (p : Fin 3 → ℝ) : Prop := ∀ i, |p i - I3.co b.c i| ≤ I3.co b.h i

/-- The interior of the box meets the interior of the cube with the center `c`. -/
def Box.Meets (b : Box) (c : I3) : Prop := ∀ i, |I3.co c i - I3.co b.c i| < 16 + I3.co b.h i

theorem Box.In.solid {b : Box} {p : Fin 3 → ℝ} (h : b.In p) : ∃ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) ∧ solid p = b.mem.pt t := by
  have key : ∀ i, ∃ s : ℝ, |s| ≤ 1 ∧ p i = I3.co b.c i + I3.co b.h i * s := fun i => by
    have hi := h i
    rcases ((abs_nonneg _).trans hi).eq_or_lt with h0 | h0
    · rw [← h0] at hi ⊢
      exact ⟨0, by simp, by linarith [abs_nonpos_iff.mp hi]⟩
    · refine ⟨(p i - I3.co b.c i) / I3.co b.h i, ?_, by field_simp; ring⟩
      rw [abs_div, abs_of_pos h0]; exact div_le_one_of_le₀ hi h0.le
  choose t ht e using key
  refine ⟨t, ht, ?_⟩
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  simp only [I3.co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
  rw [Mem.pt_eq, Within.solid, e0, e1, e2]
  simp only [Box.mem, L4.ev]
  push_cast
  congr 1 <;> ring

/-- A solid of a cube. -/
theorem solid_member (c : I3) (t : Fin 3 → ℝ) : (member c).pt t = solid fun i => I3.co c i + 16 * t i := by
  rw [Mem.pt_eq, solid]
  simp only [member, L4.ev, I3.co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  congr 1 <;> ring

/-- One coordinate of a box that is cut in half. -/
theorem half_cases {m h c : ℤ} {p : ℝ} (hp : |p - m| ≤ h) (hc : |p - c| ≤ 16) (hm : |c - m| < 16 + h) :
    (|p - (m - h / 2 : ℤ)| ≤ ((h + 1) / 2 : ℤ) ∧ |c - (m - h / 2)| < 16 + (h + 1) / 2) ∨
      |p - (m + h / 2 : ℤ)| ≤ ((h + 1) / 2 : ℤ) ∧ |c - (m + h / 2)| < 16 + (h + 1) / 2 := by
  have h0 : (0 : ℤ) ≤ h := by exact_mod_cast (abs_nonneg _).trans hp
  have e : h / 2 + (h + 1) / 2 = h := by omega
  have e' : ((h / 2 : ℤ) : ℝ) + ((h + 1) / 2 : ℤ) = h := by exact_mod_cast e
  have e2 : ((h / 2 : ℤ) : ℝ) ≤ ((h + 1) / 2 : ℤ) := by exact_mod_cast (by omega : h / 2 ≤ (h + 1) / 2)
  rw [abs_le] at hp hc
  rw [abs_lt] at hm
  simp only [abs_le, abs_lt]
  push_cast at e' e2 ⊢
  by_cases k : p ≤ m ∧ c < m + 16
  · exact .inl ⟨⟨by linarith, by linarith⟩, by omega, by omega⟩
  · have k1 : (m : ℝ) ≤ p ∧ m < c + 16 := by
      rcases not_and_or.mp k with k | k
      · have : (m : ℝ) < c + 16 := by linarith
        exact ⟨by linarith, by exact_mod_cast this⟩
      · have : (m : ℝ) + 16 ≤ c := by exact_mod_cast not_lt.mp k
        exact ⟨by linarith, by omega⟩
    exact .inr ⟨⟨by linarith, by linarith⟩, by omega, by omega⟩

theorem half_box {b : Box} {p : Fin 3 → ℝ} {c : I3} (hp : b.In p) (hc : ∀ i, |p i - I3.co c i| ≤ 16) (hm : b.Meets c) (i : ℕ) :
    ((b.half i false).In p ∧ (b.half i false).Meets c) ∨ (b.half i true).In p ∧ (b.half i true).Meets c := by
  have p0 := hp 0; have p1 := hp 1; have p2 := hp 2
  have m0 := hm 0; have m1 := hm 1; have m2 := hm 2
  simp only [Box.In, Box.Meets, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  match i with
  | 0 => exact (half_cases p0 (hc 0) m0).imp (fun h => ⟨⟨h.1, p1, p2⟩, h.2, m1, m2⟩) fun h => ⟨⟨h.1, p1, p2⟩, h.2, m1, m2⟩
  | 1 => exact (half_cases p1 (hc 1) m1).imp (fun h => ⟨⟨p0, h.1, p2⟩, m0, h.2, m2⟩) fun h => ⟨⟨p0, h.1, p2⟩, m0, h.2, m2⟩
  | _ + 2 => exact (half_cases p2 (hc 2) m2).imp (fun h => ⟨⟨p0, p1, h.1⟩, m0, m1, h.2⟩) fun h => ⟨⟨p0, p1, h.1⟩, m0, m1, h.2⟩

theorem not_off {b : Box} {c : I3} (h : b.Meets c) : b.off c = false := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [I3.co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_lt] at h0 h1 h2
  simp only [Box.off, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

/-! ## Trees -/

/-- The rows belong to rules that pass the test for a box. -/
def Rules (M : Mem) (Q : List Rows) : Prop := SmallM M ∧ ∀ R ∈ Q, ∃ w N m C s o₀ o' u' S κ, Checked M w N m C s o₀ o' u' S κ R

theorem rules_spec {M : Mem} (hM : SmallM M) {H : List (List KHold)} : ∀ {L : List ℕ} {k : List Rows → Bool}, rules bas H (vertsL M) L k = true →
    ∃ Q, k Q = true ∧ Rules M Q
  | [], _, h => ⟨_, h, hM, fun _ h => absurd h List.not_mem_nil⟩
  | D :: L, k, h => by
    obtain ⟨w, N, m, C, s, o₀, o', u', S, κ, R, h, hR⟩ := rule_spec hM h
    obtain ⟨Q, h, -, hQ⟩ := rules_spec hM h
    exact ⟨_, h, hM, List.forall_mem_cons.mpr ⟨⟨w, N, m, C, s, o₀, o', u', S, κ, hR⟩, hQ⟩⟩

theorem nth_mem {α : Type} (d : α) : ∀ (L : List α) (i : ℕ), nth d L i = d ∨ nth d L i ∈ L
  | [], _ => .inl rfl
  | _ :: _, 0 => .inr List.mem_cons_self
  | _ :: L, i + 1 => (nth_mem d L i).imp_right (List.mem_cons_of_mem _)

/-- The displacements of the cone `0 ≤ K` that are not longer than 2400 open all solids of the box that are in one of the 49 cubes. -/
def Opens (b : Box) (K : List V6) : Prop := ∀ c ∈ centres, b.Meets c → ∀ p : Fin 3 → ℝ, b.In p → (∀ i, |p i - I3.co c i| ≤ 16) →
  ∀ x : Fin 6 → ℝ, x ≠ 0 → ln x ≤ 2400 → (∀ h ∈ K, 0 ≤ h.form x) → Strong 800 (solid p) x

theorem Opens.of_halves {b : Box} {K : List V6} (i : ℕ) (h : Opens (b.half i false) K) (h' : Opens (b.half i true) K) : Opens b K :=
  fun c hc hm p hb hp => by
    rcases half_box hb hp hm i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h c hc h2 p h1 hp
    · exact h' c hc h2 p h1 hp

theorem Opens.of_cut {b : Box} {K : List V6} (D : ℕ) (h : Opens b ((fm D).neg :: K)) (h' : Opens b (fm D :: K)) : Opens b K :=
  fun c hc hm p hb hp x h0 hn hx => by
    rcases le_total ((fm D).form x) 0 with hu | hu
    · exact h c hc hm p hb hp x h0 hn (has_cons hx (by rw [V6.form_neg]; linarith))
    · exact h' c hc hm p hb hp x h0 hn (has_cons hx hu)

/-- **A tree that passes the test.** -/
theorem opens_of_check {H : List (List KHold)} : ∀ {T : KTree} {b : Box} {Q : List Rows} {K : List V6} {R : List Ra}, Rules b.mem Q → GoodK K R →
    check bas H T b Q K.length R = true → Opens b K
  | .l i, b, Q, K, R, hQ, hG, h => fun c _ _ p hb _ x h0 hn hx => by
    have hull := hG.gen.hull x (sat_forms.mpr hx)
    rw [check] at h
    rcases nth_mem ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ Q i with e | e
    · obtain ⟨_, ⟨r, hr, -⟩, -⟩ := hull.exists_ne_zero h0
      rw [e] at h
      match R with
      | r :: R => simp [leaf, fN_eq] at h
    · obtain ⟨w, N, m, C, s, o₀, o', u', S, κ, hR⟩ := hQ.2 _ e
      obtain ⟨t, ht, e⟩ := hb.solid
      rw [e]
      exact strong_of_checked hQ.1 hR ht hG.good h h0 hull hn
  | .c D s s', b, Q, K, R, hQ, hG, h => by
    rw [check] at h
    simp only [fN_eq] at h
    obtain ⟨⟨R₁, h1, h2⟩, R₂, h3, h4⟩ := cut_spec hG h
    exact .of_cut D (opens_of_check hQ h2 h1) (opens_of_check hQ h4 h3)
  | .h i L s L' s', b, Q, K, R, _, hG, h => by
    rw [check, Bool.and_eq_true] at h
    refine .of_halves i ?_ ?_
    · obtain ⟨hM, h⟩ := verts_spec h.1
      obtain ⟨Q', h, hQ⟩ := rules_spec hM h
      exact opens_of_check hQ hG h
    · obtain ⟨hM, h⟩ := verts_spec h.2
      obtain ⟨Q', h, hQ⟩ := rules_spec hM h
      exact opens_of_check hQ hG h
  | .e, b, _, _, _, _, _, h => fun c hc hm => by
    rw [check, List.all_eq_true] at h
    have := h c hc
    rw [not_off hm] at this
    exact absurd this (by decide)

/-! ## Orthants -/

/-- `1` or `-1`. -/
def sg (s i : ℕ) : ℤ := if s / 2 ^ i % 2 = 0 then -1 else 1

theorem sg_sq (s i : ℕ) : (sg s i : ℝ) * sg s i = 1 := by unfold sg; split <;> norm_num

/-- The rows of an orthant. They are also its rays. -/
def rowsO (s : ℕ) : List V6 := [⟨sg s 0, 0, 0, 0, 0, 0⟩, ⟨0, sg s 1, 0, 0, 0, 0⟩, ⟨0, 0, sg s 2, 0, 0, 0⟩, ⟨0, 0, 0, sg s 3, 0, 0⟩,
  ⟨0, 0, 0, 0, sg s 4, 0⟩, ⟨0, 0, 0, 0, 0, sg s 5⟩]

theorem orthant_rv : ∀ s < 64, (orthant s).map rv = rowsO s ∧ ∀ h ∈ rowsO s, ∀ v ∈ rowsO s, 0 ≤ h.dot v := by decide +kernel

theorem orthant_ok : ∀ s < 64, ∀ r ∈ orthant s, r.p < 2 ^ 1344 ∧ (∀ i < 7, dg r.p i < 2 ^ 62) ∧
    crd r 0 + crd r 1 + crd r 2 + crd r 3 + crd r 4 + crd r 5 + crd r 6 = 0 ∧
    |crd r 0| + |crd r 1| + |crd r 2| + |crd r 3| + |crd r 4| + |crd r 5| ≤ r.s ∧ r.n = nz (rowsO s) (rv r) := by decide +kernel

theorem orthant_good {s : ℕ} (hs : s < 64) : GoodK (rowsO s) (orthant s) := by
  obtain ⟨h1, h2⟩ := orthant_rv s hs
  have ray : ∀ {v}, v ∈ rowsO s → v.vec ∈ vecs (orthant s) := fun hv => by
    rw [← h1] at hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    exact ⟨r, hr, rfl⟩
  refine ⟨⟨fun x hx => ?_, ?_, fun x hx => ?_⟩, fun r hr => let ⟨a, b, c, d, e⟩ := orthant_ok s hs r hr; ⟨a, b, c, d, e⟩⟩
  · have hx : ∀ h ∈ rowsO s, h.form x = 0 := fun h hh => hx _ (mem_forms.mpr ⟨h, hh, rfl⟩)
    have h0 : ∀ i, (sg s i : ℝ) ≠ 0 := fun i h => by simpa [h] using sg_sq s i
    simp [rowsO, V6.form_apply, h0] at hx
    funext i
    fin_cases i <;> simp [hx]
  · rintro _ ⟨r, hr, rfl⟩
    refine sat_forms.mpr fun h hh => ?_
    rw [V6.form_vec]
    exact_mod_cast h2 h hh _ (h1 ▸ List.mem_map_of_mem hr)
  · rw [sat_forms] at hx
    simp [rowsO, V6.form_apply] at hx ray
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := ray
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hx
    convert Hull.add p0 r0 (.add p1 r1 (.add p2 r2 (.add p3 r3 (.add p4 r4 (.add p5 r5 .zero))))) using 1
    have e : ∀ i y, (sg s i : ℝ) * y * sg s i = y := fun i y => by rw [mul_right_comm, sg_sq, one_mul]
    funext i
    fin_cases i <;> simp [V6.vec, e]

theorem orthants_get {b : Box} {H : List (List KHold)} {Q : List Rows} : ∀ {T : List KTree} {s : ℕ}, orthants bas H b Q T s = true →
    ∀ i < T.length, ∃ T', check bas H T' b Q 6 (orthant (s + 2 * i)) = true
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | T :: L, s, h, i, hi => by
    rw [orthants, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨T, h.1⟩
    | succ i =>
      have := orthants_get h.2 i (by simpa using hi)
      rwa [show s.add 2 + 2 * i = s + 2 * (i + 1) by simp only [Nat.add_eq]; ring] at this

theorem bits_eq {b1 b2 b3 b4 b5 : ℕ} (l1 : b1 < 2) (l2 : b2 < 2) (l3 : b3 < 2) (l4 : b4 < 2) (l5 : b5 < 2) :
    sg (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 0 = 1 ∧
    sg (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 1 = (if b1 = 0 then -1 else 1) ∧
    sg (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 2 = (if b2 = 0 then -1 else 1) ∧
    sg (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 3 = (if b3 = 0 then -1 else 1) ∧
    sg (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 4 = (if b4 = 0 then -1 else 1) ∧
    sg (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 5 = (if b5 = 0 then -1 else 1) := by
  interval_cases b1 <;> interval_cases b2 <;> interval_cases b3 <;> interval_cases b4 <;> interval_cases b5 <;> decide

/-- Every vector with `0 ≤ x 0` is in one of the 32 orthants. -/
theorem exists_orthant {x : Fin 6 → ℝ} (hu : 0 ≤ x 0) : ∃ i < 32, ∀ h ∈ rowsO (1 + 2 * i), 0 ≤ h.form x := by
  have bit : ∀ y : ℝ, ∃ b < 2, 0 ≤ (if b = 0 then (-1 : ℝ) else 1) * y := fun y => by
    rcases le_total 0 y with hy | hy
    · exact ⟨1, by norm_num, by simpa using hy⟩
    · exact ⟨0, by norm_num, by simpa using hy⟩
  obtain ⟨b1, l1, h1⟩ := bit (x 1)
  obtain ⟨b2, l2, h2⟩ := bit (x 2)
  obtain ⟨b3, l3, h3⟩ := bit (x 3)
  obtain ⟨b4, l4, h4⟩ := bit (x 4)
  obtain ⟨b5, l5, h5⟩ := bit (x 5)
  refine ⟨b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5, by omega, ?_⟩
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := bits_eq l1 l2 l3 l4 l5
  generalize 1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5) = s at e0 e1 e2 e3 e4 e5 ⊢
  simp only [rowsO, List.forall_mem_cons, e0, e1, e2, e3, e4, e5, V6.form_apply]
  push_cast
  refine ⟨by simpa using hu, by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5, fun _ h => absurd h List.not_mem_nil⟩

/-- The rows at the end of a way that starts at the cone `K`. -/
def along : List (ℕ × Bool) → List V6 → List V6
  | [], K => K
  | (D, false) :: P, K => along P ((fm D).neg :: K)
  | (D, true) :: P, K => along P (fm D :: K)

theorem inner_spec {k : ℕ → List Ra → Bool} : ∀ {P : List (ℕ × Bool)} {K : List V6} {R : List Ra}, GoodK K R → innerCone k P K.length R = true →
    ∃ R', GoodK (along P K) R' ∧ k (along P K).length R' = true
  | [], _, _, hG, h => ⟨_, hG, h⟩
  | (D, false) :: P, _, _, hG, h => by
    simp only [innerCone, fN_eq] at h
    obtain ⟨⟨R', h1, h2⟩, -⟩ := cut_spec hG h
    exact inner_spec (K := _ :: _) h2 h1
  | (D, true) :: P, _, _, hG, h => by
    simp only [innerCone, fN_eq] at h
    obtain ⟨-, R', h1, h2⟩ := cut_spec hG h
    exact inner_spec (K := _ :: _) h2 h1

theorem opens_of_outer {H : List (List KHold)} {b : Box} {Q : List Rows} (hQ : Rules b.mem Q) : ∀ {P : List (ℕ × Bool)} {T : List KTree} {K : List V6}
    {R : List Ra}, GoodK K R → outerCones (fun t => check bas H t b Q) P T K.length R = true → Opens b (along P K) → Opens b K
  | [], _, _, _, _, _, h => h
  | (D, false) :: P, _ :: _, _, _, hG, h, h' => by
    simp only [outerCones, fN_eq] at h
    obtain ⟨⟨R₁, h1, h2⟩, R₂, h3, h4⟩ := cut_spec hG h
    exact .of_cut D (opens_of_outer hQ h2 h1 h') (opens_of_check hQ h4 h3)
  | (D, true) :: P, _ :: _, _, _, hG, h, h' => by
    simp only [outerCones, fN_eq] at h
    obtain ⟨⟨R₁, h1, h2⟩, R₂, h3, h4⟩ := cut_spec hG h
    exact .of_cut D (opens_of_check hQ h2 h1) (opens_of_outer hQ h4 h3 h')

theorem withRules_spec {b : Box} {H : List (List KHold)} {R : List ℕ} {k : Bas → List Rows → Bool} (h : withRules b H R k = true) :
    ∃ Q, k bas Q = true ∧ Rules b.mem Q := by
  simp only [withRules, fD_eq] at h
  obtain ⟨hM, h⟩ := verts_spec h
  obtain ⟨Q, h, hQ⟩ := rules_spec hM h
  exact ⟨Q, h, hQ⟩

theorem opens_of_inner {b : Box} {s : ℕ} (hs : s < 64) {P : List (ℕ × Bool)} (h : ∃ H R T, innerOK b s P H R T = true) : Opens b (along P (rowsO s)) := by
  obtain ⟨H, R, T, h⟩ := h
  match T with
  | [t] =>
    rw [innerOK] at h
    obtain ⟨Q, h, hQ⟩ := withRules_spec h
    obtain ⟨R', h1, h2⟩ := inner_spec (orthant_good hs) h
    exact opens_of_check hQ h1 h2

theorem Tested.opens {b : Box} {s : ℕ} (h : Tested b s) : ∃ n, s = 1 + 2 * n ∧ ∀ i < n, i < 32 → Opens b (rowsO (1 + 2 * i)) := by
  induction h with
  | none => exact ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | @more s n _ h ih =>
    obtain ⟨k, rfl, ih⟩ := ih
    obtain ⟨H, R, T, h⟩ := h
    simp only [boxOK, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨Q, h, hQ⟩ := withRules_spec h
    refine ⟨k + T.length, by ring, fun i hi hi' => ?_⟩
    rcases lt_or_ge i k with hk | hk
    · exact ih i hk hi'
    · obtain ⟨t, h⟩ := orthants_get h (i - k) (by omega)
      rw [show 1 + 2 * k + 2 * (i - k) = 1 + 2 * i by omega] at h
      exact opens_of_check hQ (orthant_good (by omega)) h
  | @split s j P _ h h1 h2 ih =>
    obtain ⟨k, rfl, ih⟩ := ih
    obtain ⟨H, R, T, h⟩ := h
    obtain ⟨Q, h, hQ⟩ := withRules_spec h
    refine ⟨k + 1, by ring, fun i hi hi' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hk | rfl
    · exact ih i hk hi'
    · have hs : 1 + 2 * i < 64 := by omega
      exact opens_of_outer hQ (orthant_good hs) h (.of_halves j (opens_of_inner hs h1) (opens_of_inner hs h2))

/-- **The checker is correct.** -/
theorem strong_of_tested {b : Box} (h : Tested b 65) {c : I3} (hc : c ∈ centres) (hm : b.Meets c) {p : Fin 3 → ℝ} (hb : b.In p)
    (hp : ∀ i, |p i - I3.co c i| ≤ 16) {x : Fin 6 → ℝ} (h0 : x ≠ 0) (hu : 0 ≤ x 0) (hn : ln x ≤ 2400) : Strong 800 (solid p) x := by
  obtain ⟨n, hn', h⟩ := h.opens
  obtain ⟨i, hi, hx⟩ := exists_orthant hu
  exact h i (by omega) hi c hc hm p hb hp x h0 hn hx

end NearSept.Within
