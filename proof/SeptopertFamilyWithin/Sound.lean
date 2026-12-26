module

public import MathlibSubset
public import SeptopertFamilyWithin.Cut
public import SeptopertFamilyWithin.Opens

/-!
# The program is correct
`opens_of_treeOK`: what a tree proves that passes the test. `opensWithin_of_tested`: if a box passes the test, every displacement in the half space `0 ≤ x
0` that is not longer than 2400 opens every solid of the 49 cubes with parameters in the box, with room for the terms of higher order.
-/

@[expose] public section

namespace NearSept.Within
open MinimalityExtra (septopertFamilyMember)
open NearSept.Cube DoubleDescription

/-! ## Boxes -/

/-- The parameters `p` are in the box. -/
def _root_.NearSept.Cube.Box.Contains (b : Box) (p : Fin 3 → ℝ) : Prop := ∀ i, |p i - b.center.coord i| ≤ b.radius.coord i

/-- The interior of the box meets the interior of the cube with the center `c`. -/
def _root_.NearSept.Cube.Box.Meets (b : Box) (c : Int3) : Prop := ∀ i, |c.coord i - b.center.coord i| < 16 + b.radius.coord i

theorem exists_solid_eq {b : Box} {p : Fin 3 → ℝ} (h : b.Contains p) :
    ∃ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) ∧ septopertFamilyMember p = b.family.solid t := by
  have key : ∀ i, ∃ s : ℝ, |s| ≤ 1 ∧ p i = b.center.coord i + b.radius.coord i * s := fun i => by
    have hi := h i
    rcases ((abs_nonneg _).trans hi).eq_or_lt with h0 | h0
    · rw [← h0] at hi ⊢
      exact ⟨0, by simp, by linarith [abs_nonpos_iff.mp hi]⟩
    · refine ⟨(p i - b.center.coord i) / b.radius.coord i, ?_, by field_simp; ring⟩
      rw [abs_div, abs_of_pos h0]; exact div_le_one_of_le₀ hi h0.le
  choose t ht e using key
  exact ⟨t, ht, by rw [Box.solid_family, funext e]⟩

/-- One coordinate of a box that is cut in half. -/
theorem abs_sub_half_cases {m h c : ℤ} {p : ℝ} (hp : |p - m| ≤ h) (hc : |p - c| ≤ 16) (hm : |c - m| < 16 + h) :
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

theorem contains_half {b : Box} {p : Fin 3 → ℝ} {c : Int3} (hp : b.Contains p) (hc : ∀ i, |p i - c.coord i| ≤ 16) (hm : b.Meets c) (i : ℕ) :
    ((b.half i false).Contains p ∧ (b.half i false).Meets c) ∨ (b.half i true).Contains p ∧ (b.half i true).Meets c := by
  have p0 := hp 0; have p1 := hp 1; have p2 := hp 2
  have m0 := hm 0; have m1 := hm 1; have m2 := hm 2
  simp only [Box.Contains, Box.Meets, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  match i with
  | 0 => exact (abs_sub_half_cases p0 (hc 0) m0).imp (fun h => ⟨⟨h.1, p1, p2⟩, h.2, m1, m2⟩) fun h => ⟨⟨h.1, p1, p2⟩, h.2, m1, m2⟩
  | 1 => exact (abs_sub_half_cases p1 (hc 1) m1).imp (fun h => ⟨⟨p0, h.1, p2⟩, m0, h.2, m2⟩) fun h => ⟨⟨p0, h.1, p2⟩, m0, h.2, m2⟩
  | _ + 2 => exact (abs_sub_half_cases p2 (hc 2) m2).imp (fun h => ⟨⟨p0, p1, h.1⟩, m0, m1, h.2⟩) fun h => ⟨⟨p0, p1, h.1⟩, m0, m1, h.2⟩

theorem not_avoids {b : Box} {c : Int3} (h : b.Meets c) : b.avoids c = false := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [Int3.coord, abs_lt] at h0 h1 h2
  simp only [Box.avoids, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

/-! ## Trees -/

/-- The numbers `Q` belong to rules that pass the test for the solids `M`. -/
def RulesPass (M : SolidFamily) (Q : List InsideSpeeds) : Prop := VerticesOK M ∧ ∀ R ∈ Q, ∃ D, RulePasses M D R

theorem rulesOK_spec {M : SolidFamily} (hM : VerticesOK M) {H : List (List HoldCode)} :
    ∀ {L : List ℕ} {k : List InsideSpeeds → Bool}, rulesOK basis H (vertexList M) L k = true →
    ∃ Q, k Q = true ∧ RulesPass M Q
  | [], _, h => ⟨_, h, hM, fun _ h => absurd h List.not_mem_nil⟩
  | D :: L, k, h => by
    obtain ⟨E, R, h, hR⟩ := ruleOK_spec hM h
    obtain ⟨Q, h, -, hQ⟩ := rulesOK_spec hM h
    exact ⟨_, h, hM, List.forall_mem_cons.mpr ⟨⟨E, hR⟩, hQ⟩⟩

theorem getD_mem {α : Type} (d : α) : ∀ (L : List α) (i : ℕ), L.getD i d = d ∨ L.getD i d ∈ L
  | [], _ => .inl rfl
  | _ :: _, 0 => .inr List.mem_cons_self
  | _ :: L, i + 1 => (getD_mem d L i).imp_right (List.mem_cons_of_mem _)

/-- The displacements of the cone `0 ≤ K` that are not longer than 2400 open all solids of the box that are in one of the 49 cubes. -/
def Opens (b : Box) (K : List Int6) : Prop := ∀ c ∈ cubeCenters, b.Meets c → ∀ p : Fin 3 → ℝ, b.Contains p → (∀ i, |p i - c.coord i| ≤ 16) →
  ∀ x : Fin 6 → ℝ, x ≠ 0 → dispLen x ≤ 2400 → (∀ h ∈ K, 0 ≤ h.form x) → OpensWithin 800 (septopertFamilyMember p) x

theorem Opens.of_halves {b : Box} {K : List Int6} (i : ℕ) (h : Opens (b.half i false) K) (h' : Opens (b.half i true) K) : Opens b K :=
  fun c hc hm p hb hp => by
    rcases contains_half hb hp hm i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h c hc h2 p h1 hp
    · exact h' c hc h2 p h1 hp

theorem Opens.of_cut {b : Box} {K : List Int6} (D : ℕ) (h : Opens b ((decodedForm D).neg :: K)) (h' : Opens b (decodedForm D :: K)) : Opens b K :=
  fun c hc hm p hb hp x h0 hn hx => by
    rcases le_total ((decodedForm D).form x) 0 with hu | hu
    · exact h c hc hm p hb hp x h0 hn (nonneg_cons hx (by rw [Int6.form_neg]; linarith))
    · exact h' c hc hm p hb hp x h0 hn (nonneg_cons hx hu)

/-- **A tree that passes the test.** -/
theorem opens_of_treeOK {H : List (List HoldCode)} : ∀ {T : ConeTree} {b : Box} {Q : List InsideSpeeds} {K : List Int6}
    {R : List Ray}, RulesPass b.family Q → ConeRays K R →
    treeOK basis H T b Q K.length R = true → Opens b K
  | .leaf i, b, Q, K, R, hQ, hG, h => fun c _ _ p hb _ x h0 hn hx => by
    have hull := hG.gen.hull x (sat_wallForms.mpr hx)
    rw [treeOK] at h
    rcases getD_mem ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ Q i with e | e
    · obtain ⟨_, ⟨r, hr, -⟩, -⟩ := hull.exists_ne_zero h0
      rw [e] at h
      match R with
      | r :: R => simp [leafOK, letNat_eq] at h
    · obtain ⟨D, hR⟩ := hQ.2 _ e
      obtain ⟨t, ht, e⟩ := exists_solid_eq hb
      rw [e]
      exact opensWithin_of_rulePasses hQ.1 hR ht hG.good h h0 hull hn
  | .cut D s s', b, Q, K, R, hQ, hG, h => by
    rw [treeOK] at h
    simp only [letNat_eq] at h
    obtain ⟨⟨R₁, h1, h2⟩, R₂, h3, h4⟩ := cutCone_spec hG h
    exact .of_cut D (opens_of_treeOK hQ h2 h1) (opens_of_treeOK hQ h4 h3)
  | .halve i L s L' s', b, Q, K, R, _, hG, h => by
    rw [treeOK, Bool.and_eq_true] at h
    refine .of_halves i ?_ ?_
    · obtain ⟨hM, h⟩ := withVertices_spec h.1
      obtain ⟨Q', h, hQ⟩ := rulesOK_spec hM h
      exact opens_of_treeOK hQ hG h
    · obtain ⟨hM, h⟩ := withVertices_spec h.2
      obtain ⟨Q', h, hQ⟩ := rulesOK_spec hM h
      exact opens_of_treeOK hQ hG h
  | .outside, b, _, _, _, _, _, h => fun c hc hm => by
    rw [treeOK, List.all_eq_true] at h
    have := h c hc
    rw [not_avoids hm] at this
    exact absurd this (by decide)

/-! ## Orthants -/

/-- The sign of the coordinate `i` in the orthant `s`: `1` or `-1`. -/
def signAt (s i : ℕ) : ℤ := if s / 2 ^ i % 2 = 0 then -1 else 1

theorem signAt_sq (s i : ℕ) : (signAt s i : ℝ) * signAt s i = 1 := by unfold signAt; split <;> norm_num

/-- The walls of an orthant. They are also its rays. -/
def orthantWalls (s : ℕ) : List Int6 := [⟨signAt s 0, 0, 0, 0, 0, 0⟩, ⟨0, signAt s 1, 0, 0, 0, 0⟩, ⟨0, 0, signAt s 2, 0, 0, 0⟩, ⟨0, 0, 0, signAt s 3, 0, 0⟩,
  ⟨0, 0, 0, 0, signAt s 4, 0⟩, ⟨0, 0, 0, 0, 0, signAt s 5⟩]

theorem orthantRays_vec : ∀ s < 64, (orthantRays s).map rayVec = orthantWalls s ∧ ∀ h ∈ orthantWalls s, ∀ v ∈ orthantWalls s, 0 ≤ h.dot v := by decide +kernel

theorem orthantRays_ok : ∀ s < 64, ∀ r ∈ orthantRays s, r.num < 2 ^ 1344 ∧ (∀ i < 7, rayDigit r.num i < 2 ^ 62) ∧
    coord r 0 + coord r 1 + coord r 2 + coord r 3 + coord r 4 + coord r 5 + coord r 6 = 0 ∧
    |coord r 0| + |coord r 1| + |coord r 2| + |coord r 3| + |coord r 4| + |coord r 5| ≤ r.size ∧
    r.nonzero = nonzeroWalls (orthantWalls s) (rayVec r) := by decide +kernel

theorem orthantRays_generate {s : ℕ} (hs : s < 64) : ConeRays (orthantWalls s) (orthantRays s) := by
  obtain ⟨h1, h2⟩ := orthantRays_vec s hs
  have ray : ∀ {v}, v ∈ orthantWalls s → v.vec ∈ rayVectors (orthantRays s) := fun hv => by
    rw [← h1] at hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    exact ⟨r, hr, rfl⟩
  refine ⟨⟨fun x hx => ?_, ?_, fun x hx => ?_⟩, fun r hr => let ⟨a, b, c, d, e⟩ := orthantRays_ok s hs r hr; ⟨a, b, c, d, e⟩⟩
  · have hx : ∀ h ∈ orthantWalls s, h.form x = 0 := fun h hh => hx _ (mem_wallForms.mpr ⟨h, hh, rfl⟩)
    have h0 : ∀ i, (signAt s i : ℝ) ≠ 0 := fun i h => by simpa [h] using signAt_sq s i
    simp [orthantWalls, Int6.form_apply, h0] at hx
    funext i
    fin_cases i <;> simp [hx]
  · rintro _ ⟨r, hr, rfl⟩
    refine sat_wallForms.mpr fun h hh => ?_
    rw [Int6.form_vec]
    exact_mod_cast h2 h hh _ (h1 ▸ List.mem_map_of_mem hr)
  · rw [sat_wallForms] at hx
    simp [orthantWalls, Int6.form_apply] at hx ray
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := ray
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hx
    convert Hull.add p0 r0 (.add p1 r1 (.add p2 r2 (.add p3 r3 (.add p4 r4 (.add p5 r5 .zero))))) using 1
    have e : ∀ i y, (signAt s i : ℝ) * y * signAt s i = y := fun i y => by rw [mul_right_comm, signAt_sq, one_mul]
    funext i
    fin_cases i <;> simp [Int6.vec, e]

theorem orthantsOK_get {b : Box} {H : List (List HoldCode)} {Q : List InsideSpeeds} : ∀ {T : List ConeTree} {s : ℕ}, orthantsOK basis H b Q T s = true →
    ∀ i < T.length, ∃ T', treeOK basis H T' b Q 6 (orthantRays (s + 2 * i)) = true
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | T :: L, s, h, i, hi => by
    rw [orthantsOK, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨T, h.1⟩
    | succ i =>
      have := orthantsOK_get h.2 i (by simpa using hi)
      rwa [show s.add 2 + 2 * i = s + 2 * (i + 1) by simp only [Nat.add_eq]; ring] at this

theorem signAt_bits {b1 b2 b3 b4 b5 : ℕ} (l1 : b1 < 2) (l2 : b2 < 2) (l3 : b3 < 2) (l4 : b4 < 2) (l5 : b5 < 2) :
    signAt (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 0 = 1 ∧
    signAt (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 1 = (if b1 = 0 then -1 else 1) ∧
    signAt (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 2 = (if b2 = 0 then -1 else 1) ∧
    signAt (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 3 = (if b3 = 0 then -1 else 1) ∧
    signAt (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 4 = (if b4 = 0 then -1 else 1) ∧
    signAt (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 5 = (if b5 = 0 then -1 else 1) := by
  interval_cases b1 <;> interval_cases b2 <;> interval_cases b3 <;> interval_cases b4 <;> interval_cases b5 <;> decide

/-- Every vector with `0 ≤ x 0` is in one of the 32 orthants. -/
theorem exists_orthant {x : Fin 6 → ℝ} (hu : 0 ≤ x 0) : ∃ i < 32, ∀ h ∈ orthantWalls (1 + 2 * i), 0 ≤ h.form x := by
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
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := signAt_bits l1 l2 l3 l4 l5
  generalize 1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5) = s at e0 e1 e2 e3 e4 e5 ⊢
  simp only [orthantWalls, List.forall_mem_cons, e0, e1, e2, e3, e4, e5, Int6.form_apply]
  push_cast
  refine ⟨by simpa using hu, by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5,
    fun _ h => absurd h List.not_mem_nil⟩

/-- The walls at the end of a path that starts at the cone `K`. -/
def wallsAlong : List (ℕ × Bool) → List Int6 → List Int6
  | [], K => K
  | (D, false) :: P, K => wallsAlong P ((decodedForm D).neg :: K)
  | (D, true) :: P, K => wallsAlong P (decodedForm D :: K)

theorem pathEnd_spec {k : ℕ → List Ray → Bool} : ∀ {P : List (ℕ × Bool)} {K : List Int6} {R : List Ray}, ConeRays K R → pathEnd k P K.length R = true →
    ∃ R', ConeRays (wallsAlong P K) R' ∧ k (wallsAlong P K).length R' = true
  | [], _, _, hG, h => ⟨_, hG, h⟩
  | (D, false) :: P, _, _, hG, h => by
    simp only [pathEnd, letNat_eq] at h
    obtain ⟨⟨R', h1, h2⟩, -⟩ := cutCone_spec hG h
    exact pathEnd_spec (K := _ :: _) h2 h1
  | (D, true) :: P, _, _, hG, h => by
    simp only [pathEnd, letNat_eq] at h
    obtain ⟨-, R', h1, h2⟩ := cutCone_spec hG h
    exact pathEnd_spec (K := _ :: _) h2 h1

theorem opens_of_besidePath {H : List (List HoldCode)} {b : Box} {Q : List InsideSpeeds} (hQ : RulesPass b.family Q) :
    ∀ {P : List (ℕ × Bool)} {T : List ConeTree} {K : List Int6}
    {R : List Ray}, ConeRays K R → besidePath (fun t => treeOK basis H t b Q) P T K.length R = true → Opens b (wallsAlong P K) → Opens b K
  | [], _, _, _, _, _, h => h
  | (D, false) :: P, _ :: _, _, _, hG, h, h' => by
    simp only [besidePath, letNat_eq] at h
    obtain ⟨⟨R₁, h1, h2⟩, R₂, h3, h4⟩ := cutCone_spec hG h
    exact .of_cut D (opens_of_besidePath hQ h2 h1 h') (opens_of_treeOK hQ h4 h3)
  | (D, true) :: P, _ :: _, _, _, hG, h, h' => by
    simp only [besidePath, letNat_eq] at h
    obtain ⟨⟨R₁, h1, h2⟩, R₂, h3, h4⟩ := cutCone_spec hG h
    exact .of_cut D (opens_of_treeOK hQ h2 h1) (opens_of_besidePath hQ h4 h3 h')

theorem withRules_spec {b : Box} {H : List (List HoldCode)} {R : List ℕ} {k : Basis → List InsideSpeeds → Bool} (h : withRules b H R k = true) :
    ∃ Q, k basis Q = true ∧ RulesPass b.family Q := by
  simp only [withRules, letSigned_eq] at h
  obtain ⟨hM, h⟩ := withVertices_spec h
  obtain ⟨Q, h, hQ⟩ := rulesOK_spec hM h
  exact ⟨Q, h, hQ⟩

theorem opens_of_pathEnd {b : Box} {s : ℕ} (hs : s < 64) {P : List (ℕ × Bool)} (h : ∃ H R T, pathEndPasses b s P H R T = true) :
    Opens b (wallsAlong P (orthantWalls s)) := by
  obtain ⟨H, R, T, h⟩ := h
  match T with
  | [t] =>
    rw [pathEndPasses] at h
    obtain ⟨Q, h, hQ⟩ := withRules_spec h
    obtain ⟨R', h1, h2⟩ := pathEnd_spec (orthantRays_generate hs) h
    exact opens_of_treeOK hQ h1 h2

theorem Tested.opens {b : Box} {s : ℕ} (h : Tested b s) : ∃ n, s = 1 + 2 * n ∧ ∀ i < n, i < 32 → Opens b (orthantWalls (1 + 2 * i)) := by
  induction h with
  | none => exact ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | @more s n _ h ih =>
    obtain ⟨k, rfl, ih⟩ := ih
    obtain ⟨H, R, T, h⟩ := h
    simp only [orthantsPass, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨Q, h, hQ⟩ := withRules_spec h
    refine ⟨k + T.length, by ring, fun i hi hi' => ?_⟩
    rcases lt_or_ge i k with hk | hk
    · exact ih i hk hi'
    · obtain ⟨t, h⟩ := orthantsOK_get h (i - k) (by omega)
      rw [show 1 + 2 * k + 2 * (i - k) = 1 + 2 * i by omega] at h
      exact opens_of_treeOK hQ (orthantRays_generate (by omega)) h
  | @split s j P _ h h1 h2 ih =>
    obtain ⟨k, rfl, ih⟩ := ih
    obtain ⟨H, R, T, h⟩ := h
    obtain ⟨Q, h, hQ⟩ := withRules_spec h
    refine ⟨k + 1, by ring, fun i hi hi' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hk | rfl
    · exact ih i hk hi'
    · have hs : 1 + 2 * i < 64 := by omega
      exact opens_of_besidePath hQ (orthantRays_generate hs) h (.of_halves j (opens_of_pathEnd hs h1) (opens_of_pathEnd hs h2))

/-- **The program is correct.** -/
theorem opensWithin_of_tested {b : Box} (h : Tested b 65) {c : Int3} (hc : c ∈ cubeCenters) (hm : b.Meets c) {p : Fin 3 → ℝ} (hb : b.Contains p)
    (hp : ∀ i, |p i - c.coord i| ≤ 16) {x : Fin 6 → ℝ} (h0 : x ≠ 0) (hu : 0 ≤ x 0) (hn : dispLen x ≤ 2400) : OpensWithin 800 (septopertFamilyMember p) x := by
  obtain ⟨n, hn', h⟩ := h.opens
  obtain ⟨i, hi, hx⟩ := exists_orthant hu
  exact h i (by omega) hi c hc hm p hb hp x h0 hn hx

end NearSept.Within
