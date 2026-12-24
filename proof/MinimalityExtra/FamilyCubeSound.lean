module

public import MathlibSubset
public import MinimalityExtra.SeptopertUnique
public import MinimalityExtra.FamilyCubeCheck
public import MinimalityExtra.DoubleDescription

/-!
# The checker for a cube of solids is correct

`FamilyCubeCheck.lean` has the definitions.  Here `t` is a point of the cube, and `M.pt t` is the solid at `t`.

* `clip_spec`: the rays that the checker computes generate the cone (with `DoubleDescription.Generates.clip`).
* `Q10.pos_sound`: the test of a polynomial.
* `Served.of_check`: if a tree passes the test on a cone, every displacement `-oddD a b ≠ 0` of the cone opens all solids
  of the cube.  At a leaf the motions of the rays are added.
* `Served.neg`: the mirror image of a passage serves the opposite displacement, so a tree for a half space is enough
  (`oddServed_of_cubeOK`).
-/

@[expose] public section

namespace NearSept.Cube
open Minimality SymOpen SymReq DoubleDescription
attribute [local instance] Classical.propDecidable

/-! ## Forms and rays -/

/-- The displacement as a real vector. -/
def V6.vec (v : V6) : Fin 6 → ℝ := ![v.a, v.b, v.c, v.d, v.e, v.f]

/-- The linear form. -/
noncomputable def V6.form (h : V6) : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
  (h.a : ℝ) • LinearMap.proj 0 + (h.b : ℝ) • LinearMap.proj 1 + (h.c : ℝ) • LinearMap.proj 2 +
    (h.d : ℝ) • LinearMap.proj 3 + (h.e : ℝ) • LinearMap.proj 4 + (h.f : ℝ) • LinearMap.proj 5

theorem V6.form_apply (h : V6) (x : Fin 6 → ℝ) :
    h.form x = h.a * x 0 + h.b * x 1 + h.c * x 2 + h.d * x 3 + h.e * x 4 + h.f * x 5 := by simp [form]

theorem V6.form_vec (h v : V6) : h.form v.vec = (h.dot v : ℤ) := by
  rw [form_apply]; simp [vec, dot]

theorem V6.form_neg (h : V6) (x : Fin 6 → ℝ) : h.neg.form x = -h.form x := by
  rw [form_apply, form_apply]; simp only [neg]; push_cast; ring

theorem V6.form_lin (p q : ℤ) (u v : V6) (x : Fin 6 → ℝ) : (V6.lin p u q v).form x = p * u.form x + q * v.form x := by
  simp only [form_apply, lin]; push_cast; ring

theorem V6.vec_lin (p q : ℤ) (u v : V6) : (V6.lin p u q v).vec = (p : ℝ) • u.vec + (q : ℝ) • v.vec := by
  funext i; fin_cases i <;> simp [vec, lin]

theorem V6.vec_smul (n : ℤ) (u : V6) : (u.smul n).vec = (n : ℝ) • u.vec := by
  funext i; fin_cases i <;> simp [vec, smul]

theorem V6.vec_prim (u : V6) : ∃ c : ℝ, 0 < c ∧ u.prim.vec = c • u.vec := by
  unfold prim
  extract_lets g r
  split
  · next h =>
    have hg : (0 : ℝ) < g := by exact_mod_cast h.1
    refine ⟨(g : ℝ)⁻¹, by positivity, ?_⟩
    rw [← h.2, vec_smul, smul_smul, inv_mul_cancel₀ hg.ne', one_smul]
  · exact ⟨1, one_pos, (one_smul _ _).symm⟩

/-- The rows as a set of forms. -/
noncomputable def forms (K : List V6) : Finset ((Fin 6 → ℝ) →ₗ[ℝ] ℝ) := (K.map V6.form).toFinset

theorem mem_forms {K : List V6} {f : (Fin 6 → ℝ) →ₗ[ℝ] ℝ} : f ∈ forms K ↔ ∃ h ∈ K, h.form = f := by simp [forms]

theorem forms_cons (a : V6) (K : List V6) : forms (a :: K) = insert a.form (forms K) := by simp [forms]

theorem sat_forms {K : List V6} {x : Fin 6 → ℝ} : Sat (forms K) x ↔ ∀ h ∈ K, 0 ≤ h.form x := by
  simp [Sat, mem_forms]

theorem below_forms {K : List V6} {u v : V6} :
    Below (forms K) u.vec v.vec ↔ ∀ h ∈ K, h.dot u = 0 → h.dot v = 0 := by
  simp [Below, mem_forms, V6.form_vec]

/-! ## Binary digits -/

/-- The number whose binary digits say which rows have the property `p`. -/
def digits (p : V6 → Bool) : List V6 → ℕ
  | [] => 0
  | h :: K => Nat.bit (p h) (digits p K)

theorem mask_eq (v : V6) : ∀ K, mask K v = digits (fun h => decide (h.dot v = 0)) K
  | [] => rfl
  | h :: K => by
    rw [mask, digits, mask_eq v K, Nat.bit_val]
    by_cases e : h.dot v = 0 <;> simp [e]

theorem digits_land (p q : V6 → Bool) : ∀ K, digits p K &&& digits q K = digits (fun h => p h && q h) K
  | [] => by simp [digits]
  | h :: K => by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [digits, digits, digits, ← digits_land p q K]
    cases i <;> simp [Nat.testBit_and, Nat.testBit_bit_succ]

theorem digits_inj {p q : V6 → Bool} : ∀ {K}, digits p K = digits q K ↔ ∀ h ∈ K, p h = q h
  | [] => by simp [digits]
  | h :: K => by
    rw [digits, digits, List.forall_mem_cons, ← digits_inj (K := K), Nat.bit_val, Nat.bit_val]
    cases p h <;> cases q h <;> simp <;> omega

theorem mask_land {K : List V6} {u v : V6} : mask K u &&& mask K v = mask K u ↔ ∀ h ∈ K, h.dot u = 0 → h.dot v = 0 := by
  rw [mask_eq, mask_eq, digits_land, digits_inj]
  refine forall₂_congr fun h _ => ?_
  by_cases h1 : h.dot u = 0 <;> by_cases h2 : h.dot v = 0 <;> simp [h1, h2]

theorem mask_land₂ {K : List V6} {u v w : V6} : mask K u &&& mask K v &&& mask K w = mask K u &&& mask K v ↔
    ∀ h ∈ K, h.dot u = 0 → h.dot v = 0 → h.dot w = 0 := by
  rw [mask_eq, mask_eq, mask_eq, digits_land, digits_land, digits_inj]
  refine forall₂_congr fun h _ => ?_
  by_cases h1 : h.dot u = 0 <;> by_cases h2 : h.dot v = 0 <;> by_cases h3 : h.dot w = 0 <;> simp [h1, h2, h3]

theorem mask_congr {K : List V6} {u v : V6} : mask K u = mask K v ↔ ∀ h ∈ K, h.dot u = 0 ↔ h.dot v = 0 := by
  rw [mask_eq, mask_eq, digits_inj]
  refine forall₂_congr fun h _ => ?_
  simp

theorem mask_new {K : List V6} {u v w : V6} (hw : ∀ h ∈ K, h.dot w = 0 ↔ h.dot u = 0 ∧ h.dot v = 0) :
    mask K u &&& mask K v = mask K w := by
  rw [mask_eq, mask_eq, mask_eq, digits_land, digits_inj]
  intro h hh
  simp [hw h hh]

/-! ## Double description -/

/-- The rays as a set of vectors. -/
def rays (R : List Ray) : Set (Fin 6 → ℝ) := {x | ∃ r ∈ R, r.v.vec = x}

/-- `R` generates the cone `0 ≤ K`, and the rows that vanish at the rays are the noted ones. -/
structure GoodD (K : List V6) (R : List Ray) : Prop where
  gen : Generates (forms K) (rays R)
  masks : ∀ r ∈ R, r.m = mask K r.v

def St.Good : St → Prop
  | .rows _ => True
  | .dd K R => GoodD K R

/-- `x` lies in the cone. -/
def St.Has (x : Fin 6 → ℝ) : St → Prop
  | .rows K => ∀ h ∈ K, 0 ≤ h.form x
  | .dd K _ => ∀ h ∈ K, 0 ≤ h.form x

theorem has_cons {K : List V6} {a : V6} {x : Fin 6 → ℝ} (h : ∀ h ∈ K, 0 ≤ h.form x) (ha : 0 ≤ a.form x) :
    ∀ h ∈ a :: K, 0 ≤ h.form x := List.forall_mem_cons.mpr ⟨ha, h⟩

theorem mem_oldRays {R : List Ray} {a : V6} {s : Ray} : s ∈ oldRays R a ↔
    ∃ r ∈ R, 0 ≤ a.dot r.v ∧ s = ⟨r.v, 2 * r.m + if a.dot r.v = 0 then 1 else 0⟩ := by
  simp only [oldRays, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  exact exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ => eq_comm

theorem mem_newRays {R : List Ray} {a : V6} {s : Ray} : s ∈ newRays R a ↔
    ∃ i ∈ R, 0 < a.dot i.v ∧ ∃ j ∈ R, a.dot j.v < 0 ∧ adjacent R i.m j.m = true ∧
      s = ⟨(V6.lin (a.dot i.v) j.v (-(a.dot j.v)) i.v).prim, 2 * (i.m &&& j.m) + 1⟩ := by
  simp only [newRays, List.mem_flatMap, List.mem_filterMap, List.mem_filter, decide_eq_true_eq,
    Option.ite_none_right_eq_some, Option.some.injEq, and_assoc]
  simp only [eq_comm]

theorem vec_new (a u v : V6) : ∃ c : ℝ, 0 < c ∧
    (V6.lin (a.dot u) v (-(a.dot v)) u).prim.vec = c • mix a.form u.vec v.vec := by
  obtain ⟨c, hc, h⟩ := (V6.lin (a.dot u) v (-(a.dot v)) u).vec_prim
  refine ⟨c, hc, ?_⟩
  rw [h, V6.vec_lin, mix, V6.form_vec, V6.form_vec]
  push_cast
  rfl

theorem clipD_good {K : List V6} {R : List Ray} (hG : GoodD K R) {a : V6} (hi : irrOK R = true) :
    GoodD (a :: K) (oldRays R a ++ newRays R a) := by
  have hsat : ∀ r ∈ R, Sat (forms K) r.v.vec := fun r hr => hG.gen.sat _ ⟨r, hr, rfl⟩
  have new : ∀ i ∈ R, 0 < a.dot i.v → ∀ j ∈ R, a.dot j.v < 0 → ∀ c : ℝ, 0 < c →
      Sat (forms K) (c • mix a.form i.v.vec j.v.vec) ∧ ∀ h ∈ K, h.form (c • mix a.form i.v.vec j.v.vec) = 0 ↔
        h.dot i.v = 0 ∧ h.dot j.v = 0 := by
    intro i hi' h1 j hj h2 c hc
    have h1' : 0 < a.form i.v.vec := by rw [V6.form_vec]; exact_mod_cast h1
    have h2' : a.form j.v.vec < 0 := by rw [V6.form_vec]; exact_mod_cast h2
    refine ⟨fun h hh => ?_, fun h hh => ?_⟩
    · rw [map_smul, smul_eq_mul]
      exact mul_nonneg hc.le (mix_sat (hsat i hi') (hsat j hj) h1' h2' h hh)
    · rw [map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hc.ne',
        mix_tight (hsat i hi') (hsat j hj) h1' h2' (mem_forms.mpr ⟨h, hh, rfl⟩), V6.form_vec, V6.form_vec]
      norm_cast
  constructor
  · rw [forms_cons]
    refine hG.gen.clip ?_ ?_ ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩ h
      rw [below_forms] at h ⊢
      simp only [irrOK, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hi
      have h3 := hi r hr s hs
      rw [hG.masks r hr, hG.masks s hs] at h3
      rcases h3 with h3 | h3
      · exact absurd (mask_land.mpr h) h3
      · exact fun k hk => (mask_congr.mp h3 k hk).mpr
    · rintro _ ⟨r, hr, rfl⟩
      rw [sat_insert]
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨s, hs, h0, rfl⟩ := mem_oldRays.mp hr
        exact ⟨by rw [V6.form_vec]; exact_mod_cast h0, hsat s hs⟩
      · obtain ⟨i, hi', h1, j, hj, h2, -, rfl⟩ := mem_newRays.mp hr
        obtain ⟨c, hc, e⟩ := vec_new a i.v j.v
        simp only [e]
        exact ⟨by rw [map_smul, mix_zero, smul_zero], (new i hi' h1 j hj h2 c hc).1⟩
    · rintro _ ⟨r, hr, rfl⟩ h0
      rw [V6.form_vec] at h0
      exact ⟨_, List.mem_append_left _ (mem_oldRays.mpr ⟨r, hr, by exact_mod_cast h0, rfl⟩), rfl⟩
    · rintro _ ⟨i, hi', rfl⟩ _ ⟨j, hj, rfl⟩ h1 h2 hadj
      rw [V6.form_vec] at h1 h2
      obtain ⟨c, hc, e⟩ := vec_new a i.v j.v
      refine ⟨c, hc, _, List.mem_append_right _ (mem_newRays.mpr
        ⟨i, hi', by exact_mod_cast h1, j, hj, by exact_mod_cast h2, ?_, rfl⟩), e⟩
      simp only [adjacent, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, or_assoc]
      intro k hk
      by_cases h3 : i.m &&& j.m &&& k.m = i.m &&& j.m
      · right
        rw [hG.masks i hi', hG.masks j hj, hG.masks k hk, mask_land₂] at h3
        have h4 := hadj _ ⟨k, hk, rfl⟩ (by simpa [mem_forms, V6.form_vec] using h3)
        simp only [below_forms] at h4
        rw [hG.masks i hi', hG.masks j hj, hG.masks k hk, mask_congr, mask_congr]
        exact h4.imp (fun h h' hh => ⟨h.2 h' hh, h.1 h' hh⟩) (fun h h' hh => ⟨h.2 h' hh, h.1 h' hh⟩)
      · exact Or.inl h3
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨s, hs, h0, rfl⟩ := mem_oldRays.mp hr
      simp only [mask, hG.masks s hs]
    · obtain ⟨i, hi', h1, j, hj, h2, -, rfl⟩ := mem_newRays.mp hr
      obtain ⟨c, hc, e⟩ := vec_new a i.v j.v
      have h0 : a.dot (V6.lin (a.dot i.v) j.v (-(a.dot j.v)) i.v).prim = 0 := by
        have : a.form (V6.lin (a.dot i.v) j.v (-(a.dot j.v)) i.v).prim.vec = 0 := by
          rw [e, map_smul, mix_zero, smul_zero]
        rw [V6.form_vec] at this
        exact_mod_cast this
      simp only [mask, h0, ite_true]
      rw [hG.masks i hi', hG.masks j hj, mask_new fun h hh => ?_]
      have := (new i hi' h1 j hj h2 c hc).2 h hh
      rw [← e, V6.form_vec] at this
      exact_mod_cast this

theorem clipD_spec {K : List V6} {R : List Ray} (hG : GoodD K R) (a : V6) :
    (clipD K R a).Good ∧ ∀ x, (∀ h ∈ K, 0 ≤ h.form x) → 0 ≤ a.form x → (clipD K R a).Has x := by
  unfold clipD
  split
  · exact ⟨hG, fun x hx _ => hx⟩
  split
  · next h => exact ⟨clipD_good hG h, fun x hx ha => has_cons hx ha⟩
  · exact ⟨trivial, fun x hx ha => has_cons hx ha⟩

/-- `Σ c h(x) r`. -/
noncomputable def project (x : Fin 6 → ℝ) : List (ℤ × V6 × V6) → Fin 6 → ℝ
  | [] => 0
  | q :: L => (q.1 * q.2.1.form x) • q.2.2.vec + project x L

theorem dual_form {X : V6 → ℤ} {i : Fin 6} (hX : ∀ v : V6, v.vec i = X v) (x : Fin 6 → ℝ) :
    ∀ L, (dual X L).form x = project x L i
  | [] => by simp [dual, project, V6.zero, V6.form_apply]
  | q :: L => by
    rw [dual, V6.form_lin, dual_form hX x L, project, Pi.add_apply, Pi.smul_apply, hX, smul_eq_mul]
    push_cast; ring

theorem project_hull {S : Set (Fin 6 → ℝ)} {x : Fin 6 → ℝ} {c : ℝ} (hc : 0 ≤ c) : ∀ {L : List (ℤ × V6 × V6)},
    (∀ q ∈ L, 0 ≤ q.1 ∧ 0 ≤ q.2.1.form x ∧ q.2.2.vec ∈ S) → Hull S (c • project x L)
  | [], _ => by rw [project, smul_zero]; exact .zero
  | q :: L, h => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := List.forall_mem_cons.mp h
    have h1' : (0 : ℝ) ≤ q.1 := by exact_mod_cast h1
    rw [project, smul_add, smul_smul]
    exact .add (by positivity) h3 (project_hull hc h4)

theorem basis_good {D : ℤ} {L : List (ℤ × V6 × V6)} (h : basisOK D L = true) :
    GoodD (L.map fun q => q.2.1) (L.map fun q => ⟨q.2.2, mask (L.map fun q => q.2.1) q.2.2⟩) := by
  simp only [basisOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hD, hc⟩, hn⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have key : ∀ x, project x L = (D : ℝ) • x := fun x => by
    funext i
    fin_cases i
    · exact (dual_form (X := V6.a) (i := 0) (fun _ => rfl) x L).symm.trans (by rw [h0, V6.form_apply]; simp)
    · exact (dual_form (X := V6.b) (i := 1) (fun _ => rfl) x L).symm.trans (by rw [h1, V6.form_apply]; simp)
    · exact (dual_form (X := V6.c) (i := 2) (fun _ => rfl) x L).symm.trans (by rw [h2, V6.form_apply]; simp)
    · exact (dual_form (X := V6.d) (i := 3) (fun _ => rfl) x L).symm.trans (by rw [h3, V6.form_apply]; simp)
    · exact (dual_form (X := V6.e) (i := 4) (fun _ => rfl) x L).symm.trans (by rw [h4, V6.form_apply]; simp)
    · exact (dual_form (X := V6.f) (i := 5) (fun _ => rfl) x L).symm.trans (by rw [h5, V6.form_apply]; simp)
  have zero : ∀ x, ∀ L : List (ℤ × V6 × V6), (∀ q ∈ L, q.2.1.form x = 0) → project x L = 0 := by
    intro x L
    induction L with
    | nil => exact fun _ => rfl
    | cons q L ih =>
      intro h
      obtain ⟨e, h⟩ := List.forall_mem_cons.mp h
      rw [project, e, ih h]; simp
  refine ⟨⟨fun x hx => ?_, ?_, fun x hx => ?_⟩, ?_⟩
  · have := key x
    rw [zero x L fun q hq => hx _ (mem_forms.mpr ⟨_, List.mem_map_of_mem hq, rfl⟩)] at this
    exact (smul_eq_zero.mp this.symm).resolve_left hD'.ne'
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    rw [sat_forms]
    intro h hh
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hh
    rw [V6.form_vec]
    exact_mod_cast hn q hq s hs
  · rw [sat_forms] at hx
    have := project_hull (S := rays (L.map fun q => ⟨q.2.2, mask (L.map fun q => q.2.1) q.2.2⟩)) (x := x)
      (inv_nonneg.mpr hD'.le) (L := L) fun q hq => ⟨hc q hq, hx _ (List.mem_map_of_mem hq), _, List.mem_map_of_mem hq, rfl⟩
    rwa [key, smul_smul, inv_mul_cancel₀ hD'.ne', one_smul] at this
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    rfl

theorem clips_spec : ∀ (l : List V6) (S : St), S.Good → (l.foldl St.clipD S).Good ∧
    ∀ x, S.Has x → (∀ h ∈ l, 0 ≤ h.form x) → (l.foldl St.clipD S).Has x
  | [], S, hS => ⟨hS, fun x hx _ => hx⟩
  | a :: l, S, hS => by
    have h1 : (St.clipD S a).Good ∧ ∀ x, S.Has x → 0 ≤ a.form x → (St.clipD S a).Has x := by
      cases S with
      | rows K => exact ⟨trivial, fun x hx _ => hx⟩
      | dd K R => exact clipD_spec hS a
    obtain ⟨h2, h3⟩ := clips_spec l _ h1.1
    refine ⟨h2, fun x hx hl => ?_⟩
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp hl
    exact h3 x (h1.2 x hx ha) hl

/-- **The rays of the checker generate the cone.** -/
theorem clip_spec {S : St} (hS : S.Good) (a : V6) :
    (S.clip a).Good ∧ ∀ x, S.Has x → 0 ≤ a.form x → (S.clip a).Has x := by
  cases S with
  | dd K R => exact clipD_spec hS a
  | rows K =>
    unfold St.clip
    dsimp only
    split
    · next h =>
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨h4, h5⟩ := clips_spec (findBasis (a :: K)).2.2 _ (show St.Good (.dd _ _) from basis_good h1)
      refine ⟨h4, fun x hx ha => ?_⟩
      have h6 : ∀ h ∈ a :: K, 0 ≤ h.form x := has_cons hx ha
      exact h5 x (fun h hh => h6 h (h2 h hh)) fun h hh => h6 h (h3 h hh)
    · exact ⟨trivial, fun x hx ha => has_cons hx ha⟩

/-! ## Polynomials -/

def L4.ev (t : Fin 3 → ℝ) (u : L4) : ℝ := u.p + u.q * t 0 + u.r * t 1 + u.s * t 2

def Q10.ev (t : Fin 3 → ℝ) (u : Q10) : ℝ :=
  u.p + u.q * t 0 + u.r * t 1 + u.s * t 2 + u.qq * t 0 ^ 2 + u.rr * t 1 ^ 2 + u.ss * t 2 ^ 2 + u.qr * (t 0 * t 1) +
    u.qs * (t 0 * t 2) + u.rs * (t 1 * t 2)

/-- The vector at the parameter `t`. -/
noncomputable def L3.at (t : Fin 3 → ℝ) (u : L3) : ℝ³ := !₂[u.x.ev t, u.y.ev t, u.z.ev t]

theorem L3.dot_ev (t : Fin 3 → ℝ) (u v : L3) :
    (u.dot v).ev t = u.x.ev t * v.x.ev t + u.y.ev t * v.y.ev t + u.z.ev t * v.z.ev t := by
  simp only [L3.dot, Q10.ev, L4.ev]; push_cast; ring

theorem neg_natAbs_le (n : ℤ) {s : ℝ} (hs : |s| ≤ 1) : -((n.natAbs : ℤ) : ℝ) ≤ n * s := by
  rw [Int.natCast_natAbs, Int.cast_abs]
  have h1 := neg_abs_le ((n : ℝ) * s)
  rw [abs_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg (n : ℝ))]

theorem min_zero_le (n : ℤ) {s : ℝ} (hs : |s| ≤ 1) : ((min n 0 : ℤ) : ℝ) ≤ n * s ^ 2 := by
  have h1 : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).mpr hs
  have h2 := sq_nonneg s
  push_cast
  rcases le_total (n : ℝ) 0 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; positivity

theorem Q10.pos_sound {u : Q10} (h : u.pos = true) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : 0 < u.ev t := by
  have h' := of_decide_eq_true h
  have h1 : (0 : ℝ) < ((u.p - u.q.natAbs - u.r.natAbs - u.s.natAbs + min u.qq 0 + min u.rr 0 + min u.ss 0
    - u.qr.natAbs - u.qs.natAbs - u.rs.natAbs : ℤ) : ℝ) := by exact_mod_cast h'
  have h2 : ∀ i j, |t i * t j| ≤ 1 := fun i j => by
    rw [abs_mul]; nlinarith [ht i, ht j, abs_nonneg (t i), abs_nonneg (t j)]
  simp only [Int.cast_sub, Int.cast_add] at h1
  unfold ev
  linarith [neg_natAbs_le u.q (ht 0), neg_natAbs_le u.r (ht 1), neg_natAbs_le u.s (ht 2), min_zero_le u.qq (ht 0),
    min_zero_le u.rr (ht 1), min_zero_le u.ss (ht 2), neg_natAbs_le u.qr (h2 0 1), neg_natAbs_le u.qs (h2 0 2),
    neg_natAbs_le u.rs (h2 1 2)]

/-! ## The leaves -/

/-- The solid at the parameter `t`. -/
noncomputable def Mem.pt (M : Mem) (t : Fin 3 → ℝ) (j : Fin 7) : ℝ³ := (M.x j).at t

theorem Mem.pt_eq (M : Mem) (t : Fin 3 → ℝ) :
    M.pt t = fam (M.a.ev t) (M.b.ev t) (M.c.ev t) (M.d.ev t) (M.h.ev t) := by
  funext j; fin_cases j <;> rfl

noncomputable def I3.real (w : I3) : ℝ³ := !₂[(w.x : ℝ), (w.y : ℝ), (w.z : ℝ)]

theorem edge_at (M : Mem) (t : Fin 3 → ℝ) (a b : Fin 7) : (edge M a b).at t = M.pt t b - M.pt t a := by
  ext k; fin_cases k <;> simp [edge, L3.at, Mem.pt, L4.sub, L4.ev] <;> ring

theorem side_ev (M : Mem) (w : I3) (t : Fin 3 → ℝ) (a b : Fin 7) (v : L3) :
    ((side M w a b).dot v).ev t = det3 (M.pt t b - M.pt t a) (v.at t) w.real := by
  rw [L3.dot_ev, ← edge_at]
  simp [side, L4.comb, L4.ev, L3.at, det3, cross, I3.real, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem left_pos {M : Mem} {w : I3} {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) {c a b : Fin 7} (h : left M w c a b = true) :
    0 < det3 (M.pt t b - M.pt t a) (M.pt t c - M.pt t a) w.real := by
  rw [← edge_at M t a c, ← side_ev]
  exact Q10.pos_sound h ht

/-- The two velocities in a displacement. -/
noncomputable def velA (x : Fin 6 → ℝ) : ℝ³ := !₂[x 0, x 1, x 2]
noncomputable def velB (x : Fin 6 → ℝ) : ℝ³ := !₂[x 3, x 4, x 5]

theorem openVel_eq (M : Mem) (t : Fin 3 → ℝ) (r : V6) (m : Motion) (j : Fin 7) :
    openVel (permMat ps12) ss12 (M.pt t) ((-(m.q / 2 : ℝ)) • oddD (velA r.vec) (velB r.vec))
      !₂[(m.o₀ : ℝ), (m.o₁ : ℝ), (m.o₂ : ℝ)] !₂[(m.t₀ : ℝ), (m.t₁ : ℝ), (m.t₂ : ℝ)] j =
    (vel M r m (ss12 j)).at t := by
  rw [M.pt_eq]
  ext k
  rw [openVel, PiLp.sub_apply, PiLp.add_apply, PiLp.add_apply, permMat_apply]
  fin_cases j <;> fin_cases k <;>
    simp [vel, disp, L3.at, L4.addc, L4.comb, L4.ev, Mem.x, oddD, velA, velB, V6.vec, ss12, ps12, fam, cross] <;> ring

/-- The triangle that catches the vertex `c`. -/
def Hold.tri (c : Fin 7) : Hold → Fin 3 → Fin 7
  | inner a b d => ![a, b, d]
  | corner a b => ![c, a, b]

theorem rowsOK_get {M : Mem} {c : Fin 7} {n n' : L3} : ∀ {R : List Ray} {L : List Motion}, rowsOK M c n n' R L = true →
    ∀ (i : ℕ) (h : i < R.length) (h' : i < L.length),
      (n.dot (vel M R[i].v L[i] c)).pos = true ∧ (n'.dot (vel M R[i].v L[i] c)).pos = true
  | [], _, _, i, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, i, _, h' => absurd h' (Nat.not_lt_zero _)
  | r :: R, m :: L, H, i, h, h' => by
    simp only [rowsOK, Bool.and_eq_true] at H
    cases i with
    | zero => exact ⟨H.1.1, H.1.2⟩
    | succ i => exact rowsOK_get H.2 i (by simpa using h) (by simpa using h')

theorem det3_turn (x y z u : ℝ³) : det3 (z - y) (x - y) u = det3 (y - x) (z - x) u := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem Hold.opening {M : Mem} {w : I3} {R : List Ray} {L : List Motion} {c : Fin 7} {t : Fin 3 → ℝ}
    (ht : ∀ i, |t i| ≤ 1) {i : ℕ} (h : i < R.length) (h' : i < L.length) :
    ∀ {C : Hold}, C.ok M w R L c = true →
    0 < det3 (M.pt t (C.tri c 1) - M.pt t (C.tri c 0)) (M.pt t (C.tri c 2) - M.pt t (C.tri c 0)) w.real ∧
    LeftOf (M.pt t) w.real ((vel M R[i].v L[i] c).at t) c (C.tri c 0) (C.tri c 1) ∧
    LeftOf (M.pt t) w.real ((vel M R[i].v L[i] c).at t) c (C.tri c 1) (C.tri c 2) ∧
    LeftOf (M.pt t) w.real ((vel M R[i].v L[i] c).at t) c (C.tri c 2) (C.tri c 0)
  | .inner a b d, H => by
    simp only [Hold.ok, Bool.and_eq_true] at H
    exact ⟨left_pos ht H.1.1.1, .inl (left_pos ht H.1.1.2), .inl (left_pos ht H.1.2), .inl (left_pos ht H.2)⟩
  | .corner a b, H => by
    simp only [Hold.ok, Bool.and_eq_true] at H
    have h0 := left_pos ht H.1
    obtain ⟨h1, h2⟩ := rowsOK_get H.2 i h h'
    refine ⟨h0, .inr ⟨.inl rfl, ?_⟩, .inl ?_, .inr ⟨.inr rfl, ?_⟩⟩
    · exact side_ev M w t c a _ ▸ Q10.pos_sound h1 ht
    · exact (det3_turn _ _ _ _).symm ▸ h0
    · exact side_ev M w t b c _ ▸ Q10.pos_sound h2 ht

theorem oddD_comb (c : ℝ) (x y : Fin 6 → ℝ) : -oddD (velA (c • x + y)) (velB (c • x + y)) =
    c • (-oddD (velA x) (velB x)) + (1 : ℝ) • (-oddD (velA y) (velB y)) := by
  funext j; ext k
  fin_cases j <;> fin_cases k <;> simp [oddD, velA, velB] <;> ring

/-- The motions of the rays serve the cone. -/
theorem opening_of_hull {X : Fin 7 → ℝ³} {w : ℝ³} {T : Fin 7 → Fin 3 → Fin 7} {S : Set (Fin 6 → ℝ)}
    (hS : ∀ x ∈ S, ∃ ω τ, Opening (permMat ps12) ss12 w T X (-oddD (velA x) (velB x)) ω τ) {x : Fin 6 → ℝ}
    (hx : Hull S x) : x = 0 ∨ ∃ ω τ, Opening (permMat ps12) ss12 w T X (-oddD (velA x) (velB x)) ω τ := by
  induction hx with
  | zero => exact .inl rfl
  | @add c r x hc hr hx ih =>
    rcases hc.eq_or_lt with rfl | hc
    · simpa using ih
    right
    obtain ⟨ω, τ, h⟩ := hS r hr
    rcases ih with rfl | ⟨ω', τ', h'⟩
    · have := h.combo hc.le le_rfl (by simpa using hc) h (β := 0)
      refine ⟨c • ω + (0 : ℝ) • ω, c • τ + (0 : ℝ) • τ, ?_⟩
      · rw [oddD_comb]
        have e : (1 : ℝ) • (-oddD (velA 0) (velB 0)) = (0 : ℝ) • (-oddD (velA r) (velB r)) := by
          funext j; ext k
          fin_cases j <;> fin_cases k <;> simp [oddD, velA, velB]
        rw [e]
        exact this
    · refine ⟨c • ω + (1 : ℝ) • ω', c • τ + (1 : ℝ) • τ', ?_⟩
      · rw [oddD_comb]
        exact h.combo hc.le zero_le_one (by positivity) h'

theorem Served.of_leaf {M : Mem} {w : I3} {C : List Hold} {L : List Motion} {K : List V6} {R : List Ray}
    (h : check M (.leaf w C L) (.dd K R) = true) (hG : GoodD K R) {x : Fin 6 → ℝ} (h0 : x ≠ 0)
    (hx : ∀ h ∈ K, 0 ≤ h.form x) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    Served (M.pt t) (-oddD (velA x) (velB x)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hw, hq⟩, hl⟩, hC⟩ := h
  let T : Fin 7 → Fin 3 → Fin 7 := fun j => ((C[(ss12 j).val]?).getD (.inner 0 0 0)).tri (ss12 j)
  have key := opening_of_hull (X := M.pt t) (w := w.real) (T := T) (S := rays R) (by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi' : i < L.length := by omega
    have hq' : (0 : ℝ) < L[i].q := by exact_mod_cast hq _ (List.getElem_mem hi')
    have ho : Opening (permMat ps12) ss12 w.real T (M.pt t)
        ((-(L[i].q / 2 : ℝ)) • oddD (velA R[i].v.vec) (velB R[i].v.vec))
        !₂[(L[i].o₀ : ℝ), (L[i].o₁ : ℝ), (L[i].o₂ : ℝ)] !₂[(L[i].t₀ : ℝ), (L[i].t₁ : ℝ), (L[i].t₂ : ℝ)] := by
      intro j
      rw [openVel_eq]
      have h1 := hC (ss12 j) (List.mem_finRange _)
      rcases hs : C[(ss12 j).val]? with _ | k
      · simp [hs] at h1
      · simp only [hs] at h1
        simpa only [T, hs, Option.getD_some] using Hold.opening ht hi hi' h1
    have h2 := ho.combo (α := 2 / L[i].q) (β := 0) (by positivity) le_rfl (by positivity) ho
    have e : (2 / L[i].q : ℝ) • ((-(L[i].q / 2 : ℝ)) • oddD (velA R[i].v.vec) (velB R[i].v.vec)) +
        (0 : ℝ) • ((-(L[i].q / 2 : ℝ)) • oddD (velA R[i].v.vec) (velB R[i].v.vec)) =
        -oddD (velA R[i].v.vec) (velB R[i].v.vec) := by
      rw [zero_smul, add_zero, smul_smul, ← neg_one_smul ℝ (oddD _ _)]
      congr 1
      field_simp
    rw [e] at h2
    exact ⟨_, _, h2⟩) (hG.gen.hull x (sat_forms.mpr hx))
  obtain ⟨ω, τ, ho⟩ := key.resolve_left h0
  refine ⟨w.real, T, ω, τ, fun e => hw ?_, ho⟩
  have e' : ∀ k, w.real k = 0 := fun k => by rw [e]; rfl
  have e0 := e' 0; have e1 := e' 1; have e2 := e' 2
  simp only [I3.real, PiLp.toLp_apply, Matrix.cons_val] at e0 e1 e2
  cases w
  simp only [I3.mk.injEq]
  exact ⟨by exact_mod_cast e0, by exact_mod_cast e1, by exact_mod_cast e2⟩

/-- **Soundness.** -/
theorem Served.of_check {M : Mem} {x : Fin 6 → ℝ} (h0 : x ≠ 0) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    ∀ {T : FTree} {S : St}, check M T S = true → S.Good → S.Has x → Served (M.pt t) (-oddD (velA x) (velB x))
  | .empty, .dd K R, h, hG, hx => by
    simp only [check, List.isEmpty_iff] at h
    subst h
    obtain ⟨r, ⟨s, hs, -⟩, -⟩ := (hG.gen.hull x (sat_forms.mpr hx)).exists_ne_zero h0
    exact absurd hs List.not_mem_nil
  | .empty, .rows _, h, _, _ => by simp [check] at h
  | .leaf .., .dd _ _, h, hG, hx => Served.of_leaf h hG h0 hx ht
  | .leaf .., .rows _, h, _, _ => by simp [check] at h
  | .cut u s s', S, h, hG, hx => by
    simp only [check, Bool.and_eq_true] at h
    rcases le_total 0 (u.form x) with hu | hu
    · obtain ⟨h1, h2⟩ := clip_spec hG u
      exact Served.of_check h0 ht h.2 h1 (h2 x hx hu)
    · obtain ⟨h1, h2⟩ := clip_spec hG u.neg
      exact Served.of_check h0 ht h.1 h1 (h2 x hx (by rw [V6.form_neg]; linarith))

/-! ## The opposite displacement -/

theorem det3_mirror (a b c : ℝ³) : det3 ((permMat ps12).toEuclideanLin a) ((permMat ps12).toEuclideanLin b)
    ((permMat ps12).toEuclideanLin c) = -det3 a b c := by
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, permMat_apply]
  simp [ps12]
  ring

theorem leftOf_mirror {X : Fin 7 → ℝ³} (hX : ∀ j, (permMat ps12).toEuclideanLin (X j) = X (ss12 j)) {w v : ℝ³}
    {c a b : Fin 7} (h : LeftOf X w v c a b) :
    LeftOf X ((permMat ps12).toEuclideanLin w) ((permMat ps12).toEuclideanLin v) (ss12 c) (ss12 b) (ss12 a) := by
  unfold LeftOf at h ⊢
  rw [← hX, ← hX, ← hX, ← map_sub, ← map_sub, det3_mirror, det3_mirror]
  have e1 : -det3 (X a - X b) (X c - X b) w = det3 (X b - X a) (X c - X a) w := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have e2 : -det3 (X a - X b) v w = det3 (X b - X a) v w := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [e1, e2]
  exact h.imp_right fun h => ⟨h.1.symm.imp (congrArg ss12) (congrArg ss12), h.2⟩

/-- The mirror image of a passage for an odd displacement is a passage for the opposite one. -/
theorem Served.neg {X : Fin 7 → ℝ³} (hX : X ∈ Fam) {a b : ℝ³} (h : Served X (-oddD a b)) : Served X (oddD a b) := by
  obtain ⟨w, T, ω, τ, hw, h⟩ := h
  have hX' : ∀ j, (permMat ps12).toEuclideanLin (X j) = X (ss12 j) := by
    obtain ⟨p, q, r, s, l, rfl⟩ := hX
    exact fam_sym12 p q r s l
  have hs : ∀ j, ss12 (ss12 j) = j := by decide
  refine ⟨(permMat ps12).toEuclideanLin w, fun i => ![ss12 (T (ss12 i) 0), ss12 (T (ss12 i) 2), ss12 (T (ss12 i) 1)],
    -(permMat ps12).toEuclideanLin ω, (permMat ps12).toEuclideanLin τ, fun e => hw ?_, fun i => ?_⟩
  · have e' : ∀ k, (permMat ps12).toEuclideanLin w k = 0 := fun k => by rw [e]; rfl
    simp only [permMat_apply] at e'
    ext k
    fin_cases k
    · exact e' 0
    · exact e' 2
    · exact e' 1
  · have hv : openVel (permMat ps12) ss12 X (oddD a b) (-(permMat ps12).toEuclideanLin ω)
        ((permMat ps12).toEuclideanLin τ) i =
        (permMat ps12).toEuclideanLin (openVel (permMat ps12) ss12 X (-oddD a b) ω τ (ss12 i)) := by
      obtain ⟨p, q, r, s, l, rfl⟩ := hX
      ext k
      simp only [openVel, PiLp.sub_apply, PiLp.add_apply, permMat_apply]
      fin_cases i <;> fin_cases k <;> simp [ps12, ss12, oddD, fam, cross, permMat_apply] <;> ring
    rw [hv]
    obtain ⟨h0, h1, h2, h3⟩ := h (ss12 i)
    rw [hs] at h1 h2 h3
    refine ⟨?_, leftOf_mirror hX' h3, leftOf_mirror hX' h2, leftOf_mirror hX' h1⟩
    simp only [Matrix.cons_val]
    rw [← hX', ← hX', ← hX', ← map_sub, ← map_sub, det3_mirror]
    have e : ∀ x y z u : ℝ³, -det3 (z - x) (y - x) u = det3 (y - x) (z - x) u := by
      intro x y z u
      simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [e]
    exact h0

/-- If a tree passes the test, then every mirror-odd displacement opens every solid of the cube. -/
theorem oddServed_of_cubeOK {c : I3} {u : V6} {T : FTree} (h : cubeOK c u T = true) {t : Fin 3 → ℝ}
    (ht : ∀ i, |t i| ≤ 1) : OddServed ((member c).pt t) := by
  have main : ∀ x : Fin 6 → ℝ, x ≠ 0 → 0 ≤ u.form x → Served ((member c).pt t) (-oddD (velA x) (velB x)) := by
    intro x h0 hu
    obtain ⟨h1, h2⟩ := clip_spec (S := .rows []) trivial u
    exact Served.of_check h0 ht h h1 (h2 x (fun _ h => absurd h List.not_mem_nil) hu)
  have hX : (member c).pt t ∈ Fam := ⟨_, _, _, _, _, (member c).pt_eq t⟩
  intro a b hab
  let x : Fin 6 → ℝ := ![a 0, a 1, a 2, b 0, b 1, b 2]
  have ha : velA x = a := by ext k; fin_cases k <;> rfl
  have hb : velB x = b := by ext k; fin_cases k <;> rfl
  have ha' : velA (-x) = -a := by ext k; fin_cases k <;> rfl
  have hb' : velB (-x) = -b := by ext k; fin_cases k <;> rfl
  have hx : x ≠ 0 := by
    rintro e
    have e1 : velA (0 : Fin 6 → ℝ) = 0 := by ext k; fin_cases k <;> rfl
    have e2 : velB (0 : Fin 6 → ℝ) = 0 := by ext k; fin_cases k <;> rfl
    rw [e] at ha hb
    exact hab.elim (fun h => h (ha.symm.trans e1)) fun h => h (hb.symm.trans e2)
  rcases le_total 0 (u.form x) with hu | hu
  · exact Served.neg hX (by simpa only [ha, hb] using main x hx hu)
  · have := main (-x) (neg_ne_zero.mpr hx) (by rw [map_neg]; linarith)
    rw [ha', hb'] at this
    have e : -oddD (-a) (-b) = oddD a b := by
      funext j; ext k
      fin_cases j <;> fin_cases k <;> simp [oddD]
    rwa [e] at this

end NearSept.Cube
