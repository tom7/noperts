module

public import MinimalityExtra.SingularNoperts
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Curve selection

Let `s` be a semialgebraic set in `ℝ^σ` and `p` a point in its closure. Then there is a continuous curve
`γ : [0, 1] → ℝ^σ` with `γ 0 = p` and `γ t ∈ s` for `0 < t ≤ 1` (`IsSemialgebraic.exists_curve`).

The proof works for the definable sets of any o-minimal expansion of the real field (`OMinimal`).

* **Definable choice** (`Dfn.exists_choice`). A nonempty definable set `A` of real numbers has a definable point: keep
  the points `y` of `A` with `y² ≤ z² + 1` for all `z` in `A`, take the leftmost interval of what is left, and take its
  midpoint. Coordinate by coordinate this gives a definable function `g` with `P x (g x)` for all `x` with `∃ y, P x y`.
* **A definable function `g : ℝ → ℝ` is continuous except at finitely many points** (`finite_not_continuousAt`). Let
  `V c` be the set of the `t` with `g t < c` which are limits of points `s` with `c < g s`. No point of `V c` is an
  interior point of `V c`, so `V c` is contained in its frontier, which is finite. So the union of the `V c` over the
  rational numbers `c` is countable. It is definable, so it is finite. The same holds for `-g`.
* For `t > 0` choose a point `g t` of `s` whose coordinates differ from those of `p` by less than `t`.
-/

@[expose] public section

open scoped Topology
open Set

namespace MinimalityExtra

/-- A tame family that is closed under preimages by linear maps and whose members in `ℝ^1` have finite frontiers. The
definable sets of an o-minimal expansion of the real field have these properties, in particular the semialgebraic
sets. -/
structure OMinimal (S : ∀ m : ℕ, Set (Fin m → ℝ) → Prop) : Prop extends TameFamily S where
  preimage : ∀ {k m} (A : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {s : Set (Fin m → ℝ)}, S m s → S k {x | A x ∈ s}
  frontier_finite : ∀ {T : Set ℝ}, S 1 {x | x 0 ∈ T} → (frontier T).Finite

namespace SingularNoperts

theorem isSemialgebraic_preimage_linear {k : ℕ} {σ : Type} {s : Set (σ → ℝ)} (hs : IsSemialgebraic s)
    (A : (Fin k → ℝ) →ₗ[ℝ] (σ → ℝ)) : IsSemialgebraic {x | A x ∈ s} := by
  have h : ∀ i, ∃ q : MvPolynomial (Fin k) ℝ, ∀ x, A x i = MvPolynomial.eval x q := fun i =>
    (Poly.lin ((LinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i).comp A).isLinear).exists_mvPolynomial (.refl ℝ _)
  choose q hq using h
  have e : ∀ x, A x = fun i => MvPolynomial.eval x (q i) := fun x => funext fun i => hq i x
  simpa only [e] using hs.preimage q

/-- The semialgebraic sets are an o-minimal family. -/
theorem oMinimal_isSemialgebraic : OMinimal fun m => IsSemialgebraic (σ := Fin m) where
  toTameFamily := tameFamily_isSemialgebraic
  preimage A _ hs := isSemialgebraic_preimage_linear hs A
  frontier_finite {T} hT := by
    obtain ⟨F, hF, h⟩ := hT.finite_breaks
    refine hF.subset fun t ht => ?_
    by_contra htF
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl t htF
    have key : ∀ s ∈ Metric.ball t e, (t ∈ T ↔ s ∈ T) := fun s hs => h t s fun c hcF hcu => by
      rw [Real.ball_eq_Ioo] at hball hs
      exact hball (ordConnected_Ioo.uIcc_subset (by constructor <;> linarith) hs hcu) hcF
    have hb := Metric.ball_mem_nhds t he
    by_cases htT : t ∈ T
    · exact ht.2 (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hb fun s hs => (key s hs).1 htT))
    · obtain ⟨s, hs, hsT⟩ := mem_closure_iff_nhds.1 ht.1 _ hb
      exact htT ((key s hs).2 hsT)

variable {S : ∀ m : ℕ, Set (Fin m → ℝ) → Prop}
variable {E F W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup W] [Module ℝ W]

namespace Dfn

/-- The preimage of a definable set under a linear map is definable. -/
theorem comap [Module.Finite ℝ E] (hS : OMinimal S) {P : E → Prop} (hP : Dfn S P) {l : F → E} (hl : IsLinearMap ℝ l) :
    Dfn S fun x => P (l x) := by
  intro m e
  let b := (Module.finBasis ℝ E).equivFun
  have := hS.preimage (b.toLinearMap ∘ₗ hl.mk' ∘ₗ e.toLinearMap) (hP _ b.symm)
  simpa using this

/-- Equations between vectors are definable. -/
theorem eq_vec [Module.Finite ℝ F] (hS : TameFamily S) {f g : E → F} (hf : ∀ φ : F →ₗ[ℝ] ℝ, Poly fun x => φ (f x))
    (hg : ∀ φ : F →ₗ[ℝ] ℝ, Poly fun x => φ (g x)) : Dfn S fun x => f x = g x := by
  let b := (Module.finBasis ℝ F).equivFun
  refine (all_fin hS fun i => eq hS (hf (LinearMap.proj i ∘ₗ b.toLinearMap))
    (hg (LinearMap.proj i ∘ₗ b.toLinearMap))).congr fun x => ?_
  rw [← b.injective.eq_iff, funext_iff]
  rfl

/-- The sections of a definable set are definable. -/
theorem slice [Module.Finite ℝ E] [Module.Finite ℝ F] (hS : OMinimal S) {P : E → F → Prop}
    (hP : Dfn S fun z : E × F => P z.1 z.2) (x : E) : Dfn S (P x) := by
  have h : Dfn S fun y : F => ∃ x' : E, x' = x ∧ P x' y := by
    refine ex hS.toTameFamily (.and hS.toTameFamily (eq_vec hS.toTameFamily (fun φ => ?_) fun φ => .const _)
      (hP.comap hS (l := fun z : F × E => (z.2, z.1)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩))
    exact .lin (φ ∘ₗ LinearMap.snd ℝ F E).isLinear
  exact h.congr fun y => by simp

theorem frontier_finite (hS : OMinimal S) {T : Set ℝ} (hT : Dfn S fun t => t ∈ T) : (frontier T).Finite :=
  hS.frontier_finite (hT 1 (LinearEquiv.funUnique (Fin 1) ℝ ℝ))

/-- `v w ∈ A (u w)` is definable for a definable family of sets `A` and linear `u`, `v`. -/
theorem mem [Module.Finite ℝ E] (hS : OMinimal S) {A : E → Set ℝ} (hA : Dfn S fun z : E × ℝ => z.2 ∈ A z.1)
    {u : W → E} {v : W → ℝ} (hu : IsLinearMap ℝ u) (hv : IsLinearMap ℝ v) : Dfn S fun w => v w ∈ A (u w) :=
  hA.comap hS (l := fun w => (u w, v w)) ⟨fun x y => Prod.ext (hu.map_add x y) (hv.map_add x y),
    fun c x => Prod.ext (hu.map_smul c x) (hv.map_smul c x)⟩

end Dfn

/-! ## Definable choice -/

/-- The points of `A` that are almost as close to `0` as possible. -/
def small (A : Set ℝ) : Set ℝ := {y | y ∈ A ∧ ∀ z, z ∈ A → y ^ 2 ≤ z ^ 2 + 1}

/-- The leftmost interval of `A`. -/
def leftmost (A : Set ℝ) : Set ℝ := {y | y ∈ A ∧ ∀ z, z ∈ A → ∀ w, z ≤ w → w ≤ y → w ∈ A}

/-- The midpoint of the leftmost interval of `small A`. -/
noncomputable def pick (A : Set ℝ) : ℝ := (sInf (leftmost (small A)) + sSup (leftmost (small A))) / 2

theorem small_nonempty {A : Set ℝ} (hA : A.Nonempty) : (small A).Nonempty := by
  have hb : BddBelow ((fun y => y ^ 2) '' A) := ⟨0, by rintro _ ⟨y, -, rfl⟩; positivity⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hA.image fun y => y ^ 2) (lt_add_one _)
  exact ⟨y, hy, fun z hz => h.le.trans (by gcongr; exact csInf_le hb ⟨z, hz, rfl⟩)⟩

theorem small_bounded (A : Set ℝ) : ∃ r, ∀ y ∈ small A, -r ≤ y ∧ y ≤ r := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨0, fun y hy => absurd hy.1 (by simp)⟩
  · refine ⟨z ^ 2 + 1, fun y hy => ?_⟩
    have := hy.2 z hz
    constructor <;> nlinarith [sq_nonneg (y + 1), sq_nonneg (y - 1), sq_nonneg z, sq_nonneg y]

/-- A preconnected set that meets `T` and its complement contains a point of the frontier of `T`. -/
theorem exists_frontier_of_preconnected {X : Type*} [TopologicalSpace X] {s T : Set X} (hs : IsPreconnected s)
    (h : (s ∩ T).Nonempty) (h' : (s ∩ Tᶜ).Nonempty) : (s ∩ frontier T).Nonempty := by
  by_contra hf
  have hn : ∀ x ∈ s, x ∉ frontier T := fun x hx hx' => hf ⟨x, hx, hx'⟩
  have h1 : ∀ x ∈ s, x ∈ T → x ∈ interior T := fun x hx hxT => by
    by_contra hi
    exact hn x hx ⟨subset_closure hxT, hi⟩
  have h2 : ∀ x ∈ s, x ∉ T → x ∈ interior Tᶜ := fun x hx hxT => by
    by_contra hi
    exact hn x hx (frontier_compl T ▸ ⟨subset_closure hxT, hi⟩)
  obtain ⟨x, hx, hxT⟩ := h
  obtain ⟨y, hy, hyT⟩ := h'
  obtain ⟨z, -, hz, hz'⟩ := hs _ _ isOpen_interior isOpen_interior
    (fun z hz => (em (z ∈ T)).imp (h1 z hz) (h2 z hz)) ⟨x, hx, h1 x hx hxT⟩ ⟨y, hy, h2 y hy hyT⟩
  exact interior_subset hz' (interior_subset hz)

/-- Next to each point, a set with finite frontier contains all points on the right or none. -/
theorem eventually_or {T : Set ℝ} (hT : (frontier T).Finite) (a : ℝ) :
    (∀ᶠ t in 𝓝[>] a, t ∈ T) ∨ ∀ᶠ t in 𝓝[>] a, t ∉ T := by
  have h1 : (frontier T \ {a})ᶜ ∈ 𝓝[>] a :=
    mem_nhdsWithin_of_mem_nhds ((hT.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hI : Ioo a u ∈ 𝓝[>] a := Ioo_mem_nhdsGT hu
  by_cases h2 : (Ioo a u ∩ T).Nonempty
  · left
    filter_upwards [hI] with t ht
    by_contra htT
    obtain ⟨c, hc, hcf⟩ := exists_frontier_of_preconnected isPreconnected_Ioo h2 ⟨t, ht, htT⟩
    exact h hc ⟨hcf, hc.1.ne'⟩
  · right
    filter_upwards [hI] with t ht htT
    exact h2 ⟨t, ht, htT⟩

theorem leftmost_nonempty {A : Set ℝ} (hA : A.Nonempty) (hb : BddBelow A) (hf : (frontier A).Finite) :
    (leftmost A).Nonempty := by
  have hle : ∀ z ∈ A, sInf A ≤ z := fun z hz => csInf_le hb hz
  by_cases ha : sInf A ∈ A
  · exact ⟨_, ha, fun z hz w hzw hw => (le_antisymm hw ((hle z hz).trans hzw)) ▸ ha⟩
  have hlt : ∀ z ∈ A, sInf A < z := fun z hz => lt_of_le_of_ne (hle z hz) fun h => ha (h ▸ hz)
  rcases eventually_or hf (sInf A) with h | h
  · obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    have hu : sInf A < u := hu
    refine ⟨(sInf A + u) / 2, h ⟨by linarith, by linarith⟩, fun z hz w hzw hw => h ⟨(hlt z hz).trans_le hzw, ?_⟩⟩
    linarith
  · obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    obtain ⟨z, hz, hzu⟩ := exists_lt_of_csInf_lt hA hu
    exact absurd hz (h ⟨hlt z hz, hzu⟩)

theorem pick_mem {A : Set ℝ} (hA : A.Nonempty) (hf : (frontier (small A)).Finite) : pick A ∈ A := by
  obtain ⟨r, hr⟩ := small_bounded A
  obtain ⟨y, hy⟩ := leftmost_nonempty (small_nonempty hA) ⟨-r, fun y hy => (hr y hy).1⟩ hf
  have hbb : BddBelow (leftmost (small A)) := ⟨-r, fun y hy => (hr y hy.1).1⟩
  have hba : BddAbove (leftmost (small A)) := ⟨r, fun y hy => (hr y hy.1).2⟩
  have h1 := csInf_le hbb hy
  have h2 := le_csSup hba hy
  rcases (h1.trans h2).eq_or_lt with h | h
  · have : pick A = y := by rw [pick]; linarith
    exact this ▸ hy.1.1
  · obtain ⟨a, ha, ha'⟩ := exists_lt_of_csInf_lt ⟨y, hy⟩
      (show sInf (leftmost (small A)) < pick A by rw [pick]; linarith)
    obtain ⟨b, hb, hb'⟩ := exists_lt_of_lt_csSup ⟨y, hy⟩
      (show pick A < sSup (leftmost (small A)) by rw [pick]; linarith)
    exact (hb.2 a ha.1 _ ha'.le hb'.le).1

/-- The definition of `pick A` as a formula. -/
theorem eq_pick_iff (A : Set ℝ) (y : ℝ) : y = pick A ↔ ((¬ ∃ z, z ∈ leftmost (small A)) ∧ y = 0) ∨
    ∃ a, ∃ b, ((∀ z, z ∈ leftmost (small A) → a ≤ z) ∧ ∀ c, (∀ z, z ∈ leftmost (small A) → c ≤ z) → c ≤ a) ∧
      ((∀ z, z ∈ leftmost (small A) → z ≤ b) ∧ ∀ c, (∀ z, z ∈ leftmost (small A) → z ≤ c) → b ≤ c) ∧ 2 * y = a + b := by
  obtain ⟨r, hr⟩ := small_bounded A
  by_cases h : (leftmost (small A)).Nonempty
  · have h1 := isGLB_csInf h ⟨-r, fun y hy => (hr y hy.1).1⟩
    have h2 := isLUB_csSup h ⟨r, fun y hy => (hr y hy.1).2⟩
    constructor
    · intro hy
      exact Or.inr ⟨_, _, ⟨fun z hz => h1.1 hz, fun c hc => h1.2 fun z hz => hc z hz⟩,
        ⟨fun z hz => h2.1 hz, fun c hc => h2.2 fun z hz => hc z hz⟩, by rw [hy, pick]; ring⟩
    · rintro (⟨h0, -⟩ | ⟨a, b, ⟨ha, ha'⟩, ⟨hb, hb'⟩, hy⟩)
      · exact absurd h h0
      · have e1 := h1.unique (show IsGLB _ a from ⟨fun z hz => ha z hz, fun c hc => ha' c fun z hz => hc hz⟩)
        have e2 := h2.unique (show IsLUB _ b from ⟨fun z hz => hb z hz, fun c hc => hb' c fun z hz => hc hz⟩)
        rw [pick, e1, e2]
        linarith
  · have h0 : pick A = 0 := by rw [pick, not_nonempty_iff_eq_empty.1 h]; simp
    rw [h0]
    refine ⟨fun hy => Or.inl ⟨h, hy⟩, ?_⟩
    rintro (⟨-, hy⟩ | ⟨a, b, ⟨-, ha⟩, -⟩)
    · exact hy
    · exact absurd (ha (a + 1) fun z hz => absurd ⟨z, hz⟩ h) (by linarith)

section

variable [Module.Finite ℝ E]

theorem dfn_small (hS : OMinimal S) {A : E → Set ℝ} (hA : Dfn S fun z : E × ℝ => z.2 ∈ A z.1) :
    Dfn S fun z : E × ℝ => z.2 ∈ small (A z.1) := by
  have hT := hS.toTameFamily
  refine .and hT hA (Dfn.all hT (.imp hT (hA.mem hS ?_ ?_) (.le hT (.pow (.lin ?_) 2) (.add (.pow (.lin ?_) 2) (.const 1)))))
  all_goals exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem dfn_leftmost (hS : OMinimal S) {A : E → Set ℝ} (hA : Dfn S fun z : E × ℝ => z.2 ∈ A z.1) :
    Dfn S fun z : E × ℝ => z.2 ∈ leftmost (A z.1) := by
  have hT := hS.toTameFamily
  refine .and hT hA (Dfn.all hT (.imp hT (hA.mem hS ?_ ?_) (Dfn.all hT (.imp hT (.le hT (.lin ?_) (.lin ?_))
    (.imp hT (.le hT (.lin ?_) (.lin ?_)) (hA.mem hS ?_ ?_))))))
  all_goals exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem dfn_pick (hS : OMinimal S) {A : E → Set ℝ} (hA : Dfn S fun z : E × ℝ => z.2 ∈ A z.1) :
    Dfn S fun z : E × ℝ => z.2 = pick (A z.1) := by
  have hT := hS.toTameFamily
  have h := dfn_leftmost hS (A := fun x => small (A x)) (dfn_small hS hA)
  refine Dfn.congr ?_ fun z => eq_pick_iff _ _
  refine .or hT (.and hT (.not hT (Dfn.ex hT (h.mem hS (A := fun x => leftmost (small (A x))) ?_ ?_))) (.eq hT (.lin ?_) (.const 0)))
    (Dfn.ex hT (Dfn.ex hT (.and hT (.and hT (Dfn.all hT (.imp hT (h.mem hS (A := fun x => leftmost (small (A x))) ?_ ?_) (.le hT (.lin ?_) (.lin ?_))))
      (Dfn.all hT (.imp hT (Dfn.all hT (.imp hT (h.mem hS (A := fun x => leftmost (small (A x))) ?_ ?_) (.le hT (.lin ?_) (.lin ?_)))) (.le hT (.lin ?_) (.lin ?_)))))
      (.and hT (.and hT (Dfn.all hT (.imp hT (h.mem hS (A := fun x => leftmost (small (A x))) ?_ ?_) (.le hT (.lin ?_) (.lin ?_))))
      (Dfn.all hT (.imp hT (Dfn.all hT (.imp hT (h.mem hS (A := fun x => leftmost (small (A x))) ?_ ?_) (.le hT (.lin ?_) (.lin ?_)))) (.le hT (.lin ?_) (.lin ?_)))))
      (.eq hT (.mul (.const 2) (.lin ?_)) (.add (.lin ?_) (.lin ?_)))))))
  all_goals exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem exists_choice_real (hS : OMinimal S) {P : E → ℝ → Prop} (hP : Dfn S fun z : E × ℝ => P z.1 z.2) :
    ∃ g : E → ℝ, (Dfn S fun z : E × ℝ => z.2 = g z.1) ∧ ∀ x, (∃ y, P x y) → P x (g x) := by
  have hA : Dfn S fun z : E × ℝ => z.2 ∈ {y | P z.1 y} := hP
  exact ⟨fun x => pick {y | P x y}, dfn_pick hS (A := fun x => {y | P x y}) hA, fun x hx =>
    pick_mem (A := {y | P x y}) hx (Dfn.frontier_finite hS (Dfn.slice hS
      (P := fun x y => y ∈ small {y | P x y}) (dfn_small hS (A := fun x => {y | P x y}) hA) x))⟩

theorem exists_choice_pi (hS : OMinimal S) (k : ℕ) : ∀ {P : E → (Fin k → ℝ) → Prop},
    (Dfn S fun z : E × (Fin k → ℝ) => P z.1 z.2) →
      ∃ g : E → Fin k → ℝ, (Dfn S fun z : E × (Fin k → ℝ) => z.2 = g z.1) ∧ ∀ x, (∃ y, P x y) → P x (g x) := by
  have hT := hS.toTameFamily
  induction k with
  | zero =>
    intro P hP
    refine ⟨fun _ => 0, (Dfn.lt hT (.const 0) (.const 1)).congr fun z => ?_, fun x ⟨y, hy⟩ => ?_⟩
    · simp [Subsingleton.elim z.2 0]
    · rwa [Subsingleton.elim y 0] at hy
  | succ k ih =>
    intro P hP
    have hc : IsLinearMap ℝ fun w : (E × ℝ) × (Fin k → ℝ) => (w.1.1, (Fin.cons w.1.2 w.2 : Fin (k + 1) → ℝ)) :=
      (Dfn.assocEquiv E k).toLinearMap.isLinear
    have hc' : IsLinearMap ℝ fun w : (E × (Fin k → ℝ)) × ℝ => (w.1.1, (Fin.cons w.2 w.1.2 : Fin (k + 1) → ℝ)) :=
      ((Dfn.assocEquiv E k).toLinearMap ∘ₗ (IsLinearMap.mk'
        (fun w : (E × (Fin k → ℝ)) × ℝ => ((w.1.1, w.2), w.1.2)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)).isLinear
    obtain ⟨g, hg, hgP⟩ := exists_choice_real hS (P := fun x t => ∃ y : Fin k → ℝ, P x (Fin.cons t y))
      (Dfn.ex hT (hP.comap hS hc))
    obtain ⟨f, hf, hfP⟩ := ih (P := fun x y => P x (Fin.cons (g x) y)) (by
      have h : Dfn S fun z : E × (Fin k → ℝ) => ∃ t : ℝ, t = g z.1 ∧ P z.1 (Fin.cons t z.2) :=
        Dfn.ex hT (.and hT (hg.comap hS (l := fun w : (E × (Fin k → ℝ)) × ℝ => (w.1.1, w.2))
          ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (hP.comap hS hc'))
      exact h.congr fun z => by simp)
    refine ⟨fun x => Fin.cons (g x) (f x), ?_, fun x ⟨y, hy⟩ => hfP x (hgP x ⟨y 0, Fin.tail y, by simpa using hy⟩)⟩
    refine (Dfn.and hT (hg.comap hS (l := fun z : E × (Fin (k + 1) → ℝ) => (z.1, z.2 0)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
      (hf.comap hS (l := fun z : E × (Fin (k + 1) → ℝ) => (z.1, Fin.tail z.2))
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩)).congr fun z => ?_
    constructor
    · intro h; rw [h]; simp
    · rintro ⟨h1, h2⟩
      change z.2 = Fin.cons (g z.1) (f z.1)
      rw [← h1, ← h2, Fin.cons_self_tail]

/-- **Definable choice.** If `P` is definable, there is a function `g` with definable graph such that `P x (g x)` holds
for all `x` for which there is a `y` with `P x y`. -/
theorem Dfn.exists_choice [Module.Finite ℝ F] (hS : OMinimal S) {P : E → F → Prop}
    (hP : Dfn S fun z : E × F => P z.1 z.2) :
    ∃ g : E → F, (Dfn S fun z : E × F => z.2 = g z.1) ∧ ∀ x, (∃ y, P x y) → P x (g x) := by
  let b := (Module.finBasis ℝ F).equivFun
  obtain ⟨g, hg, h⟩ := exists_choice_pi hS _ (P := fun x y => P x (b.symm y))
    (hP.comap hS (LinearMap.prodMap (LinearMap.id (R := ℝ) (M := E)) b.symm.toLinearMap).isLinear)
  refine ⟨fun x => b.symm (g x), (hg.comap hS
    (LinearMap.prodMap (LinearMap.id (R := ℝ) (M := E)) b.toLinearMap).isLinear).congr fun z => ?_,
    fun x ⟨y, hy⟩ => h x ⟨b y, by simpa using hy⟩⟩
  exact b.eq_symm_apply

end

/-! ## Definable functions of one variable are continuous except at finitely many points -/

/-- The points at which `g` is not upper semicontinuous. -/
def Jump (g : ℝ → ℝ) (c t : ℝ) : Prop := g t < c ∧ ∀ δ : ℝ, 0 < δ → ∃ s, (s - t) ^ 2 < δ ∧ c < g s

theorem dfn_jump (hS : OMinimal S) {g : ℝ → ℝ} (hg : Dfn S fun z : ℝ × ℝ => z.2 = g z.1) :
    Dfn S fun z : ℝ × ℝ => Jump g z.2 z.1 := by
  have hT := hS.toTameFamily
  have h1 : Dfn S fun z : ℝ × ℝ => z.2 ∈ {y | g z.1 < y} := by
    have h : Dfn S fun z : ℝ × ℝ => ∃ y : ℝ, y = g z.1 ∧ y < z.2 :=
      Dfn.ex hT (.and hT (hg.comap hS (l := fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
        (.lt hT (.lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (.lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩)))
    exact h.congr fun z => by simp
  have h2 : Dfn S fun z : ℝ × ℝ => z.2 ∈ {y | y < g z.1} := by
    have h : Dfn S fun z : ℝ × ℝ => ∃ y : ℝ, y = g z.1 ∧ z.2 < y :=
      Dfn.ex hT (.and hT (hg.comap hS (l := fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
        (.lt hT (.lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (.lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩)))
    exact h.congr fun z => by simp
  refine .and hT h1 (Dfn.all hT (.imp hT (.lt hT (.const 0) (.lin ?_)) (Dfn.ex hT (.and hT
    (.lt hT (.pow (.sub (.lin ?_) (.lin ?_)) 2) (.lin ?_)) (h2.mem hS (A := fun t => {y | y < g t}) (u := fun w : ((ℝ × ℝ) × ℝ) × ℝ => w.2) (v := fun w => w.1.1.2) ?_ ?_)))))
  all_goals exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- No interior point of `{t | Jump g c t}` belongs to it. -/
theorem jump_subset_frontier (g : ℝ → ℝ) (c : ℝ) : {t | Jump g c t} ⊆ frontier {t | Jump g c t} := by
  refine fun t ht => ⟨subset_closure ht, fun hi => ?_⟩
  obtain ⟨e, he, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
  obtain ⟨s, hs, hcs⟩ := ht.2 (e ^ 2) (by positivity)
  exact lt_asymm hcs (hb (Metric.mem_ball.2 (Real.dist_eq s t ▸ abs_lt_of_sq_lt_sq hs he.le))).1

theorem finite_jumps (hS : OMinimal S) {g : ℝ → ℝ} (hg : Dfn S fun z : ℝ × ℝ => z.2 = g z.1) :
    {t | ∃ c, Jump g c t}.Finite := by
  have hj := dfn_jump hS hg
  refine finite_of_dfn hS.toTameFamily (Dfn.ex_real hS.toTameFamily hj) ?_
  have hc : (⋃ c : ℚ, {t | Jump g c t}).Countable := countable_iUnion fun c =>
    ((Dfn.frontier_finite hS (T := {t | Jump g c t}) (Dfn.slice hS (P := fun c t => Jump g c t)
      (hj.comap hS (l := fun z : ℝ × ℝ => (z.2, z.1)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩) c)).subset
        (jump_subset_frontier g c)).countable
  refine hc.mono ?_
  rintro t ⟨c, h1, h2⟩
  obtain ⟨q, hq, hqc⟩ := exists_rat_btwn h1
  refine mem_iUnion.2 ⟨q, hq, fun δ hδ => ?_⟩
  obtain ⟨s, hs, hcs⟩ := h2 δ hδ
  exact ⟨s, hs, hqc.trans hcs⟩

theorem eventually_lt_of_no_jump {g : ℝ → ℝ} {t : ℝ} (h : ¬ ∃ c, Jump g c t) {c : ℝ} (hc : g t < c) :
    ∀ᶠ s in 𝓝 t, g s < c := by
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  have h1 : ¬ Jump g d t := fun hj => h ⟨d, hj⟩
  simp only [Jump, hd, true_and, not_forall, not_exists, not_and, not_lt] at h1
  obtain ⟨δ, hδ, h1⟩ := h1
  have h2 : ∀ᶠ s in 𝓝 t, (s - t) ^ 2 < δ := by
    have : Continuous fun s : ℝ => (s - t) ^ 2 := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [h2] with s hs using (h1 s hs).trans_lt hdc

/-- **A definable function of one variable is continuous except at finitely many points.** -/
theorem finite_not_continuousAt (hS : OMinimal S) {g : ℝ → ℝ} (hg : Dfn S fun z : ℝ × ℝ => z.2 = g z.1) :
    {t | ¬ ContinuousAt g t}.Finite := by
  have hg' : Dfn S fun z : ℝ × ℝ => z.2 = -g z.1 :=
    (hg.comap hS (l := fun z : ℝ × ℝ => (z.1, -z.2))
      (LinearMap.prodMap (LinearMap.id (R := ℝ) (M := ℝ)) (-LinearMap.id)).isLinear).congr fun z => neg_eq_iff_eq_neg.symm
  refine ((finite_jumps hS hg).union (finite_jumps hS (g := fun t => -g t) hg')).subset fun t ht => ?_
  by_contra h
  rw [mem_union, not_or] at h
  refine ht (tendsto_order.2 ⟨fun c hc => ?_, fun c hc => eventually_lt_of_no_jump h.1 hc⟩)
  filter_upwards [eventually_lt_of_no_jump h.2 (neg_lt_neg hc)] with s hs using neg_lt_neg_iff.1 hs

/-! ## Curve selection -/

/-- **Curve selection.** From each point `p` in the closure of a definable set, a continuous curve goes into the set. -/
theorem Dfn.exists_curve [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [Module.Finite ℝ E] (hS : OMinimal S) {P : E → Prop} (hP : Dfn S P) {p : E} (hp : p ∈ closure {x | P x}) :
    ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧ ∀ t ∈ Ioc (0 : ℝ) 1, P (γ t) := by
  have hT := hS.toTameFamily
  let φ := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hφ : ∀ i, IsLinearMap ℝ fun y => φ y i := fun i =>
    ((LinearMap.proj i).comp (Module.finBasis ℝ E).equivFun.toLinearMap).isLinear
  obtain ⟨g, hg, hgP⟩ := Dfn.exists_choice hS (P := fun (t : ℝ) (y : E) => P y ∧ ∀ i, (φ y i - φ p i) ^ 2 < t ^ 2) (by
    refine .and hT (hP.comap hS ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (.all_fin hT fun i =>
      .lt hT (.pow (.sub ((Poly.lin (hφ i)).comp (LinearMap.snd ℝ ℝ E)) (.const _)) 2) (.pow (.lin ?_) 2))
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
  -- the points `g t`
  have hgP : ∀ t : ℝ, 0 < t → P (g t) ∧ ∀ i, (φ (g t) i - φ p i) ^ 2 < t ^ 2 := by
    intro t ht
    have h1 : ∀ᶠ y in 𝓝 p, ∀ i, (φ y i - φ p i) ^ 2 < t ^ 2 := by
      rw [Filter.eventually_all]
      intro i
      have : Continuous fun y => (φ y i - φ p i) ^ 2 :=
        (((continuous_apply i).comp φ.continuous).sub continuous_const).pow 2
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using pow_pos ht 2)
    obtain ⟨y, hy, hyP⟩ := mem_closure_iff_nhds.1 hp _ h1
    exact hgP t ⟨y, hyP, hy⟩
  have hfin : ∀ i, {t | ¬ ContinuousAt (fun t => φ (g t) i) t}.Finite := by
    intro i
    refine finite_not_continuousAt hS ?_
    have h : Dfn S fun z : ℝ × ℝ => ∃ y : E, y = g z.1 ∧ z.2 = φ y i := by
      refine Dfn.ex hT (.and hT (hg.comap hS (l := fun w : (ℝ × ℝ) × E => (w.1.1, w.2)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
        (.eq hT (.lin ?_) ((Poly.lin (hφ i)).comp (LinearMap.snd ℝ (ℝ × ℝ) E))))
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact h.congr fun z => by simp
  -- no bad points in `(0, u]`
  have hB : ((⋃ i, {t | ¬ ContinuousAt (fun t => φ (g t) i) t}) \ {0})ᶜ ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (((finite_iUnion hfin).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨u, hu, hB⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hB
  have hu : 0 < u := hu
  have hcont : ∀ t ∈ Ioc 0 u, ∀ i, ContinuousAt (fun t => φ (g t) i) t := by
    intro t ht i
    by_contra h
    exact hB ht ⟨mem_iUnion.2 ⟨i, h⟩, ht.1.ne'⟩
  let γ : ℝ → E := fun t => if 0 < t then g (u * t) else p
  have hγ : ∀ t, 0 < t → γ t = g (u * t) := fun t ht => ite_eq_left ht
  have hγ0 : γ 0 = p := ite_eq_right (lt_irrefl _)
  refine ⟨γ, ?_, hγ0, fun t ht => by rw [hγ t ht.1]; exact (hgP _ (mul_pos hu ht.1)).1⟩
  suffices h : ∀ i, ContinuousOn (fun t => φ (γ t) i) (Icc 0 1) by
    have := φ.symm.continuous.comp_continuousOn (continuousOn_pi.2 h)
    simpa [Function.comp_def] using this
  intro i t ht
  refine ContinuousAt.continuousWithinAt ?_
  rcases ht.1.eq_or_lt with rfl | h0
  · have hb : ∀ t, |φ (γ t) i - φ p i| ≤ u * |t| := by
      intro t
      by_cases h : 0 < t
      · rw [hγ t h, abs_of_pos h]
        exact (abs_lt_of_sq_lt_sq ((hgP _ (mul_pos hu h)).2 i) (mul_pos hu h).le).le
      · rw [show γ t = p from ite_eq_right h, sub_self, abs_zero]
        positivity
    rw [ContinuousAt, hγ0, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun t => (Real.dist_eq _ _).trans_le (hb t)) ?_
    have : Continuous fun t : ℝ => u * |t| := by fun_prop
    simpa using this.tendsto 0
  · have h1 : ContinuousAt (fun t => φ (g (u * t)) i) t :=
      ContinuousAt.comp (g := fun t => φ (g t) i) (f := fun t => u * t)
        (hcont _ ⟨mul_pos hu h0, by nlinarith [ht.2]⟩ i) (by fun_prop)
    refine h1.congr ?_
    filter_upwards [lt_mem_nhds h0] with s hs
    rw [hγ s hs]

end SingularNoperts

open SingularNoperts

/-- **Curve selection** for semialgebraic sets: from each point `p` in the closure of a semialgebraic set `s`, a
continuous curve goes into `s`. -/
theorem _root_.IsSemialgebraic.exists_curve {σ : Type} [Finite σ] {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) {p : σ → ℝ}
    (hp : p ∈ closure s) :
    ∃ γ : ℝ → σ → ℝ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧ ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∈ s :=
  Dfn.exists_curve oMinimal_isSemialgebraic (P := fun x => x ∈ s)
    (fun _ e => isSemialgebraic_preimage_linear hs e.toLinearMap) hp

/-- An instance: `0` is in the closure of `{x | 0 < x}`. -/
example : ∃ γ : ℝ → Fin 1 → ℝ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = 0 ∧ ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∈
    {x : Fin 1 → ℝ | 0 < MvPolynomial.eval x (.X 0 : MvPolynomial (Fin 1) ℝ)} := by
  refine (IsSemialgebraic.pos _).exists_curve (mem_closure_iff_seq_limit.2
    ⟨fun n _ => 1 / ((n : ℝ) + 1), fun n => ?_, tendsto_pi_nhds.2 fun _ => tendsto_one_div_add_atTop_nhds_zero_nat⟩)
  simp only [mem_ofPred_eq, MvPolynomial.eval_X]
  positivity

end MinimalityExtra
