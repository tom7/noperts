module

public import Minimality.Type29CapSplitTies
public import Minimality.Type29CapSplitSamples

@[expose] public section

open Finset Filter
open scoped RealInnerProductSpace Topology

namespace Minimality.H29

/-- Strict one-sided sign of a linear form on the arc from u to v.
The slope equals the second endpoint value when the first value is zero. -/
def CapLexPos (a b : ℝ) : Prop := 0 < a ∨ (a = 0 ∧ 0 < b)

theorem CapLexPos.eventually {a b : ℝ} (h : CapLexPos a b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a + t*(b-a) := by
  rcases h with h | ⟨rfl,h⟩
  · exact Split.HEL.ev_pos_of_cont (g := fun t : ℝ => a+t*(b-a)) (by fun_prop) (by simpa)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using mul_pos ht h

private theorem capLexDet_ev (P E u v : ℝ³)
    (h : CapLexPos (Split.det3 P E u) (Split.det3 P E v)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Split.det3 P E (capArcView u v t) := by
  simpa only [capArcView_det] using h.eventually

private theorem capLexInner (D u v : ℝ³) (t : ℝ) :
    ⟪D,capArcView u v t⟫ = ⟪D,u⟫+t*(⟪D,v⟫-⟪D,u⟫) := by
  simp only [capArcView,inner_add_right,real_inner_smul_right]
  ring

/-- One-sided triangle orientation. -/
def CapLexDet (P E u v : ℝ³) : Prop :=
  CapLexPos (Split.det3 P E u) (Split.det3 P E v)

/-- A fixed inward motion, or a hiding triangle, verified by one-sided
determinant signs at the start of an arc. -/
def CapLexTilt (V : Finset ℝ³) (u v ω τ x : ℝ³) : Prop :=
  (∃ a ∈ V, ∃ b ∈ V,
    CapLexDet (b - x) (a - x) u v ∧
    CapLexDet (b - x) (cross ω x + τ) u v ∧
    CapLexDet (x - a) (cross ω x + τ) u v) ∨
  (∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V,
    CapLexDet (b - a) (c - a) u v ∧
    CapLexDet (b - a) (x - a) u v ∧
    CapLexDet (c - b) (x - b) u v ∧
    CapLexDet (a - c) (x - c) u v)

theorem CapLexTilt.eventually {V : Finset ℝ³} {u v ω τ x : ℝ³}
    (h : CapLexTilt V u v ω τ x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Split.TiltCert V (capArcView u v t) ω τ x := by
  rcases h with ⟨a, ha, b, hb, h₁, h₂, h₃⟩ | ⟨a, ha, b, hb, c, hc, h₁, h₂, h₃, h₄⟩
  · filter_upwards [capLexDet_ev _ _ _ _ h₁, capLexDet_ev _ _ _ _ h₂,
      capLexDet_ev _ _ _ _ h₃] with t ht₁ ht₂ ht₃
    exact Or.inl ⟨a, ha, b, hb, ht₁, ht₂, ht₃⟩
  · filter_upwards [capLexDet_ev _ _ _ _ h₁, capLexDet_ev _ _ _ _ h₂,
      capLexDet_ev _ _ _ _ h₃, capLexDet_ev _ _ _ _ h₄] with t ht₁ ht₂ ht₃ ht₄
    exact Or.inr ⟨a, ha, b, hb, c, hc, ht₁, ht₂, ht₃, ht₄⟩

/-- A common one-sided motion on the six-point base yields a cap certificate. -/
theorem capSandwichClosedFree29_of_lexTilt {x : Fin 7 → ℝ³} {f ω τ : ℝ³}
    (hf : Cap29Foot x f) (j : Fin 7) (hj : j = 4 ∨ j = 5)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ y ∈ (univ.erase 6).image x,
      CapLexTilt ((univ.erase 6).image x) (capArcView (x 3-f) (x j-f) s) (x j-f) ω τ y) :
    CapSandwichClosedFree29 x := by
  let u := x 3-f
  let v := x j-f
  let V := (univ.erase 6).image x
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      Split.HEL.ev_pos_of_cont (g := fun t : ℝ => 1-t) (by fun_prop) (by simp)] with t h0 h1
    exact ⟨h0.le, (sub_pos.mp h1).le⟩
  have hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ V,
      Split.TiltCert V (capArcView (capArcView u v s) v t) ω τ y := by
    have he := eventually_all.2 (fun y : V => (h y y.property).eventually)
    exact he.mono (fun t ht y hy => ht ⟨y, hy⟩)
  obtain ⟨t, ht, hc⟩ := (ht.and hc).exists
  let r := s+t*(1-s)
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg hs.1 (mul_nonneg ht.1 (sub_nonneg.mpr hs.2))
    · dsimp only [r]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2)]
  have heq : capArcView (capArcView u v s) v t = capArcView u v r := by
    simp only [capArcView,smul_add,smul_smul,r]
    rw [show (1-t)*(1-s) = 1-(s+t*(1-s)) by ring, add_assoc, ← add_smul,
      show (1-t)*s+t = s+t*(1-s) by ring]
  exact capSandwichClosedFree29_of_arc hf hr j hj ⟨ω, τ, heq ▸ hc⟩

theorem CapSandwichHole29.no_lexTilt {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : CapSandwichHole29 N) {f ω τ : ℝ³} (hf : Cap29Foot x f)
    (j : Fin 7) (hj : j = 4 ∨ j = 5) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ¬ (∀ y ∈ (univ.erase 6).image x,
      CapLexTilt ((univ.erase 6).image x) (capArcView (x 3-f) (x j-f) s) (x j-f) ω τ y) :=
  fun ht => h.2 (capSandwichClosedFree29_of_lexTilt hf j hj hs ht)

#print axioms CapSandwichHole29.no_lexTilt

/-- One-sided product sign for one split row, with fixed orientation. -/
def CapLexSplitRow (D P E u v : ℝ³) (positive : Bool) : Prop :=
  let a := ⟪D,u⟫
  let b := ⟪D,v⟫
  let c := Split.det3 P E u
  let d := Split.det3 P E v
  if positive then
    (CapLexPos a b ∧ CapLexPos c d) ∨ (CapLexPos (-a) (-b) ∧ CapLexPos (-c) (-d))
  else
    (CapLexPos a b ∧ CapLexPos (-c) (-d)) ∨ (CapLexPos (-a) (-b) ∧ CapLexPos c d)

private theorem capLexSplitRow_ev (D P E u v : ℝ³) (positive : Bool)
    (h : CapLexSplitRow D P E u v positive) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (if positive then (1 : ℝ) else -1) *
      (⟪D,capArcView u v t⟫ * Split.det3 P E (capArcView u v t)) := by
  have hn (a b : ℝ) (h : CapLexPos (-a) (-b)) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), a+t*(b-a) < 0 := by
    filter_upwards [h.eventually] with t ht
    apply neg_pos.mp
    convert ht using 1
    ring
  simp only [capLexInner,capArcView_det]
  cases positive
  · rcases h with ⟨hd,ho⟩ | ⟨hd,ho⟩
    · filter_upwards [hd.eventually, hn _ _ ho] with t ht hs
      exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg ht hs)
    · filter_upwards [hn _ _ hd, ho.eventually] with t ht hs
      exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos ht hs)
  · rcases h with ⟨hd,ho⟩ | ⟨hd,ho⟩
    · filter_upwards [hd.eventually, ho.eventually] with t ht hs
      exact mul_pos zero_lt_one (mul_pos ht hs)
    · filter_upwards [hn _ _ hd, hn _ _ ho] with t ht hs
      exact mul_pos zero_lt_one (mul_pos_of_neg_of_neg ht hs)

/-- The full one-sided split certificate at the foot normal.
Both factors of a split row and the silhouette itself can tie. -/
def CapLexNormalSplit (x : Fin 7 → ℝ³) (u v : ℝ³) {k : ℕ} [NeZero k]
    (lab : ZMod k → Fin 6) (a c : ZMod k) (positive : Bool) : Prop :=
  let X := capBase29 x
  let Y := fun i => X (lab i)
  let E := Y (a+1)-Y a
  let C := Y c-Y a
  let G := ⟪E,E⟫ • C-⟪C,E⟫ • E
  (∀ m i, m ≠ lab i → m ≠ lab (i+1) → CapLexDet (Y (i+1)-Y i) (X m-Y i) u v) ∧
  (∀ m, (∀ i, m ≠ lab i) → ∃ p q r : Fin 6,
    CapLexDet (X q-X p) (X r-X p) u v ∧ CapLexDet (X q-X p) (X m-X p) u v ∧
    CapLexDet (X r-X q) (X m-X q) u v ∧ CapLexDet (X p-X r) (X m-X r) u v) ∧
  (∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i+1) → j ≠ c →
    CapLexSplitRow (Y j-Y c) (Y (i+1)-Y i) E u v positive) ∧
  (⟪E,u⟫ ≠ 0 ∨ ⟪E,v⟫ ≠ 0) ∧ (⟪G,u⟫ ≠ 0 ∨ ⟪G,v⟫ ≠ 0)

set_option maxHeartbeats 800000 in
theorem capLexNormalSplit_eventually {x : Fin 7 → ℝ³} {u v : ℝ³}
    {k : ℕ} [NeZero k] (lab : ZMod k → Fin 6) (a c : ZMod k) (positive : Bool)
    (h : CapLexNormalSplit x u v (k := k) lab a c positive) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), CapStrictSplit (capBase29 x) (capArcView u v t)
      (k := k) lab a c (if positive then 1 else -1) := by
  let X := capBase29 x
  let Y := fun i => X (lab i)
  let σ : ℝ := if positive then 1 else -1
  obtain ⟨hR,hH,hS,hE,hG⟩ := h
  have hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), Split.StrictRimN X (capArcView u v t) lab := by
    unfold Split.StrictRimN
    refine eventually_all.2 fun m => eventually_all.2 fun i => ?_
    by_cases h0 : m = lab i
    · exact Eventually.of_forall (fun _ hn => (hn h0).elim)
    by_cases h1 : m = lab (i+1)
    · exact Eventually.of_forall (fun _ _ hn => (hn h1).elim)
    exact (capLexDet_ev _ _ u v (hR m i h0 h1)).mono (fun _ h _ _ => h)
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), Split.HiddenInTriangles X (capArcView u v t) lab := by
    unfold Split.HiddenInTriangles
    refine eventually_all.2 fun m => ?_
    by_cases hm : ∀ i, m ≠ lab i
    · obtain ⟨p,q,r,h1,h2,h3,h4⟩ := hH m hm
      filter_upwards [capLexDet_ev _ _ u v h1,capLexDet_ev _ _ u v h2,
        capLexDet_ev _ _ u v h3,capLexDet_ev _ _ u v h4] with t h1 h2 h3 h4
      intro _
      exact ⟨X p,mem_image_of_mem X (mem_univ _),X q,mem_image_of_mem X (mem_univ _),
        X r,mem_image_of_mem X (mem_univ _),h1,h2,h3,h4⟩
    · exact Eventually.of_forall (fun _ h => (hm h).elim)
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), Split.SplitRows Y (capArcView u v t) a c σ := by
    unfold Split.SplitRows
    refine eventually_all.2 fun i => eventually_all.2 fun l => ?_
    by_cases hi : i = a
    · exact Eventually.of_forall (fun _ h => (h hi).elim)
    by_cases hl : l = i ∨ l = i+1
    · by_cases hc : l = c
      · exact Eventually.of_forall (fun _ _ _ h => (h hc).elim)
      exact (capLexSplitRow_ev _ _ _ u v positive (hS i l hi hl hc)).mono (fun _ h _ _ _ => h)
    · exact Eventually.of_forall (fun _ _ h => (hl h).elim)
  have hne (n : ℝ³) (hn : ⟪n,u⟫ ≠ 0 ∨ ⟪n,v⟫ ≠ 0) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪n,capArcView u v t⟫ ≠ 0 := by
    by_cases hu : ⟪n,u⟫ = 0
    · have hv := hn.resolve_left (not_not.mpr hu)
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [capLexInner,hu,sub_zero,zero_add]
      exact mul_ne_zero ht.ne' hv
    · have H := Split.HEL.ev_pos_of_cont
        (g := fun t : ℝ => (⟪n,u⟫+t*(⟪n,v⟫-⟪n,u⟫))^2)
        (by fun_prop) (by simpa using sq_pos_of_ne_zero hu)
      filter_upwards [H] with t ht
      rw [capLexInner]
      exact fun hz => ht.ne' (by simp [hz])
  let E := Y (a+1)-Y a
  let C := Y c-Y a
  let G := ⟪E,E⟫ • C-⟪C,E⟫ • E
  filter_upwards [hr,hh,hs,hne E hE,hne G hG] with t hr hh hs hE hG
  refine ⟨hr,hh,hs,hE,?_⟩
  simpa only [G,E,C,Y,X,inner_sub_left,real_inner_smul_left] using hG

theorem capSandwichClosedFree29_of_lexArcStart {x : Fin 7 → ℝ³} {f : ℝ³}
    (hf : Cap29Foot x f) (j : Fin 7) (hj : j = 4 ∨ j = 5)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (lab : ZMod k → Fin 6)
    (hinj : Function.Injective lab) (a c : ZMod k) (positive : Bool)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h : CapLexNormalSplit x (capArcView (x 3-f) (x j-f) s) (x j-f)
      (k := k) lab a c positive) : CapSandwichClosedFree29 x := by
  let u := x 3-f
  let v := x j-f
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      Split.HEL.ev_pos_of_cont (g := fun t : ℝ => 1-t) (by fun_prop) (by simp)] with t h0 h1
    exact ⟨h0.le,(sub_pos.mp h1).le⟩
  obtain ⟨t,ht,hcert⟩ := (hI.and
    (capLexNormalSplit_eventually lab a c positive h)).exists
  let r := s+t*(1-s)
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg hs.1 (mul_nonneg ht.1 (sub_nonneg.mpr hs.2))
    · dsimp only [r]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2)]
  have heq : capArcView (capArcView u v s) v t = capArcView u v r := by
    simp only [capArcView,smul_add,smul_smul,r]
    rw [show (1-t)*(1-s) = 1-(s+t*(1-s)) by ring, add_assoc, ← add_smul,
      show (1-t)*s+t = s+t*(1-s) by ring]
  exact capSandwichClosedFree29_of_arcSplitRows hf hr j hj hk lab a c
    (if positive then 1 else -1) hinj (heq ▸ hcert)

theorem capSandwichClosedFree29_of_lexNormal {x : Fin 7 → ℝ³} {f : ℝ³}
    (hf : Cap29Foot x f) (j : Fin 7) (hj : j = 4 ∨ j = 5)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (lab : ZMod k → Fin 6)
    (hinj : Function.Injective lab) (a c : ZMod k) (positive : Bool)
    (h : CapLexNormalSplit x (x 3-f) (x j-f) (k := k) lab a c positive) :
    CapSandwichClosedFree29 x := by
  apply capSandwichClosedFree29_of_lexArcStart hf j hj hk lab hinj a c positive
    (s := 0) ⟨le_rfl,zero_le_one⟩
  simpa [capArcView] using h

/-- A depth-tied view picked by exact interpolation. -/
noncomputable def capDepthTie (D u v : ℝ³) : ℝ :=
  ⟪D,u⟫ / (⟪D,u⟫-⟪D,v⟫)

theorem capDepthTie_zero (D u v : ℝ³) (h : ⟪D,u⟫ ≠ ⟪D,v⟫) :
    ⟪D,capArcView u v (capDepthTie D u v)⟫ = 0 := by
  rw [capLexInner,capDepthTie]
  field_simp [sub_ne_zero.mpr h]
  ring

/-- The depth ties 01 and 12 on the arc toward vertex 4. Each is
tested on the side of increasing arc parameter. -/
def CapTwoDepthTies (x : Fin 7 → ℝ³) (f : ℝ³) : Prop :=
  let u := x 3-f
  let v := x 4-f
  ∃ D : ℝ³, (D = x 1-x 0 ∨ D = x 2-x 1) ∧
    ⟪D,u⟫ ≠ ⟪D,v⟫ ∧ capDepthTie D u v ∈ Set.Ico (0 : ℝ) 1 ∧
    ∃ (k : ℕ) (_ : 3 ≤ k) (_ : NeZero k) (lab : ZMod k → Fin 6),
      Function.Injective lab ∧ ∃ (a c : ZMod k) (positive : Bool),
        CapLexNormalSplit x (capArcView u v (capDepthTie D u v)) v
          (k := k) lab a c positive

theorem capSandwichClosedFree29_of_twoDepthTies {x : Fin 7 → ℝ³} {f : ℝ³}
    (hf : Cap29Foot x f) (h : CapTwoDepthTies x f) : CapSandwichClosedFree29 x := by
  obtain ⟨D,_,_,hs,k,hk,hk0,lab,hinj,a,c,positive,hcert⟩ := h
  let _ := hk0
  exact capSandwichClosedFree29_of_lexArcStart hf 4 (Or.inl rfl) hk lab hinj a c positive
    ⟨hs.1,hs.2.le⟩ hcert

theorem CapSandwichHole29.no_twoDepthTies {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : CapSandwichHole29 N) {f : ℝ³} (hf : Cap29Foot x f) : ¬ CapTwoDepthTies x f :=
  fun ht => h.2 (capSandwichClosedFree29_of_twoDepthTies hf ht)

end Minimality.H29
