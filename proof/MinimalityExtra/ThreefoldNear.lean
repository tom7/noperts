module

public import MinimalityExtra
public import MinimalityExtra.RobustCriterion
public import MinimalityExtra.ArcCap
public import MinimalityExtra.MirrorCap
public import MinimalityExtra.RigidAtView
import MinimalityExtra.PassageSymmetry

/-!
# Solids with a three-fold axis near a given one

`cap x z p` is `capSolid x z (p 0) (p 1) (p 2)` (`ArcCap.lean`). `Sym g p` says that the three edges `p` at the apex are unit vectors, any two with the
product `g`. Two facts about one solid `cap x₀ z₀ q` are hypotheses here:

* a shadow fits into a shadow, even with contact, only if the two poses differ by a permutation of the three edges at the apex;
* the solid is rigid to first order (`Robust.RigidAt`) at all views, except certain degenerate ones.

Then the solids `cap x z p` close to it have no passage. The proof takes a limit of passages. The inner poses can be corrected by the permutation, so
both poses have the same limit. Then `RigidAt.no_limit` excludes the views that are not degenerate, and `mirror_cap` the normals `q i - q j` of the
mirrors.

* `no_pass_near_strict`: only the mirror normals are degenerate. The angles at the apex of `cap x₀ z₀ q` are right or a little obtuse, and there is no
  condition on the solids nearby.
* `no_pass_near`: right angles at the apex. Then the arcs `q j - t (q i)`, `0 ≤ t ≤ z₀ / x₀`, may be degenerate too. The solids nearby must have angles
  of at least 90 degrees, and `arc_cap` excludes the arcs.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace Matrix

namespace ThreefoldNear

open Robust ArcCap MirrorCap

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

/-- `capSolid` for a family of three edges. -/
def cap (x z : ℝ) (p : Fin 3 → ℝ³) : Fin 7 → ℝ³ := capSolid x z (p 0) (p 1) (p 2)

/-- Unit vectors with the same product `g` for any two of them. -/
def Sym (g : ℝ) (p : Fin 3 → ℝ³) : Prop := ∀ i j, ⟪p i, p j⟫ = if i = j then 1 else g

theorem Sym.perm {g : ℝ} {p : Fin 3 → ℝ³} (h : Sym g p) (π : Equiv.Perm (Fin 3)) : Sym g (p ∘ π) := by
  intro i j
  exact (h _ _).trans (by simp only [π.injective.eq_iff])

theorem Sym.edges {g : ℝ} {p : Fin 3 → ℝ³} (h : Sym g p) : Edges g (p 0) (p 1) (p 2) :=
  ⟨by simpa using h 0 0, by simpa using h 1 1, by simpa using h 2 2, by simpa using h 0 1, by simpa using h 0 2, by simpa using h 1 2⟩

/-- The vertices are the apex, the ends of the edges, and three points that are symmetric in the other two edges. -/
theorem cap_cases (i : Fin 7) : (∀ x z p, cap x z p i = 0) ∨ (∃ k, ∀ x z p, cap x z p i = p k) ∨
    ∃ k, ∀ x z p, cap x z p i = x • ∑ j, p j + (z - x) • p k := by
  fin_cases i
  · exact Or.inl fun _ _ _ => rfl
  · exact Or.inr (Or.inl ⟨0, fun _ _ _ => rfl⟩)
  · exact Or.inr (Or.inl ⟨1, fun _ _ _ => rfl⟩)
  · exact Or.inr (Or.inl ⟨2, fun _ _ _ => rfl⟩)
  · refine Or.inr (Or.inr ⟨0, fun x z p => ?_⟩)
    change z • p 0 + x • p 1 + x • p 2 = _
    rw [Fin.sum_univ_three]; module
  · refine Or.inr (Or.inr ⟨1, fun x z p => ?_⟩)
    change x • p 0 + z • p 1 + x • p 2 = _
    rw [Fin.sum_univ_three]; module
  · refine Or.inr (Or.inr ⟨2, fun x z p => ?_⟩)
    change x • p 0 + x • p 1 + z • p 2 = _
    rw [Fin.sum_univ_three]; module

theorem cap_edge (x z : ℝ) (p : Fin 3 → ℝ³) (k : Fin 3) : ∃ i, cap x z p i = p k := by
  fin_cases k
  exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem cap_low (x z : ℝ) (p : Fin 3 → ℝ³) (k : Fin 3) : ∃ i, cap x z p i = x • ∑ j, p j + (z - x) • p k := by
  fin_cases k
  · refine ⟨4, ?_⟩
    change z • p 0 + x • p 1 + x • p 2 = _
    rw [Fin.sum_univ_three]; simp only [Fin.zero_eta]; module
  · refine ⟨5, ?_⟩
    change x • p 0 + z • p 1 + x • p 2 = _
    rw [Fin.sum_univ_three]; simp only [Fin.mk_one]; module
  · refine ⟨6, ?_⟩
    change x • p 0 + x • p 1 + z • p 2 = _
    rw [Fin.sum_univ_three]; simp only [Fin.reduceFinMk]; module

/-- A permutation of the edges only renames the vertices. -/
theorem cap_perm (x z : ℝ) (p : Fin 3 → ℝ³) (π : Equiv.Perm (Fin 3)) (i : Fin 7) : ∃ j, cap x z (p ∘ π) i = cap x z p j := by
  rcases cap_cases i with h | ⟨k, h⟩ | ⟨k, h⟩
  · exact ⟨0, h _ _ _⟩
  · obtain ⟨j, hj⟩ := cap_edge x z p (π k)
    exact ⟨j, by rw [h, hj]; rfl⟩
  · obtain ⟨j, hj⟩ := cap_low x z p (π k)
    exact ⟨j, by rw [h, hj]; simp only [Function.comp, Equiv.sum_comp π p]⟩

theorem cap_perm' (x z : ℝ) (p : Fin 3 → ℝ³) (π : Equiv.Perm (Fin 3)) (i : Fin 7) : ∃ j, cap x z p i = cap x z (p ∘ π) j := by
  obtain ⟨j, hj⟩ := cap_perm x z (p ∘ π) π⁻¹ i
  refine ⟨j, hj ▸ ?_⟩
  congr 1
  ext k : 1
  simp [Function.comp]

/-! ## Passages -/

variable {ι κ : Type*}

/-- A passage of one family of points is one of every other family with the same points. -/
theorem Pass.range {w : ι → ℝ³} {w' : κ → ℝ³} {Ri Ro : M₃} {o : ℝ²} (h : Pass w Ri o Ro) (h1 : ∀ i, ∃ j, w' i = w j)
    (h2 : ∀ j, ∃ i, w j = w' i) : Pass w' Ri o Ro := by
  intro m hm i
  obtain ⟨j, hj⟩ := h1 i
  obtain ⟨k, hk⟩ := h m hm j
  obtain ⟨l, hl⟩ := h2 k
  exact ⟨l, by rwa [hj, ← hl]⟩

theorem Pass.hull [Finite ι] [Nonempty ι] {w : ι → ℝ³} {Ri Ro : M₃} {o : ℝ²} (h : Pass w Ri o Ro) (i : ι) :
    o + sh Ri (w i) ∈ convexHull ℝ (Set.range fun j => sh Ro (w j)) := by
  by_contra hi
  obtain ⟨m, hm⟩ := exists_separating hi
  have hm0 : m ≠ 0 := by
    rintro rfl
    simpa using hm (Classical.arbitrary ι)
  obtain ⟨j, hj⟩ := h m hm0 i
  exact lt_asymm hj (hm j)

/-- A passage is not trivial. -/
theorem Pass.false_of_eq [Finite ι] [Nonempty ι] {w : ι → ℝ³} {Ri Ro : M₃} (h : Pass w Ri 0 Ro)
    (h1 : ∀ j, ∃ i, sh Ro (w j) = sh Ri (w i)) : False := by
  have hm : (!₂[1, 0] : ℝ²) ≠ 0 := fun h => by simpa using congrArg (fun x : ℝ² => x 0) h
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ⟪(!₂[1, 0] : ℝ²), sh Ro (w j)⟫
  obtain ⟨i, hi⟩ := h1 j
  obtain ⟨k, hk⟩ := h _ hm i
  rw [zero_add, ← hi] at hk
  exact absurd (hj k) (not_le.2 hk)

/-- A passage of a solid that is scaled and shifted. -/
theorem Pass.unscale {w : ι → ℝ³} {a : ℝ³} {s : ℝ} (hs : 0 < s) {Ri Ro : M₃} {o : ℝ²} (h : Pass (fun i => a + s • w i) Ri o Ro) :
    Pass w Ri (s⁻¹ • (o + sh Ri a - sh Ro a)) Ro := by
  intro m hm i
  obtain ⟨j, hj⟩ := h m hm i
  refine ⟨j, ?_⟩
  simp only [ArcCap.sh_add_right, sh_smul_right, inner_add_right, inner_sub_right, inner_smul_right] at hj ⊢
  have e : s⁻¹ * (⟪m, o⟫ + ⟪m, sh Ri a⟫ - ⟪m, sh Ro a⟫) + ⟪m, sh Ri (w i)⟫ < ⟪m, sh Ro (w j)⟫ := by
    rw [← sub_pos]
    have h1 : ⟪m, sh Ro (w j)⟫ - (s⁻¹ * (⟪m, o⟫ + ⟪m, sh Ri a⟫ - ⟪m, sh Ro a⟫) + ⟪m, sh Ri (w i)⟫) =
        s⁻¹ * ((⟪m, sh Ro a⟫ + s * ⟪m, sh Ro (w j)⟫) - (⟪m, o⟫ + (⟪m, sh Ri a⟫ + s * ⟪m, sh Ri (w i)⟫))) := by
      field_simp; ring
    rw [h1]
    exact mul_pos (inv_pos.2 hs) (by linarith)
  exact e

/-! ## The view -/

theorem sh_view {R : M₃} (hR : R ∈ SO3) : sh R (view R) = 0 := by
  rw [view, ← sh_mul, mul_transpose_self_of_mem hR, sh_eq]
  ext i; fin_cases i <;> simp

theorem view_ne {R : M₃} (hR : R ∈ SO3) : view R ≠ 0 := by
  intro h
  have h1 : R.toEuclideanLin (view R) = !₂[0, 0, 1] := by
    rw [view, ← MinimalityExtra.tel_mul, mul_transpose_self_of_mem hR]; simp
  rw [h, map_zero] at h1
  simpa using congrArg (fun x : ℝ³ => x 2) h1

theorem sh_eq_zero_of_view {R : M₃} (hR : R ∈ SO3) {c : ℝ} {y : ℝ³} (h : view R = c • y) : sh R y = 0 := by
  have h1 := sh_view hR
  have hc : c ≠ 0 := by
    rintro rfl
    exact view_ne hR (by rw [h, zero_smul])
  rw [h, sh_smul_right] at h1
  exact (smul_eq_zero.1 h1).resolve_left hc

/-! ## The symmetries -/

/-- Two triples of edges with the same products differ by an orthogonal map. -/
theorem exists_orth {g : ℝ} (hg : |g| ≤ 1 / 4) {p p' : Fin 3 → ℝ³} (h : Sym g p) (h' : Sym g p') :
    ∃ G ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ i, G.toEuclideanLin (p i) = p' i := by
  have hg' := abs_le.1 hg
  have g2 : g ^ 2 ≤ 1 / 16 := by nlinarith only [hg']
  have hc : 0 < √((1 + g) / 2 - g ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hh : 0 < √((1 - g) / 2) := Real.sqrt_pos.2 (by linarith)
  have hc2 := Real.sq_sqrt (by linarith : 0 ≤ (1 + g) / 2 - g ^ 2)
  have hh2 := Real.sq_sqrt (by linarith only [hg'] : 0 ≤ (1 - g) / 2)
  obtain ⟨F, hF, F0, F1, F2, -⟩ := exists_frame hc hh hc2 hh2 h.edges
  obtain ⟨F', hF', F0', F1', F2', -⟩ := exists_frame hc hh hc2 hh2 h'.edges
  have hFF : Fᵀ * F = 1 := mul_eq_one_comm.mp hF
  have key : ∀ x, (F' * Fᵀ).toEuclideanLin (F.toEuclideanLin x) = F'.toEuclideanLin x := by
    intro x
    rw [← MinimalityExtra.tel_mul, Matrix.mul_assoc, hFF, Matrix.mul_one]
  refine ⟨F' * Fᵀ, MinimalityExtra.orth_iff.2 ?_, fun i => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Fᵀ, hFF, Matrix.one_mul, hF']
  · fin_cases i
    · change _ = p' 0; rw [← F0', ← key, F0]; rfl
    · change _ = p' 1; rw [← F1', ← key, F1]; rfl
    · change _ = p' 2; rw [← F2', ← key, F2]; rfl

theorem map_cap (G : M₃) (x z : ℝ) (p : Fin 3 → ℝ³) (i : Fin 7) :
    G.toEuclideanLin (cap x z p i) = cap x z (fun k => G.toEuclideanLin (p k)) i := map_capSolid _ _ _ _ _ _ _

/-- The inner pose can be corrected by a symmetry of the solid. -/
theorem exists_turned {g : ℝ} (hg : |g| ≤ 1 / 4) {x z : ℝ} {p : Fin 3 → ℝ³} (h : Sym g p) (π : Equiv.Perm (Fin 3)) {Ri Ro : M₃}
    (hRi : Ri ∈ SO3) {o : ℝ²} (hp : Pass (cap x z p) Ri o Ro) :
    ∃ R ∈ SO3, (∀ i, sh R (p (π i)) = sh Ri (p i)) ∧ Pass (cap x z p) R o Ro := by
  obtain ⟨G, hG, hGp⟩ := exists_orth hg h (h.perm π)
  have key : ∀ y, sh (Matrix.diagonal ![1, 1, G.det] * Ri * Gᵀ) (G.toEuclideanLin y) = sh Ri y := by
    intro y
    rw [← sh_mul, Matrix.mul_assoc, MinimalityExtra.orth_iff' hG, Matrix.mul_one]
    exact MinimalityExtra.proj_diag _ _ _
  refine ⟨_, MinimalityExtra.new_rot hG hRi, fun i => ?_, fun m hm i => ?_⟩
  · rw [← key, hGp]; rfl
  · obtain ⟨j, hj⟩ := cap_perm' x z p π i
    have h1 : cap x z p i = G.toEuclideanLin (cap x z p j) := by
      rw [hj, map_cap]; congr 1; ext k : 1; exact (hGp k).symm
    obtain ⟨l, hl⟩ := hp m hm j
    exact ⟨l, by rwa [h1, key]⟩

theorem exists_perm : ∀ i j : Fin 3, i ≠ j → ∃ π : Equiv.Perm (Fin 3), π 0 = i ∧ π 2 = j := by decide

/-- `arc_cap` for any two of the three edges: the views are close to the arc `p (ρ 2) - t (p (ρ 0))`. -/
theorem arc_cap_all {x₀ z₀ : ℝ} (hx : 1 / 2 < x₀) (hx1 : x₀ < 1) (hz : 0 < z₀) (hzx : z₀ < x₀ ^ 2)
    (hk : x₀ * (1 - x₀) < z₀ * (x₀ + z₀)) (hS : z₀ ^ 3 < (x₀ ^ 2 + z₀ ^ 2) * (1 - x₀)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z g t b : ℝ, |x - x₀| < δ → |z - z₀| < δ → -δ < g → g ≤ 0 → -δ < t → t < z₀ / x₀ + δ →
      |b| < δ → ∀ p : Fin 3 → ℝ³, Sym g p → ∀ ρ : Equiv.Perm (Fin 3), ∀ Ri ∈ SO3, ∀ Ro ∈ SO3,
      sh Ro (p (ρ 2) - t • p (ρ 0) - b • p (ρ 1)) = 0 → (∀ i j, |(Ri - Ro) i j| < δ) →
      ∀ o, (∀ i, o + sh Ri (cap x z p i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap x z p j))) → Ri = Ro ∧ o = 0 := by
  obtain ⟨δ, hδ, H⟩ := arc_cap hx hx1 hz hzx hk hS
  refine ⟨δ, hδ, fun x z g t b ex ez eg eg0 et et1 eb p hp ρ Ri hRi Ro hRo hU hd o hfit => ?_⟩
  refine H x z g t b ex ez eg eg0 et et1 eb _ _ _ (hp.perm ρ).edges Ri hRi Ro hRo hU hd o fun i => ?_
  obtain ⟨j, hj⟩ := cap_perm x z p ρ i
  change o + sh Ri (cap x z (p ∘ ρ) i) ∈ _
  rw [hj]
  refine convexHull_mono ?_ (hfit j)
  rintro _ ⟨k, rfl⟩
  obtain ⟨l, hl⟩ := cap_perm' x z p ρ k
  exact ⟨l, congrArg (sh Ro) hl.symm⟩

/-! ## The composition -/

theorem tendsto_cap {x z : ℕ → ℝ} {p : ℕ → Fin 3 → ℝ³} {x₀ z₀ : ℝ} {q : Fin 3 → ℝ³} (lx : Tendsto x atTop (𝓝 x₀)) (lz : Tendsto z atTop (𝓝 z₀))
    (lp : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 (q i))) (i : Fin 7) : Tendsto (fun k => cap (x k) (z k) (p k) i) atTop (𝓝 (cap x₀ z₀ q i)) := by
  rcases cap_cases i with h | ⟨l, h⟩ | ⟨l, h⟩ <;> simp only [h]
  · exact tendsto_const_nhds
  · exact lp l
  · exact (lx.smul (tendsto_finsetSum _ fun j _ => lp j)).add ((lz.sub lx).smul (lp l))

/-- The normals of the three mirrors. -/
def MirrorNormal (q : Fin 3 → ℝ³) (u : ℝ³) : Prop := ∃ i j, i ≠ j ∧ ∃ c : ℝ, u = c • (q i - q j)

/-- **The composition.** Solids `cap x z p` near `cap x₀ z₀ q`, with a property `P x z g`, have no passage, if two facts hold: The fits of
`cap x₀ z₀ q`, even with contact, are only the trivial ones (`hfit`). And passages of solids with the property `P` do not tend to a pose of
`cap x₀ z₀ q` with a view that is not a mirror normal, if both rotations have the same limit (`hno`). The angles at the apex of `cap x₀ z₀ q` are right
angles or a little obtuse. `hW` and `hV` are conditions of `mirror_cap`; for right angles they follow from the others. -/
theorem no_pass_near_of {P : ℝ → ℝ → ℝ → Prop} {x₀ z₀ g₀ : ℝ} (hx : 1 / 2 < x₀) (hx1 : x₀ < 1) (hz : 0 < z₀) (hzx : z₀ < x₀)
    (hg₀ : -(1 / 10) ≤ g₀) (hg₀0 : g₀ ≤ 0) (hW : 0 ≤ g₀ * z₀ + (1 + g₀) / 2 * (2 * x₀ - 1)) (hV : 0 < z₀ + g₀ * (2 * x₀ - 1))
    {q : Fin 3 → ℝ³} (hq : Sym g₀ q)
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap x₀ z₀ q i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap x₀ z₀ q j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (q i) = sh Ro (q (π i)))
    (hno : ∀ (x z g : ℕ → ℝ) (p : ℕ → Fin 3 → ℝ³), ∀ R ∈ SO3, ∀ (Ri Ro : ℕ → M₃) (o : ℕ → ℝ²), ¬ MirrorNormal q (view R) →
      Tendsto x atTop (𝓝 x₀) → Tendsto z atTop (𝓝 z₀) → Tendsto g atTop (𝓝 g₀) → (∀ i, Tendsto (fun k => p k i) atTop (𝓝 (q i))) →
      (∀ k, Sym (g k) (p k)) → (∀ k, P (x k) (z k) (g k)) → (∀ k, Ri k ∈ SO3) → (∀ k, Ro k ∈ SO3) → Tendsto Ri atTop (𝓝 R) → Tendsto Ro atTop (𝓝 R) →
      (∀ k, Pass (cap (x k) (z k) (p k)) (Ri k) (o k) (Ro k)) → False) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x z g : ℝ) (p : Fin 3 → ℝ³), P x z g → |x - x₀| < ε → |z - z₀| < ε → |g - g₀| < ε → Sym g p →
      (∀ i, ‖p i - q i‖ < ε) → ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o, ¬ Pass (cap x z p) Ri o Ro := by
  have hside : g₀ = 0 ∨ g₀ < 0 ∧ 1 ≤ 2 * x₀ ∧ 0 ≤ g₀ * z₀ + (1 + g₀) / 2 * (2 * x₀ - 1) ∧ 0 < z₀ + g₀ * (2 * x₀ - 1) :=
    hg₀0.eq_or_lt.imp_right fun h => ⟨h, by linarith, hW, hV⟩
  by_contra hcon
  have key : ∀ k : ℕ, ∃ (x z g : ℝ) (p : Fin 3 → ℝ³), P x z g ∧ |x - x₀| < 1 / ((k : ℝ) + 1) ∧ |z - z₀| < 1 / ((k : ℝ) + 1) ∧
      |g - g₀| < 1 / ((k : ℝ) + 1) ∧ Sym g p ∧ (∀ i, ‖p i - q i‖ < 1 / ((k : ℝ) + 1)) ∧
      ∃ Ri ∈ SO3, ∃ Ro ∈ SO3, ∃ o, Pass (cap x z p) Ri o Ro := by
    intro k
    by_contra hk
    exact hcon ⟨1 / ((k : ℝ) + 1), by positivity, fun x z g p h0 h1 h2 h3 h5 h6 Ri hRi Ro hRo o hp =>
      hk ⟨x, z, g, p, h0, h1, h2, h3, h5, h6, Ri, hRi, Ro, hRo, o, hp⟩⟩
  choose x z g p hP₀ ex ez eg hs ep Ri hRi Ro hRo o hp using key
  have l0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lx : Tendsto x atTop (𝓝 x₀) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => (ex k).le) l0)
  have lz : Tendsto z atTop (𝓝 z₀) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => (ez k).le) l0)
  have lg : Tendsto g atTop (𝓝 g₀) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => (eg k).le) l0)
  have lp : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 (q i)) := fun i => tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => (ep k i).le) l0)
  have lw := tendsto_cap lx lz lp
  -- the limit is a fit
  have hb : ∃ C, ∀ k i, ‖cap (x k) (z k) (p k) i‖ ≤ C := by
    have h1 : ∀ i, ∃ C, ∀ k, ‖cap (x k) (z k) (p k) i‖ ≤ C := fun i => by
      obtain ⟨C, hC⟩ := (lw i).norm.bddAbove_range
      exact ⟨C, fun k => hC ⟨k, rfl⟩⟩
    choose C hC using h1
    exact ⟨∑ i, |C i|, fun k i => (hC i k).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))⟩
  obtain ⟨C, hC⟩ := hb
  obtain ⟨⟨o₀, A, R⟩, ⟨-, hA, hR⟩, φ, hφ, hlim⟩ :=
    ((isCompact_closedBall (0 : ℝ²) (2 * C)).prod (isCompact_SO3.prod isCompact_SO3)).tendsto_subseq
      (x := fun k => (o k, Ri k, Ro k))
      (fun k => ⟨mem_closedBall_zero_iff.mpr ((hp k).norm_offset_le (hRi k) (hRo k) (hC k)), hRi k, hRo k⟩)
  have hφ' := hφ.tendsto_atTop
  have lo : Tendsto (fun k => o (φ k)) atTop (𝓝 o₀) := (continuous_fst.tendsto _).comp hlim
  have l2 : Tendsto (fun k => (Ri (φ k), Ro (φ k))) atTop (𝓝 (A, R)) := (continuous_snd.tendsto _).comp hlim
  have lA : Tendsto (fun k => Ri (φ k)) atTop (𝓝 A) := (continuous_fst.tendsto _).comp l2
  have lR : Tendsto (fun k => Ro (φ k)) atTop (𝓝 R) := (continuous_snd.tendsto _).comp l2
  have hfits : ∀ i, o₀ + sh A (cap x₀ z₀ q i) ∈ convexHull ℝ (Set.range fun j => sh R (cap x₀ z₀ q j)) := by
    intro i
    by_contra hi
    obtain ⟨m, hm⟩ := exists_separating hi
    have hm0 : m ≠ 0 := by
      rintro rfl
      simpa using hm 0
    have hev : ∀ᶠ k in atTop, ∀ j, ⟪m, sh (Ro (φ k)) (cap (x (φ k)) (z (φ k)) (p (φ k)) j)⟫ <
        ⟪m, o (φ k) + sh (Ri (φ k)) (cap (x (φ k)) (z (φ k)) (p (φ k)) i)⟫ := by
      rw [eventually_all]
      intro j
      exact (tendsto_const_nhds.inner (tendsto_sh lR ((lw j).comp hφ'))).eventually_lt
        (tendsto_const_nhds.inner (lo.add (tendsto_sh lA ((lw i).comp hφ')))) (hm j)
    obtain ⟨k, hk⟩ := hev.exists
    obtain ⟨j, hj⟩ := hp (φ k) m hm0 i
    exact lt_asymm hj (hk j)
  obtain ⟨π, hπ⟩ := hfit A hA R hR o₀ hfits
  -- correct the inner poses by `π`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ≥ N, |g (φ k)| ≤ 1 / 4 := by
    have h1 := (lg.comp hφ').abs.eventually (gt_mem_nhds (abs_lt.2 ⟨by linarith, by linarith⟩ : |g₀| < 1 / 4))
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    exact ⟨N, fun k hk => (hN k hk).le⟩
  have hturn := fun k : ℕ => exists_turned (hN (k + N) (by omega)) (hs (φ (k + N))) π (hRi (φ (k + N))) (hp (φ (k + N)))
  choose Q hQ hQs hQp using hturn
  obtain ⟨A', hA', ψ, hψ, lQ⟩ := isCompact_SO3.tendsto_subseq hQ
  let θ : ℕ → ℕ := fun k => φ (ψ k + N)
  have hθ : Tendsto θ atTop atTop := hφ'.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop)
  have hψN : Tendsto (fun k => ψ k + N) atTop atTop := (tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
  have lR' : Tendsto (fun k => Ro (θ k)) atTop (𝓝 R) := lR.comp hψN
  have hA'R : A' = R := by
    have h1 : ∀ i, sh A' (q i) = sh R (q i) := by
      intro i
      obtain ⟨j, rfl⟩ := π.surjective i
      rw [← hπ]
      refine tendsto_nhds_unique (tendsto_sh lQ ((lp (π j)).comp hθ)) ?_
      exact (tendsto_sh (lA.comp hψN) ((lp j).comp hθ)).congr fun k => (hQs (ψ k) j).symm
    obtain ⟨e0, e1, e2, e01, e02, e12⟩ := hq.edges
    exact eq_of_sh_eq hg₀ hg₀0 e0 e1 e2 e01 e02 e12 hA' hR (h1 0) (h1 1) (h1 2)
  rw [hA'R] at lQ
  have ld : Tendsto (fun k => Q (ψ k) - Ro (θ k)) atTop (𝓝 0) := by simpa using lQ.sub lR'
  have hP : ∀ k, Pass (cap (x (θ k)) (z (θ k)) (p (θ k))) (Q (ψ k)) (o (θ k)) (Ro (θ k)) := fun k => hQp (ψ k)
  have small : ∀ {y : ℕ → ℝ} {δ : ℝ}, Tendsto y atTop (𝓝 0) → 0 < δ → ∀ᶠ k in atTop, |y (θ k)| < δ := by
    intro y δ hy hδ
    have h1 := (hy.comp hθ).abs.eventually (gt_mem_nhds (by simpa using hδ : |(0 : ℝ)| < δ))
    exact h1
  have dsmall : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ k in atTop, ∀ i j, |(Q (ψ k) - Ro (θ k)) i j| < δ := by
    intro δ hδ
    have h1 := ld.norm.eventually (gt_mem_nhds (by simpa using hδ : ‖(0 : M₃)‖ < δ))
    exact h1.mono fun k hk i j => (Matrix.norm_lt_iff hδ).1 hk i j
  by_cases hdeg : MirrorNormal q (view R)
  · obtain ⟨i, j, hij, c, hc⟩ := hdeg
    obtain ⟨ρ, rfl, rfl⟩ := exists_perm i j hij
    have hU := sh_eq_zero_of_view hR hc
    obtain ⟨δ, hδ, H⟩ := mirror_cap hz hzx hx1 (by linarith only [hx, hz]) (abs_lt.2 ⟨by linarith, by linarith⟩) hside
    have lU : Tendsto (fun k => sh (Ro (θ k)) (p (θ k) (ρ 0) - p (θ k) (ρ 2))) atTop (𝓝 0) := by
      rw [← hU]
      exact tendsto_sh lR' (((lp (ρ 0)).sub (lp (ρ 2))).comp hθ)
    have hUs : ∀ᶠ k in atTop, ‖sh (Ro (θ k)) (p (θ k) (ρ 0) - p (θ k) (ρ 2))‖ < δ :=
      lU.norm.eventually (gt_mem_nhds (by simpa using hδ))
    obtain ⟨k, k1, k2, k3, k4, k5⟩ := ((small (tendsto_sub_nhds_zero_iff.2 lx) hδ).and
      ((small (tendsto_sub_nhds_zero_iff.2 lz) hδ).and ((small (tendsto_sub_nhds_zero_iff.2 lg) hδ).and (hUs.and (dsmall hδ))))).exists
    have hPρ := Pass.range (hP k) (cap_perm _ _ _ ρ) (cap_perm' _ _ _ ρ)
    obtain ⟨o0, hr⟩ := H _ _ _ k1 k2 k3 _ _ _ ((hs (θ k)).perm ρ).edges _ (hQ (ψ k)) _ (hRo (θ k))
      (fun i => (PiLp.norm_apply_le _ i).trans_lt k4) k5 _ (Pass.hull hPρ)
    rw [o0] at hPρ
    rcases hr with hr | ⟨r0, r1, r2⟩
    · exact Pass.false_of_eq hPρ fun j => ⟨j, by rw [hr]⟩
    · refine Pass.false_of_eq hPρ fun j => ⟨MirrorCap.flip j, ?_⟩
      fin_cases j <;> simp only [cap, capSolid, MirrorCap.flip, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        sh_zero_right, ArcCap.sh_add_right, sh_smul_right, r0, r1, r2] <;> abel
  · exact hno (x ∘ θ) (z ∘ θ) (g ∘ θ) (fun k => p (θ k)) R hR (fun k => Q (ψ k)) (fun k => Ro (θ k)) (fun k => o (θ k)) hdeg (lx.comp hθ)
      (lz.comp hθ) (lg.comp hθ) (fun i => (lp i).comp hθ) (fun k => hs (θ k)) (fun k => hP₀ (θ k)) (fun k => hQ (ψ k)) (fun k => hRo (θ k)) lQ lR' hP

/-- **Symmetric solids near a strictly rigid one have no passage.** `cap x₀ z₀ q` has only the trivial fits, even with contact, and it is rigid to first
order at all views except the three mirror normals. Then the solids `cap x z p` close to it have no passage. There is no condition on their angles or
on their sides. -/
theorem no_pass_near_strict {x₀ z₀ g₀ : ℝ} (hx : 1 / 2 < x₀) (hx1 : x₀ < 1) (hz : 0 < z₀) (hzx : z₀ < x₀)
    (hg₀ : -(1 / 10) ≤ g₀) (hg₀0 : g₀ ≤ 0) (hW : 0 ≤ g₀ * z₀ + (1 + g₀) / 2 * (2 * x₀ - 1)) (hV : 0 < z₀ + g₀ * (2 * x₀ - 1))
    {q : Fin 3 → ℝ³} (hq : Sym g₀ q)
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap x₀ z₀ q i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap x₀ z₀ q j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (q i) = sh Ro (q (π i)))
    (hrig : ∀ u, u ≠ 0 → ¬ MirrorNormal q u → RigidAt (cap x₀ z₀ q) u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x z g : ℝ) (p : Fin 3 → ℝ³), |x - x₀| < ε → |z - z₀| < ε → |g - g₀| < ε → Sym g p →
      (∀ i, ‖p i - q i‖ < ε) → ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o, ¬ Pass (cap x z p) Ri o Ro := by
  obtain ⟨ε, hε, H⟩ := no_pass_near_of (P := fun _ _ _ => True) hx hx1 hz hzx hg₀ hg₀0 hW hV hq hfit
    fun x z g p R hR Ri Ro o hdeg lx lz _ lp _ _ hRi hRo lRi lRo hP =>
      (hrig _ (view_ne hR) hdeg).no_limit hR lRo (tendsto_cap lx lz lp) hRi hRo (by simpa using lRi.sub lRo) hP
  exact ⟨ε, hε, fun x z g p => H x z g p trivial⟩

/-! ## A right angle at the apex -/

/-- The views where `cap x₀ z₀ q` need not be rigid to first order, if the angles at the apex are right angles: the mirror normals and the six arcs. -/
def Degenerate (τ : ℝ) (q : Fin 3 → ℝ³) (u : ℝ³) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ c : ℝ, u = c • (q i - q j) ∨ ∃ t, 0 ≤ t ∧ t ≤ τ ∧ u = c • (q j - t • q i)

/-- Passages do not tend to a pose with a view on one of the six arcs, if the angles at the apex are at least right angles. -/
theorem arc_no_limit {x₀ z₀ : ℝ} (hx : 1 / 2 < x₀) (hx1 : x₀ < 1) (hz : 0 < z₀) (hzx : z₀ < x₀ ^ 2)
    (hk : x₀ * (1 - x₀) < z₀ * (x₀ + z₀)) (hS : z₀ ^ 3 < (x₀ ^ 2 + z₀ ^ 2) * (1 - x₀)) {q : Fin 3 → ℝ³} (hq : Sym 0 q)
    {x z g : ℕ → ℝ} {p : ℕ → Fin 3 → ℝ³} {R : M₃} (hR : R ∈ SO3) {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} {i j : Fin 3} (hij : i ≠ j) {c t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ z₀ / x₀) (hc : view R = c • (q j - t • q i)) (lx : Tendsto x atTop (𝓝 x₀)) (lz : Tendsto z atTop (𝓝 z₀))
    (lg : Tendsto g atTop (𝓝 0)) (lp : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 (q i))) (hs : ∀ k, Sym (g k) (p k)) (hg0 : ∀ k, g k ≤ 0)
    (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3) (lRi : Tendsto Ri atTop (𝓝 R)) (lRo : Tendsto Ro atTop (𝓝 R))
    (hP : ∀ k, Pass (cap (x k) (z k) (p k)) (Ri k) (o k) (Ro k)) : False := by
  obtain ⟨ρ, rfl, rfl⟩ := exists_perm i j hij
  have ld : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0) := by simpa using lRi.sub lRo
  have small : ∀ {y : ℕ → ℝ} {δ : ℝ}, Tendsto y atTop (𝓝 0) → 0 < δ → ∀ᶠ k in atTop, |y k| < δ := fun hy hδ =>
    hy.abs.eventually (gt_mem_nhds (by simpa using hδ))
  have dsmall : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ k in atTop, ∀ i j, |(Ri k - Ro k) i j| < δ := by
    intro δ hδ
    have h1 := ld.norm.eventually (gt_mem_nhds (by simpa using hδ : ‖(0 : M₃)‖ < δ))
    exact h1.mono fun k hk i j => (Matrix.norm_lt_iff hδ).1 hk i j
  have hx0 : 0 < x₀ := by linarith
  have hzx' : z₀ < x₀ := by nlinarith only [hx, hx1, hzx]
  have hU := sh_eq_zero_of_view hR hc
  obtain ⟨δ, hδ, H⟩ := arc_cap hx hx1 hz hzx hk hS
  have ht2 : t ≤ 1 := ht1.trans ((div_le_one hx0).2 hzx'.le)
  let E : ℕ → ℝ² := fun k => sh (Ro k) (p k (ρ 0))
  let F : ℕ → ℝ² := fun k => sh (Ro k) (p k (ρ 1))
  let y : ℕ → ℝ² := fun k => sh (Ro k) (p k (ρ 2) - t • p k (ρ 0))
  have lE : Tendsto E atTop (𝓝 (sh R (q (ρ 0)))) := tendsto_sh lRo ((lp _))
  have lF : Tendsto F atTop (𝓝 (sh R (q (ρ 1)))) := tendsto_sh lRo ((lp _))
  have ly : Tendsto y atTop (𝓝 0) := by
    rw [← hU]
    exact tendsto_sh lRo (((lp (ρ 2)).sub ((lp (ρ 0)).const_smul t)))
  have hD : sh R (q (ρ 0)) 0 * sh R (q (ρ 1)) 1 - sh R (q (ρ 0)) 1 * sh R (q (ρ 1)) 0 ≠ 0 := by
    have hU' : sh R (q (ρ 2) - t • q (ρ 0) - (0 : ℝ) • q (ρ 1)) = 0 := by rw [zero_smul, sub_zero]; exact hU
    obtain ⟨g00, g01, g11⟩ := (hq.perm ρ).edges.gram hR hU'
    obtain ⟨s0, s1⟩ := sq_bounds (g := 0) (t := t) (b := 0) (by norm_num) le_rfl (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num)
    have h1 := half_le_abs_det (by norm_num) le_rfl s0 s1 g00 g01 g11
    intro h2
    simp only [Function.comp] at h1
    rw [h2, abs_zero] at h1
    norm_num at h1
  have co : ∀ (j : Fin 2) {f : ℕ → ℝ²} {f₀ : ℝ²}, Tendsto f atTop (𝓝 f₀) → Tendsto (fun k => f k j) atTop (𝓝 (f₀ j)) :=
    fun j f f₀ h => ((PiLp.continuous_apply 2 _ j).tendsto f₀).comp h
  have lD := ((co 0 lE).mul (co 1 lF)).sub ((co 1 lE).mul (co 0 lF))
  have lα : Tendsto (fun k => cX (E k) (F k) (y k)) atTop (𝓝 0) := by
    have := (((co 0 ly).mul (co 1 lF)).sub ((co 1 ly).mul (co 0 lF))).div lD hD
    simp only [PiLp.zero_apply, zero_mul, sub_zero, zero_div] at this
    exact this
  have lβ : Tendsto (fun k => cY (E k) (F k) (y k)) atTop (𝓝 0) := by
    have := (((co 0 lE).mul (co 1 ly)).sub ((co 1 lE).mul (co 0 ly))).div lD hD
    simp only [PiLp.zero_apply, mul_zero, sub_zero, zero_div] at this
    exact this
  have ab : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 0) → ∀ᶠ k in atTop, |f k| < δ := fun hf =>
    hf.abs.eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨k, k1, k2, k3, k4, k5, k6, k7⟩ := ((small (tendsto_sub_nhds_zero_iff.2 lx) hδ).and
    ((small (tendsto_sub_nhds_zero_iff.2 lz) hδ).and ((small lg hδ).and ((ab lα).and ((ab lβ).and
      ((dsmall hδ).and (lD.eventually_ne hD))))))).exists
  have hPρ := Pass.range (hP k) (cap_perm _ _ _ ρ) (cap_perm' _ _ _ ρ)
  have hy := eq_coord k7 (y k)
  have hV : sh (Ro k) (p k (ρ 2) - (t + cX (E k) (F k) (y k)) • p k (ρ 0) - cY (E k) (F k) (y k) • p k (ρ 1)) = 0 := by
    have h1 : p k (ρ 2) - (t + cX (E k) (F k) (y k)) • p k (ρ 0) - cY (E k) (F k) (y k) • p k (ρ 1) =
        (p k (ρ 2) - t • p k (ρ 0)) - (cX (E k) (F k) (y k) • p k (ρ 0) + cY (E k) (F k) (y k) • p k (ρ 1)) := by module
    rw [h1, sh_sub_right, ArcCap.sh_add_right, sh_smul_right, sh_smul_right]
    exact sub_eq_zero.2 hy
  have k4' := abs_lt.1 k4
  obtain ⟨hr, o0⟩ := H _ _ _ _ _ k1 k2 (abs_lt.1 k3).1 (hg0 _) (by linarith) (by linarith) k5 _ _ _ ((hs k).perm ρ).edges _
    (hRi k) _ (hRo k) hV k6 _ (Pass.hull hPρ)
  rw [o0] at hPρ
  exact Pass.false_of_eq hPρ fun j => ⟨j, by rw [hr]⟩

/-- `no_pass_near_of` for a solid with right angles at the apex and neighbors with angles of at least 90 degrees. `hno` is needed only off the six arcs. -/
theorem no_pass_near_of_right {P : ℝ → ℝ → Prop} {x₀ z₀ : ℝ} (hx : 1 / 2 < x₀) (hx1 : x₀ < 1) (hz : 0 < z₀) (hzx : z₀ < x₀ ^ 2)
    (hk : x₀ * (1 - x₀) < z₀ * (x₀ + z₀)) (hS : z₀ ^ 3 < (x₀ ^ 2 + z₀ ^ 2) * (1 - x₀)) {q : Fin 3 → ℝ³} (hq : Sym 0 q)
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap x₀ z₀ q i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap x₀ z₀ q j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (q i) = sh Ro (q (π i)))
    (hno : ∀ (x z g : ℕ → ℝ) (p : ℕ → Fin 3 → ℝ³), ∀ R ∈ SO3, ∀ (Ri Ro : ℕ → M₃) (o : ℕ → ℝ²), ¬ Degenerate (z₀ / x₀) q (view R) →
      Tendsto x atTop (𝓝 x₀) → Tendsto z atTop (𝓝 z₀) → Tendsto g atTop (𝓝 0) → (∀ i, Tendsto (fun k => p k i) atTop (𝓝 (q i))) →
      (∀ k, Sym (g k) (p k)) → (∀ k, P (x k) (z k)) → (∀ k, Ri k ∈ SO3) → (∀ k, Ro k ∈ SO3) → Tendsto Ri atTop (𝓝 R) → Tendsto Ro atTop (𝓝 R) →
      (∀ k, Pass (cap (x k) (z k) (p k)) (Ri k) (o k) (Ro k)) → False) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x z g : ℝ) (p : Fin 3 → ℝ³), P x z → |x - x₀| < ε → |z - z₀| < ε → |g| < ε → g ≤ 0 → Sym g p →
      (∀ i, ‖p i - q i‖ < ε) → ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o, ¬ Pass (cap x z p) Ri o Ro := by
  obtain ⟨ε, hε, H⟩ := no_pass_near_of (P := fun x z g => P x z ∧ g ≤ 0) hx hx1 hz (by nlinarith only [hx, hx1, hzx])
    (by norm_num) le_rfl (by linarith)
    (by linarith) hq hfit fun x z g p R hR Ri Ro o hm lx lz lg lp hs hP₀ hRi hRo lRi lRo hP => by
      by_cases hdeg : Degenerate (z₀ / x₀) q (view R)
      · obtain ⟨i, j, hij, c, hc | ⟨t, ht0, ht1, hc⟩⟩ := hdeg
        · exact hm ⟨i, j, hij, c, hc⟩
        · exact arc_no_limit hx hx1 hz hzx hk hS hq hR hij ht0 ht1 hc lx lz lg lp hs (fun k => (hP₀ k).2) hRi hRo lRi lRo hP
      · exact hno x z g p R hR Ri Ro o hdeg lx lz lg lp hs (fun k => (hP₀ k).1) hRi hRo lRi lRo hP
  exact ⟨ε, hε, fun x z g p h0 h1 h2 h3 h4 => H x z g p ⟨h0, h4⟩ h1 h2 (by rwa [sub_zero])⟩

/-- **Solids with a three-fold axis near a given one, with angles of at least 90 degrees at the apex, have no passage**, if two facts hold for the
given one: its fits, even with contact, are only the trivial ones, and it is rigid to first order away from the degenerate views. -/
theorem no_pass_near {x₀ z₀ : ℝ} (hx : 1 / 2 < x₀) (hx1 : x₀ < 1) (hz : 0 < z₀) (hzx : z₀ < x₀ ^ 2)
    (hk : x₀ * (1 - x₀) < z₀ * (x₀ + z₀)) (hS : z₀ ^ 3 < (x₀ ^ 2 + z₀ ^ 2) * (1 - x₀)) {q : Fin 3 → ℝ³} (hq : Sym 0 q)
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap x₀ z₀ q i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap x₀ z₀ q j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (q i) = sh Ro (q (π i)))
    (hrig : ∀ u, u ≠ 0 → ¬ Degenerate (z₀ / x₀) q u → RigidAt (cap x₀ z₀ q) u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x z g : ℝ) (p : Fin 3 → ℝ³), |x - x₀| < ε → |z - z₀| < ε → |g| < ε → g ≤ 0 → Sym g p →
      (∀ i, ‖p i - q i‖ < ε) → ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o, ¬ Pass (cap x z p) Ri o Ro := by
  obtain ⟨ε, hε, H⟩ := no_pass_near_of_right (P := fun _ _ => True) hx hx1 hz hzx hk hS hq hfit
    fun x z g p R hR Ri Ro o hdeg lx lz _ lp _ _ hRi hRo lRi lRo hP =>
      (hrig _ (view_ne hR) hdeg).no_limit hR lRo (tendsto_cap lx lz lp) hRi hRo (by simpa using lRi.sub lRo) hP
  exact ⟨ε, hε, fun x z g p => H x z g p trivial⟩

/-- The edges of the SeptopertM18 at its apex, divided by their length `27 / 32`. -/
noncomputable def edgesM18 : Fin 3 → ℝ³ := ![!₂[-1 / 3, 2 / 3, 2 / 3], !₂[2 / 3, -1 / 3, 2 / 3], !₂[2 / 3, 2 / 3, -1 / 3]]

theorem sym_edgesM18 : Sym 0 edgesM18 := by
  intro i j
  rw [inner3]
  fin_cases i <;> fin_cases j <;> simp [edgesM18] <;> norm_num

/-- The SeptopertM18 as a solid `cap`, up to the order of the vertices. -/
theorem septopertM18_eq (i : Fin 7) : MinimalityExtra.septopertM18Pulled 0 (![6, 0, 1, 2, 3, 4, 5] i) =
    !₂[-9 / 32, -9 / 32, -9 / 32] + (27 / 32 : ℝ) • cap (64 / 81) (22 / 81) edgesM18 i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [MinimalityExtra.septopertM18Pulled, cap, capSolid, edgesM18] <;> norm_num

/-- **Symmetric solids near the SeptopertM18 with angles of at least 90 degrees at the apex are Noperts**, if the SeptopertM18 has only trivial fits
and is rigid to first order at the views that are not degenerate. The solids may be scaled by any factor `s` and shifted. -/
theorem not_isRupert_near_m18
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap (64 / 81) (22 / 81) edgesM18 i) ∈
      convexHull ℝ (Set.range fun j => sh Ro (cap (64 / 81) (22 / 81) edgesM18 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM18 i) = sh Ro (edgesM18 (π i)))
    (hrig : ∀ u, u ≠ 0 → ¬ Degenerate (22 / 64) edgesM18 u → RigidAt (cap (64 / 81) (22 / 81) edgesM18) u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x z g s : ℝ) (a : ℝ³) (p : Fin 3 → ℝ³), |x - 64 / 81| < ε → |z - 22 / 81| < ε → |g| < ε → g ≤ 0 → 0 < s →
      Sym g p → (∀ i, ‖p i - edgesM18 i‖ < ε) → ¬ IsRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := shape_m18
  have e : (22 / 81 : ℝ) / (64 / 81) = 22 / 64 := by norm_num
  obtain ⟨ε, hε, H⟩ := no_pass_near h1 h2 h3 h4 h5 h6 sym_edgesM18 hfit (by rw [e]; exact hrig)
  refine ⟨ε, hε, fun x z g s a p ex ez eg hg hs hp ep hR => ?_⟩
  obtain ⟨Ri, hRi, Ro, hRo, o, hP⟩ := exists_pass_of_isRupert hR
  exact H x z g p ex ez eg hg hp ep Ri hRi Ro hRo _ (Pass.unscale hs hP)

end ThreefoldNear
