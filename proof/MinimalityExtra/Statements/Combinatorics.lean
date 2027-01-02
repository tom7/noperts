module

public import MinimalityExtra.Statements.Basics

/-!
# Facts from combinatorics and linear algebra, and counterexamples

Tools about arrangements of great circles, cones and silhouettes. `ArrangementVerticesSuffice` reduces a search
over views to finitely many of them; `ChirotopeDoesNotDetermineSilhouette` and `BoxesHaveNoUnimodalView` show that
natural shortcuts fail.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace

open Finset

/-! ## The chirotope -/

section Chirotope

open Matrix

/-- Two labeled 5-point configurations have the same *chirotope*: Every 4-point determinant has the
same sign in both. -/
def SameChirotope (x y : Fin 5 → Fin 3 → ℝ) : Prop :=
  ∀ i j k l : Fin 5,
    SignType.sign (tripleProduct (x j - x i) (x k - x i) (x l - x i)) =
      SignType.sign (tripleProduct (y j - y i) (y k - y i) (y l - y i))

/-- No four of the five points are coplanar. -/
def ChirotopeGeneric (x : Fin 5 → Fin 3 → ℝ) : Prop :=
  ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    tripleProduct (x j - x i) (x k - x i) (x l - x i) ≠ 0

/-- The directed pair `(a, b)` is a side of the shadow of `p` along `u`: All other points lie
strictly to its left. Used with `u` the direction from point `3` to point `4`, so point `4` is
exempt, since it projects onto point `3`. -/
def IsShadowSide (p : Fin 5 → Fin 3 → ℝ) (u : Fin 3 → ℝ) (a b : Fin 5) : Prop :=
  ∀ m : Fin 5, m ≠ a → m ≠ b → m ≠ 4 → 0 < tripleProduct (p b - p a) (p m - p a) u

/-- **The chirotope does not determine the silhouette.** Two generic 5-point configurations with the
same chirotope can have different shadows along the line through the same two of their points. That
direction depends on 5-point determinants such as `det(b - a, d - c, e - c)`, which the chirotope
does not record, so a certificate at such a view cannot depend on the chirotope alone. -/
def ChirotopeDoesNotDetermineSilhouette : Prop :=
  ∃ x y : Fin 5 → Fin 3 → ℝ, ChirotopeGeneric x ∧ ChirotopeGeneric y ∧ SameChirotope x y ∧
    ∃ a b : Fin 5, a ≠ 4 ∧ b ≠ 4 ∧ a ≠ b ∧
      IsShadowSide x (x 4 - x 3) a b ∧ ¬ IsShadowSide y (y 4 - y 3) a b

end Chirotope

/-! ## Arrangements of great circles -/

section ArrangementVertices

open Matrix

/-- **Arrangement vertices suffice.** Finitely many linear forms in the view cut the sphere of views
along great circles. If some view makes all the forms positive, then a vertex of this arrangement,
with a small tilt to break its ties, does too. So a search for a cell defined by the signs of linear
forms need only try arrangement vertices. Conditions of the opposite sign are handled by negating
the form. The two independent forms are what make a vertex exist, and a nonempty chamber does not supply them (see `ChamberNeedsRank`). -/
def ArrangementVerticesSuffice : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 3 → ℝ),
    (∃ i j, LinearIndependent ℝ ![l i, l j]) →
    (∃ d : Fin 3 → ℝ, ∀ k, 0 < l k ⬝ᵥ d) →
    ∃ (u₀ : Fin 3 → ℝ) (i j : Fin n) (d : Fin 3 → ℝ),
      u₀ ≠ 0 ∧ LinearIndependent ℝ ![l i, l j] ∧ l i ⬝ᵥ u₀ = 0 ∧ l j ⬝ᵥ u₀ = 0 ∧
      ∀ k, 0 < l k ⬝ᵥ u₀ ∨ (l k ⬝ᵥ u₀ = 0 ∧ 0 < l k ⬝ᵥ d)

/-- **Arrangement vertices suffice (spanning forms).** `ArrangementVerticesSuffice` for forms that
span the dual of `ℝ³`. Spanning forms contain an independent pair, so this is a special case. -/
def ArrangementVerticesSufficeSpan : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 3 → ℝ),
    Submodule.span ℝ (Set.range l) = ⊤ →
    (∃ d : Fin 3 → ℝ, ∀ k, 0 < l k ⬝ᵥ d) →
    ∃ (u₀ : Fin 3 → ℝ) (i j : Fin n) (d : Fin 3 → ℝ),
      u₀ ≠ 0 ∧ LinearIndependent ℝ ![l i, l j] ∧ l i ⬝ᵥ u₀ = 0 ∧ l j ⬝ᵥ u₀ = 0 ∧
      ∀ k, 0 < l k ⬝ᵥ u₀ ∨ (l k ⬝ᵥ u₀ = 0 ∧ 0 < l k ⬝ᵥ d)

/-- **Arrangement vertices suffice (explicit tilt).** `ArrangementVerticesSuffice` with its
lexicographic conclusion written out: `u₀ + ε • d` makes all the forms positive for every small
`ε > 0`. -/
def ArrangementVerticesSufficeLex : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 3 → ℝ),
    (∃ i j, LinearIndependent ℝ ![l i, l j]) →
    (∃ d : Fin 3 → ℝ, ∀ k, 0 < l k ⬝ᵥ d) →
    ∃ (u₀ : Fin 3 → ℝ) (i j : Fin n) (d : Fin 3 → ℝ),
      u₀ ≠ 0 ∧ LinearIndependent ℝ ![l i, l j] ∧ l i ⬝ᵥ u₀ = 0 ∧ l j ⬝ᵥ u₀ = 0 ∧
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ k, 0 < l k ⬝ᵥ (u₀ + ε • d))

/-- **The independent pair is not automatic.** A nonempty family of forms can have a nonempty
chamber without containing two independent forms (one form, for instance), so the rank hypothesis
of `ArrangementVerticesSuffice` is a real condition and not a consequence of the chamber being
nonempty. -/
def ChamberNeedsRank : Prop :=
  ∃ (n : ℕ) (l : Fin n → Fin 3 → ℝ), 0 < n ∧
    (∃ d : Fin 3 → ℝ, ∀ k, 0 < l k ⬝ᵥ d) ∧
    ¬ ∃ i j, LinearIndependent ℝ ![l i, l j]

end ArrangementVertices

/-! ## Boxes -/

section Box

/-- **Rectangular boxes have no unimodal view.** At a generic view the six rim corners alternate
high and low. The cube is Rupert, so the unimodal criterion misses even the classical example.
Written out in full because `HasUnimodalView` is for seven points. -/
def BoxesHaveNoUnimodalView : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ∀ (u : ℝ³) (k : ℕ) (_ : NeZero k) (lab : ZMod k → Fin 8),
    3 ≤ k → Function.Injective lab → StrictRimN (boxPts a b c) u lab →
      ¬ IsCyclicUnimodal (fun i => ⟪boxPts a b c (lab i), u⟫)

end Box

/-!
## Combinatorial silhouette codes of types 24 and 29

A view splits the faces into the front faces `S` and the back faces `Sᶜ`. Which `S` are possible can
be bounded from the combinatorics alone.
-/

section SilhouetteCodes

/-- The edges of a polygon given by its cyclic vertex list, each as an ordered pair `(min, max)`. -/
def polyEdges (L : List (Fin 7)) : Finset (Fin 7 × Fin 7) :=
  ((L.zip (L.rotate 1)).map fun p => (min p.1 p.2, max p.1 p.2)).toFinset

/-- Two faces, given by the cyclic vertex lists `F f`, share an edge. -/
def FacesAdjacent (F : Fin 9 → List (Fin 7)) (f g : Fin 9) : Bool :=
  decide (polyEdges (F f) ∩ polyEdges (F g)).Nonempty

/-- One step of exploring `S` through adjacent faces: `T` together with the faces of `S` adjacent to
a face of `T`. -/
def exploreFaces (adj : Fin 9 → Fin 9 → Bool) (S T : Finset (Fin 9)) :
    Finset (Fin 9) :=
  T ∪ S.filter (fun g => ∃ f ∈ T, adj f g = true)

/-- `S` is connected in the dual graph: Exploring from some face of `S` for 8 steps, enough for 9
faces, reaches all of `S`. The bounded search keeps this decidable. -/
def DualConnected (adj : Fin 9 → Fin 9 → Bool) (S : Finset (Fin 9)) : Prop :=
  ∃ f ∈ S, (exploreFaces adj S)^[8] {f} = S

/-- The edges lying on a face of `S` and on a face outside `S`. -/
def silhouetteEdges (F : Fin 9 → List (Fin 7)) (S : Finset (Fin 9)) : Finset (Fin 7 × Fin 7) :=
  (S.biUnion fun f => polyEdges (F f)) ∩ (Sᶜ.biUnion fun g => polyEdges (F g))

/-- One step of exploring the vertices touched by the edge set `B` along edges of `B`. -/
def exploreVertices (B : Finset (Fin 7 × Fin 7)) (T : Finset (Fin 7)) : Finset (Fin 7) :=
  T ∪ Finset.univ.filter (fun w => ∃ e ∈ B, (e.1 ∈ T ∧ w = e.2) ∨ (e.2 ∈ T ∧ w = e.1))

/-- The nonempty edge set `B` is one simple cycle: Every vertex lies on `0` or `2` edges of `B`, and
exploring along `B` from some touched vertex for 6 steps, enough for 7 vertices, reaches all touched
vertices. -/
def IsSingleCycle (B : Finset (Fin 7 × Fin 7)) : Prop :=
  B.Nonempty ∧ (∀ v : Fin 7, (B.filter (fun e => v = e.1 ∨ v = e.2)).card = 0 ∨
      (B.filter (fun e => v = e.1 ∨ v = e.2)).card = 2) ∧
    ∃ v : Fin 7, (∃ e ∈ B, v = e.1 ∨ v = e.2) ∧
      (exploreVertices B)^[6] {v} = Finset.univ.filter (fun w => ∃ e ∈ B, w = e.1 ∨ w = e.2)

/-- `S` is a combinatorial silhouette code of the polytope with faces `F`: `S` and its complement
are nonempty and connected in the dual graph, and the edges between them form one simple cycle. -/
def IsSilhouetteCode (F : Fin 9 → List (Fin 7)) (S : Finset (Fin 9)) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ IsSingleCycle (silhouetteEdges F S) ∧
    DualConnected (FacesAdjacent F) S ∧ DualConnected (FacesAdjacent F) Sᶜ

instance (adj : Fin 9 → Fin 9 → Bool) (S : Finset (Fin 9)) :
    Decidable (DualConnected adj S) := by
  unfold DualConnected; infer_instance

instance (B : Finset (Fin 7 × Fin 7)) : Decidable (IsSingleCycle B) := by
  unfold IsSingleCycle; infer_instance

instance (F : Fin 9 → List (Fin 7)) (S : Finset (Fin 9)) : Decidable (IsSilhouetteCode F S) := by
  unfold IsSilhouetteCode; infer_instance

/-- The 9 faces of type 29 as cyclic vertex lists (`sevenTypeFaces 28` of the proof). -/
def type29Faces : Fin 9 → List (Fin 7) :=
  ![[0,1,2],[0,1,5],[0,2,3],[0,3,5],[1,2,4],[1,4,6,5],[2,3,4],[3,4,6],[3,5,6]]

/-- **Counts of silhouette codes.** Of the `2^9` sets of front faces, exactly 174 are
combinatorially possible for type 24 and 198 for type 29. Reversing the view swaps `S` and `Sᶜ`, so
exactly 87 and 99 of them contain face 0. These are combinatorial possibilities: The count does not
claim that a code is realized by a view of a given polytope. -/
def SilhouetteCodeCounts : Prop :=
  (Finset.univ.filter (IsSilhouetteCode type24Faces)).card = 174 ∧
  (Finset.univ.filter (IsSilhouetteCode type29Faces)).card = 198 ∧
  (Finset.univ.filter (fun S => (0 : Fin 9) ∈ S ∧ IsSilhouetteCode type24Faces S)).card = 87 ∧
  (Finset.univ.filter (fun S => (0 : Fin 9) ∈ S ∧ IsSilhouetteCode type29Faces S)).card = 99

end SilhouetteCodes

/-! ## Torque forms -/

section TorqueForms

open Matrix

/-- The covector `ι_x ω = det (x, ·)` on the screen `ℝ²`, as a vector: `det (x, y) = tfJ x ⬝ᵥ y`. -/
def tfJ (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 1, x 0]

/-- The area form `det (a, b)` of the screen `ℝ²`. -/
def tfDet (a b : Fin 2 → ℝ) : ℝ := a 0 * b 1 - a 1 * b 0

/-- The symmetric product `f ⊙ ι_x ω` as a matrix: the form
`(y, y') ↦ (f(y) det (x, y') + f(y') det (x, y)) / 2`. -/
noncomputable def torqueTerm (x f : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![f 0 * tfJ x 0, (f 0 * tfJ x 1 + f 1 * tfJ x 0) / 2;
     (f 0 * tfJ x 1 + f 1 * tfJ x 0) / 2, f 1 * tfJ x 1]

/-- The torque form `S_f = Σ_i f_i ⊙ ι_{x_i} ω` of covector loads `f i` at screen points `x i`. -/
noncomputable def torqueForm {n : ℕ} (x f : Fin n → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ i, torqueTerm (x i) (f i)

/-- **Torque forms (Theorem T, algebraic content).** A *load* puts a force `f i` on each screen
point `x i` of depth `z i`. It is *balanced* if `Σ f i = 0` and `Σ z i • f i = 0`, so that
translations and tilts do no work on it, and only spin remains. One symmetric form `S_f` holds its
torque in every screen metric at once. In the order of the formula: `S_f` is symmetric; for a
balanced load it is unchanged by the shears `x i ↦ x i + z i • a + b`; the torque in the metric
`g = AᵀA` is `√(det g) · tr (g⁻¹ S_f)`; and two opposite parallel forces have indefinite `S_f`, with
zero torque at `g` exactly when they form a horizontal double normal in `g`.

This is the algebra only. The criterion it serves, that a view is free exactly when the torques of
the extreme balanced loads have one sign, is not stated here. -/
def TorqueForms : Prop :=
  (∀ (n : ℕ) (x f : Fin n → Fin 2 → ℝ), (torqueForm x f)ᵀ = torqueForm x f) ∧
  (∀ (n : ℕ) (x f : Fin n → Fin 2 → ℝ) (z : Fin n → ℝ),
    ∑ i, f i = 0 → ∑ i, z i • f i = 0 → ∀ a b : Fin 2 → ℝ,
      torqueForm (fun i => x i + z i • a + b) f = torqueForm x f) ∧
  (∀ (n : ℕ) (x f : Fin n → Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ), 0 < A.det →
    ∑ i, tfDet (A *ᵥ x i) ((Aᵀ)⁻¹ *ᵥ f i) =
      Real.sqrt (Aᵀ * A).det * ((Aᵀ * A)⁻¹ * torqueForm x f).trace) ∧
  (∀ (nn q c : Fin 2 → ℝ) (m : ℝ), m ≠ 0 → nn ⬝ᵥ (q - c) ≠ 0 →
    (torqueForm ![q, c] ![m • nn, (-m) • nn]).det < 0 ∧
    ∀ g : Matrix (Fin 2) (Fin 2) ℝ, g.PosDef →
      (((g⁻¹ * torqueForm ![q, c] ![m • nn, (-m) • nn]).trace = 0) ↔
        tfJ nn ⬝ᵥ (g *ᵥ (q - c)) = 0))

end TorqueForms

/-- **Face-normal views (Lemma FN (iii), the half-plane case).** Look straight at a face, placed at
depth `0`: Its vertices form the polygon, and the remaining vertices have positive depth and project
into the closed polygon, some perhaps onto its boundary. If a single tilt `d` moves all of those
strictly inside, that is, it has `det(e_i, u, d) > 0` for every side `e_i` touched by a remaining
vertex, then `x` has a unimodal view. The tilted view has the planar face as its rim. With
`UnimodalViewIsRupert`, `x` is Rupert. -/
def FaceNormalHalfPlane : Prop :=
  ∀ (x : Fin 7 → ℝ³) (k : ℕ) [NeZero k] (lab : ZMod k → Fin 7) (u d : ℝ³),
    3 ≤ k → Function.Injective lab →
    (∀ i, ⟪x (lab i), u⟫ = 0) →
    (∀ i j, j ≠ i → j ≠ i + 1 →
      0 < det3 (x (lab (i + 1)) - x (lab i)) (x (lab j) - x (lab i)) u) →
    (∀ m, (∀ j, m ≠ lab j) → 0 < ⟪x m, u⟫ ∧
      ∀ i, 0 ≤ det3 (x (lab (i + 1)) - x (lab i)) (x m - x (lab i)) u) →
    d ≠ 0 → ⟪d, u⟫ = 0 →
    (∀ i, (∃ m, (∀ j, m ≠ lab j) ∧
        det3 (x (lab (i + 1)) - x (lab i)) (x m - x (lab i)) u = 0) →
      0 < det3 (x (lab (i + 1)) - x (lab i)) u d) →
    HasUnimodalView x

/-- **The failure of the converse is not confined to one shape.** There are seven points in `ℝ³`
with a quadrilateral face, and a tolerance, such that every nearby seven points that still have a
quadrilateral face (the same four kept coplanar, the other three strictly below) have all vertices
exposed, a first-order passage, and no unimodal view. Closeness is measured in each point
separately. So the failure of `FirstOrderPassageNoUnimodalView` holds on a whole
neighborhood inside the family of point sets with a planar quadrilateral. -/
def ExistsOpenFamilyWithoutUnimodalView : Prop :=
  ∃ (x₀ : Fin 7 → ℝ³) (ε : ℝ), 0 < ε ∧ HasQuadFace x₀ ∧
    ∀ x : Fin 7 → ℝ³, (∀ i, dist (x i) (x₀ i) < ε) → HasQuadFace x →
      (∀ i, ∃ c : ℝ³, ∀ j, j ≠ i → ⟪c, x j⟫ < ⟪c, x i⟫) ∧
      HasFirstOrderPassage (univ.image x) ∧ ¬ HasUnimodalView x

section TricappedNoperts

open scoped RealInnerProductSpace EuclideanGeometry

open scoped EuclideanGeometry

section PentagonalCones

open Matrix

/-- **Every pentagonal cone is self-polar for exactly one inner product.** (Gauss's pentagramma mirificum.) Let `v 0, …, v 4` span a cone in space with five
extreme rays, in this cyclic order: For each `i` the other three vectors are strictly on the positive side of the plane through `v i` and `v (i + 1)`. Then there is an inner
product, given by a positive definite matrix `G`, for which `v i` and `v (i + 2)` are perpendicular for all `i` (modulo 5). Every symmetric matrix that satisfies these five
equations is a multiple of `G`. For this inner product the cone is its own dual: A vector `y` has nonnegative products with all `v i` if and only if it is a
combination of the `v i` with nonnegative coefficients.

So the corner of a solid at a vertex of degree 5 has one distinguished shape up to linear maps. For a corner of degree 3 the same property would only say that the
three edges are perpendicular.

Why: A symmetric matrix has six entries, and there are five equations. In the basis `v 0`, `v 2`, `v 3` they can be solved explicitly, and the
signs of the determinants show that the solution is positive definite. The vector `v (i + 3)` is perpendicular to `v i` and `v (i + 1)`, so it is the inner normal of the face of the cone
between them. -/
def PentagonalConeIsSelfPolar : Prop :=
  ∀ v : Fin 5 → Fin 3 → ℝ, (∀ i j, j ≠ i → j ≠ i + 1 → 0 < (Matrix.of ![v i, v (i + 1), v j]).det) →
    ∃ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef ∧ (∀ i, v i ⬝ᵥ G *ᵥ v (i + 2) = 0) ∧
      (∀ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm → (∀ i, v i ⬝ᵥ H *ᵥ v (i + 2) = 0) → ∃ c : ℝ, H = c • G) ∧
      ∀ y, (∀ i, 0 ≤ v i ⬝ᵥ G *ᵥ y) ↔ ∃ c : Fin 5 → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • v i

/-- **Every pentagonal cone has a self-polar linear image.** This is `PentagonalConeIsSelfPolar` in terms of linear maps. The cone is as there. There is a linear bijection `A` such that `A (v i)`
and `A (v (i + 2))` are perpendicular for all `i` (modulo 5), and any other linear map with this property is `A` followed by a similarity (or zero): It multiplies all lengths by the same factor.

Why: Write the matrix `G` as `Aᵀ A`. -/
def PentagonalConeHasSelfPolarImage : Prop :=
  ∀ v : Fin 5 → ℝ³, (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (v i) (v (i + 1)) (v j)) →
    ∃ A : ℝ³ ≃ₗ[ℝ] ℝ³, (∀ i, ⟪A (v i), A (v (i + 2))⟫ = 0) ∧
      ∀ A' : ℝ³ →ₗ[ℝ] ℝ³, (∀ i, ⟪A' (v i), A' (v (i + 2))⟫ = 0) → ∃ c : ℝ, 0 ≤ c ∧ ∀ y, ‖A' y‖ = c * ‖A y‖

end PentagonalCones

end TricappedNoperts

section Stieltjes

/-- **Stieltjes decomposition of symmetric positive definite matrices with nonpositive off-diagonals.**
Every `n × n` Stieltjes matrix `G` has `G⁻¹ ≥ 0` entrywise, `d := G⁻¹ 1 > 0`, and decomposes as
`∑ k, μ k e_k e_kᵀ + ∑ i < j, lam i j (ξ i e_i - ξ j e_j)(ξ i e_i - ξ j e_j)ᵀ` with
`ξ k = μ k = 1 / d k > 0` and `lam i j = -G i j / (ξ i ξ j) ≥ 0`; conversely, any such sum
with `μ > 0`, `ξ > 0`, `lam ≥ 0` is symmetric positive definite with nonpositive off-diagonals. -/
def StieltjesDecomposition : Prop :=
  (∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ),
    G.PosDef → (∀ i j : Fin n, i ≠ j → G i j ≤ 0) →
    let d : Fin n → ℝ := Matrix.mulVec G⁻¹ fun _ => 1
    let ξ : Fin n → ℝ := fun k => 1 / d k
    let μ : Fin n → ℝ := ξ
    let lam : Fin n → Fin n → ℝ := fun i j => -G i j / (ξ i * ξ j)
    (∀ i j : Fin n, 0 ≤ G⁻¹ i j) ∧
    (∀ k, 0 < d k) ∧ (∀ k, 0 < μ k) ∧ (∀ i j, i < j → 0 ≤ lam i j) ∧
    G = (∑ k : Fin n, μ k • Matrix.vecMulVec (Pi.single k 1) (Pi.single k 1)) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          lam i j • Matrix.vecMulVec (ξ i • Pi.single i 1 - ξ j • Pi.single j 1)
                                     (ξ i • Pi.single i 1 - ξ j • Pi.single j 1)) ∧
  (∀ (n : ℕ) (μ ξ : Fin n → ℝ) (lam : Fin n → Fin n → ℝ),
    (∀ k, 0 < μ k) → (∀ k, 0 < ξ k) → (∀ i j, i < j → 0 ≤ lam i j) →
    let M : Matrix (Fin n) (Fin n) ℝ :=
      (∑ k : Fin n, μ k • Matrix.vecMulVec (Pi.single k 1) (Pi.single k 1)) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        lam i j • Matrix.vecMulVec (ξ i • Pi.single i 1 - ξ j • Pi.single j 1)
                                   (ξ i • Pi.single i 1 - ξ j • Pi.single j 1)
    M.PosDef ∧ ∀ i j : Fin n, i ≠ j → M i j ≤ 0)

end Stieltjes

section DeterminantCover

open scoped Matrix

/-- **The determinant criterion for covering all directions.** For each `j` let `L j` be a set of vectors in `ℝⁿ`, and take the cone of the directions `d` that have a positive scalar product with every vector of `L j`. These `n` cones and their negatives cover all directions `d ≠ 0` if and only if the determinants of all matrices whose `j`-th row is in `L j` are all positive, or are all negative.

The sets need not be finite or nonempty. If all of them are finite, this is a test with finitely many determinants. -/
def DeterminantCoveringCriterion : Prop :=
  ∀ (n : ℕ) (L : Fin n → Set (Fin n → ℝ)),
    (∀ d : Fin n → ℝ, d ≠ 0 → ∃ j, (∀ l ∈ L j, 0 < l ⬝ᵥ d) ∨ ∀ l ∈ L j, l ⬝ᵥ d < 0) ↔
      (∀ M : Matrix (Fin n) (Fin n) ℝ, (∀ j, M j ∈ L j) → 0 < M.det) ∨
        ∀ M : Matrix (Fin n) (Fin n) ℝ, (∀ j, M j ∈ L j) → M.det < 0

/-- **Fewer than `n` such cones never cover.** With `m < n` nonempty sets of vectors in `ℝⁿ`, there is a direction `d ≠ 0` that is in none of the `m` cones and in none of their negatives. -/
def FewerThanDimensionConesDoNotCover : Prop :=
  ∀ (m n : ℕ) (L : Fin m → Set (Fin n → ℝ)), m < n → (∀ j, (L j).Nonempty) →
    ∃ d : Fin n → ℝ, d ≠ 0 ∧ ∀ j, ¬ (∀ l ∈ L j, 0 < l ⬝ᵥ d) ∧ ¬ (∀ l ∈ L j, l ⬝ᵥ d < 0)

end DeterminantCover

end MinimalityExtra
