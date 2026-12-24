module

public import Pipeline.KCapPoint
public import Pipeline.ArcCapCover
public import Pipeline.CapStrict

@[expose] public section

/-!
# Balanced certificates for a quarter of the views near a mirror normal

Near the normal `X` of a mirror of a solid the views are `u = X + a A + b B`. If the symmetries of the solid allow `0 ≤ a, b ≤ μ₀`, only a quarter of a square
of views is left. The Cayley vector of the relative rotation is `w = ω₀ W₀ + ω₁ W₁ + ω₂ W₂`, where `ω₂` is of second order: `|ω₀| ≤ R₀ μ₀`, `|ω₁| ≤ R₁ μ₀`,
`|ω₂| ≤ R₂ μ₀²`. The charts blow up the point `a = b = 0`, `w = 0`:

  `(a, b) = μ e (1, τ)` or `μ e (τ, 1)`,  `ω = (μ s₀, μ s₁, μ² s₂)`,

and `(e, s)` is on the boundary of `[0, 1] × ∏ [-R i, R i]`. The range `0 ≤ τ ≤ 1` is cut at one point for each of the two orders of `a` and `b`, so that a
line of views where the shadow changes its shape can be a side of the boxes. The variables of a chart are `(μ, t, y₂, y₃, y₄)`, where `t` runs from 0 to 1 on
the piece of `τ`:

* `fe`: `e = 1`, `s = (y₂, y₃, y₄)`;
* `face k σ`: `e = y₂`, `s k = σ R k`, the other two are `y₃`, `y₄`;
* `cone k σ`: `e = 1`, `s i = c i y₂ v i`, where `v` is on the face `(k, σ)` of the cube `[-1, 1]³`. These charts cover the boxes of `fe` with `|s i| ≤ c i`.

A box of a chart is excluded by a balanced witness (`Leaf.not_fits_of_prepare`), or since the pose is not in the cell of the mirror (`tiePoly`): with the matrix
`Q`, where `-Q` is the reflection, the relative rotation `H_u R Q` has a larger trace than `R`.

`eq_zero_of_fits`: with a checked certificate, the identity is the only fit with contact in the cap.
-/

namespace Noperts.Pipeline.KCap.QuarterCap

open Noperts.Pipeline.KCap.PVec
open Noperts.Pipeline.Cap (CTree treeParts check_treeParts weighted_cube)
open Noperts.Pipeline.ArcCap (sym Mem inBox_vec mem_sym mem_zero mem_one exists_sign eval_faceCoord_of)
open scoped Matrix

variable {K : Type} [ExactScalarOps K]

/-- The frame, the matrix `Q` of the mirror by its columns, and the sizes of a cap. -/
structure Setup (K : Type) where
  X : KVec K
  A : KVec K
  B : KVec K
  W : Fin 3 → KVec K
  Q : Fin 3 → KVec K
  mu0 : ℚ
  R : Fin 3 → ℚ
  c : Fin 3 → ℚ
  /-- Where the range of `τ` is cut, for `b ≤ a` (`false`) and for `a ≤ b` (`true`). -/
  cut : Bool → ℚ

def Setup.Ok (s : Setup K) : Prop := 0 ≤ s.mu0 ∧ (∀ i, 0 < s.R i) ∧ (∀ i, 0 < s.c i) ∧ ∀ b, 0 < s.cut b ∧ s.cut b < 1

instance (s : Setup K) : Decidable s.Ok := by unfold Setup.Ok; infer_instance

inductive Kind where
  | fe
  | face (k : Fin 3) (sg : Bool)
  | cone (k : Fin 3) (sg : Bool)
deriving DecidableEq, Repr

/-- `side`: whether `a ≤ b`. `upper`: whether `τ` is above the cut. -/
structure ChartId where
  side : Bool
  upper : Bool
  kind : Kind
deriving DecidableEq, Repr

def allKinds : List Kind := .fe :: (List.finRange 3).flatMap fun k => [true, false].flatMap fun sg => [.face k sg, .cone k sg]

def allCharts : List ChartId := [false, true].flatMap fun side => [false, true].flatMap fun upper => allKinds.map (⟨side, upper, ·⟩)

theorem mem_allCharts (id : ChartId) : id ∈ allCharts := by
  obtain ⟨side, upper, k⟩ := id
  have hk : k ∈ allKinds := by
    rcases k with _ | ⟨k, sg⟩ | ⟨k, sg⟩
    · simp [allKinds]
    all_goals cases sg <;> simp [allKinds]
  cases side <;> cases upper <;> simp [allCharts, hk]

/-! ### The polynomials of a chart -/

/-- The ends of a piece of the range of `τ`. -/
def Setup.piece (s : Setup K) (side upper : Bool) : ℚ × ℚ := if upper then (s.cut side, 1) else (0, s.cut side)

def tauP (s : Setup K) (id : ChartId) : KPoly K 5 :=
  KPoly.add 5 (pconst (s.piece id.side id.upper).1)
    (KPoly.mul 5 (pconst ((s.piece id.side id.upper).2 - (s.piece id.side id.upper).1)) (pvar 1))

def eP : Kind → KPoly K 5
  | .face _ _ => pvar 2
  | _ => kOne

def sP (s : Setup K) : Kind → Fin 3 → KPoly K 5
  | .fe, i => pvar i.succ.succ
  | .face k sg, i => faceCoord 3 k sg (s.R k) i
  | .cone k sg, i => KPoly.mul 5 (pconst (s.c i)) (KPoly.mul 5 (pvar 2) (faceCoord 3 k sg 1 i))

/-- The view `X + a A + b B`. -/
def viewP (s : Setup K) (id : ChartId) : PVec K :=
  let m := KPoly.mul 5 (pvar 0) (eP id.kind)
  let n := KPoly.mul 5 m (tauP s id)
  PVec.add (PVec.const s.X)
    (PVec.add (PVec.smul (if id.side then n else m) (PVec.const s.A)) (PVec.smul (if id.side then m else n) (PVec.const s.B)))

/-- The Cayley vector `μ s₀ W₀ + (μ s₁ W₁ + μ² s₂ W₂)`. -/
def rotP (s : Setup K) (id : ChartId) : PVec K :=
  PVec.add (PVec.smul (KPoly.mul 5 (pvar 0) (sP s id.kind 0)) (PVec.const (s.W 0)))
    (PVec.add (PVec.smul (KPoly.mul 5 (pvar 0) (sP s id.kind 1)) (PVec.const (s.W 1)))
      (PVec.smul (KPoly.mul 5 (KPoly.mul 5 (pvar 0) (pvar 0)) (sP s id.kind 2)) (PVec.const (s.W 2))))

/-- The ranges of the two free coordinates of a face. -/
def Setup.free (s : Setup K) (k : Fin 3) : ℚ × ℚ := if k = 0 then (s.R 1, s.R 2) else if k = 1 then (s.R 0, s.R 2) else (s.R 0, s.R 1)

/-- The root box of a chart, as (lower end, width). -/
def rootBox (s : Setup K) (id : ChartId) : Box :=
  match id.kind with
  | .fe => ![(0, s.mu0), (0, 1), sym (s.R 0), sym (s.R 1), sym (s.R 2)]
  | .face k _ => ![(0, s.mu0), (0, 1), (0, 1), sym (s.free k).1, sym (s.free k).2]
  | .cone _ _ => ![(0, s.mu0), (0, 1), (0, 1), (-1, 2), (-1, 2)]

/-- The blow-up variables. If one of them is 0, the rotation is the identity. -/
def blowVars : Kind → List (Fin 5)
  | .cone _ _ => [0, 2]
  | _ => [0]

/-! ### The cell of the mirror -/

def kbasis (j : Fin 3) : KVec K := fun i => if i = j then ExactScalarOps.one else ExactScalarOps.zero

/-- `2 u · (N Q u) - |u|² (tr (N Q) + tr N)`, where `N` is the numerator of the Cayley rotation of `w`. -/
def tiePoly (u w : PVec K) (Q : Fin 3 → KVec K) : KPoly K 5 :=
  let NQ : Fin 3 → PVec K := fun j => PVec.force (cayleyNum w (Q j))
  let N : Fin 3 → PVec K := fun j => PVec.force (cayleyNum w (kbasis j))
  let NQu : PVec K := PVec.add (PVec.smul (u 0) (NQ 0)) (PVec.add (PVec.smul (u 1) (NQ 1)) (PVec.smul (u 2) (NQ 2)))
  let tr : KPoly K 5 := KPoly.add 5 (KPoly.add 5 (NQ 0 0) (NQ 1 1)) (KPoly.add 5 (NQ 2 2) (KPoly.add 5 (KPoly.add 5 (N 0 0) (N 1 1)) (N 2 2)))
  KPoly.sub 5 (KPoly.mul 5 kTwo (PVec.dot u NQu)) (KPoly.mul 5 (PVec.dot u u) tr)

/-- The matrix with the columns `Q`. -/
noncomputable def colMat [ExactScalarVal K] (Q : Fin 3 → KVec K) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => kval (Q j) i

theorem eval_tiePoly [ExactScalarVal K] (uP wP : PVec K) (Q : Fin 3 → KVec K) (y : Fin 5 → ℝ) :
    let u := uP.eval y
    let w := wP.eval y
    let N := cayleyNumeratorMatrix (w 0) (w 1) (w 2)
    KPoly.eval 5 (tiePoly uP wP Q) y =
      2 * Pipeline.PVec.rdot u ((N * colMat Q).mulVec u) - Pipeline.PVec.rdot u u * (Matrix.trace (N * colMat Q) + Matrix.trace N) := by
  have hb : ∀ j i : Fin 3, kval (kbasis (K := K) j) i = if i = j then 1 else 0 := by
    intro j i; simp only [kval, kbasis]; split_ifs <;> simp [ExactScalarVal.val_one, ExactScalarVal.val_zero]
  have e : ∀ (v : KVec K) (k : Fin 3), KPoly.eval 5 (cayleyNum wP v k) y = rcayleyNum (wP.eval y) (kval v) k :=
    fun v k => congrFun (eval_cayleyNum wP v y) k
  have eu : ∀ k, KPoly.eval 5 (uP k) y = uP.eval y k := fun k => rfl
  simp only [tiePoly, PVec.force_eq, KPoly.eval_sub, KPoly.eval_mul, PVec.eval_dot, KPoly.eval_add, eval_kTwo, PVec.eval_add, PVec.eval_smul, eval_cayleyNum,
    e, eu]
  generalize uP.eval y = u
  generalize wP.eval y = w
  simp only [rcayleyNum, colMat, hb, rdot, rcross, Pipeline.PVec.rdot, cayleyNumeratorMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, Matrix.trace,
    Matrix.diag, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp
  ring

/-! ### Good points -/

/-- The solid with the vertices `V`. -/
noncomputable def hull [ExactScalarVal K] (V : Array (KVec K)) : Set ℝ³ := convexHull ℝ {v | ∃ vj ∈ V.toList.map kval, v = Cap.toEuc vj}

/-- With the view `u` and the Cayley vector `w`, a fit with contact in the cell of the mirror is the identity. -/
def PoseGood [ExactScalarVal K] (V : Array (KVec K)) (Q : Fin 3 → KVec K) (u w : Fin 3 → ℝ) : Prop :=
  ∀ (p : MatrixPose) (ξ : ℝ), p.view = ξ • u → p.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) →
    Matrix.trace (halfTurnMat p.view * p.relativeRotation * colMat Q) ≤ Matrix.trace p.relativeRotation → FitsWithin 0 p (hull V) → w = 0

theorem poseGood_of_tiePoly [ExactScalarVal K] (V : Array (KVec K)) (uP wP : PVec K) (Q : Fin 3 → KVec K) (y : Fin 5 → ℝ)
    (h : 0 < KPoly.eval 5 (tiePoly uP wP Q) y) : PoseGood V Q (uP.eval y) (wP.eval y) := by
  intro p ξ hview hR hcell _
  exfalso
  have hsq := view_sq_sum p
  rw [Fin.sum_univ_three, hview] at hsq
  simp only [Pi.smul_apply, smul_eq_mul] at hsq
  have hξ : ξ ≠ 0 := by rintro rfl; norm_num at hsq
  rw [eval_tiePoly] at h
  rw [hview, halfTurnMat_smul ξ hξ, hR] at hcell
  generalize uP.eval y = u at h hcell hsq
  generalize wP.eval y = w at h hcell
  have hu : 0 < Pipeline.PVec.rdot u u := by
    have h0 : 0 ≤ Pipeline.PVec.rdot u u := by simp only [Pipeline.PVec.rdot]; nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]
    refine h0.lt_of_ne fun h1 => ?_
    simp only [Pipeline.PVec.rdot] at h1
    nlinarith [congrArg (fun x => ξ ^ 2 * x) h1]
  have hD : 0 < 1 + Pipeline.PVec.rdot w w := by
    simp only [Pipeline.PVec.rdot]; nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]
  have hid := Cap.trace_halfTurn_sub u w hu.ne' (colMat Q)
  simp only [] at hid h
  rw [← hid] at h
  linarith [(mul_pos_iff_of_pos_left (mul_pos hD hu)).mp h]

/-! ### Certificates -/

/-- A chart of a certificate: its witnesses, and a subdivision of the root box whose leaves name witnesses. -/
structure Chart where
  id : ChartId
  wits : Array Leaf
  tree : CTree

/-- The box is in the part `|s i| ≤ c i` of the chart `fe`, which the charts `cone` cover. -/
def coneOk (s : Setup K) (k : Kind) (box : Box) : Bool :=
  decide (k = .fe) && decide (∀ i : Fin 3, -s.c i ≤ (box i.succ.succ).1 ∧ (box i.succ.succ).1 + (box i.succ.succ).2 ≤ s.c i)

def leafOk (cache : Array (Option (LeafPolys K))) (vars : List (Fin 5)) (i : ℕ) (box : Box) : Bool :=
  match cache[i]? with
  | some (some P) => P.check vars box
  | _ => false

/-- The check of a chart, with the subtrees at depth `d` as parallel tasks. -/
def chartOk (V : Array (KVec K)) (s : Setup K) (d : ℕ) (e : Chart) : Bool :=
  let root := rootBox s e.id
  let vars := blowVars e.id.kind
  let cd := chartDataOf (PVec.force (viewP s e.id)) (PVec.force (rotP s e.id)) V
  let cache := e.wits.map (Leaf.prepare V cd vars root)
  let tie := DPoly.of (divVars vars (tiePoly cd.u cd.w s.Q))
  let parts := (treeParts d e.tree root).toArray
  ParallelBool.allParB (fun k => match parts[k]? with
    | some t => t.1.check (leafOk cache vars) (tie.pos vars) (coneOk s e.id.kind) t.2
    | none => true) parts.size parts.size

/-- The check of a certificate: Each chart is there, and is good. -/
def certOk (V : Array (KVec K)) (s : Setup K) (d : ℕ) (cert : List Chart) : Bool :=
  decide s.Ok && allCharts.all fun id => match cert.find? fun e => e.id = id with
    | some e => chartOk V s d e
    | none => false

/-! ### Values of the polynomials -/

section values

variable [ExactScalarVal K]

/-- The view `X + a A + b B`, where `(a, b) = m (1, τ)` or `m (τ, 1)`. -/
noncomputable def viewR (s : Setup K) (side : Bool) (m τ : ℝ) : Fin 3 → ℝ :=
  kval s.X + ((if side then m * τ else m) • kval s.A + (if side then m else m * τ) • kval s.B)

/-- The Cayley vector `μ s₀ W₀ + (μ s₁ W₁ + μ² s₂ W₂)`. -/
noncomputable def rotR (s : Setup K) (μ : ℝ) (σ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (μ * σ 0) • kval (s.W 0) + ((μ * σ 1) • kval (s.W 1) + (μ * μ * σ 2) • kval (s.W 2))

noncomputable def tauR (s : Setup K) (side upper : Bool) (t : ℝ) : ℝ :=
  (s.piece side upper).1 + ((s.piece side upper).2 - (s.piece side upper).1) * t

theorem eval_viewP (s : Setup K) (id : ChartId) (y : Fin 5 → ℝ) :
    (viewP s id).eval y = viewR s id.side (y 0 * KPoly.eval 5 (eP (K := K) id.kind) y) (tauR s id.side id.upper (y 1)) := by
  obtain ⟨side, upper, k⟩ := id
  cases side <;> simp [viewP, viewR, tauP, tauR, PVec.eval_add, PVec.eval_smul, PVec.eval_const, KPoly.eval_mul, KPoly.eval_add, eval_pconst, eval_pvar]

theorem eval_rotP (s : Setup K) (id : ChartId) (y : Fin 5 → ℝ) :
    (rotP s id).eval y = rotR s (y 0) fun i => KPoly.eval 5 (sP s id.kind i) y := by
  simp only [rotP, rotR, PVec.eval_add, PVec.eval_smul, PVec.eval_const, KPoly.eval_mul, eval_pvar]

theorem rotP_tip (s : Setup K) (id : ChartId) (y : Fin 5 → ℝ) (h : ∃ i ∈ blowVars id.kind, y i = 0) : (rotP s id).eval y = 0 := by
  obtain ⟨i, hi, h0⟩ := h
  rw [eval_rotP]
  obtain ⟨side, upper, k⟩ := id
  rcases k with _ | ⟨k, sg⟩ | ⟨k, sg⟩ <;> simp only [blowVars, List.mem_cons, List.not_mem_nil, or_false] at hi
  · subst hi; simp [rotR, h0]
  · subst hi; simp [rotR, h0]
  · rcases hi with rfl | rfl
    · simp [rotR, h0]
    · simp [rotR, sP, KPoly.eval_mul, eval_pvar, h0]

omit [ExactScalarOps K] [ExactScalarVal K] in
theorem rootBox_width {s : Setup K} (hs : s.Ok) (id : ChartId) : ∀ i, 0 ≤ (rootBox s id i).2 := by
  obtain ⟨h0, hR, -, -⟩ := hs
  have hR' : ∀ i, 0 ≤ (sym (s.R i)).2 := fun i => by simp only [sym]; linarith [hR i]
  obtain ⟨side, upper, k⟩ := id
  intro i
  rcases k with _ | ⟨k, sg⟩ | ⟨k, sg⟩
  · fin_cases i <;> simp [rootBox, h0] <;> exact hR' _
  · fin_cases i <;> simp [rootBox, h0] <;> fin_cases k <;> simp [Setup.free] <;> exact hR' _
  · fin_cases i <;> simp [rootBox, h0]

omit [ExactScalarOps K] [ExactScalarVal K] in
theorem rootBox_blow (s : Setup K) (id : ChartId) (y : Fin 5 → ℝ) (hy : KPoly.InBox (rootBox s id) y) : ∀ i ∈ blowVars id.kind, 0 ≤ y i := by
  obtain ⟨side, upper, k⟩ := id
  have h0 := (hy 0).1
  have h2 := (hy 2).1
  rcases k with _ | ⟨k, sg⟩ | ⟨k, sg⟩ <;> simp [blowVars, rootBox] at h0 h2 ⊢
  · exact h0
  · exact h0
  · exact ⟨h0, h2⟩

/-- **A checked chart**: Each point of its root box is good, or it is in the part of `fe` that the cones cover. -/
theorem chart_good {V : Array (KVec K)} {s : Setup K} {d : ℕ} {e : Chart} (hs : s.Ok) (h : chartOk V s d e = true) (y : Fin 5 → ℝ)
    (hy : KPoly.InBox (rootBox s e.id) y) :
    (e.id.kind = .fe ∧ ∀ i : Fin 3, |y i.succ.succ| ≤ s.c i) ∨ PoseGood V s.Q ((viewP s e.id).eval y) ((rotP s e.id).eval y) := by
  by_cases htip : ∃ i ∈ blowVars e.id.kind, y i = 0
  · exact Or.inr fun _ _ _ _ _ _ => rotP_tip s e.id y htip
  have hv : ∀ i ∈ blowVars e.id.kind, 0 < y i := fun i hi =>
    (rootBox_blow s e.id y hy i hi).lt_of_ne fun h0 => htip ⟨i, hi, h0.symm⟩
  have hw := rootBox_width hs e.id
  simp only [chartOk, PVec.force_eq] at h
  have hall := ParallelBool.all_of_parB h
  have htree : e.tree.check
      (leafOk (e.wits.map (Leaf.prepare V (chartDataOf (viewP s e.id) (rotP s e.id) V) (blowVars e.id.kind) (rootBox s e.id))) (blowVars e.id.kind))
      ((DPoly.of (divVars (blowVars e.id.kind) (tiePoly (viewP s e.id) (rotP s e.id) s.Q))).pos (blowVars e.id.kind)) (coneOk s e.id.kind)
      (rootBox s e.id) = true := by
    rw [← check_treeParts _ _ _ d, List.all_eq_true]
    intro t ht
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ht
    have := hall k (by simpa using (List.getElem?_eq_some_iff.mp hk).1)
    simpa only [List.getElem?_toArray, hk, chartDataOf] using this
  refine CTree.check_sound _ _ _ (fun z => z = y → (e.id.kind = .fe ∧ ∀ i : Fin 3, |z i.succ.succ| ≤ s.c i) ∨
    PoseGood V s.Q ((viewP s e.id).eval z) ((rotP s e.id).eval z)) ?_ ?_ ?_ e.tree _ hw htree y hy rfl
  · rintro i box hbw hleaf z hyb rfl
    right
    unfold leafOk at hleaf
    split at hleaf
    · next P hP =>
      rw [Array.getElem?_map] at hP
      obtain ⟨l, -, hl⟩ := Option.map_eq_some_iff.mp hP
      intro p ξ hview hR _ hfit
      exact absurd hfit (l.not_fits_of_prepare _ _ V _ _ P hl box hleaf hw hbw z hy hyb hv (hull V) rfl p ξ hview hR)
    · exact absurd hleaf (by simp)
  · rintro box hbw hprune z hyb rfl
    exact Or.inr (poseGood_of_tiePoly V _ _ _ z (eval_pos_of_divVars _ z hv _ (DPoly.pos_sound hprune hbw hyb hv)))
  · rintro box - hcone z hyb rfl
    simp only [coneOk, Bool.and_eq_true, decide_eq_true_eq] at hcone
    refine Or.inl ⟨hcone.1, fun i => abs_le.mpr ?_⟩
    have h1 : -(s.c i : ℝ) ≤ (box i.succ.succ).1 := by exact_mod_cast (hcone.2 i).1
    have h2 : ((box i.succ.succ).1 : ℝ) + (box i.succ.succ).2 ≤ s.c i := by exact_mod_cast (hcone.2 i).2
    exact ⟨h1.trans (hyb _).1, (hyb _).2.trans h2⟩

/-! ### The charts cover the cap -/

/-- What the charts of a checked certificate say. -/
def ChartsGood (V : Array (KVec K)) (s : Setup K) : Prop :=
  ∀ (id : ChartId) (y : Fin 5 → ℝ), KPoly.InBox (rootBox s id) y →
    (id.kind = .fe ∧ ∀ i : Fin 3, |y i.succ.succ| ≤ s.c i) ∨ PoseGood V s.Q ((viewP s id).eval y) ((rotP s id).eval y)

theorem chartsGood_of_cert {V : Array (KVec K)} {s : Setup K} {d : ℕ} {cert : List Chart} (h : certOk V s d cert = true) : s.Ok ∧ ChartsGood V s := by
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun id y hy => ?_⟩
  have h1 := h.2 id (mem_allCharts id)
  split at h1
  · next e he =>
    obtain rfl : e.id = id := by simpa using List.find?_some he
    exact chart_good h.1 h1 y hy
  · exact absurd h1 (by simp)

theorem good_cone {V : Array (KVec K)} {s : Setup K} (hs : s.Ok) (hg : ChartsGood V s) (side upper : Bool) {μ t : ℝ} {σ : Fin 3 → ℝ}
    (hμ : Mem (0, s.mu0) μ) (ht : Mem (0, 1) t) (hσ : ∀ i, |σ i| ≤ s.c i) :
    PoseGood V s.Q (viewR s side μ (tauR s side upper t)) (rotR s μ σ) := by
  have hc : ∀ i, (0 : ℝ) < s.c i := fun i => by exact_mod_cast hs.2.2.1 i
  obtain ⟨r, hr0, -, ⟨i0, hi0⟩, k, sg, v, hvk, hv1, hv⟩ := maxface (n := 3) (by norm_num) fun i => σ i / s.c i
  have hr1 : r ≤ 1 := by
    rw [← hi0, abs_div, abs_of_pos (hc i0)]
    exact (div_le_one (hc i0)).mpr (hσ i0)
  have hb := other3_bound k v hv1
  set y : Fin 5 → ℝ := ![μ, t, r, (other3 k v).1, (other3 k v).2] with hy
  have hin : KPoly.InBox (rootBox s ⟨side, upper, .cone k sg⟩) y :=
    inBox_vec hμ ht (mem_zero hr0 (by simpa using hr1)) (mem_one hb.1) (mem_one hb.2)
  rcases hg _ y hin with ⟨h, -⟩ | h
  · cases h
  have e : (fun i => KPoly.eval 5 (sP s (.cone k sg) i) y) = σ := by
    funext i
    simp only [sP, KPoly.eval_mul, eval_pconst, eval_pvar]
    rw [hy, eval_faceCoord_of k sg 1 v (by simpa using hvk) i]
    have h1 := hv i
    have h2 := (hc i).ne'
    simp only [Matrix.cons_val]
    rw [← h1]
    field_simp
  rw [eval_viewP, eval_rotP, e] at h
  simpa [y, eP, eval_kOne] using h

theorem good_of_cube {V : Array (KVec K)} {s : Setup K} (hs : s.Ok) (hg : ChartsGood V s) (side upper : Bool) {μ t e : ℝ} {σ : Fin 3 → ℝ}
    (hμ : Mem (0, s.mu0) μ) (ht : Mem (0, 1) t) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hσ : ∀ i, |σ i| ≤ s.R i) (hf : e = 1 ∨ ∃ k, |σ k| = s.R k) :
    PoseGood V s.Q (viewR s side (μ * e) (tauR s side upper t)) (rotR s μ σ) := by
  have m : ∀ i : Fin 3, Mem (sym (s.R i)) (σ i) := fun i => mem_sym (hσ i)
  rcases hf with rfl | ⟨k, hk⟩
  · by_cases hc : ∀ i, |σ i| ≤ s.c i
    · rw [mul_one]
      exact good_cone hs hg side upper hμ ht hc
    · set y : Fin 5 → ℝ := ![μ, t, σ 0, σ 1, σ 2] with hy
      have e : ∀ i : Fin 3, y i.succ.succ = σ i := fun i => by fin_cases i <;> rfl
      rcases hg ⟨side, upper, .fe⟩ y (inBox_vec hμ ht (m 0) (m 1) (m 2)) with ⟨-, h⟩ | h
      · exact absurd (fun i => e i ▸ h i) hc
      rw [eval_viewP, eval_rotP] at h
      simpa only [sP, eP, eval_pvar, eval_kOne, e, y, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  · obtain ⟨sg, hsg⟩ := exists_sign hk
    set y : Fin 5 → ℝ := ![μ, t, e, (other3 k σ).1, (other3 k σ).2] with hy
    have hfree : Mem (sym (s.free k).1) (other3 k σ).1 ∧ Mem (sym (s.free k).2) (other3 k σ).2 := by
      fin_cases k
      · exact ⟨m 1, m 2⟩
      · exact ⟨m 0, m 2⟩
      · exact ⟨m 0, m 1⟩
    rcases hg ⟨side, upper, .face k sg⟩ y (inBox_vec hμ ht (mem_zero he0 (by simpa using he1)) hfree.1 hfree.2) with ⟨h, -⟩ | h
    · cases h
    have e' : (fun i => KPoly.eval 5 (sP s (.face k sg) i) y) = σ := by
      funext i
      exact eval_faceCoord_of k sg _ σ (by push_cast; exact hsg) i _ _ _
    rw [eval_viewP, eval_rotP, e'] at h
    simpa [y, eP, eval_pvar] using h

omit [ExactScalarOps K] [ExactScalarVal K] in
/-- A ratio in `[0, 1]` is on one of the two pieces. -/
theorem exists_piece {s : Setup K} (hs : s.Ok) (side : Bool) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ∃ upper t, Mem (0, 1) t ∧ tauR s side upper t = τ := by
  obtain ⟨c0, c1⟩ := hs.2.2.2 side
  have c0' : (0 : ℝ) < s.cut side := by exact_mod_cast c0
  have c1' : (s.cut side : ℝ) < 1 := by exact_mod_cast c1
  rcases le_total τ (s.cut side) with h | h
  · refine ⟨false, τ / s.cut side, mem_zero (div_nonneg h0 c0'.le) (by simpa using (div_le_one c0').mpr h), ?_⟩
    simp [tauR, Setup.piece]
    field_simp
  · refine ⟨true, (τ - s.cut side) / (1 - s.cut side), mem_zero (div_nonneg (by linarith) (by linarith)) ?_, ?_⟩
    · simpa using (div_le_one (by linarith)).mpr (by linarith)
    · have : (1 : ℝ) - s.cut side ≠ 0 := by linarith
      simp [tauR, Setup.piece]
      field_simp
      ring

/-- The orders of the three coordinates of the rotation. -/
def order : Fin 3 → ℕ := ![1, 1, 2]

/-- **The charts cover the cap.** -/
theorem good_of_charts {V : Array (KVec K)} {s : Setup K} (hs : s.Ok) (hg : ChartsGood V s) {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ s.mu0) (hb0 : 0 ≤ b)
    (hb : b ≤ s.mu0) {ω : Fin 3 → ℝ} (hω : ∀ i, |ω i| ≤ s.R i * (s.mu0 : ℝ) ^ order i) :
    PoseGood V s.Q (kval s.X + (a • kval s.A + b • kval s.B)) (ω 0 • kval (s.W 0) + (ω 1 • kval (s.W 1) + ω 2 • kval (s.W 2))) := by
  -- the larger one of `a` and `b`, and the ratio
  obtain ⟨side, m, τ, hm0, hm1, hτ0, hτ1, hv⟩ : ∃ (side : Bool) (m τ : ℝ), 0 ≤ m ∧ m ≤ s.mu0 ∧ 0 ≤ τ ∧ τ ≤ 1 ∧
      kval s.X + (a • kval s.A + b • kval s.B) = viewR s side m τ := by
    rcases le_total b a with h | h
    · refine ⟨false, a, b / a, ha0, ha, div_nonneg hb0 ha0, div_le_one_of_le₀ h ha0, ?_⟩
      have : a * (b / a) = b := by
        rcases eq_or_ne a 0 with h0 | h0
        · rw [h0] at h ⊢; rw [zero_mul]; linarith
        · field_simp
      simp [viewR, this]
    · refine ⟨true, b, a / b, hb0, hb, div_nonneg ha0 hb0, div_le_one_of_le₀ h hb0, ?_⟩
      have : b * (a / b) = a := by
        rcases eq_or_ne b 0 with h0 | h0
        · rw [h0] at h ⊢; rw [zero_mul]; linarith
        · field_simp
      simp [viewR, this]
  obtain ⟨μ, e, σ, hμ0, hμ1, he0, he1, hme, hσ, hf⟩ := weighted_cube order (by intro i; fin_cases i <;> simp [order]) (fun i => (s.R i : ℝ))
    (fun i => by exact_mod_cast hs.2.1 i) s.mu0 m hm0 hm1 ω hω
  obtain ⟨upper, t, ht, rfl⟩ := exists_piece hs side hτ0 hτ1
  have h := good_of_cube hs hg side upper (mem_zero hμ0 hμ1) ht he0 he1 (fun i => (hσ i).2) hf
  rw [hv, hme]
  have hr : ω 0 • kval (s.W 0) + (ω 1 • kval (s.W 1) + ω 2 • kval (s.W 2)) = rotR s μ σ := by
    rw [(hσ 0).1, (hσ 1).1, (hσ 2).1]
    simp [rotR, order, sq]
  rw [hr]
  exact h

/-- **Fits with contact in the cap**: With a checked certificate, the only one in the cell of the mirror is the identity. -/
theorem eq_zero_of_fits {V : Array (KVec K)} {s : Setup K} {d : ℕ} {cert : List Chart} (h : certOk V s d cert = true) (p : MatrixPose) {ξ a b : ℝ}
    (hview : p.view = ξ • (kval s.X + (a • kval s.A + b • kval s.B))) (ha0 : 0 ≤ a) (ha : a ≤ s.mu0) (hb0 : 0 ≤ b) (hb : b ≤ s.mu0)
    {w ω : Fin 3 → ℝ} (hR : p.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2))
    (hw : w = ω 0 • kval (s.W 0) + (ω 1 • kval (s.W 1) + ω 2 • kval (s.W 2))) (hω : ∀ i, |ω i| ≤ s.R i * (s.mu0 : ℝ) ^ order i)
    (hcell : Matrix.trace (halfTurnMat p.view * p.relativeRotation * colMat s.Q) ≤ Matrix.trace p.relativeRotation) (hfit : FitsWithin 0 p (hull V)) :
    w = 0 := by
  obtain ⟨hs, hg⟩ := chartsGood_of_cert h
  subst hw
  exact good_of_charts hs hg ha0 ha hb0 hb hω p ξ hview hR hcell hfit

end values

/-! ### Reading a certificate -/

/-- A witness: `l n s`, then for each contact `a b m S_1 … S_m`, then the number of choices and `n` inner vertices for each of them. -/
def parseLeaf (line : String) : Leaf := Id.run do
  let t := (((line.splitOn " ").filter (· ≠ "")).map fun x => x.toInt?.getD 0).toArray
  let num : ℕ → ℕ := fun i => (t.getD i 0).toNat
  let n := num 1
  let mut i := 3
  let mut edges : Array (ℕ × ℕ) := #[]
  let mut outer : Array (List ℕ) := #[]
  for _ in [0:n] do
    edges := edges.push (num i, num (i + 1))
    let m := num (i + 2)
    outer := outer.push ((List.range m).map fun j => num (i + 3 + j))
    i := i + 3 + m
  let start := i + 1
  let inner := (List.range (num i)).map fun r => (List.range n).map fun k => num (start + r * n + k)
  return { s := (t.getD 2 0 : ℤ), edges := edges.toList, outer := outer.toList, inner }

/-- A subdivision in preorder, one node for each line: `s AXIS`, `l …` (a witness), `p` (the cell of the mirror), `c` (covered by the cones). Returns the
tree, the next line, and the different witnesses so far. -/
partial def parseTree (lines : Array String) (i : ℕ) (wits : Array String) : CTree × ℕ × Array String :=
  let line := lines.getD i ""
  if line.startsWith "s" then
    let a := ((line.drop 2).toString.trimAscii.toString.toNat?).getD 0
    let (l, j, wits) := parseTree lines (i + 1) wits
    let (r, k, wits) := parseTree lines j wits
    (.split ⟨a % 5, Nat.mod_lt _ (by norm_num)⟩ l r, k, wits)
  else if line.startsWith "l" then
    match wits.findIdx? (· == line) with
    | some w => (.leaf w, i + 1, wits)
    | none => (.leaf wits.size, i + 1, wits.push line)
  else if line.startsWith "p" then (.prune, i + 1, wits)
  else if line.startsWith "c" && !line.startsWith "chart" then (.cone, i + 1, wits)
  else (.fail, i, wits)

/-- The charts of a file. Each one starts with `chart u SIDE UPPER KIND K SIGN` (`SIDE` 0 or 2, `KIND` 0, 1, 2 for `fe`, `face`, `cone`). Nothing here has
to be trusted: `certOk` checks the result. -/
def decodeCert (lines : Array String) : List Chart := Id.run do
  let mut out : Array Chart := #[]
  let mut i := 0
  while i < lines.size do
    let t := (((lines.getD i "").splitOn " ").filter (· ≠ "")).toArray
    if t.getD 0 "" == "chart" then
      let num : ℕ → ℕ := fun j => ((t.getD j "").toNat?).getD 9
      let k : Fin 3 := ⟨num 5 % 3, Nat.mod_lt _ (by norm_num)⟩
      let kind : Kind := match num 4 with | 0 => .fe | 1 => .face k (num 6 == 1) | _ => .cone k (num 6 == 1)
      let (tree, j, wits) := parseTree lines (i + 1) #[]
      out := out.push ⟨⟨num 2 == 2, num 3 == 1, kind⟩, wits.map parseLeaf, tree⟩
      i := max j (i + 1)
    else i := i + 1
  return out.toList

/-- The main function of a program `name` that reads a certificate, checks it, and instantiates the claim `P`. With the argument `diag` it only prints the
result and the time of each chart. -/
def capMain (name claim : String) (V : Array (KVec K)) (s : Setup K) (d : ℕ) {P : Prop} (sound : ∀ cert, certOk V s d cert = true → P)
    (args : List String) : IO UInt32 := do
  let (file, diag) ← match args with
    | [f] => pure (f, false)
    | [f, "diag"] => pure (f, true)
    | _ => throw (IO.userError s!"usage: {name} <cap.cert> [diag]")
  let cert := decodeCert (← IO.FS.lines file)
  IO.println s!"cap: {cert.length} charts of {allCharts.length}, {V.size} vertices, {(cert.map (·.wits.size)).sum} witnesses"
  let t0 ← IO.monoMsNow
  if diag then
    for e in cert do
      let t1 ← IO.monoMsNow
      let r := chartOk V s d e
      IO.println s!"chart {repr e.id.kind} side {e.id.side} upper {e.id.upper}: {r}, {(← IO.monoMsNow) - t1} ms"
      (← IO.getStdout).flush
    return 0
  if h : certOk V s d cert = true then
    let _holds : PLift P := ⟨sound cert h⟩
    IO.println s!"valid strict cap certificate: {claim} verified, {(← IO.monoMsNow) - t0} ms"
    return 0
  else
    IO.eprintln s!"the strict cap check fails ({(← IO.monoMsNow) - t0} ms)"
    return 1

end Noperts.Pipeline.KCap.QuarterCap
