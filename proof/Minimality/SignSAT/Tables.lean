module
public import Minimality.SignSAT.Orient
/-!
# The sign-matrix SAT bridge (3): the two sign tables

`Shape.tri` and `Shape.nl` are search trees from a key (three differences, or three facets) to a
route, that is, a recipe for the sign of the determinant.  `rtOK` and `nrOK` check one route by
computation, `rtOK_sound` and `nrOK_sound` say that a checked route gives the true sign, and `TabOK`
is the check of all routes of both trees, a single `decide +kernel` per tree in the file of a type.
So no key needs a proof of its own.  The integer identities between differences are found by a search
over coefficients in `{-1, 0, 1}` (`detOK`).
-/

@[expose] public section
set_option autoImplicit false
set_option linter.concreteInstances false -- `[Shape]` and `[TieData]` are parameters without a type
open scoped RealInnerProductSpace
open Classical
namespace Minimality.SignSAT
open Minimality.H29.SAT Minimality.SATTree
variable [Shape] [ShapeOK] [OriTabOK]
omit [Shape] [ShapeOK] [OriTabOK] in
/-- The Gram identity for two normals orthogonal to `d`, against two vectors `u, v`. -/
theorem binet (a b d u v : ℝ³) (ha : ⟪a, d⟫ = 0) (hb : ⟪b, d⟫ = 0) :
    det3 a b d * det3 u v d = ⟪d, d⟫ * (⟪a, u⟫ * ⟪b, v⟫ - ⟪a, v⟫ * ⟪b, u⟫) := by
  have e : det3 a b d * det3 u v d =
      ⟪a, u⟫ * ⟪b, v⟫ * ⟪d, d⟫ + ⟪a, v⟫ * ⟪b, d⟫ * ⟪d, u⟫ + ⟪a, d⟫ * ⟪b, u⟫ * ⟪d, v⟫ -
      ⟪a, d⟫ * ⟪b, v⟫ * ⟪d, u⟫ - ⟪a, u⟫ * ⟪b, d⟫ * ⟪d, v⟫ - ⟪a, v⟫ * ⟪b, u⟫ * ⟪d, d⟫ := by
    simp only [det3_expand, inn3]; ring
  rw [e, ha, hb]; ring

/-- **The sign of `det3 Na Nb d` along a shared edge** `p q` of facets `a, b`, from the orientation of
a triple of `a`, with `r'` of `b` off `a` and `s'` of `a` off `b`. -/
theorem kap_sound {g : Geo} (hF : FacOK g) (hO : OriOK g) (a b p q r' s' : Nat)
    (hpa : inF a p = true) (hqa : inF a q = true) (hpb : inF b p = true) (hqb : inF b q = true)
    (hrb : inF b r' = true) (hra : inF a r' = false) (hsa : inF a s' = true) (hsb : inF b s' = false)
    (hr7 : r' < 7) (hs7 : s' < 7) (ho : oriv a p q s' ≠ 0) (hd : g.x p - g.x q ≠ 0) :
    0 < (-(oriv a p q s') : ℝ) * det3 (g.N a) (g.N b) (g.x p - g.x q) := by
  have ha : ⟪g.N a, g.x p - g.x q⟫ = 0 := hF.zero a p q hpa hqa
  have hb : ⟪g.N b, g.x p - g.x q⟫ = 0 := hF.zero b p q hpb hqb
  have B := binet (g.N a) (g.N b) (g.x p - g.x q) (g.x r' - g.x p) (g.x s' - g.x p) ha hb
  have i1 : ⟪g.N a, g.x s' - g.x p⟫ = 0 := hF.zero a s' p hsa hpa
  have i2 : ⟪g.N b, g.x r' - g.x p⟫ = 0 := hF.zero b r' p hrb hpb
  have p1 : 0 < ⟪g.N a, g.x p - g.x r'⟫ := hF.pos a p r' hr7 hpa hra
  have p2 : 0 < ⟪g.N b, g.x p - g.x s'⟫ := hF.pos b p s' hs7 hpb hsb
  have e1 : ⟪g.N a, g.x r' - g.x p⟫ = - ⟪g.N a, g.x p - g.x r'⟫ := by rw [← inner_neg_right, neg_sub]
  have e2 : ⟪g.N b, g.x s' - g.x p⟫ = - ⟪g.N b, g.x p - g.x s'⟫ := by rw [← inner_neg_right, neg_sub]
  have dd : 0 < ⟪g.x p - g.x q, g.x p - g.x q⟫ := real_inner_self_pos.mpr hd
  rw [i1, i2, e1, e2] at B
  have P : 0 < (-⟪g.N a, g.x p - g.x r'⟫) * (-⟪g.N b, g.x p - g.x s'⟫) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hDW : 0 < det3 (g.N a) (g.N b) (g.x p - g.x q) *
      det3 (g.x r' - g.x p) (g.x s' - g.x p) (g.x p - g.x q) := by
    rw [B]; nlinarith
  have Wd : det3 (g.x r' - g.x p) (g.x s' - g.x p) (g.x p - g.x q) = Bq g p q s' r' := by
    simp only [Bq, det3_expand, PiLp.sub_apply]; ring
  rw [Wd] at hDW
  have hb4 : 0 < -(oriv a p q s' : ℝ) * Bq g p q s' r' := by
    have o := oriv_sound hO a p q s' ho
    exact brk_fwd hF a p q s' r' hpa hqa hsa hr7 hra (oriv a p q s' : ℝ) o
  have hε : (0 : ℝ) < (oriv a p q s' : ℝ) * (oriv a p q s' : ℝ) :=
    mul_self_pos.2 (by exact_mod_cast ho)
  have hXY : 0 < (-(oriv a p q s' : ℝ) * det3 (g.N a) (g.N b) (g.x p - g.x q)) *
      (-(oriv a p q s' : ℝ) * Bq g p q s' r') := by
    have : (-(oriv a p q s' : ℝ) * det3 (g.N a) (g.N b) (g.x p - g.x q)) *
      (-(oriv a p q s' : ℝ) * Bq g p q s' r') = ((oriv a p q s' : ℝ) * (oriv a p q s' : ℝ)) *
        (det3 (g.N a) (g.N b) (g.x p - g.x q) * Bq g p q s' r') := by ring
    rw [this]; exact mul_pos hε hDW
  exact (pos_iff_pos_of_mul_pos hXY).mpr hb4

omit [ShapeOK] [OriTabOK] in
/-- Two distinct points separated by a facet differ. -/
theorem dne {g : Geo} (hF : FacOK g) (p q f : Nat) (hq : q < 7) (hp : inF f p = true) (hqf : inF f q = false) :
    g.x p - g.x q ≠ 0 := by
  intro h
  have := hF.pos f p q hq hp hqf
  rw [h] at this; simp at this

/-- The entry of a normal key along a shared edge: the constant times the facing of `c`. -/
def nlS (a p q s' c : Nat) : S3 := mul3 (cS (-(oriv a p q s'))) (fup3 c p q)

/-- **The product of a constant and a facing along a shared edge**, three valued. -/
private theorem nl_core3 {g : Geo} (hF : FacOK g) (hO : OriOK g) (a b c p q r' s' : Nat)
    (hpa : inF a p = true) (hqa : inF a q = true) (hpb : inF b p = true) (hqb : inF b q = true)
    (hrb : inF b r' = true) (hra : inF a r' = false) (hsa : inF a s' = true) (hsb : inF b s' = false)
    (hr7 : r' < 7) (hs7 : s' < 7) (hp7 : p < 7) (hq7 : q < 7)
    (ho : oriv a p q s' ≠ 0) (hd : g.x p - g.x q ≠ 0) :
    Sg3 (rho g) (nlS a p q s' c) (det3 (g.N a) (g.N b) (g.N c)) := by
  have K := kap_sound hF hO a b p q r' s' hpa hqa hpb hqb hrb hra hsa hsb hr7 hs7 ho hd
  have dd : 0 < ⟪g.x p - g.x q, g.x p - g.x q⟫ := real_inner_self_pos.mpr hd
  have ha : ⟪g.x p - g.x q, g.N a⟫ = 0 := by rw [real_inner_comm]; exact hF.zero a p q hpa hqa
  have hb : ⟪g.x p - g.x q, g.N b⟫ = 0 := by rw [real_inner_comm]; exact hF.zero b p q hpb hqb
  have id := det_perp (g.N a) (g.N b) (g.N c) (g.x p - g.x q) ha hb
  have e : det3 (g.N a) (g.N b) (g.N c) =
      (1 / ⟪g.x p - g.x q, g.x p - g.x q⟫) *
        (det3 (g.N a) (g.N b) (g.x p - g.x q) * ⟪g.N c, g.x p - g.x q⟫) := by
    rw [real_inner_comm (g.x p - g.x q) (g.N c)]; field_simp; linarith [id]
  have SA := Sg3_of_mulpos (rho_proper g) (n := -(oriv a p q s')) (by push_cast; exact K)
  have P := Sg3.mul3 (rho_proper g) (rho_gateOK g) SA (fup3_sound hF c p q hp7 hq7)
  rw [e]
  exact Sg3.scale (by positivity) P

/-- The check of a normal-table key: facets `a, b` share the edge `p q`, `r'` is a vertex of `b`
off `a`, `s'` of `a` off `b`, and the entry is the constant times the facing of `c`. -/
def nlChk (a b c p q r' s' : Nat) (ent : S3) : Bool :=
  inF a p && inF a q && inF b p && inF b q && inF b r' && !inF a r' && inF a s' && !inF b s' &&
  decide (r' < 7) && decide (s' < 7) && decide (p < 7) && decide (q < 7) &&
  decide (oriv a p q s' ≠ 0) && (List.range Shape.nF).any (fun f => inF f p && !inF f q) &&
  decide (ent = nlS a p q s' c)

/-- **A checked normal-table key is true** (for the rotation `a b c` of the key). -/
private theorem nl_chk3 {g : Geo} (hF : FacOK g) (hO : OriOK g) (a b c p q r' s' : Nat) (ent : S3)
    (h : nlChk a b c p q r' s' ent = true) :
    Sg3 (rho g) ent (det3 (g.N a) (g.N b) (g.N c)) := by
  simp only [nlChk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true,
    List.mem_range, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpa, hqa⟩, hpb⟩, hqb⟩, hrb⟩, hra⟩, hsa⟩, hsb⟩, hr7⟩, hs7⟩, hp7⟩, hq7⟩,
    ho⟩, ⟨f, hf8, hfpq⟩⟩, hent⟩ := h
  rw [hent]
  exact nl_core3 hF hO a b c p q r' s' hpa hqa hpb hqb hrb hra hsa hsb hr7 hs7 hp7 hq7 ho
    (dne hF p q f hq7 hfpq.1 hfpq.2)

/-- Rotation 0 of a key. -/
theorem nl_key0 {g : Geo} (hF : FacOK g) (hO : OriOK g) (r s t p q r' s' : Nat) (ent : S3)
    (h : nlChk s t r p q r' s' ent = true) : Sg3 (rho g) ent (det3 (g.N r) (g.N s) (g.N t)) := by
  have := nl_chk3 hF hO s t r p q r' s' ent h
  rw [det3_cyc]; exact this

/-- Rotation 1 of a key. -/
theorem nl_key1 {g : Geo} (hF : FacOK g) (hO : OriOK g) (r s t p q r' s' : Nat) (ent : S3)
    (h : nlChk t r s p q r' s' ent = true) : Sg3 (rho g) ent (det3 (g.N r) (g.N s) (g.N t)) := by
  have := nl_chk3 hF hO t r s p q r' s' ent h
  rw [det3_cyc, det3_cyc]; exact this

/-- Rotation 2 of a key. -/
theorem nl_key2 {g : Geo} (hF : FacOK g) (hO : OriOK g) (r s t p q r' s' : Nat) (ent : S3)
    (h : nlChk r s t p q r' s' ent = true) : Sg3 (rho g) ent (det3 (g.N r) (g.N s) (g.N t)) :=
  nl_chk3 hF hO r s t p q r' s' ent h

omit [ShapeOK] [OriTabOK] in
/-- A normal-table key that is an atom (no two of the three facets share an edge). -/
theorem nl_atom3 {g : Geo} (r s t : Nat) :
    Sg3 (rho g) (atomS (V.nv r s t)) (det3 (g.N r) (g.N s) (g.N t)) :=
  Sg3_atomG g (v := V.nv r s t) (by simp [rho])

/-! ### Differences of points as integer combinations -/

/-- Coefficient of point `i` in `x a - x b`. -/
def dl (a b i : Nat) : Int := (if a = i then 1 else 0) - (if b = i then 1 else 0)

/-- `x a - x b = α (x a1 - x b1) + β (x a2 - x b2) + γ (x a3 - x b3)`, checked on the coefficients. -/
def coOK (a b a1 b1 a2 b2 a3 b3 : Nat) (α β γ : Int) : Bool :=
  (List.range 7).all fun i => dl a b i == α * dl a1 b1 i + β * dl a2 b2 i + γ * dl a3 b3 i

omit [Shape] [ShapeOK] [OriTabOK] in
theorem dl_sum (x : Nat → ℝ³) (a b : Nat) (ha : a < 7) (hb : b < 7) (j : Fin 3) :
    (x a - x b) j = ∑ i ∈ Finset.range 7, (dl a b i : ℝ) * x i j := by
  simp only [dl, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, PiLp.sub_apply]
  simp [Finset.sum_ite_eq, ha, hb]

omit [Shape] [ShapeOK] [OriTabOK] in
theorem coOK_sound (x : Nat → ℝ³) {a b a1 b1 a2 b2 a3 b3 : Nat} {α β γ : Int}
    (h : coOK a b a1 b1 a2 b2 a3 b3 α β γ = true) (ha : a < 7) (hb : b < 7) (h1 : a1 < 7) (h1' : b1 < 7)
    (h2 : a2 < 7) (h2' : b2 < 7) (h3 : a3 < 7) (h3' : b3 < 7) (j : Fin 3) :
    (x a - x b) j = α * (x a1 - x b1) j + β * (x a2 - x b2) j + γ * (x a3 - x b3) j := by
  rw [dl_sum x a b ha hb, dl_sum x a1 b1 h1 h1', dl_sum x a2 b2 h2 h2', dl_sum x a3 b3 h3 h3',
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := (List.all_eq_true.mp h) i (List.mem_range.mpr (Finset.mem_range.mp hi))
  rw [beq_iff_eq] at this
  rw [this]; push_cast; ring

/-- The coefficients tried: 27 triples of `-1, 0, 1`. -/
def co27 : List (Int × Int × Int) :=
  [1, -1, 0].flatMap fun a => [0, 1, -1].flatMap fun b => [0, 1, -1].map fun c => (a, b, c)

/-- The coefficients of edge `e` in the basis of three point pairs. -/
def coOf (e a1 b1 a2 b2 a3 b3 : Nat) : Option (Int × Int × Int) :=
  co27.find? fun t => coOK (EA e) (EB e) a1 b1 a2 b2 a3 b3 t.1 t.2.1 t.2.2

omit [Shape] [ShapeOK] [OriTabOK] in
theorem coOf_spec {e a1 b1 a2 b2 a3 b3 : Nat} {u : Int × Int × Int} (h : coOf e a1 b1 a2 b2 a3 b3 = some u) :
    coOK (EA e) (EB e) a1 b1 a2 b2 a3 b3 u.1 u.2.1 u.2.2 = true := List.find?_some (p := fun t : Int × Int × Int =>
      coOK (EA e) (EB e) a1 b1 a2 b2 a3 b3 t.1 t.2.1 t.2.2) h

/-- `det3` of the edges `e1 e2 e3` is `c` times `det3` of the three point pairs. -/
def detOK (e1 e2 e3 a1 b1 a2 b2 a3 b3 : Nat) (c : Int) : Bool :=
  Nat.blt e1 21 && Nat.blt e2 21 && Nat.blt e3 21 && Nat.blt a1 7 && Nat.blt b1 7 && Nat.blt a2 7 && Nat.blt b2 7 &&
  Nat.blt a3 7 && Nat.blt b3 7 &&
  match coOf e1 a1 b1 a2 b2 a3 b3, coOf e2 a1 b1 a2 b2 a3 b3, coOf e3 a1 b1 a2 b2 a3 b3 with
  | some u, some v, some w =>
    u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) + u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1) == c
  | _, _, _ => false

omit [Shape] [ShapeOK] [OriTabOK] in
theorem EAB_lt : ∀ e < 21, EA e < 7 ∧ EB e < 7 := by decide +kernel

omit [Shape] [ShapeOK] [OriTabOK] in
theorem detOK_sound (g : Geo) {e1 e2 e3 a1 b1 a2 b2 a3 b3 : Nat} {c : Int}
    (h : detOK e1 e2 e3 a1 b1 a2 b2 a3 b3 c = true) :
    det3 (g.dv e1) (g.dv e2) (g.dv e3) = (c : ℝ) * det3 (g.x a1 - g.x b1) (g.x a2 - g.x b2) (g.x a3 - g.x b3) := by
  unfold detOK at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, p1⟩, q1⟩, p2⟩, q2⟩, p3⟩, q3⟩, h⟩ := h
  cases hu : coOf e1 a1 b1 a2 b2 a3 b3 with
  | none => simp [hu] at h
  | some u =>
  cases hv : coOf e2 a1 b1 a2 b2 a3 b3 with
  | none => simp [hu, hv] at h
  | some v =>
  cases hw : coOf e3 a1 b1 a2 b2 a3 b3 with
  | none => simp [hu, hv, hw] at h
  | some w =>
  simp only [hu, hv, hw, beq_iff_eq] at h
  have U := coOK_sound g.x (coOf_spec hu) (EAB_lt e1 h1).1 (EAB_lt e1 h1).2 p1 q1 p2 q2 p3 q3
  have W := coOK_sound g.x (coOf_spec hv) (EAB_lt e2 h2).1 (EAB_lt e2 h2).2 p1 q1 p2 q2 p3 q3
  have Z := coOK_sound g.x (coOf_spec hw) (EAB_lt e3 h3).1 (EAB_lt e3 h3).2 p1 q1 p2 q2 p3 q3
  rw [← h]
  simp only [Geo.dv, det3_expand, U, W, Z]
  push_cast; ring

/-! ### Routes -/

/-- The entry of a triple route. -/
def Rt.ent : Rt → S3
  | .zc => zeroS
  | .zq _ => zeroS
  | .fac T x y o oi => if oi == 1 then negS (facS T x y o) else facS T x y o
  | .b4 T p q r _ c => cS (c * -oriv T p q r)
  | .at v c => scaleS c (atomS v)

/-- `facChk` without the comparison of the entry. -/
def facChk0 (e1 e2 e3 T x y o oi : Nat) : Bool :=
  Nat.blt T Shape.nF && inFe T x && inFe T y && !inFe T o && Nat.blt (EA o) 7 && Nat.blt (EB o) 7 &&
  (oppSides T x y || decide (Aconst T x y ≠ 0)) &&
  ((oi == 0 && e1 == o && e2 == x && e3 == y) || (oi == 1 && e1 == x && e2 == o && e3 == y) ||
   (oi == 2 && e1 == x && e2 == y && e3 == o))

/-- The check of an atom route. -/
def atChk (a b c : Nat) : V → Int → Bool
  | .br p q r s, k => detOK a b c q p r p s p k
  | .lv p q r s t, k => detOK a b c q p r p s t k
  | .mv e f h, k => detOK a b c (EA e) (EB e) (EA f) (EB f) (EA h) (EB h) k
  | _, _ => false

/-- **The check of one key of the triple table.** -/
def rtOK (a b c : Nat) : Rt → Bool
  | .zc => detOK a b c (EA a) (EB a) (EA b) (EB b) (EA b) (EB b) 0
  | .zq T => Nat.blt T Shape.nF && (inFe T a && inFe T b && inFe T c)
  | .fac T x y o oi => facChk0 a b c T x y o oi
  | .b4 T p q r s k => inF T p && inF T q && inF T r && !inF T s && Nat.blt s 7 && decide (oriv T p q r ≠ 0) &&
      decide (k ≠ 0) && detOK a b c q p r p s p k
  | .at v k => atChk a b c v k

theorem rtOK_sound {g : Geo} (hF : FacOK g) (hO : OriOK g) (a b c : Nat) (r : Rt) (h : rtOK a b c r = true) :
    Sg3 (rho g) r.ent (det3 (g.dv a) (g.dv b) (g.dv c)) := by
  cases r with
  | zc => exact entry_zero (rho_proper g) (by rw [detOK_sound g h]; simp)
  | zq T =>
    simp only [rtOK, Bool.and_eq_true (Nat.blt _ _), Nat.blt_eq] at h
    exact zq_key3 hF _ _ _ T h.1 h.2
  | fac T x y o oi =>
    refine fac_key3 hF hO a b c T x y o oi _ ?_
    simpa [rtOK, facChk0, facChk, Rt.ent] using h
  | b4 T p q r s k =>
    simp only [rtOK, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, hs⟩, h7⟩, ho⟩, hk⟩, hd⟩ := h
    exact b4_key3 hF hO a b c T p q r s k hp hq hr hs h7 ho hk (detOK_sound g hd)
  | «at» v k =>
    cases v
    case br => exact at_key3 a b c _ k rfl (detOK_sound g h)
    case lv => exact at_key3 a b c _ k rfl (detOK_sound g h)
    case mv => exact at_key3 a b c _ k rfl (detOK_sound g h)
    all_goals simp [rtOK, atChk] at h

/-- The entry of a normal route at the key `k`. -/
def Nr.ent (k : Nat × Nat × Nat) : Nr → S3
  | .atom => atomS (V.nv k.1 k.2.1 k.2.2)
  | .rot i p q _ s' =>
    nlS ([k.1, k.2.1, k.2.2].getD ((i + 1) % 3) 0) p q s' ([k.1, k.2.1, k.2.2].getD i 0)

/-- `nlChk` without the comparison of the entry. -/
def nlChk0 (a b p q r' s' : Nat) : Bool :=
  inF a p && inF a q && inF b p && inF b q && inF b r' && !inF a r' && inF a s' && !inF b s' &&
  Nat.blt r' 7 && Nat.blt s' 7 && Nat.blt p 7 && Nat.blt q 7 &&
  decide (oriv a p q s' ≠ 0) && (List.range Shape.nF).any (fun f => inF f p && !inF f q)

/-- **The check of one key of the normal table.** -/
def nrOK (a b c : Nat) : Nr → Bool
  | .atom => true
  | .rot i p q r' s' => (i == 0 && nlChk0 b c p q r' s') || (i == 1 && nlChk0 c a p q r' s') ||
      (i == 2 && nlChk0 a b p q r' s')

omit [ShapeOK] [OriTabOK] in
theorem nlChk0_chk {a b c p q r' s' : Nat} (h : nlChk0 a b p q r' s' = true) :
    nlChk a b c p q r' s' (nlS a p q s' c) = true := by
  simpa [nlChk0, nlChk] using h

theorem nrOK_sound {g : Geo} (hF : FacOK g) (hO : OriOK g) (a b c : Nat) (r : Nr) (h : nrOK a b c r = true) :
    Sg3 (rho g) (r.ent (a, b, c)) (det3 (g.N a) (g.N b) (g.N c)) := by
  cases r with
  | atom => exact nl_atom3 a b c
  | rot i p q r' s' =>
    simp only [nrOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩
    · exact nl_key0 hF hO a b c p q r' s' _ (nlChk0_chk h)
    · exact nl_key1 hF hO a b c p q r' s' _ (nlChk0_chk h)
    · exact nl_key2 hF hO a b c p q r' s' _ (nlChk0_chk h)

/-! ### Checked trees -/

/-- All entries of a tree pass `f`, by the recursor. -/
noncomputable def allT {α : Type} (f : Nat → α → Bool) (t : KT α) : Bool :=
  KT.rec (motive := fun _ => Bool) true (fun _ k v _ il ir => il && (f k v && ir)) t

omit [Shape] [ShapeOK] [OriTabOK] in
theorem allT_look {α : Type} {f : Nat → α → Bool} {n : Nat} {v : α} :
    ∀ (t : KT α), allT f t = true → look t n = some v → f n v = true
  | .leaf, _, h => by simp [look] at h
  | .node l k w r, ha, h => by
    have ha' : (allT f l && (f k w && allT f r)) = true := ha
    simp only [Bool.and_eq_true] at ha'
    have e : look (KT.node l k w r) n = bif Nat.beq n k then some w else bif Nat.ble n k then look l n else look r n := rfl
    rw [e] at h
    cases h1 : Nat.beq n k with
    | true =>
      rw [h1] at h
      obtain rfl : w = v := by simpa using h
      rw [Nat.eq_of_beq_eq_true h1]; exact ha'.2.1
    | false =>
      rw [h1] at h
      cases h2 : Nat.ble n k with
      | true => rw [h2] at h; exact allT_look l ha'.1 h
      | false => rw [h2] at h; exact allT_look r ha'.2.2 h

/-- `f` at the three digits of a key. -/
def at3 {α : Type} (f : Nat → Nat → Nat → α → Bool) (n : Nat) (v : α) : Bool := f (n / 441) (n / 21 % 21) (n % 21) v

omit [Shape] [ShapeOK] [OriTabOK] in
theorem allT_find {α : Type} {f : Nat → Nat → Nat → α → Bool} {t : KT α} (h : allT (at3 f) t = true) {a b c : Nat} {v : α}
    (hf : fastFind t a b c = some v) : f a b c v = true := by
  unfold fastFind at hf
  cases hg : Nat.ble b 20 && Nat.ble c 20 with
  | false => rw [hg] at hf; cases hf
  | true =>
    rw [hg] at hf
    simp only [Bool.and_eq_true] at hg
    have hb := Nat.le_of_ble_eq_true hg.1
    have hc := Nat.le_of_ble_eq_true hg.2
    have := allT_look t h hf
    unfold at3 SATTree.code at this
    rwa [show (a * 441 + b * 21 + c) / 441 = a by omega, show (a * 441 + b * 21 + c) / 21 % 21 = b by omega,
      show (a * 441 + b * 21 + c) % 21 = c by omega] at this


/-- The two route tables pass their checks. -/
class TabOK : Prop where
  tri : allT (at3 rtOK) Shape.tri = true
  nl : allT (at3 nrOK) Shape.nl = true
variable [TabOK]

/-- The triple table. -/
def triOf (a b c : Nat) : S3 := ((fastFind Shape.tri a b c).map fun r => r.ent).getD zeroS
/-- The normal table. -/
def nlOf (a b c : Nat) : S3 := ((fastFind Shape.nl a b c).map fun r => r.ent (a, b, c)).getD zeroS
def hasTri (a b c : Nat) : Bool := (fastFind Shape.tri a b c).isSome
def hasNl (a b c : Nat) : Bool := (fastFind Shape.nl a b c).isSome
/-- The tables of the type. -/
def tab3 : Tab := ⟨triOf, nlOf, fup3⟩

/-- **The tables are true for every shape with `FacOK` and `OriOK`.** -/
theorem entOK_tab3 {g : Geo} (hF : FacOK g) (hO : OriOK g) :
    EntOK tab3 g (fun a b c => hasTri a b c = true) (fun a b c => hasNl a b c = true)
      (fun _ p q => p < 7 ∧ q < 7) where
  ent a b c h := by
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    have := rtOK_sound hF hO a b c r (allT_find TabOK.tri hr)
    show Sg3 _ (triOf a b c) _
    simpa [triOf, hr] using this
  nl a b c h := by
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    have := nrOK_sound hF hO a b c r (allT_find TabOK.nl hr)
    show Sg3 _ (nlOf a b c) _
    simpa [nlOf, hr] using this
  fup t p q h := fup3_sound hF t p q h.1 h.2

end Minimality.SignSAT
