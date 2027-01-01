module

public import MinimalityExtra.TricappedInequalities.CapFive.Closed

/-!
# The two systems for real numbers

Each theorem names the numbers of a system, in the order of its gates, and then its rows.
-/

@[expose] public section

namespace MinimalityExtra.TricappedCapFive

open MinimalityLibrary.EmptyBoxCertificate

set_option maxRecDepth 100000

theorem holds {v : ℕ → ℝ} {r : ℕ} {x : ℝ} (e : v r = x) (h : 0 ≤ x) : ({ reg := r } : Row).Holds v := fun _ => e ▸ h
theorem holds_guard {v : ℕ → ℝ} {r g : ℕ} {x y : ℝ} (e : v r = x) (e' : v g = y) (h : 0 < y → 0 ≤ x) :
    ({ reg := r, guard := some g } : Row).Holds v := fun H => e ▸ h (e' ▸ H g rfl)

set_option maxHeartbeats 1600000 in
/-- Case A: numbers with these values, in this box, do not satisfy the rows `w` and the clauses `c`. -/
theorem no_solutionA {q r ta d e t s c b bd D w rs J G qD m X num ft psi T B rB V v sb tsb mu mi sd th cost f1 f2 f3 mn U K Fq Z : ℝ}
    (h_t : t = r * ta)
    (h_s : s = 1 - t)
    (h_c : c = ta + s)
    (h_b : b = r * c)
    (h_bd : bd = d * b)
    (h_D : D = bd / s)
    (h_w : w = 1 - r)
    (h_rs : rs = r * s)
    (h_J : J = q + rs)
    (h_G : G = r + (q * w))
    (h_qD : qD = q + D)
    (h_m : m = t / s)
    (h_X : X = q - m)
    (h_num : num = (e * G) + (q * (b * X)))
    (h_ft : ft = num / J)
    (h_psi : psi = min e ft)
    (h_T : T = ((q * e) - (b * D)) - (t * psi))
    (h_B : B = e + b)
    (h_rB : rB = r * B)
    (h_V : V = (X * (B + (bd + (q * s)))) - (t * psi))
    (h_v : v = T / V)
    (h_sb : sb = s / c)
    (h_tsb : tsb = t * sb)
    (h_mu : mu = (d * (1 - v)) - tsb)
    (h_mi : mi = min s d)
    (h_sd : sd = s - mi)
    (h_th : th = T / (T + (b + rB)))
    (h_cost : cost = th * (r * sd))
    (h_f1 : f1 = ft / B)
    (h_f2 : f2 = ((D * G) + (q * (q * X))) / (J * qD))
    (h_f3 : f3 = ((e * G) - (q * (b * (w * th)))) / ((e * J) + (b * rs)))
    (h_mn : mn = min mu 0)
    (h_U : U = 1 / s)
    (h_K : K = (q * (G - (b * U))) / J)
    (h_Fq : Fq = q + (t * K))
    (h_Z : Z = (b * (G - (q * X))) / (J * B))
    (q0 : 1 ≤ 2 * q) (q1 : q ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1) (ta0 : 0 ≤ ta) (ta1 : ta ≤ 1) (d0 : 0 ≤ d) (d1 : d ≤ 1) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (w0 : 0 ≤ (qD - 1) - ta)
    (w1 : 0 ≤ 1 - D)
    (w2 : 0 ≤ 1 - (2 * t))
    (w3 : 0 ≤ q - e)
    (w4 : 0 ≤ s - e)
    (w5 : 0 ≤ T)
    (w6 : 0 ≤ (e + t) - (q * s))
    (c0 : 0 ≤ 0 - V ∨
      ((0 < mu → 0 ≤ (cost + (d - X)) - (mu * f1)) ∧ (0 < mu → 0 ≤ (cost + (d - X)) - (mu * f3)) ∧ (0 < mu → 0 ≤ (cost + (d - X)) - (mu * f2)) ∧
          (0 < mu → 0 ≤ ((r * sd) + (d - X)) - (mu * f2)) ∧ 0 ≤ (cost + (d - X)) - (mn * (q + (w * th))) ∧ 0 ≤ ((r * sd) + (d - X)) - (mn * (q + w))))
    (c1 : 0 ≤ 0 - ((((c + psi) - (U * (q + b))) + (d * K)) - (sb * Fq)) ∨
      0 ≤ (d * Z) - q ∨
      0 ≤ (d * Fq) - V ∨
      0 ≤ 0 - mu) : False := by
  have g0 : sysA.value [q, r, ta, d, e] 0 = q := values_of_lt _ _ _ _ (by decide)
  have g1 : sysA.value [q, r, ta, d, e] 1 = r := values_of_lt _ _ _ _ (by decide)
  have g2 : sysA.value [q, r, ta, d, e] 2 = ta := values_of_lt _ _ _ _ (by decide)
  have g3 : sysA.value [q, r, ta, d, e] 3 = d := values_of_lt _ _ _ _ (by decide)
  have g4 : sysA.value [q, r, ta, d, e] 4 = e := values_of_lt _ _ _ _ (by decide)
  have H := values_gate sysA.gates sysA.nv (fun i => [q, r, ta, d, e].getD i 0) (by decide +kernel)
  have g5 : sysA.value [q, r, ta, d, e] 5 = 1 := (H 0 _ rfl).trans Int.cast_one
  have g6 : sysA.value [q, r, ta, d, e] 6 = 2 := (H 1 _ rfl).trans (Int.cast_ofNat _)
  have g7 : sysA.value [q, r, ta, d, e] 7 = 0 := (H 2 _ rfl).trans Int.cast_zero
  have g8 : sysA.value [q, r, ta, d, e] 8 = t := ((H 3 _ rfl).trans (congrArg₂ (· * ·) g1 g2)).trans h_t.symm
  have g9 : sysA.value [q, r, ta, d, e] 9 = s := ((H 4 _ rfl).trans (congrArg₂ (· - ·) g5 g8)).trans h_s.symm
  have g10 : sysA.value [q, r, ta, d, e] 10 = c := ((H 5 _ rfl).trans (congrArg₂ (· + ·) g2 g9)).trans h_c.symm
  have g11 : sysA.value [q, r, ta, d, e] 11 = b := ((H 6 _ rfl).trans (congrArg₂ (· * ·) g1 g10)).trans h_b.symm
  have g12 : sysA.value [q, r, ta, d, e] 12 = bd := ((H 7 _ rfl).trans (congrArg₂ (· * ·) g3 g11)).trans h_bd.symm
  have g13 : sysA.value [q, r, ta, d, e] 13 = D := ((H 8 _ rfl).trans (congrArg₂ (· / ·) g12 g9)).trans h_D.symm
  have g14 : sysA.value [q, r, ta, d, e] 14 = w := ((H 9 _ rfl).trans (congrArg₂ (· - ·) g5 g1)).trans h_w.symm
  have g15 : sysA.value [q, r, ta, d, e] 15 = rs := ((H 10 _ rfl).trans (congrArg₂ (· * ·) g1 g9)).trans h_rs.symm
  have g16 : sysA.value [q, r, ta, d, e] 16 = J := ((H 11 _ rfl).trans (congrArg₂ (· + ·) g0 g15)).trans h_J.symm
  have g17 : sysA.value [q, r, ta, d, e] 17 = (q * w) := (H 12 _ rfl).trans (congrArg₂ (· * ·) g0 g14)
  have g18 : sysA.value [q, r, ta, d, e] 18 = G := ((H 13 _ rfl).trans (congrArg₂ (· + ·) g1 g17)).trans h_G.symm
  have g19 : sysA.value [q, r, ta, d, e] 19 = qD := ((H 14 _ rfl).trans (congrArg₂ (· + ·) g0 g13)).trans h_qD.symm
  have g20 : sysA.value [q, r, ta, d, e] 20 = (t + bd) := (H 15 _ rfl).trans (congrArg₂ (· + ·) g8 g12)
  have g21 : sysA.value [q, r, ta, d, e] 21 = (e + (t + bd)) := (H 16 _ rfl).trans (congrArg₂ (· + ·) g4 g20)
  have g22 : sysA.value [q, r, ta, d, e] 22 = (t * qD) := (H 17 _ rfl).trans (congrArg₂ (· * ·) g8 g19)
  have g23 : sysA.value [q, r, ta, d, e] 23 = m := ((H 18 _ rfl).trans (congrArg₂ (· / ·) g8 g9)).trans h_m.symm
  have g24 : sysA.value [q, r, ta, d, e] 24 = X := ((H 19 _ rfl).trans (congrArg₂ (· - ·) g0 g23)).trans h_X.symm
  have g25 : sysA.value [q, r, ta, d, e] 25 = (b * X) := (H 20 _ rfl).trans (congrArg₂ (· * ·) g11 g24)
  have g26 : sysA.value [q, r, ta, d, e] 26 = (e * G) := (H 21 _ rfl).trans (congrArg₂ (· * ·) g4 g18)
  have g27 : sysA.value [q, r, ta, d, e] 27 = (q * (b * X)) := (H 22 _ rfl).trans (congrArg₂ (· * ·) g0 g25)
  have g28 : sysA.value [q, r, ta, d, e] 28 = num := ((H 23 _ rfl).trans (congrArg₂ (· + ·) g26 g27)).trans h_num.symm
  have g29 : sysA.value [q, r, ta, d, e] 29 = ft := ((H 24 _ rfl).trans (congrArg₂ (· / ·) g28 g16)).trans h_ft.symm
  have g30 : sysA.value [q, r, ta, d, e] 30 = psi := ((H 25 _ rfl).trans (congrArg₂ min g4 g29)).trans h_psi.symm
  have g31 : sysA.value [q, r, ta, d, e] 31 = (q * e) := (H 26 _ rfl).trans (congrArg₂ (· * ·) g0 g4)
  have g32 : sysA.value [q, r, ta, d, e] 32 = (b * D) := (H 27 _ rfl).trans (congrArg₂ (· * ·) g11 g13)
  have g33 : sysA.value [q, r, ta, d, e] 33 = ((q * e) - (b * D)) := (H 28 _ rfl).trans (congrArg₂ (· - ·) g31 g32)
  have g34 : sysA.value [q, r, ta, d, e] 34 = (t * psi) := (H 29 _ rfl).trans (congrArg₂ (· * ·) g8 g30)
  have g35 : sysA.value [q, r, ta, d, e] 35 = T := ((H 30 _ rfl).trans (congrArg₂ (· - ·) g33 g34)).trans h_T.symm
  have g36 : sysA.value [q, r, ta, d, e] 36 = B := ((H 31 _ rfl).trans (congrArg₂ (· + ·) g4 g11)).trans h_B.symm
  have g37 : sysA.value [q, r, ta, d, e] 37 = rB := ((H 32 _ rfl).trans (congrArg₂ (· * ·) g1 g36)).trans h_rB.symm
  have g38 : sysA.value [q, r, ta, d, e] 38 = (q * s) := (H 33 _ rfl).trans (congrArg₂ (· * ·) g0 g9)
  have g39 : sysA.value [q, r, ta, d, e] 39 = (bd + (q * s)) := (H 34 _ rfl).trans (congrArg₂ (· + ·) g12 g38)
  have g40 : sysA.value [q, r, ta, d, e] 40 = (B + (bd + (q * s))) := (H 35 _ rfl).trans (congrArg₂ (· + ·) g36 g39)
  have g41 : sysA.value [q, r, ta, d, e] 41 = (X * (B + (bd + (q * s)))) := (H 36 _ rfl).trans (congrArg₂ (· * ·) g24 g40)
  have g42 : sysA.value [q, r, ta, d, e] 42 = V := ((H 37 _ rfl).trans (congrArg₂ (· - ·) g41 g34)).trans h_V.symm
  have g43 : sysA.value [q, r, ta, d, e] 43 = v := ((H 38 _ rfl).trans (congrArg₂ (· / ·) g35 g42)).trans h_v.symm
  have g44 : sysA.value [q, r, ta, d, e] 44 = sb := ((H 39 _ rfl).trans (congrArg₂ (· / ·) g9 g10)).trans h_sb.symm
  have g45 : sysA.value [q, r, ta, d, e] 45 = tsb := ((H 40 _ rfl).trans (congrArg₂ (· * ·) g8 g44)).trans h_tsb.symm
  have g46 : sysA.value [q, r, ta, d, e] 46 = (1 - v) := (H 41 _ rfl).trans (congrArg₂ (· - ·) g5 g43)
  have g47 : sysA.value [q, r, ta, d, e] 47 = (d * (1 - v)) := (H 42 _ rfl).trans (congrArg₂ (· * ·) g3 g46)
  have g48 : sysA.value [q, r, ta, d, e] 48 = mu := ((H 43 _ rfl).trans (congrArg₂ (· - ·) g47 g45)).trans h_mu.symm
  have g49 : sysA.value [q, r, ta, d, e] 49 = mi := ((H 44 _ rfl).trans (congrArg₂ min g9 g3)).trans h_mi.symm
  have g50 : sysA.value [q, r, ta, d, e] 50 = sd := ((H 45 _ rfl).trans (congrArg₂ (· - ·) g9 g49)).trans h_sd.symm
  have g51 : sysA.value [q, r, ta, d, e] 51 = (b + rB) := (H 46 _ rfl).trans (congrArg₂ (· + ·) g11 g37)
  have g52 : sysA.value [q, r, ta, d, e] 52 = (T + (b + rB)) := (H 47 _ rfl).trans (congrArg₂ (· + ·) g35 g51)
  have g53 : sysA.value [q, r, ta, d, e] 53 = th := ((H 48 _ rfl).trans (congrArg₂ (· / ·) g35 g52)).trans h_th.symm
  have g54 : sysA.value [q, r, ta, d, e] 54 = (r * sd) := (H 49 _ rfl).trans (congrArg₂ (· * ·) g1 g50)
  have g55 : sysA.value [q, r, ta, d, e] 55 = cost := ((H 50 _ rfl).trans (congrArg₂ (· * ·) g53 g54)).trans h_cost.symm
  have g56 : sysA.value [q, r, ta, d, e] 56 = (d - X) := (H 51 _ rfl).trans (congrArg₂ (· - ·) g3 g24)
  have g57 : sysA.value [q, r, ta, d, e] 57 = (cost + (d - X)) := (H 52 _ rfl).trans (congrArg₂ (· + ·) g55 g56)
  have g58 : sysA.value [q, r, ta, d, e] 58 = ((r * sd) + (d - X)) := (H 53 _ rfl).trans (congrArg₂ (· + ·) g54 g56)
  have g59 : sysA.value [q, r, ta, d, e] 59 = f1 := ((H 54 _ rfl).trans (congrArg₂ (· / ·) g29 g36)).trans h_f1.symm
  have g60 : sysA.value [q, r, ta, d, e] 60 = (D * G) := (H 55 _ rfl).trans (congrArg₂ (· * ·) g13 g18)
  have g61 : sysA.value [q, r, ta, d, e] 61 = (q * X) := (H 56 _ rfl).trans (congrArg₂ (· * ·) g0 g24)
  have g62 : sysA.value [q, r, ta, d, e] 62 = (q * (q * X)) := (H 57 _ rfl).trans (congrArg₂ (· * ·) g0 g61)
  have g63 : sysA.value [q, r, ta, d, e] 63 = ((D * G) + (q * (q * X))) := (H 58 _ rfl).trans (congrArg₂ (· + ·) g60 g62)
  have g64 : sysA.value [q, r, ta, d, e] 64 = (J * qD) := (H 59 _ rfl).trans (congrArg₂ (· * ·) g16 g19)
  have g65 : sysA.value [q, r, ta, d, e] 65 = f2 := ((H 60 _ rfl).trans (congrArg₂ (· / ·) g63 g64)).trans h_f2.symm
  have g66 : sysA.value [q, r, ta, d, e] 66 = (w * th) := (H 61 _ rfl).trans (congrArg₂ (· * ·) g14 g53)
  have g67 : sysA.value [q, r, ta, d, e] 67 = (b * (w * th)) := (H 62 _ rfl).trans (congrArg₂ (· * ·) g11 g66)
  have g68 : sysA.value [q, r, ta, d, e] 68 = (q * (b * (w * th))) := (H 63 _ rfl).trans (congrArg₂ (· * ·) g0 g67)
  have g69 : sysA.value [q, r, ta, d, e] 69 = ((e * G) - (q * (b * (w * th)))) := (H 64 _ rfl).trans (congrArg₂ (· - ·) g26 g68)
  have g70 : sysA.value [q, r, ta, d, e] 70 = (e * J) := (H 65 _ rfl).trans (congrArg₂ (· * ·) g4 g16)
  have g71 : sysA.value [q, r, ta, d, e] 71 = (b * rs) := (H 66 _ rfl).trans (congrArg₂ (· * ·) g11 g15)
  have g72 : sysA.value [q, r, ta, d, e] 72 = ((e * J) + (b * rs)) := (H 67 _ rfl).trans (congrArg₂ (· + ·) g70 g71)
  have g73 : sysA.value [q, r, ta, d, e] 73 = f3 := ((H 68 _ rfl).trans (congrArg₂ (· / ·) g69 g72)).trans h_f3.symm
  have g74 : sysA.value [q, r, ta, d, e] 74 = mn := ((H 69 _ rfl).trans (congrArg₂ min g48 g7)).trans h_mn.symm
  have g75 : sysA.value [q, r, ta, d, e] 75 = (qD - 1) := (H 70 _ rfl).trans (congrArg₂ (· - ·) g19 g5)
  have g76 : sysA.value [q, r, ta, d, e] 76 = ((qD - 1) - ta) := (H 71 _ rfl).trans (congrArg₂ (· - ·) g75 g2)
  have g77 : sysA.value [q, r, ta, d, e] 77 = (1 - D) := (H 72 _ rfl).trans (congrArg₂ (· - ·) g5 g13)
  have g78 : sysA.value [q, r, ta, d, e] 78 = (2 * t) := (H 73 _ rfl).trans (congrArg₂ (· * ·) g6 g8)
  have g79 : sysA.value [q, r, ta, d, e] 79 = (1 - (2 * t)) := (H 74 _ rfl).trans (congrArg₂ (· - ·) g5 g78)
  have g80 : sysA.value [q, r, ta, d, e] 80 = (q - e) := (H 75 _ rfl).trans (congrArg₂ (· - ·) g0 g4)
  have g81 : sysA.value [q, r, ta, d, e] 81 = (s - e) := (H 76 _ rfl).trans (congrArg₂ (· - ·) g9 g4)
  have g82 : sysA.value [q, r, ta, d, e] 82 = (e + t) := (H 77 _ rfl).trans (congrArg₂ (· + ·) g4 g8)
  have g83 : sysA.value [q, r, ta, d, e] 83 = ((e + t) - (q * s)) := (H 78 _ rfl).trans (congrArg₂ (· - ·) g82 g38)
  have g84 : sysA.value [q, r, ta, d, e] 84 = (0 - V) := (H 79 _ rfl).trans (congrArg₂ (· - ·) g7 g42)
  have g85 : sysA.value [q, r, ta, d, e] 85 = (mu * f1) := (H 80 _ rfl).trans (congrArg₂ (· * ·) g48 g59)
  have g86 : sysA.value [q, r, ta, d, e] 86 = ((cost + (d - X)) - (mu * f1)) := (H 81 _ rfl).trans (congrArg₂ (· - ·) g57 g85)
  have g87 : sysA.value [q, r, ta, d, e] 87 = (mu * f3) := (H 82 _ rfl).trans (congrArg₂ (· * ·) g48 g73)
  have g88 : sysA.value [q, r, ta, d, e] 88 = ((cost + (d - X)) - (mu * f3)) := (H 83 _ rfl).trans (congrArg₂ (· - ·) g57 g87)
  have g89 : sysA.value [q, r, ta, d, e] 89 = (mu * f2) := (H 84 _ rfl).trans (congrArg₂ (· * ·) g48 g65)
  have g90 : sysA.value [q, r, ta, d, e] 90 = ((cost + (d - X)) - (mu * f2)) := (H 85 _ rfl).trans (congrArg₂ (· - ·) g57 g89)
  have g91 : sysA.value [q, r, ta, d, e] 91 = (((r * sd) + (d - X)) - (mu * f2)) := (H 86 _ rfl).trans (congrArg₂ (· - ·) g58 g89)
  have g92 : sysA.value [q, r, ta, d, e] 92 = (q + (w * th)) := (H 87 _ rfl).trans (congrArg₂ (· + ·) g0 g66)
  have g93 : sysA.value [q, r, ta, d, e] 93 = (mn * (q + (w * th))) := (H 88 _ rfl).trans (congrArg₂ (· * ·) g74 g92)
  have g94 : sysA.value [q, r, ta, d, e] 94 = ((cost + (d - X)) - (mn * (q + (w * th)))) := (H 89 _ rfl).trans (congrArg₂ (· - ·) g57 g93)
  have g95 : sysA.value [q, r, ta, d, e] 95 = (q + w) := (H 90 _ rfl).trans (congrArg₂ (· + ·) g0 g14)
  have g96 : sysA.value [q, r, ta, d, e] 96 = (mn * (q + w)) := (H 91 _ rfl).trans (congrArg₂ (· * ·) g74 g95)
  have g97 : sysA.value [q, r, ta, d, e] 97 = (((r * sd) + (d - X)) - (mn * (q + w))) := (H 92 _ rfl).trans (congrArg₂ (· - ·) g58 g96)
  have g98 : sysA.value [q, r, ta, d, e] 98 = U := ((H 93 _ rfl).trans (congrArg₂ (· / ·) g5 g9)).trans h_U.symm
  have g99 : sysA.value [q, r, ta, d, e] 99 = (b * U) := (H 94 _ rfl).trans (congrArg₂ (· * ·) g11 g98)
  have g100 : sysA.value [q, r, ta, d, e] 100 = (G - (b * U)) := (H 95 _ rfl).trans (congrArg₂ (· - ·) g18 g99)
  have g101 : sysA.value [q, r, ta, d, e] 101 = (q * (G - (b * U))) := (H 96 _ rfl).trans (congrArg₂ (· * ·) g0 g100)
  have g102 : sysA.value [q, r, ta, d, e] 102 = K := ((H 97 _ rfl).trans (congrArg₂ (· / ·) g101 g16)).trans h_K.symm
  have g103 : sysA.value [q, r, ta, d, e] 103 = (t * K) := (H 98 _ rfl).trans (congrArg₂ (· * ·) g8 g102)
  have g104 : sysA.value [q, r, ta, d, e] 104 = Fq := ((H 99 _ rfl).trans (congrArg₂ (· + ·) g0 g103)).trans h_Fq.symm
  have g105 : sysA.value [q, r, ta, d, e] 105 = (G - (q * X)) := (H 100 _ rfl).trans (congrArg₂ (· - ·) g18 g61)
  have g106 : sysA.value [q, r, ta, d, e] 106 = (b * (G - (q * X))) := (H 101 _ rfl).trans (congrArg₂ (· * ·) g11 g105)
  have g107 : sysA.value [q, r, ta, d, e] 107 = (J * B) := (H 102 _ rfl).trans (congrArg₂ (· * ·) g16 g36)
  have g108 : sysA.value [q, r, ta, d, e] 108 = Z := ((H 103 _ rfl).trans (congrArg₂ (· / ·) g106 g107)).trans h_Z.symm
  have g109 : sysA.value [q, r, ta, d, e] 109 = (c + psi) := (H 104 _ rfl).trans (congrArg₂ (· + ·) g10 g30)
  have g110 : sysA.value [q, r, ta, d, e] 110 = (q + b) := (H 105 _ rfl).trans (congrArg₂ (· + ·) g0 g11)
  have g111 : sysA.value [q, r, ta, d, e] 111 = (U * (q + b)) := (H 106 _ rfl).trans (congrArg₂ (· * ·) g98 g110)
  have g112 : sysA.value [q, r, ta, d, e] 112 = ((c + psi) - (U * (q + b))) := (H 107 _ rfl).trans (congrArg₂ (· - ·) g109 g111)
  have g113 : sysA.value [q, r, ta, d, e] 113 = (d * K) := (H 108 _ rfl).trans (congrArg₂ (· * ·) g3 g102)
  have g114 : sysA.value [q, r, ta, d, e] 114 = (((c + psi) - (U * (q + b))) + (d * K)) := (H 109 _ rfl).trans (congrArg₂ (· + ·) g112 g113)
  have g115 : sysA.value [q, r, ta, d, e] 115 = (sb * Fq) := (H 110 _ rfl).trans (congrArg₂ (· * ·) g44 g104)
  have g116 : sysA.value [q, r, ta, d, e] 116 = ((((c + psi) - (U * (q + b))) + (d * K)) - (sb * Fq)) :=
      (H 111 _ rfl).trans (congrArg₂ (· - ·) g114 g115)
  have g117 : sysA.value [q, r, ta, d, e] 117 = (0 - ((((c + psi) - (U * (q + b))) + (d * K)) - (sb * Fq))) :=
      (H 112 _ rfl).trans (congrArg₂ (· - ·) g7 g116)
  have g118 : sysA.value [q, r, ta, d, e] 118 = (d * Z) := (H 113 _ rfl).trans (congrArg₂ (· * ·) g3 g108)
  have g119 : sysA.value [q, r, ta, d, e] 119 = ((d * Z) - q) := (H 114 _ rfl).trans (congrArg₂ (· - ·) g118 g0)
  have g120 : sysA.value [q, r, ta, d, e] 120 = (d * Fq) := (H 115 _ rfl).trans (congrArg₂ (· * ·) g3 g104)
  have g121 : sysA.value [q, r, ta, d, e] 121 = ((d * Fq) - V) := (H 116 _ rfl).trans (congrArg₂ (· - ·) g120 g42)
  have g122 : sysA.value [q, r, ta, d, e] 122 = (0 - mu) := (H 117 _ rfl).trans (congrArg₂ (· - ·) g7 g48)
  have k0 : ∃ i ∈ [0, 1], ∀ w ∈ sysA.alts.getD i [], w.Holds (sysA.value [q, r, ta, d, e]) := by
    rcases c0 with h0 | ⟨h0, h1, h2, h3, h4, h5⟩
    · exact ⟨0, by decide, List.forall_mem_cons.2 ⟨holds g84 h0, List.forall_mem_nil _⟩⟩
    · exact ⟨1, by
          decide, List.forall_mem_cons.2 ⟨holds_guard g86 g48 h0, List.forall_mem_cons.2 ⟨holds_guard g88 g48 h1,
            List.forall_mem_cons.2 ⟨holds_guard g90 g48 h2, List.forall_mem_cons.2 ⟨holds_guard g91 g48 h3, List.forall_mem_cons.2 ⟨holds g94 h4,
            List.forall_mem_cons.2 ⟨holds g97 h5, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  have k1 : ∃ i ∈ [2, 3, 4, 5], ∀ w ∈ sysA.alts.getD i [], w.Holds (sysA.value [q, r, ta, d, e]) := by
    rcases c1 with h0 | h0 | h0 | h0
    · exact ⟨2, by decide, List.forall_mem_cons.2 ⟨holds g117 h0, List.forall_mem_nil _⟩⟩
    · exact ⟨3, by decide, List.forall_mem_cons.2 ⟨holds g119 h0, List.forall_mem_nil _⟩⟩
    · exact ⟨4, by decide, List.forall_mem_cons.2 ⟨holds g121 h0, List.forall_mem_nil _⟩⟩
    · exact ⟨5, by decide, List.forall_mem_cons.2 ⟨holds g122 h0, List.forall_mem_nil _⟩⟩
  refine closedA.absurd (B := [(8388608, 16777216), (0, 16777216), (0, 16777216), (0, 16777216), (0, 16777216)])
    (by decide +kernel) (by decide +kernel) (by decide) (xs := [q, r, ta, d, e]) rfl ?_
    (List.forall_mem_cons.2 ⟨holds g76 w0, List.forall_mem_cons.2 ⟨holds g77 w1, List.forall_mem_cons.2 ⟨holds g79 w2,
        List.forall_mem_cons.2 ⟨holds g80 w3, List.forall_mem_cons.2 ⟨holds g81 w4, List.forall_mem_cons.2 ⟨holds g35 w5,
        List.forall_mem_cons.2 ⟨holds g83 w6, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1,
        List.forall_mem_nil _⟩⟩)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩ <;> push_cast <;> linarith

set_option maxHeartbeats 1600000 in
/-- Case B: numbers with these values, in this box, do not satisfy the rows `w` and the clauses `c`. -/
theorem no_solutionB {q r ta d e t s c b bd D w rs J G qD den m X num ft psi T B rB V v sb tsb mu mi sd th cost f1 f2 f3 mn l2 bq X2 p2 T2 V2 v2 mu2
    th2 f4 mn2 U K Fq Z : ℝ}
    (h_t : t = r * ta)
    (h_s : s = 1 - t)
    (h_c : c = ta + s)
    (h_b : b = r * c)
    (h_bd : bd = d * b)
    (h_D : D = bd / s)
    (h_w : w = 1 - r)
    (h_rs : rs = r * s)
    (h_J : J = q + rs)
    (h_G : G = r + (q * w))
    (h_qD : qD = q + D)
    (h_den : den = e + (t + bd))
    (h_m : m = (t * qD) / den)
    (h_X : X = q - m)
    (h_num : num = (e * G) + (q * (b * X)))
    (h_ft : ft = num / J)
    (h_psi : psi = min e ft)
    (h_T : T = ((q * e) - (b * D)) - (t * psi))
    (h_B : B = e + b)
    (h_rB : rB = r * B)
    (h_V : V = (X * (B + (bd + (q * s)))) - (t * psi))
    (h_v : v = T / V)
    (h_sb : sb = s / c)
    (h_tsb : tsb = t * sb)
    (h_mu : mu = (d * (1 - v)) - tsb)
    (h_mi : mi = min s d)
    (h_sd : sd = s - mi)
    (h_th : th = T / (T + (b + rB)))
    (h_cost : cost = th * (r * sd))
    (h_f1 : f1 = ft / B)
    (h_f2 : f2 = ((D * G) + (q * (q * X))) / (J * qD))
    (h_f3 : f3 = ((e * G) - (q * (b * (w * th)))) / ((e * J) + (b * rs)))
    (h_mn : mn = min mu 0)
    (h_l2 : l2 = (r * qD) / ((r + s) + bq))
    (h_bq : bq = b / q)
    (h_X2 : X2 = q - l2)
    (h_p2 : p2 = (t * (e * G)) / J)
    (h_T2 : T2 = ((q * e) - (b * D)) - p2)
    (h_V2 : V2 = ((B + (bd + (q * s))) * X2) - p2)
    (h_v2 : v2 = T2 / V2)
    (h_mu2 : mu2 = (d * (1 - v2)) - tsb)
    (h_th2 : th2 = T2 / ((b + rB) + T2))
    (h_f4 : f4 = ((D * G) + (q * (q * X2))) / (J * qD))
    (h_mn2 : mn2 = min mu2 0)
    (h_U : U = qD / den)
    (h_K : K = (q * (G - (b * U))) / J)
    (h_Fq : Fq = q + (t * K))
    (h_Z : Z = (b * (G - (q * X))) / (J * B))
    (q0 : 1 ≤ 2 * q) (q1 : q ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1) (ta0 : 0 ≤ ta) (ta1 : ta ≤ 1) (d0 : 0 ≤ d) (d1 : d ≤ 1) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (w0 : 0 ≤ (qD - 1) - ta)
    (w1 : 0 ≤ 1 - D)
    (w2 : 0 ≤ 1 - (2 * t))
    (w3 : 0 ≤ q - e)
    (w4 : 0 ≤ s - e)
    (w5 : 0 ≤ T)
    (w6 : 0 ≤ ((q * s) - t) - e)
    (w7 : 0 ≤ T2)
    (c0 : 0 ≤ 0 - V2 ∨
      (0 ≤ 0 - V ∧ (0 < mu2 → 0 ≤ ((r * sd) + (d - X2)) - (mu2 * f4)) ∧ (0 < mu2 → 0 ≤ ((d - X2) + ((r * sd) * th2)) - (mu2 * f4)) ∧
          0 ≤ ((d - X2) + ((r * sd) * th2)) - (mn2 * (q + (w * th2))) ∧ 0 ≤ ((r * sd) + (d - X2)) - (mn2 * (q + w))) ∨
      ((0 < mu → 0 ≤ (cost + (d - X)) - (mu * f1)) ∧ (0 < mu → 0 ≤ (cost + (d - X)) - (mu * f3)) ∧ (0 < mu → 0 ≤ (cost + (d - X)) - (mu * f2)) ∧
          (0 < mu → 0 ≤ ((r * sd) + (d - X)) - (mu * f2)) ∧ 0 ≤ (cost + (d - X)) - (mn * (q + (w * th))) ∧ 0 ≤ ((r * sd) + (d - X)) - (mn * (q + w)) ∧
          (0 < mu2 → 0 ≤ ((r * sd) + (d - X2)) - (mu2 * f4)) ∧ (0 < mu2 → 0 ≤ ((d - X2) + ((r * sd) * th2)) - (mu2 * f4)) ∧
          0 ≤ ((d - X2) + ((r * sd) * th2)) - (mn2 * (q + (w * th2))) ∧ 0 ≤ ((r * sd) + (d - X2)) - (mn2 * (q + w))))
    (c1 : 0 ≤ 0 - ((((c + psi) - (U * (q + b))) + (d * K)) - (sb * Fq)) ∨
      0 ≤ (d * Z) - q ∨
      0 ≤ (d * Fq) - V ∨
      0 ≤ 0 - mu) : False := by
  have g0 : sysB.value [q, r, ta, d, e] 0 = q := values_of_lt _ _ _ _ (by decide)
  have g1 : sysB.value [q, r, ta, d, e] 1 = r := values_of_lt _ _ _ _ (by decide)
  have g2 : sysB.value [q, r, ta, d, e] 2 = ta := values_of_lt _ _ _ _ (by decide)
  have g3 : sysB.value [q, r, ta, d, e] 3 = d := values_of_lt _ _ _ _ (by decide)
  have g4 : sysB.value [q, r, ta, d, e] 4 = e := values_of_lt _ _ _ _ (by decide)
  have H := values_gate sysB.gates sysB.nv (fun i => [q, r, ta, d, e].getD i 0) (by decide +kernel)
  have g5 : sysB.value [q, r, ta, d, e] 5 = 1 := (H 0 _ rfl).trans Int.cast_one
  have g6 : sysB.value [q, r, ta, d, e] 6 = 2 := (H 1 _ rfl).trans (Int.cast_ofNat _)
  have g7 : sysB.value [q, r, ta, d, e] 7 = 0 := (H 2 _ rfl).trans Int.cast_zero
  have g8 : sysB.value [q, r, ta, d, e] 8 = t := ((H 3 _ rfl).trans (congrArg₂ (· * ·) g1 g2)).trans h_t.symm
  have g9 : sysB.value [q, r, ta, d, e] 9 = s := ((H 4 _ rfl).trans (congrArg₂ (· - ·) g5 g8)).trans h_s.symm
  have g10 : sysB.value [q, r, ta, d, e] 10 = c := ((H 5 _ rfl).trans (congrArg₂ (· + ·) g2 g9)).trans h_c.symm
  have g11 : sysB.value [q, r, ta, d, e] 11 = b := ((H 6 _ rfl).trans (congrArg₂ (· * ·) g1 g10)).trans h_b.symm
  have g12 : sysB.value [q, r, ta, d, e] 12 = bd := ((H 7 _ rfl).trans (congrArg₂ (· * ·) g3 g11)).trans h_bd.symm
  have g13 : sysB.value [q, r, ta, d, e] 13 = D := ((H 8 _ rfl).trans (congrArg₂ (· / ·) g12 g9)).trans h_D.symm
  have g14 : sysB.value [q, r, ta, d, e] 14 = w := ((H 9 _ rfl).trans (congrArg₂ (· - ·) g5 g1)).trans h_w.symm
  have g15 : sysB.value [q, r, ta, d, e] 15 = rs := ((H 10 _ rfl).trans (congrArg₂ (· * ·) g1 g9)).trans h_rs.symm
  have g16 : sysB.value [q, r, ta, d, e] 16 = J := ((H 11 _ rfl).trans (congrArg₂ (· + ·) g0 g15)).trans h_J.symm
  have g17 : sysB.value [q, r, ta, d, e] 17 = (q * w) := (H 12 _ rfl).trans (congrArg₂ (· * ·) g0 g14)
  have g18 : sysB.value [q, r, ta, d, e] 18 = G := ((H 13 _ rfl).trans (congrArg₂ (· + ·) g1 g17)).trans h_G.symm
  have g19 : sysB.value [q, r, ta, d, e] 19 = qD := ((H 14 _ rfl).trans (congrArg₂ (· + ·) g0 g13)).trans h_qD.symm
  have g20 : sysB.value [q, r, ta, d, e] 20 = (t + bd) := (H 15 _ rfl).trans (congrArg₂ (· + ·) g8 g12)
  have g21 : sysB.value [q, r, ta, d, e] 21 = den := ((H 16 _ rfl).trans (congrArg₂ (· + ·) g4 g20)).trans h_den.symm
  have g22 : sysB.value [q, r, ta, d, e] 22 = (t * qD) := (H 17 _ rfl).trans (congrArg₂ (· * ·) g8 g19)
  have g23 : sysB.value [q, r, ta, d, e] 23 = m := ((H 18 _ rfl).trans (congrArg₂ (· / ·) g22 g21)).trans h_m.symm
  have g24 : sysB.value [q, r, ta, d, e] 24 = X := ((H 19 _ rfl).trans (congrArg₂ (· - ·) g0 g23)).trans h_X.symm
  have g25 : sysB.value [q, r, ta, d, e] 25 = (b * X) := (H 20 _ rfl).trans (congrArg₂ (· * ·) g11 g24)
  have g26 : sysB.value [q, r, ta, d, e] 26 = (e * G) := (H 21 _ rfl).trans (congrArg₂ (· * ·) g4 g18)
  have g27 : sysB.value [q, r, ta, d, e] 27 = (q * (b * X)) := (H 22 _ rfl).trans (congrArg₂ (· * ·) g0 g25)
  have g28 : sysB.value [q, r, ta, d, e] 28 = num := ((H 23 _ rfl).trans (congrArg₂ (· + ·) g26 g27)).trans h_num.symm
  have g29 : sysB.value [q, r, ta, d, e] 29 = ft := ((H 24 _ rfl).trans (congrArg₂ (· / ·) g28 g16)).trans h_ft.symm
  have g30 : sysB.value [q, r, ta, d, e] 30 = psi := ((H 25 _ rfl).trans (congrArg₂ min g4 g29)).trans h_psi.symm
  have g31 : sysB.value [q, r, ta, d, e] 31 = (q * e) := (H 26 _ rfl).trans (congrArg₂ (· * ·) g0 g4)
  have g32 : sysB.value [q, r, ta, d, e] 32 = (b * D) := (H 27 _ rfl).trans (congrArg₂ (· * ·) g11 g13)
  have g33 : sysB.value [q, r, ta, d, e] 33 = ((q * e) - (b * D)) := (H 28 _ rfl).trans (congrArg₂ (· - ·) g31 g32)
  have g34 : sysB.value [q, r, ta, d, e] 34 = (t * psi) := (H 29 _ rfl).trans (congrArg₂ (· * ·) g8 g30)
  have g35 : sysB.value [q, r, ta, d, e] 35 = T := ((H 30 _ rfl).trans (congrArg₂ (· - ·) g33 g34)).trans h_T.symm
  have g36 : sysB.value [q, r, ta, d, e] 36 = B := ((H 31 _ rfl).trans (congrArg₂ (· + ·) g4 g11)).trans h_B.symm
  have g37 : sysB.value [q, r, ta, d, e] 37 = rB := ((H 32 _ rfl).trans (congrArg₂ (· * ·) g1 g36)).trans h_rB.symm
  have g38 : sysB.value [q, r, ta, d, e] 38 = (q * s) := (H 33 _ rfl).trans (congrArg₂ (· * ·) g0 g9)
  have g39 : sysB.value [q, r, ta, d, e] 39 = (bd + (q * s)) := (H 34 _ rfl).trans (congrArg₂ (· + ·) g12 g38)
  have g40 : sysB.value [q, r, ta, d, e] 40 = (B + (bd + (q * s))) := (H 35 _ rfl).trans (congrArg₂ (· + ·) g36 g39)
  have g41 : sysB.value [q, r, ta, d, e] 41 = (X * (B + (bd + (q * s)))) := (H 36 _ rfl).trans (congrArg₂ (· * ·) g24 g40)
  have g42 : sysB.value [q, r, ta, d, e] 42 = V := ((H 37 _ rfl).trans (congrArg₂ (· - ·) g41 g34)).trans h_V.symm
  have g43 : sysB.value [q, r, ta, d, e] 43 = v := ((H 38 _ rfl).trans (congrArg₂ (· / ·) g35 g42)).trans h_v.symm
  have g44 : sysB.value [q, r, ta, d, e] 44 = sb := ((H 39 _ rfl).trans (congrArg₂ (· / ·) g9 g10)).trans h_sb.symm
  have g45 : sysB.value [q, r, ta, d, e] 45 = tsb := ((H 40 _ rfl).trans (congrArg₂ (· * ·) g8 g44)).trans h_tsb.symm
  have g46 : sysB.value [q, r, ta, d, e] 46 = (1 - v) := (H 41 _ rfl).trans (congrArg₂ (· - ·) g5 g43)
  have g47 : sysB.value [q, r, ta, d, e] 47 = (d * (1 - v)) := (H 42 _ rfl).trans (congrArg₂ (· * ·) g3 g46)
  have g48 : sysB.value [q, r, ta, d, e] 48 = mu := ((H 43 _ rfl).trans (congrArg₂ (· - ·) g47 g45)).trans h_mu.symm
  have g49 : sysB.value [q, r, ta, d, e] 49 = mi := ((H 44 _ rfl).trans (congrArg₂ min g9 g3)).trans h_mi.symm
  have g50 : sysB.value [q, r, ta, d, e] 50 = sd := ((H 45 _ rfl).trans (congrArg₂ (· - ·) g9 g49)).trans h_sd.symm
  have g51 : sysB.value [q, r, ta, d, e] 51 = (b + rB) := (H 46 _ rfl).trans (congrArg₂ (· + ·) g11 g37)
  have g52 : sysB.value [q, r, ta, d, e] 52 = (T + (b + rB)) := (H 47 _ rfl).trans (congrArg₂ (· + ·) g35 g51)
  have g53 : sysB.value [q, r, ta, d, e] 53 = th := ((H 48 _ rfl).trans (congrArg₂ (· / ·) g35 g52)).trans h_th.symm
  have g54 : sysB.value [q, r, ta, d, e] 54 = (r * sd) := (H 49 _ rfl).trans (congrArg₂ (· * ·) g1 g50)
  have g55 : sysB.value [q, r, ta, d, e] 55 = cost := ((H 50 _ rfl).trans (congrArg₂ (· * ·) g53 g54)).trans h_cost.symm
  have g56 : sysB.value [q, r, ta, d, e] 56 = (d - X) := (H 51 _ rfl).trans (congrArg₂ (· - ·) g3 g24)
  have g57 : sysB.value [q, r, ta, d, e] 57 = (cost + (d - X)) := (H 52 _ rfl).trans (congrArg₂ (· + ·) g55 g56)
  have g58 : sysB.value [q, r, ta, d, e] 58 = ((r * sd) + (d - X)) := (H 53 _ rfl).trans (congrArg₂ (· + ·) g54 g56)
  have g59 : sysB.value [q, r, ta, d, e] 59 = f1 := ((H 54 _ rfl).trans (congrArg₂ (· / ·) g29 g36)).trans h_f1.symm
  have g60 : sysB.value [q, r, ta, d, e] 60 = (D * G) := (H 55 _ rfl).trans (congrArg₂ (· * ·) g13 g18)
  have g61 : sysB.value [q, r, ta, d, e] 61 = (q * X) := (H 56 _ rfl).trans (congrArg₂ (· * ·) g0 g24)
  have g62 : sysB.value [q, r, ta, d, e] 62 = (q * (q * X)) := (H 57 _ rfl).trans (congrArg₂ (· * ·) g0 g61)
  have g63 : sysB.value [q, r, ta, d, e] 63 = ((D * G) + (q * (q * X))) := (H 58 _ rfl).trans (congrArg₂ (· + ·) g60 g62)
  have g64 : sysB.value [q, r, ta, d, e] 64 = (J * qD) := (H 59 _ rfl).trans (congrArg₂ (· * ·) g16 g19)
  have g65 : sysB.value [q, r, ta, d, e] 65 = f2 := ((H 60 _ rfl).trans (congrArg₂ (· / ·) g63 g64)).trans h_f2.symm
  have g66 : sysB.value [q, r, ta, d, e] 66 = (w * th) := (H 61 _ rfl).trans (congrArg₂ (· * ·) g14 g53)
  have g67 : sysB.value [q, r, ta, d, e] 67 = (b * (w * th)) := (H 62 _ rfl).trans (congrArg₂ (· * ·) g11 g66)
  have g68 : sysB.value [q, r, ta, d, e] 68 = (q * (b * (w * th))) := (H 63 _ rfl).trans (congrArg₂ (· * ·) g0 g67)
  have g69 : sysB.value [q, r, ta, d, e] 69 = ((e * G) - (q * (b * (w * th)))) := (H 64 _ rfl).trans (congrArg₂ (· - ·) g26 g68)
  have g70 : sysB.value [q, r, ta, d, e] 70 = (e * J) := (H 65 _ rfl).trans (congrArg₂ (· * ·) g4 g16)
  have g71 : sysB.value [q, r, ta, d, e] 71 = (b * rs) := (H 66 _ rfl).trans (congrArg₂ (· * ·) g11 g15)
  have g72 : sysB.value [q, r, ta, d, e] 72 = ((e * J) + (b * rs)) := (H 67 _ rfl).trans (congrArg₂ (· + ·) g70 g71)
  have g73 : sysB.value [q, r, ta, d, e] 73 = f3 := ((H 68 _ rfl).trans (congrArg₂ (· / ·) g69 g72)).trans h_f3.symm
  have g74 : sysB.value [q, r, ta, d, e] 74 = mn := ((H 69 _ rfl).trans (congrArg₂ min g48 g7)).trans h_mn.symm
  have g75 : sysB.value [q, r, ta, d, e] 75 = (qD - 1) := (H 70 _ rfl).trans (congrArg₂ (· - ·) g19 g5)
  have g76 : sysB.value [q, r, ta, d, e] 76 = ((qD - 1) - ta) := (H 71 _ rfl).trans (congrArg₂ (· - ·) g75 g2)
  have g77 : sysB.value [q, r, ta, d, e] 77 = (1 - D) := (H 72 _ rfl).trans (congrArg₂ (· - ·) g5 g13)
  have g78 : sysB.value [q, r, ta, d, e] 78 = (2 * t) := (H 73 _ rfl).trans (congrArg₂ (· * ·) g6 g8)
  have g79 : sysB.value [q, r, ta, d, e] 79 = (1 - (2 * t)) := (H 74 _ rfl).trans (congrArg₂ (· - ·) g5 g78)
  have g80 : sysB.value [q, r, ta, d, e] 80 = (q - e) := (H 75 _ rfl).trans (congrArg₂ (· - ·) g0 g4)
  have g81 : sysB.value [q, r, ta, d, e] 81 = (s - e) := (H 76 _ rfl).trans (congrArg₂ (· - ·) g9 g4)
  have g82 : sysB.value [q, r, ta, d, e] 82 = ((q * s) - t) := (H 77 _ rfl).trans (congrArg₂ (· - ·) g38 g8)
  have g83 : sysB.value [q, r, ta, d, e] 83 = (((q * s) - t) - e) := (H 78 _ rfl).trans (congrArg₂ (· - ·) g82 g4)
  have g84 : sysB.value [q, r, ta, d, e] 84 = (r * qD) := (H 79 _ rfl).trans (congrArg₂ (· * ·) g1 g19)
  have g85 : sysB.value [q, r, ta, d, e] 85 = (r + s) := (H 80 _ rfl).trans (congrArg₂ (· + ·) g1 g9)
  have g86 : sysB.value [q, r, ta, d, e] 86 = bq := ((H 81 _ rfl).trans (congrArg₂ (· / ·) g11 g0)).trans h_bq.symm
  have g87 : sysB.value [q, r, ta, d, e] 87 = ((r + s) + bq) := (H 82 _ rfl).trans (congrArg₂ (· + ·) g85 g86)
  have g88 : sysB.value [q, r, ta, d, e] 88 = l2 := ((H 83 _ rfl).trans (congrArg₂ (· / ·) g84 g87)).trans h_l2.symm
  have g89 : sysB.value [q, r, ta, d, e] 89 = X2 := ((H 84 _ rfl).trans (congrArg₂ (· - ·) g0 g88)).trans h_X2.symm
  have g90 : sysB.value [q, r, ta, d, e] 90 = (t * (e * G)) := (H 85 _ rfl).trans (congrArg₂ (· * ·) g8 g26)
  have g91 : sysB.value [q, r, ta, d, e] 91 = p2 := ((H 86 _ rfl).trans (congrArg₂ (· / ·) g90 g16)).trans h_p2.symm
  have g92 : sysB.value [q, r, ta, d, e] 92 = T2 := ((H 87 _ rfl).trans (congrArg₂ (· - ·) g33 g91)).trans h_T2.symm
  have g93 : sysB.value [q, r, ta, d, e] 93 = ((B + (bd + (q * s))) * X2) := (H 88 _ rfl).trans (congrArg₂ (· * ·) g40 g89)
  have g94 : sysB.value [q, r, ta, d, e] 94 = V2 := ((H 89 _ rfl).trans (congrArg₂ (· - ·) g93 g91)).trans h_V2.symm
  have g95 : sysB.value [q, r, ta, d, e] 95 = v2 := ((H 90 _ rfl).trans (congrArg₂ (· / ·) g92 g94)).trans h_v2.symm
  have g96 : sysB.value [q, r, ta, d, e] 96 = (1 - v2) := (H 91 _ rfl).trans (congrArg₂ (· - ·) g5 g95)
  have g97 : sysB.value [q, r, ta, d, e] 97 = (d * (1 - v2)) := (H 92 _ rfl).trans (congrArg₂ (· * ·) g3 g96)
  have g98 : sysB.value [q, r, ta, d, e] 98 = mu2 := ((H 93 _ rfl).trans (congrArg₂ (· - ·) g97 g45)).trans h_mu2.symm
  have g99 : sysB.value [q, r, ta, d, e] 99 = (d - X2) := (H 94 _ rfl).trans (congrArg₂ (· - ·) g3 g89)
  have g100 : sysB.value [q, r, ta, d, e] 100 = ((b + rB) + T2) := (H 95 _ rfl).trans (congrArg₂ (· + ·) g51 g92)
  have g101 : sysB.value [q, r, ta, d, e] 101 = th2 := ((H 96 _ rfl).trans (congrArg₂ (· / ·) g92 g100)).trans h_th2.symm
  have g102 : sysB.value [q, r, ta, d, e] 102 = ((r * sd) * th2) := (H 97 _ rfl).trans (congrArg₂ (· * ·) g54 g101)
  have g103 : sysB.value [q, r, ta, d, e] 103 = ((d - X2) + ((r * sd) * th2)) := (H 98 _ rfl).trans (congrArg₂ (· + ·) g99 g102)
  have g104 : sysB.value [q, r, ta, d, e] 104 = ((r * sd) + (d - X2)) := (H 99 _ rfl).trans (congrArg₂ (· + ·) g54 g99)
  have g105 : sysB.value [q, r, ta, d, e] 105 = (q * X2) := (H 100 _ rfl).trans (congrArg₂ (· * ·) g0 g89)
  have g106 : sysB.value [q, r, ta, d, e] 106 = (q * (q * X2)) := (H 101 _ rfl).trans (congrArg₂ (· * ·) g0 g105)
  have g107 : sysB.value [q, r, ta, d, e] 107 = ((D * G) + (q * (q * X2))) := (H 102 _ rfl).trans (congrArg₂ (· + ·) g60 g106)
  have g108 : sysB.value [q, r, ta, d, e] 108 = f4 := ((H 103 _ rfl).trans (congrArg₂ (· / ·) g107 g64)).trans h_f4.symm
  have g109 : sysB.value [q, r, ta, d, e] 109 = mn2 := ((H 104 _ rfl).trans (congrArg₂ min g98 g7)).trans h_mn2.symm
  have g110 : sysB.value [q, r, ta, d, e] 110 = (0 - V2) := (H 105 _ rfl).trans (congrArg₂ (· - ·) g7 g94)
  have g111 : sysB.value [q, r, ta, d, e] 111 = (0 - V) := (H 106 _ rfl).trans (congrArg₂ (· - ·) g7 g42)
  have g112 : sysB.value [q, r, ta, d, e] 112 = (mu2 * f4) := (H 107 _ rfl).trans (congrArg₂ (· * ·) g98 g108)
  have g113 : sysB.value [q, r, ta, d, e] 113 = (((r * sd) + (d - X2)) - (mu2 * f4)) := (H 108 _ rfl).trans (congrArg₂ (· - ·) g104 g112)
  have g114 : sysB.value [q, r, ta, d, e] 114 = (((d - X2) + ((r * sd) * th2)) - (mu2 * f4)) := (H 109 _ rfl).trans (congrArg₂ (· - ·) g103 g112)
  have g115 : sysB.value [q, r, ta, d, e] 115 = (w * th2) := (H 110 _ rfl).trans (congrArg₂ (· * ·) g14 g101)
  have g116 : sysB.value [q, r, ta, d, e] 116 = (q + (w * th2)) := (H 111 _ rfl).trans (congrArg₂ (· + ·) g0 g115)
  have g117 : sysB.value [q, r, ta, d, e] 117 = (mn2 * (q + (w * th2))) := (H 112 _ rfl).trans (congrArg₂ (· * ·) g109 g116)
  have g118 : sysB.value [q, r, ta, d, e] 118 = (((d - X2) + ((r * sd) * th2)) - (mn2 * (q + (w * th2)))) :=
      (H 113 _ rfl).trans (congrArg₂ (· - ·) g103 g117)
  have g119 : sysB.value [q, r, ta, d, e] 119 = (q + w) := (H 114 _ rfl).trans (congrArg₂ (· + ·) g0 g14)
  have g120 : sysB.value [q, r, ta, d, e] 120 = (mn2 * (q + w)) := (H 115 _ rfl).trans (congrArg₂ (· * ·) g109 g119)
  have g121 : sysB.value [q, r, ta, d, e] 121 = (((r * sd) + (d - X2)) - (mn2 * (q + w))) := (H 116 _ rfl).trans (congrArg₂ (· - ·) g104 g120)
  have g122 : sysB.value [q, r, ta, d, e] 122 = (mu * f1) := (H 117 _ rfl).trans (congrArg₂ (· * ·) g48 g59)
  have g123 : sysB.value [q, r, ta, d, e] 123 = ((cost + (d - X)) - (mu * f1)) := (H 118 _ rfl).trans (congrArg₂ (· - ·) g57 g122)
  have g124 : sysB.value [q, r, ta, d, e] 124 = (mu * f3) := (H 119 _ rfl).trans (congrArg₂ (· * ·) g48 g73)
  have g125 : sysB.value [q, r, ta, d, e] 125 = ((cost + (d - X)) - (mu * f3)) := (H 120 _ rfl).trans (congrArg₂ (· - ·) g57 g124)
  have g126 : sysB.value [q, r, ta, d, e] 126 = (mu * f2) := (H 121 _ rfl).trans (congrArg₂ (· * ·) g48 g65)
  have g127 : sysB.value [q, r, ta, d, e] 127 = ((cost + (d - X)) - (mu * f2)) := (H 122 _ rfl).trans (congrArg₂ (· - ·) g57 g126)
  have g128 : sysB.value [q, r, ta, d, e] 128 = (((r * sd) + (d - X)) - (mu * f2)) := (H 123 _ rfl).trans (congrArg₂ (· - ·) g58 g126)
  have g129 : sysB.value [q, r, ta, d, e] 129 = (q + (w * th)) := (H 124 _ rfl).trans (congrArg₂ (· + ·) g0 g66)
  have g130 : sysB.value [q, r, ta, d, e] 130 = (mn * (q + (w * th))) := (H 125 _ rfl).trans (congrArg₂ (· * ·) g74 g129)
  have g131 : sysB.value [q, r, ta, d, e] 131 = ((cost + (d - X)) - (mn * (q + (w * th)))) := (H 126 _ rfl).trans (congrArg₂ (· - ·) g57 g130)
  have g132 : sysB.value [q, r, ta, d, e] 132 = (mn * (q + w)) := (H 127 _ rfl).trans (congrArg₂ (· * ·) g74 g119)
  have g133 : sysB.value [q, r, ta, d, e] 133 = (((r * sd) + (d - X)) - (mn * (q + w))) := (H 128 _ rfl).trans (congrArg₂ (· - ·) g58 g132)
  have g134 : sysB.value [q, r, ta, d, e] 134 = U := ((H 129 _ rfl).trans (congrArg₂ (· / ·) g19 g21)).trans h_U.symm
  have g135 : sysB.value [q, r, ta, d, e] 135 = (b * U) := (H 130 _ rfl).trans (congrArg₂ (· * ·) g11 g134)
  have g136 : sysB.value [q, r, ta, d, e] 136 = (G - (b * U)) := (H 131 _ rfl).trans (congrArg₂ (· - ·) g18 g135)
  have g137 : sysB.value [q, r, ta, d, e] 137 = (q * (G - (b * U))) := (H 132 _ rfl).trans (congrArg₂ (· * ·) g0 g136)
  have g138 : sysB.value [q, r, ta, d, e] 138 = K := ((H 133 _ rfl).trans (congrArg₂ (· / ·) g137 g16)).trans h_K.symm
  have g139 : sysB.value [q, r, ta, d, e] 139 = (t * K) := (H 134 _ rfl).trans (congrArg₂ (· * ·) g8 g138)
  have g140 : sysB.value [q, r, ta, d, e] 140 = Fq := ((H 135 _ rfl).trans (congrArg₂ (· + ·) g0 g139)).trans h_Fq.symm
  have g141 : sysB.value [q, r, ta, d, e] 141 = (G - (q * X)) := (H 136 _ rfl).trans (congrArg₂ (· - ·) g18 g61)
  have g142 : sysB.value [q, r, ta, d, e] 142 = (b * (G - (q * X))) := (H 137 _ rfl).trans (congrArg₂ (· * ·) g11 g141)
  have g143 : sysB.value [q, r, ta, d, e] 143 = (J * B) := (H 138 _ rfl).trans (congrArg₂ (· * ·) g16 g36)
  have g144 : sysB.value [q, r, ta, d, e] 144 = Z := ((H 139 _ rfl).trans (congrArg₂ (· / ·) g142 g143)).trans h_Z.symm
  have g145 : sysB.value [q, r, ta, d, e] 145 = (c + psi) := (H 140 _ rfl).trans (congrArg₂ (· + ·) g10 g30)
  have g146 : sysB.value [q, r, ta, d, e] 146 = (q + b) := (H 141 _ rfl).trans (congrArg₂ (· + ·) g0 g11)
  have g147 : sysB.value [q, r, ta, d, e] 147 = (U * (q + b)) := (H 142 _ rfl).trans (congrArg₂ (· * ·) g134 g146)
  have g148 : sysB.value [q, r, ta, d, e] 148 = ((c + psi) - (U * (q + b))) := (H 143 _ rfl).trans (congrArg₂ (· - ·) g145 g147)
  have g149 : sysB.value [q, r, ta, d, e] 149 = (d * K) := (H 144 _ rfl).trans (congrArg₂ (· * ·) g3 g138)
  have g150 : sysB.value [q, r, ta, d, e] 150 = (((c + psi) - (U * (q + b))) + (d * K)) := (H 145 _ rfl).trans (congrArg₂ (· + ·) g148 g149)
  have g151 : sysB.value [q, r, ta, d, e] 151 = (sb * Fq) := (H 146 _ rfl).trans (congrArg₂ (· * ·) g44 g140)
  have g152 : sysB.value [q, r, ta, d, e] 152 = ((((c + psi) - (U * (q + b))) + (d * K)) - (sb * Fq)) :=
      (H 147 _ rfl).trans (congrArg₂ (· - ·) g150 g151)
  have g153 : sysB.value [q, r, ta, d, e] 153 = (0 - ((((c + psi) - (U * (q + b))) + (d * K)) - (sb * Fq))) :=
      (H 148 _ rfl).trans (congrArg₂ (· - ·) g7 g152)
  have g154 : sysB.value [q, r, ta, d, e] 154 = (d * Z) := (H 149 _ rfl).trans (congrArg₂ (· * ·) g3 g144)
  have g155 : sysB.value [q, r, ta, d, e] 155 = ((d * Z) - q) := (H 150 _ rfl).trans (congrArg₂ (· - ·) g154 g0)
  have g156 : sysB.value [q, r, ta, d, e] 156 = (d * Fq) := (H 151 _ rfl).trans (congrArg₂ (· * ·) g3 g140)
  have g157 : sysB.value [q, r, ta, d, e] 157 = ((d * Fq) - V) := (H 152 _ rfl).trans (congrArg₂ (· - ·) g156 g42)
  have g158 : sysB.value [q, r, ta, d, e] 158 = (0 - mu) := (H 153 _ rfl).trans (congrArg₂ (· - ·) g7 g48)
  have k0 : ∃ i ∈ [0, 1, 2], ∀ w ∈ sysB.alts.getD i [], w.Holds (sysB.value [q, r, ta, d, e]) := by
    rcases c0 with h0 | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · exact ⟨0, by decide, List.forall_mem_cons.2 ⟨holds g110 h0, List.forall_mem_nil _⟩⟩
    · exact ⟨1, by
          decide, List.forall_mem_cons.2 ⟨holds g111 h0, List.forall_mem_cons.2 ⟨holds_guard g113 g98 h1,
            List.forall_mem_cons.2 ⟨holds_guard g114 g98 h2, List.forall_mem_cons.2 ⟨holds g118 h3, List.forall_mem_cons.2 ⟨holds g121 h4,
            List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
    · exact ⟨2, by
          decide, List.forall_mem_cons.2 ⟨holds_guard g123 g48 h0, List.forall_mem_cons.2 ⟨holds_guard g125 g48 h1,
            List.forall_mem_cons.2 ⟨holds_guard g127 g48 h2, List.forall_mem_cons.2 ⟨holds_guard g128 g48 h3, List.forall_mem_cons.2 ⟨holds g131 h4,
            List.forall_mem_cons.2 ⟨holds g133 h5, List.forall_mem_cons.2 ⟨holds_guard g113 g98 h6, List.forall_mem_cons.2 ⟨holds_guard g114 g98 h7,
            List.forall_mem_cons.2 ⟨holds g118 h8, List.forall_mem_cons.2 ⟨holds g121 h9, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have k1 : ∃ i ∈ [3, 4, 5, 6], ∀ w ∈ sysB.alts.getD i [], w.Holds (sysB.value [q, r, ta, d, e]) := by
    rcases c1 with h0 | h0 | h0 | h0
    · exact ⟨3, by decide, List.forall_mem_cons.2 ⟨holds g153 h0, List.forall_mem_nil _⟩⟩
    · exact ⟨4, by decide, List.forall_mem_cons.2 ⟨holds g155 h0, List.forall_mem_nil _⟩⟩
    · exact ⟨5, by decide, List.forall_mem_cons.2 ⟨holds g157 h0, List.forall_mem_nil _⟩⟩
    · exact ⟨6, by decide, List.forall_mem_cons.2 ⟨holds g158 h0, List.forall_mem_nil _⟩⟩
  refine closedB.absurd (B := [(8388608, 16777216), (0, 16777216), (0, 16777216), (0, 16777216), (0, 16777216)])
    (by decide +kernel) (by decide +kernel) (by decide) (xs := [q, r, ta, d, e]) rfl ?_
    (List.forall_mem_cons.2 ⟨holds g76 w0, List.forall_mem_cons.2 ⟨holds g77 w1, List.forall_mem_cons.2 ⟨holds g79 w2,
        List.forall_mem_cons.2 ⟨holds g80 w3, List.forall_mem_cons.2 ⟨holds g81 w4, List.forall_mem_cons.2 ⟨holds g35 w5,
        List.forall_mem_cons.2 ⟨holds g83 w6, List.forall_mem_cons.2 ⟨holds g92 w7, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨k0,
        List.forall_mem_cons.2 ⟨k1, List.forall_mem_nil _⟩⟩)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩ <;> push_cast <;> linarith


end MinimalityExtra.TricappedCapFive
