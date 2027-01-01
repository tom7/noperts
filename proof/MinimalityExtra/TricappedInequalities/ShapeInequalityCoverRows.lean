module

public import MinimalityExtra.TricappedInequalities.ShapeInequalityReduction
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCoverSystem

/-!
# The inequalities for the seven letters as a system for the box checker
-/

@[expose] public section

namespace MinimalityExtra.TricappedShapeInequality.SevenLettersCover

open MinimalityLibrary.EmptyBoxCertificate

set_option maxRecDepth 100000

/-- The box of the seven letters, in units `2⁻²⁴`. -/
def root : List (ℤ × ℤ) :=
  [(0, 16777216), (0, 16777216), (0, 16777216), (0, 16777216), (0, 33554432), (0, 33554432), (0, 16777216)]

section values

local macro "letter " n:ident : tactic => `(tactic| (unfold $n; first | ring1 | (unfold Seven.y; ring1)))

variable (m : Seven)

/-- The registers at the letters. -/
local notation "V" => Sys.value sys [m.s, m.d, m.q, m.r, m.η, m.κ, m.l]

theorem gate (k : ℕ) (g : Gate) (h : sys.gates[k]? = some g) : V (7 + k) = g.val V :=
  values_gate sys.gates 7 _ (by decide +kernel) k g h

theorem g0 : V 0 = m.s := rfl
theorem g1 : V 1 = m.d := rfl
theorem g2 : V 2 = m.q := rfl
theorem g3 : V 3 = m.r := rfl
theorem g4 : V 4 = m.η := rfl
theorem g5 : V 5 = m.κ := rfl
theorem g6 : V 6 = m.l := rfl
theorem g7 : V 7 = 1 := (gate m 0 _ rfl).trans (by norm_num [Gate.val])
theorem g8 : V 8 = m.u := (gate m 1 _ rfl).trans (by simp only [Gate.val]; rw [g7, g0]; letter Seven.u)
theorem g9 : V 9 = m.y := (gate m 2 _ rfl).trans (by simp only [Gate.val]; rw [g7, g3]; letter Seven.y)
theorem g10 : V 10 = m.d * m.u := (gate m 3 _ rfl).trans (by simp only [Gate.val]; rw [g1, g8])
theorem g11 : V 11 = m.p := (gate m 4 _ rfl).trans (by simp only [Gate.val]; rw [g7, g10]; letter Seven.p)
theorem g12 : V 12 = m.η * m.u := (gate m 5 _ rfl).trans (by simp only [Gate.val]; rw [g4, g8])
theorem g13 : V 13 = m.Y := (gate m 6 _ rfl).trans (by simp only [Gate.val]; rw [g2, g12]; letter Seven.Y)
theorem g14 : V 14 = m.κ * m.u := (gate m 7 _ rfl).trans (by simp only [Gate.val]; rw [g5, g8])
theorem g15 : V 15 = m.e := (gate m 8 _ rfl).trans (by simp only [Gate.val]; rw [g2, g14]; letter Seven.e)
theorem g16 : V 16 = m.s * m.y := (gate m 9 _ rfl).trans (by simp only [Gate.val]; rw [g0, g9])
theorem g17 : V 17 = m.b := (gate m 10 _ rfl).trans (by simp only [Gate.val]; rw [g7, g16]; letter Seven.b)
theorem g18 : V 18 = m.B := (gate m 11 _ rfl).trans (by simp only [Gate.val]; rw [g15, g17]; letter Seven.B)
theorem g19 : V 19 = m.s * m.r := (gate m 12 _ rfl).trans (by simp only [Gate.val]; rw [g0, g3])
theorem g20 : V 20 = m.J := (gate m 13 _ rfl).trans (by simp only [Gate.val]; rw [g2, g19]; letter Seven.J)
theorem g21 : V 21 = m.q * m.y := (gate m 14 _ rfl).trans (by simp only [Gate.val]; rw [g2, g9])
theorem g22 : V 22 = m.G := (gate m 15 _ rfl).trans (by simp only [Gate.val]; rw [g3, g21]; letter Seven.G)
theorem g23 : V 23 = 1 - m.d := (gate m 16 _ rfl).trans (by simp only [Gate.val]; rw [g7, g1])
theorem g24 : V 24 = m.r * m.p := (gate m 17 _ rfl).trans (by simp only [Gate.val]; rw [g3, g11])
theorem g25 : V 25 = m.R := (gate m 18 _ rfl).trans (by simp only [Gate.val]; rw [g2, g24]; letter Seven.R)
theorem g26 : V 26 = m.η - m.κ := (gate m 19 _ rfl).trans (by simp only [Gate.val]; rw [g4, g5])
theorem g27 : V 27 = m.b * (m.η - m.κ) := (gate m 20 _ rfl).trans (by simp only [Gate.val]; rw [g17, g26])
theorem g28 : V 28 = m.Y * m.e := (gate m 21 _ rfl).trans (by simp only [Gate.val]; rw [g13, g15])
theorem g29 : V 29 = m.W := (gate m 22 _ rfl).trans (by simp only [Gate.val]; rw [g27, g28]; letter Seven.W)
theorem g30 : V 30 = m.q * m.Y := (gate m 23 _ rfl).trans (by simp only [Gate.val]; rw [g2, g13])
theorem g31 : V 31 = m.u * m.G := (gate m 24 _ rfl).trans (by simp only [Gate.val]; rw [g8, g22])
theorem g32 : V 32 = (m.q * m.Y) - (m.u * m.G) := (gate m 25 _ rfl).trans (by simp only [Gate.val]; rw [g30, g31])
theorem g33 : V 33 = m.b * ((m.q * m.Y) - (m.u * m.G)) := (gate m 26 _ rfl).trans (by simp only [Gate.val]; rw [g17, g32])
theorem g34 : V 34 = m.e * m.G := (gate m 27 _ rfl).trans (by simp only [Gate.val]; rw [g15, g22])
theorem g35 : V 35 = m.s * (m.e * m.G) := (gate m 28 _ rfl).trans (by simp only [Gate.val]; rw [g0, g34])
theorem g36 : V 36 = m.Q := (gate m 29 _ rfl).trans (by simp only [Gate.val]; rw [g33, g35]; letter Seven.Q)
theorem g37 : V 37 = (1 - m.d) * m.Q := (gate m 30 _ rfl).trans (by simp only [Gate.val]; rw [g23, g36])
theorem g38 : V 38 = m.B * m.J := (gate m 31 _ rfl).trans (by simp only [Gate.val]; rw [g18, g20])
theorem g39 : V 39 = m.s * m.d := (gate m 32 _ rfl).trans (by simp only [Gate.val]; rw [g0, g1])
theorem g40 : V 40 = (m.B * m.J) * (m.s * m.d) := (gate m 33 _ rfl).trans (by simp only [Gate.val]; rw [g38, g39])
theorem g41 : V 41 = m.K := (gate m 34 _ rfl).trans (by simp only [Gate.val]; rw [g37, g40]; letter Seven.K)
theorem g42 : V 42 = m.s * m.Y := (gate m 35 _ rfl).trans (by simp only [Gate.val]; rw [g0, g13])
theorem g43 : V 43 = m.b + (m.s * m.Y) := (gate m 36 _ rfl).trans (by simp only [Gate.val]; rw [g17, g42])
theorem g44 : V 44 = m.c := (gate m 37 _ rfl).trans (by simp only [Gate.val]; rw [g3, g43]; letter Seven.c)
theorem g45 : V 45 = m.d * m.q := (gate m 38 _ rfl).trans (by simp only [Gate.val]; rw [g1, g2])
theorem g46 : V 46 = m.η * m.p := (gate m 39 _ rfl).trans (by simp only [Gate.val]; rw [g4, g11])
theorem g47 : V 47 = (m.d * m.q) + (m.η * m.p) := (gate m 40 _ rfl).trans (by simp only [Gate.val]; rw [g45, g46])
theorem g48 : V 48 = m.s * ((m.d * m.q) + (m.η * m.p)) := (gate m 41 _ rfl).trans (by simp only [Gate.val]; rw [g0, g47])
theorem g49 : V 49 = m.g := (gate m 42 _ rfl).trans (by simp only [Gate.val]; rw [g11, g48]; letter Seven.g)
theorem g50 : V 50 = m.s * m.R := (gate m 43 _ rfl).trans (by simp only [Gate.val]; rw [g0, g25])
theorem g51 : V 51 = m.c - m.W := (gate m 44 _ rfl).trans (by simp only [Gate.val]; rw [g44, g29])
theorem g52 : V 52 = m.W * m.K := (gate m 45 _ rfl).trans (by simp only [Gate.val]; rw [g29, g41])
theorem g53 : V 53 = ((1 - m.d) * m.Q) * m.c := (gate m 46 _ rfl).trans (by simp only [Gate.val]; rw [g37, g44])
theorem g54 : V 54 = m.f := (gate m 47 _ rfl).trans (by simp only [Gate.val]; rw [g52, g53]; letter Seven.f)
theorem g55 : V 55 = m.y * m.p := (gate m 48 _ rfl).trans (by simp only [Gate.val]; rw [g9, g11])
theorem g56 : V 56 = m.q - (m.y * m.p) := (gate m 49 _ rfl).trans (by simp only [Gate.val]; rw [g2, g55])
theorem g57 : V 57 = m.h := (gate m 50 _ rfl).trans (by simp only [Gate.val]; rw [g56, g6]; letter Seven.h)
theorem g58 : V 58 = m.r * m.h := (gate m 51 _ rfl).trans (by simp only [Gate.val]; rw [g3, g57])
theorem g59 : V 59 = m.T := (gate m 52 _ rfl).trans (by simp only [Gate.val]; rw [g58, g8]; letter Seven.T)
theorem g60 : V 60 = m.q * m.b := (gate m 53 _ rfl).trans (by simp only [Gate.val]; rw [g2, g17])
theorem g61 : V 61 = (m.B * m.J) - (m.q * m.b) := (gate m 54 _ rfl).trans (by simp only [Gate.val]; rw [g38, g60])
theorem g62 : V 62 = m.Y * ((m.B * m.J) - (m.q * m.b)) := (gate m 55 _ rfl).trans (by simp only [Gate.val]; rw [g13, g61])
theorem g63 : V 63 = m.V := (gate m 56 _ rfl).trans (by simp only [Gate.val]; rw [g62, g34]; letter Seven.V)
theorem g64 : V 64 = 1 - m.Y := (gate m 57 _ rfl).trans (by simp only [Gate.val]; rw [g7, g13])
theorem g65 : V 65 = m.y * (1 - m.Y) := (gate m 58 _ rfl).trans (by simp only [Gate.val]; rw [g9, g64])
theorem g66 : V 66 = (m.B * m.J) * (m.y * (1 - m.Y)) := (gate m 59 _ rfl).trans (by simp only [Gate.val]; rw [g38, g65])
theorem g67 : V 67 = m.V' := (gate m 60 _ rfl).trans (by simp only [Gate.val]; rw [g63, g66]; letter Seven.V')
theorem g68 : V 68 = m.b * m.V := (gate m 61 _ rfl).trans (by simp only [Gate.val]; rw [g17, g63])
theorem g69 : V 69 = m.T * m.V' := (gate m 62 _ rfl).trans (by simp only [Gate.val]; rw [g59, g67])
theorem g70 : V 70 = (m.b * m.V) + (m.T * m.V') := (gate m 63 _ rfl).trans (by simp only [Gate.val]; rw [g68, g69])
theorem g71 : V 71 = (((1 - m.d) * m.Q) * m.c) * (m.b * m.V) := (gate m 64 _ rfl).trans (by simp only [Gate.val]; rw [g53, g68])
theorem g72 : V 72 = m.u * m.f := (gate m 65 _ rfl).trans (by simp only [Gate.val]; rw [g8, g54])
theorem g73 : V 73 = m.V' * (m.u * m.f) := (gate m 66 _ rfl).trans (by simp only [Gate.val]; rw [g67, g72])
theorem g74 : V 74 = ((((1 - m.d) * m.Q) * m.c) * (m.b * m.V)) + (m.V' * (m.u * m.f)) :=
    (gate m 67 _ rfl).trans (by simp only [Gate.val]; rw [g71, g73])
theorem g75 : V 75 = m.B * (1 - m.d) := (gate m 68 _ rfl).trans (by simp only [Gate.val]; rw [g18, g23])
theorem g76 : V 76 = m.u * (m.B * (1 - m.d)) := (gate m 69 _ rfl).trans (by simp only [Gate.val]; rw [g8, g75])
theorem g77 : V 77 = m.r * m.l := (gate m 70 _ rfl).trans (by simp only [Gate.val]; rw [g3, g6])
theorem g78 : V 78 = m.y * m.R := (gate m 71 _ rfl).trans (by simp only [Gate.val]; rw [g9, g25])
theorem g79 : V 79 = (m.r * m.l) + (m.y * m.R) := (gate m 72 _ rfl).trans (by simp only [Gate.val]; rw [g77, g78])
theorem g80 : V 80 = (m.u * (m.B * (1 - m.d))) * ((m.r * m.l) + (m.y * m.R)) := (gate m 73 _ rfl).trans (by simp only [Gate.val]; rw [g76, g79])
theorem g81 : V 81 = m.G - (m.q * m.Y) := (gate m 74 _ rfl).trans (by simp only [Gate.val]; rw [g22, g30])
theorem g82 : V 82 = m.y * (1 - m.d) := (gate m 75 _ rfl).trans (by simp only [Gate.val]; rw [g9, g23])
theorem g83 : V 83 = m.u * (m.y * (1 - m.d)) := (gate m 76 _ rfl).trans (by simp only [Gate.val]; rw [g8, g82])
theorem g84 : V 84 = m.l + (m.u * (m.y * (1 - m.d))) := (gate m 77 _ rfl).trans (by simp only [Gate.val]; rw [g6, g83])
theorem g85 : V 85 = (m.G - (m.q * m.Y)) * (m.l + (m.u * (m.y * (1 - m.d)))) := (gate m 78 _ rfl).trans (by simp only [Gate.val]; rw [g81, g84])
theorem g86 : V 86 = m.p * m.B := (gate m 79 _ rfl).trans (by simp only [Gate.val]; rw [g11, g18])
theorem g87 : V 87 = m.s * m.l := (gate m 80 _ rfl).trans (by simp only [Gate.val]; rw [g0, g6])
theorem g88 : V 88 = (m.p * m.B) - (m.s * m.l) := (gate m 81 _ rfl).trans (by simp only [Gate.val]; rw [g86, g87])
theorem g89 : V 89 = ((m.G - (m.q * m.Y)) * (m.l + (m.u * (m.y * (1 - m.d))))) * ((m.p * m.B) - (m.s * m.l)) :=
    (gate m 82 _ rfl).trans (by simp only [Gate.val]; rw [g85, g88])
theorem g90 : V 90 = ((m.u * (m.B * (1 - m.d))) * ((m.r * m.l) + (m.y * m.R))) - (((m.G - (m.q * m.Y)) * (m.l + (m.u * (m.y * (1 - m.d))))) * ((m.p *
    m.B) - (m.s * m.l))) := (gate m 83 _ rfl).trans (by simp only [Gate.val]; rw [g80, g89])
theorem g91 : V 91 = m.R - m.l := (gate m 84 _ rfl).trans (by simp only [Gate.val]; rw [g25, g6])
theorem g92 : V 92 = m.q - (m.d * m.u) := (gate m 85 _ rfl).trans (by simp only [Gate.val]; rw [g2, g10])
theorem g93 : V 93 = m.s * (m.R - m.l) := (gate m 86 _ rfl).trans (by simp only [Gate.val]; rw [g0, g91])
theorem g94 : V 94 = (m.q - (m.d * m.u)) - (m.s * (m.R - m.l)) := (gate m 87 _ rfl).trans (by simp only [Gate.val]; rw [g92, g93])
theorem g95 : V 95 = m.A₀ := (gate m 88 _ rfl).trans (by simp only [Gate.val]; rw [g22, g94]; letter Seven.A₀)
theorem g96 : V 96 = m.J * (m.R - m.l) := (gate m 89 _ rfl).trans (by simp only [Gate.val]; rw [g20, g91])
theorem g97 : V 97 = m.s * (m.J * (m.R - m.l)) := (gate m 90 _ rfl).trans (by simp only [Gate.val]; rw [g0, g96])
theorem g98 : V 98 = m.u * (1 - m.d) := (gate m 91 _ rfl).trans (by simp only [Gate.val]; rw [g8, g23])
theorem g99 : V 99 = m.G * (m.u * (1 - m.d)) := (gate m 92 _ rfl).trans (by simp only [Gate.val]; rw [g22, g98])
theorem g100 : V 100 = (m.s * (m.J * (m.R - m.l))) - (m.G * (m.u * (1 - m.d))) := (gate m 93 _ rfl).trans (by simp only [Gate.val]; rw [g97, g99])
theorem g101 : V 101 = m.s * m.b := (gate m 94 _ rfl).trans (by simp only [Gate.val]; rw [g0, g17])
theorem g102 : V 102 = m.r * (m.s * m.b) := (gate m 95 _ rfl).trans (by simp only [Gate.val]; rw [g3, g101])
theorem g103 : V 103 = m.A₁ := (gate m 96 _ rfl).trans (by simp only [Gate.val]; rw [g100, g102]; letter Seven.A₁)
theorem g104 : V 104 = m.y * m.A₁ := (gate m 97 _ rfl).trans (by simp only [Gate.val]; rw [g9, g103])
theorem g105 : V 105 = m.A₀ + (m.y * m.A₁) := (gate m 98 _ rfl).trans (by simp only [Gate.val]; rw [g95, g104])
theorem g106 : V 106 = m.r * m.b := (gate m 99 _ rfl).trans (by simp only [Gate.val]; rw [g3, g17])
theorem g107 : V 107 = (m.A₀ + (m.y * m.A₁)) + (m.r * m.b) := (gate m 100 _ rfl).trans (by simp only [Gate.val]; rw [g105, g106])
theorem g108 : V 108 = m.Y * m.A₁ := (gate m 101 _ rfl).trans (by simp only [Gate.val]; rw [g13, g103])
theorem g109 : V 109 = m.A₀ + (m.Y * m.A₁) := (gate m 102 _ rfl).trans (by simp only [Gate.val]; rw [g95, g108])
theorem g110 : V 110 = (m.s * m.R) * (m.A₀ + (m.Y * m.A₁)) := (gate m 103 _ rfl).trans (by simp only [Gate.val]; rw [g50, g109])
theorem g111 : V 111 = m.u * m.g := (gate m 104 _ rfl).trans (by simp only [Gate.val]; rw [g8, g49])
theorem g112 : V 112 = 0 := (gate m 105 _ rfl).trans (by norm_num [Gate.val])
theorem g113 : V 113 = 0 - ((m.A₀ + (m.y * m.A₁)) + (m.r * m.b)) := (gate m 106 _ rfl).trans (by simp only [Gate.val]; rw [g112, g107])
theorem g114 : V 114 = min (0 - ((m.A₀ + (m.y * m.A₁)) + (m.r * m.b))) 0 := (gate m 107 _ rfl).trans (by simp only [Gate.val]; rw [g113, g112])
theorem g115 : V 115 = 0 - (min (0 - ((m.A₀ + (m.y * m.A₁)) + (m.r * m.b))) 0) := (gate m 108 _ rfl).trans (by simp only [Gate.val]; rw [g112, g114])
theorem g116 : V 116 = (m.u * m.g) * (0 - (min (0 - ((m.A₀ + (m.y * m.A₁)) + (m.r * m.b))) 0)) :=
    (gate m 109 _ rfl).trans (by simp only [Gate.val]; rw [g111, g115])
theorem g117 : V 117 = ((m.s * m.R) * (m.A₀ + (m.Y * m.A₁))) + ((m.u * m.g) * (0 - (min (0 - ((m.A₀ + (m.y * m.A₁)) + (m.r * m.b))) 0))) :=
    (gate m 110 _ rfl).trans (by simp only [Gate.val]; rw [g110, g116])
theorem g118 : V 118 = m.κ - m.d := (gate m 111 _ rfl).trans (by simp only [Gate.val]; rw [g5, g1])
theorem g119 : V 119 = m.s - m.e := (gate m 112 _ rfl).trans (by simp only [Gate.val]; rw [g0, g15])
theorem g120 : V 120 = m.b * m.G := (gate m 113 _ rfl).trans (by simp only [Gate.val]; rw [g17, g22])
theorem g121 : V 121 = m.s * (m.b * m.G) := (gate m 114 _ rfl).trans (by simp only [Gate.val]; rw [g0, g120])
theorem g122 : V 122 = m.e * m.J := (gate m 115 _ rfl).trans (by simp only [Gate.val]; rw [g15, g20])
theorem g123 : V 123 = m.L := (gate m 116 _ rfl).trans (by simp only [Gate.val]; rw [g121, g122]; letter Seven.L)
theorem g124 : V 124 = m.y * m.L := (gate m 117 _ rfl).trans (by simp only [Gate.val]; rw [g9, g123])
theorem g125 : V 125 = (m.e * m.G) + (m.r * m.b) := (gate m 118 _ rfl).trans (by simp only [Gate.val]; rw [g34, g106])
theorem g126 : V 126 = m.b * ((m.e * m.G) + (m.r * m.b)) := (gate m 119 _ rfl).trans (by simp only [Gate.val]; rw [g17, g125])
theorem g127 : V 127 = m.N := (gate m 120 _ rfl).trans (by simp only [Gate.val]; rw [g124, g126]; letter Seven.N)
theorem g128 : V 128 = 0 - m.N := (gate m 121 _ rfl).trans (by simp only [Gate.val]; rw [g112, g127])
theorem g129 : V 129 = m.J - (m.u * m.G) := (gate m 122 _ rfl).trans (by simp only [Gate.val]; rw [g20, g31])
theorem g130 : V 130 = m.e * (m.J - (m.u * m.G)) := (gate m 123 _ rfl).trans (by simp only [Gate.val]; rw [g15, g129])
theorem g131 : V 131 = m.u * (m.b * m.G) := (gate m 124 _ rfl).trans (by simp only [Gate.val]; rw [g8, g120])
theorem g132 : V 132 = m.M := (gate m 125 _ rfl).trans (by simp only [Gate.val]; rw [g130, g131]; letter Seven.M)
theorem g133 : V 133 = min (0 - m.N) 0 := (gate m 126 _ rfl).trans (by simp only [Gate.val]; rw [g128, g112])
theorem g134 : V 134 = 0 - (min (0 - m.N) 0) := (gate m 127 _ rfl).trans (by simp only [Gate.val]; rw [g112, g133])
theorem g135 : V 135 = m.b * m.M := (gate m 128 _ rfl).trans (by simp only [Gate.val]; rw [g17, g132])
theorem g136 : V 136 = m.s * (0 - (min (0 - m.N) 0)) := (gate m 129 _ rfl).trans (by simp only [Gate.val]; rw [g0, g134])
theorem g137 : V 137 = (m.b * m.M) + (m.s * (0 - (min (0 - m.N) 0))) := (gate m 130 _ rfl).trans (by simp only [Gate.val]; rw [g135, g136])
theorem g138 : V 138 = m.Y * m.L := (gate m 131 _ rfl).trans (by simp only [Gate.val]; rw [g13, g123])
theorem g139 : V 139 = m.b * (m.e * m.G) := (gate m 132 _ rfl).trans (by simp only [Gate.val]; rw [g17, g34])
theorem g140 : V 140 = (m.Y * m.L) - (m.b * (m.e * m.G)) := (gate m 133 _ rfl).trans (by simp only [Gate.val]; rw [g138, g139])
theorem g141 : V 141 = (m.s * m.R) * ((m.Y * m.L) - (m.b * (m.e * m.G))) := (gate m 134 _ rfl).trans (by simp only [Gate.val]; rw [g50, g140])
theorem g142 : V 142 = (m.u * m.g) * (0 - (min (0 - m.N) 0)) := (gate m 135 _ rfl).trans (by simp only [Gate.val]; rw [g111, g134])
theorem g143 : V 143 = ((m.s * m.R) * ((m.Y * m.L) - (m.b * (m.e * m.G)))) + ((m.u * m.g) * (0 - (min (0 - m.N) 0))) :=
    (gate m 136 _ rfl).trans (by simp only [Gate.val]; rw [g141, g142])
theorem g144 : V 144 = m.h - m.u := (gate m 137 _ rfl).trans (by simp only [Gate.val]; rw [g57, g8])

end values

theorem neg_min (x : ℝ) : 0 - min (0 - x) 0 = max x 0 := by
  rcases le_total 0 x with h | h
  · rw [min_eq_left (by linarith), max_eq_left h]; ring
  · rw [min_eq_right (by linarith), max_eq_right h]; ring

theorem holds_rows {m : Seven} (O : m.Rows) : ∀ w ∈ sys.rows, w.Holds (sys.value [m.s, m.d, m.q, m.r, m.η, m.κ, m.l]) := by
  refine List.forall_mem_cons.2 ⟨fun _ => ?_, List.forall_mem_cons.2 ⟨fun h => ?_, List.forall_mem_cons.2 ⟨fun h => ?_,
    List.forall_mem_cons.2 ⟨fun h => ?_, List.forall_mem_cons.2 ⟨fun _ => ?_, List.forall_mem_cons.2 ⟨fun h => ?_,
    List.forall_mem_cons.2 ⟨fun _ => ?_, List.forall_mem_cons.2 ⟨fun _ => ?_, List.forall_mem_cons.2 ⟨fun _ => ?_,
    List.forall_mem_cons.2 ⟨fun _ => ?_, List.forall_mem_cons.2 ⟨fun _ => ?_, List.forall_mem_cons.2 ⟨fun _ => ?_,
    List.forall_mem_cons.2 ⟨fun h => ?_, List.forall_mem_cons.2 ⟨fun _ => ?_, List.forall_mem_cons.2 ⟨fun _ => ?_,
    List.forall_mem_cons.2 ⟨fun _ => ?_, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact O.ten.trans_eq (g49 m).symm
  · have h := h 41 rfl
    rw [g41] at h
    exact (O.HA (Or.inl h.le)).trans_eq (g54 m).symm
  · have h := h 36 rfl
    rw [g36] at h
    exact (O.HA (Or.inr (Or.inl h.le))).trans_eq (g54 m).symm
  · have h := h 51 rfl
    rw [g51] at h
    exact (O.HA (Or.inr (Or.inr (sub_pos.1 h).le))).trans_eq (g54 m).symm
  · exact O.WO.trans_eq (g70 m).symm
  · have h := h 36 rfl
    rw [g36] at h
    exact (O.WOHA h.le).trans_eq (by rw [g74]; ring)
  · exact O.KJ.trans_eq (by rw [g90]; ring)
  · exact O.EL.trans_eq (by rw [g117, neg_min]; ring_nf)
  · exact O.T.trans_eq (g59 m).symm
  · exact O.ek.trans_eq (g118 m).symm
  · exact O.es.trans_eq (g119 m).symm
  · exact O.WA.trans_eq (by rw [g137, neg_min])
  · have h := h 128 rfl
    rw [g128] at h
    exact (O.WA' (by linarith)).trans_eq (g132 m).symm
  · exact O.W.trans_eq (g29 m).symm
  · exact O.WA''.trans_eq (by rw [g143, neg_min]; ring)
  · exact O.h.trans_eq (g144 m).symm

/-- If the checker closes the box, then `SevenLetters` is true. -/
theorem sevenLetters_of_closed (h : sys.Closed (boxNumber root) 0) : SevenLetters := by
  intro m D O
  refine h.absurd (B := root) (xs := [m.s, m.d, m.q, m.r, m.η, m.κ, m.l]) (by decide +kernel) rfl (by decide +kernel) rfl ?_ (holds_rows O)
    (fun _ h => nomatch h)
  simp only [root, InBox, and_true]
  push_cast
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := D
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end MinimalityExtra.TricappedShapeInequality.SevenLettersCover
