module

public import MinimalityLibrary.EmptyBoxCertificate

/-!
# Seven inequalities for five letters have no solution

The system is given as data for the checker of `MinimalityLibrary.EmptyBoxCertificate`. The certificate divides the box `[0, 1]⁵` into 96 boxes, with
261 steps. `no_solution` is the result for real numbers.
-/

@[expose] public section

namespace MinimalityExtra.TricappedShapeInequality.FiveLettersCover

open MinimalityLibrary.EmptyBoxCertificate

set_option maxRecDepth 100000

/-- The gates and the rows, for the letters `s, r, q, e, c`. -/
def sys : Sys where
  nv := 5
  gates := [.const 1, .sub 5 0, .sub 5 1, .mul 0 7, .sub 5 8, .add 3 9, .mul 0 1, .add 2 11, .mul 2 7, .add 1 13, .mul 3 4, 
    .mul 0 2, .sub 15 16, .add 6 17, .sub 5 4, .mul 0 19, .mul 4 10, .sub 20 21, .mul 8 10, .mul 3 9, .add 23 24, .mul 12 25, 
    .mul 19 26, .mul 9 10, .mul 1 9, .mul 4 29, .sub 30 14, .mul 28 31, .add 27 32, .sub 2 8, .mul 1 34, .sub 35 6, .sub 0 3, 
    .sub 2 3, .sub 34 6]
  rows := [{ reg := 18 }, { reg := 22 }, { reg := 33 }, { reg := 36 }, { reg := 37 }, { reg := 38 }, { reg := 39 }]

/-! ### The programs -/

def p0 : Prog sys := ⟨0, 84, [.cst 0x3ffffff000000000000000000000000000000000000000004000001000000, .sub 0 384, .sub 384 1152, .mul 1152 0, .sub 1152 0, .add 3072 0, .mul 2304 2688, .add 3456 0, .mul 3840 1920, .add 3840 0, .mul 4992 5376, .mul 4224 4992, .sub 384 0, .add 4224 0, .row 0, .sub 5376 7296, .mul 6144 0, .mul 8064 4224, .sub 384 0, .row 0, .mul 6144 5376, .mul 9216 6144, .add 384 0, .mul 5760 0, .mul 3072 0, .mul 7680 7296, .mul 10368 8064, .mul 11904 0, .sub 0 6912, .mul 1152 0, .add 1920 0, .row 0, .sub 13056 10752, .mul 13056 0, .sub 0 12288, .row 0, .sub 13824 14976, .row 0, .sub 15360 15744, .row 0, .sub 2688 14592, .row 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by decide +kernel⟩
def p1 : Prog sys := ⟨0, 36, [.cst 0x3ffffff000000000000000000000000000000000000000004000001000000, .sub 0 384, .sub 384 1152, .mul 1152 0, .sub 1152 0, .add 3072 0, .mul 3456 3840, .mul 2688 3456, .sub 384 0, .add 2688 0, .row 0, .sub 3840 5760, .mul 4608 0, .mul 6528 2688, .sub 384 0, .row 0, .sub 6912 4608, .mul 6912 0, .sub 0 6144, .row 0],
  [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0], by decide +kernel⟩
def p2 : Prog sys := ⟨0, 36, [.cst 0x3ffffff000000000000000000000000000000000000000004000001000000, .sub 0 384, .sub 384 1152, .mul 1152 0, .sub 1152 0, .add 3072 0, .mul 2304 2688, .add 3456 0, .mul 3840 1920, .add 3840 0, .mul 4992 5376, .mul 4224 4992, .sub 384 0, .add 4224 0, .row 0, .sub 5376 7296, .mul 4608 3840, .mul 7680 4608, .add 384 0, .mul 4224 0, .mul 1536 0, .mul 6144 5760, .mul 8832 6528, .mul 10368 0, .sub 0 5376, .mul 1152 0, .add 1920 0, .row 0, .sub 11520 9216, .mul 11520 0, .sub 0 10752, .row 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by decide +kernel⟩
def p3 : Prog sys := ⟨0, 24, [.cst 0x3ffffff000000000000000000000000000000000000000004000001000000, .sub 0 384, .sub 384 1152, .mul 1152 0, .sub 1152 0, .add 3072 0, .mul 2304 2688, .add 3456 0, .mul 3840 1920, .add 3840 0, .mul 4992 5376, .mul 4224 4992, .sub 384 0, .add 4224 0, .row 0, .sub 5376 7296, .mul 4608 3840, .mul 7680 4608, .add 384 0, .mul 4224 0, .mul 1536 0, .mul 6144 5760, .mul 8832 6528, .mul 10368 0, .sub 0 5376, .mul 1152 0, .add 1920 0, .row 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by decide +kernel⟩
def p4 : Prog sys := ⟨0, 48, [.cst 0x3ffffff000000000000000000000000000000000000000004000001000000, .sub 0 384, .sub 384 1152, .mul 1152 0, .sub 1152 0, .add 3072 0, .mul 3456 3840, .mul 2688 3456, .sub 384 0, .add 2688 0, .row 0, .sub 3840 5760, .mul 4608 0, .mul 6528 2688, .sub 384 0, .row 0, .sub 6912 4608, .mul 6912 0, .sub 0 6144, .row 0, .sub 8448 8832, .row 0],
  [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 1], by decide +kernel⟩
def p5 : Prog sys := ⟨0, 36, [.cst 0x3ffffff000000000000000000000000000000000000000004000001000000, .sub 0 384, .sub 384 1152, .mul 1152 0, .sub 1152 0, .add 3072 0, .mul 2304 2688, .add 3456 0, .mul 3840 1920, .add 3840 0, .mul 4992 5376, .mul 4224 4992, .sub 384 0, .add 4224 0, .row 0, .sub 5376 7296, .mul 4608 3840, .mul 7680 4608, .add 384 0, .mul 4224 0, .mul 1536 0, .mul 6144 5760, .mul 8832 6528, .mul 10368 0, .sub 0 5376, .mul 1152 0, .add 1920 0, .row 0, .sub 10752 11904, .row 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3], by decide +kernel⟩
def p6 : Prog sys := ⟨0, 48, [.cst 0x3ffffff000000000000000000000000000000000000000004000001000000, .sub 0 384, .sub 384 1152, .mul 1152 0, .sub 1152 0, .add 3072 0, .mul 2304 2688, .add 3456 0, .mul 3840 1920, .add 3840 0, .mul 4992 5376, .mul 4224 4992, .sub 384 0, .add 4224 0, .row 0, .sub 5376 7296, .mul 4608 3840, .mul 7680 4608, .add 384 0, .mul 4224 0, .mul 1536 0, .mul 6144 5760, .mul 8832 6528, .mul 10368 0, .sub 0 5376, .mul 1152 0, .add 1920 0, .row 0, .sub 11520 9216, .mul 11520 0, .sub 0 10752, .row 0, .sub 12288 13440, .row 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by decide +kernel⟩
/-- The programs of the certificate. -/
def tab : Tab sys := .node (.node (.node (.leaf p0) (.leaf p4)) (.node (.leaf p2) (.leaf p6))) (.node (.node (.leaf p1) (.leaf p5)) (.leaf p3))

/-! ### The certificate -/

theorem t0 : sys.All (.cons 0x000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000000800000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000 0 .nil) :=
  check_sound sys tab [] (by simp) 701
    0x8ff000000600000ffffff08068afff966081611fff84608170ffff82208184c000000ecd000ffffff0807370000006af000fffbd808000100452ffff0000814ccfff000081000000000000000fff0c526b080000000000000fff27e370080000000000e58fff12cea4080fff1c08af0810010ed30efff081fff000083fff000000081000000fff081000000fff081000000fff0810040c9207fff081000000fff081003000000fff081000000000000fff4d54e6080fff2da083000000000000fff1122c1080001fff5a7083fff63e083fff68d083004000000000000fff5d71de080fff000083fff4c8083001003a48fffc6b082000000000906fff02ebce080000000000aa380ffffba9080000000000a14fff02cb0308000383afffd5a082d34932fff082000000fff081004ee8fffe83082f3bfffe2a082fff2cbd16081fff393083fff000d16081004001fff220083b3efffc38082001a69fffbe6082afdfffbf6082003e5afff000082fecfff0000820023d2fff43f0813befff9880821fefff70c0829cefffe08082fff00066f081001fff136083fff000000081002004000000000000fe2d97101fff080fff12de8b08103e14bfff0819fdfff99c082ffffe1ef4082004fffe5b275082002000000000c46fff067bd8080000000000f52fff08cd9b080003000003001000000000000000fff256000080000000000000fff3e90000809f2fff000082a5cfff000082fff000000081001000000000672fff266000080000000215773fff2b1000080000000000a2afff303000080fff000000085000000000000000fff5e6000080000000000b38fff03c000080000000000bf2fff0db000080001003000000000000fff6c8000080fff000000081000000fff1367870811ed000000fff0000007b4080fff000000081001004be100400000034dfebfff0809b900000043d000ffffff08000193b000000000000fffc4e080fff00000000000012e712080bff000000000000fffccc08000033b000000fff39a7260800000b9000000fff0005960800007a1000fffc9d1baeec0800006c2000fffae0217f3a0800003ca000000fff07f6f4080000348000000fff000926080f5f747fff082004001fff0000000000840001a2000000fff000304080000000000fff97615ce83080001fff6a3f730820003a8000000fff0006ca080004003000000000000fff231000080000000000fffbbf102000080001fff8a3000082fff841000082fff000083fff0da000000631000000080004000000000fecfff3af000080fffbf10000820000ba000fffb4d2a0000080000000000fff9bb24f000080000fff0000000000000000000800000003d70000f7fff000862080fff1da9e0081fff00089f081fff000000000000000000080001fff000000000000000666080004000000000000fff924000080fff000000081000002
    _ (by decide +kernel)
theorem t1 : sys.All (.cons 0x000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000003ffffff800000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000 0 .nil) :=
  check_sound sys tab [] (by simp) 785
    0x2620004320000005ccfff080000000fff0810041972cc0000000005ccfff080694000000000000fff8270801f869cfff0000003f0aa2080fff0000000000842f6b090000000005edfff0802497fffff000000492bc1080fff000000085fff000000081402000492fff084402129491fff084488fff8ff081479149490fff08447c144487fff084fff000083fffd89000082001fff0000000000844b91543e5fff0845bd000000fff084577fff523081bc215a3f3fff0844b61453f3fff084c00160438fff084fff000083000000000000fff1240000800005c500080163e354fff080fff28690508100150dfff4e9081000fff000000000084002000fff00008156d1a047ffff08400058b000000fff000701080000701000fffbdd000f16080001451000000fff084c76000000fff084284000000fff0840043a210f472fff084000000319000fff4cd8a6080fff54f083000000000000fe0fff609080001000fff0000814e8fff3a308500000085e000fff04acfe0800000003f70000004c2fff0800004a3209000fff000a3108000046b245000fff000a25080000423293000fff007a180800002bf000ffffc7000000080002449fff3eb085000000000000fffaeb3f6080000000fff000081000000749a2bae31e4fff08000000083b9a3bed0fcfff080ca3fffebd08200000000073f48ffffc6308000000030ffff000413d160807d3b8bfffdbb08633ffff33f0810003befff85608100026d507b91b871f1fff080000000000f31fe5061fff080fff000000081002499fff423081001001000fff0000818cafffcaf08576ffffae20852cefffc3908521bfffb710858dffffea80857fd9c9c24fff086c7ff7efff082818bd2fffece0860006e7a90b72fff086672afbafefff086004001001fff000000085284000fff085fff000083862fffb8f085fff0000838aafffe55085fff9d40836dff758c4fff086001001fff7b6083fffede0000826c3b66ad2fff08668bb96a99fff086001000000fff081fff0008d3085004000000fff081fff000000085fff0008d3085fff874083fff842083fff759083440fffbf80823fdfffb4c082fff94e08365e96abc9fff086fffb2d083004e9aef9fff082ed2f3cfff082125fff0007490860010010030022a7fff8f4085525c3dc8bfff08600008b6e0b77ada000fff08024efff000878086001fff000000000084b7f000000fff084fff000000085000684fff00000000097b080fff7c3083fff000083f85e28fff0820002c7000000fff0009d308067ec0d9fefff08663bc489c6fff086004fff000742081001003fff0000834e4fffc18085559cc2970fff086469bd0823fff086001159000000fff084000684fff00000000097b080004fff000000000084fff000000085fff78a083fff8cb083fff7fe0839cbfffe9d0820001d9000000fff00083e080fff00076c081001fff9b3ed1082fff000789081004fff3d2083fff000000081000001003002004000000fff5b7081206fff2f78e50842574b900000000054dfff080037250000fff0000007750807ff000000000000fff92408000000033dfff0003529cd080fff29f7e8081fff000000081000001003fff000000000084fff000000085
    _ (by decide +kernel)

theorem closed : sys.Closed 0x000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000 0 :=
  Sys.closed tab [(0x000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000000800000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000, 0), (0x000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000003ffffff800000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000004000000000000000000000000000000000000000000000004000001000000, 0)]
    (List.forall_mem_cons.2 ⟨t0.1, List.forall_mem_cons.2 ⟨t1.1, by simp⟩⟩) 4
    0x7f07f003 _ _ (by decide +kernel)

/-! ### The registers as formulas -/

section values

variable {s r q e c : ℝ}

/-- The registers at the letters. -/
local notation "V" => Sys.value sys [s, r, q, e, c]

theorem gate (k : ℕ) (g : Gate) (h : sys.gates[k]? = some g) : V (5 + k) = g.val V :=
  values_gate sys.gates 5 _ (by decide +kernel) k g h

theorem g0 : V 0 = s := rfl
theorem g1 : V 1 = r := rfl
theorem g2 : V 2 = q := rfl
theorem g3 : V 3 = e := rfl
theorem g4 : V 4 = c := rfl
theorem g5 : V 5 = 1 := (gate 0 _ rfl).trans (by norm_num [Gate.val])
theorem g6 : V 6 = 1 - s := (gate 1 _ rfl).trans (by simp only [Gate.val]; rw [g5, g0])
theorem g7 : V 7 = 1 - r := (gate 2 _ rfl).trans (by simp only [Gate.val]; rw [g5, g1])
theorem g8 : V 8 = s * (1 - r) := (gate 3 _ rfl).trans (by simp only [Gate.val]; rw [g0, g7])
theorem g9 : V 9 = 1 - (s * (1 - r)) := (gate 4 _ rfl).trans (by simp only [Gate.val]; rw [g5, g8])
theorem g10 : V 10 = e + (1 - (s * (1 - r))) := (gate 5 _ rfl).trans (by simp only [Gate.val]; rw [g3, g9])
theorem g11 : V 11 = s * r := (gate 6 _ rfl).trans (by simp only [Gate.val]; rw [g0, g1])
theorem g12 : V 12 = q + (s * r) := (gate 7 _ rfl).trans (by simp only [Gate.val]; rw [g2, g11])
theorem g13 : V 13 = q * (1 - r) := (gate 8 _ rfl).trans (by simp only [Gate.val]; rw [g2, g7])
theorem g14 : V 14 = r + (q * (1 - r)) := (gate 9 _ rfl).trans (by simp only [Gate.val]; rw [g1, g13])
theorem g15 : V 15 = e * c := (gate 10 _ rfl).trans (by simp only [Gate.val]; rw [g3, g4])
theorem g16 : V 16 = s * q := (gate 11 _ rfl).trans (by simp only [Gate.val]; rw [g0, g2])
theorem g17 : V 17 = (e * c) - (s * q) := (gate 12 _ rfl).trans (by simp only [Gate.val]; rw [g15, g16])
theorem g18 : V 18 = (1 - s) + ((e * c) - (s * q)) := (gate 13 _ rfl).trans (by simp only [Gate.val]; rw [g6, g17])
theorem g19 : V 19 = 1 - c := (gate 14 _ rfl).trans (by simp only [Gate.val]; rw [g5, g4])
theorem g20 : V 20 = s * (1 - c) := (gate 15 _ rfl).trans (by simp only [Gate.val]; rw [g0, g19])
theorem g21 : V 21 = c * (e + (1 - (s * (1 - r)))) := (gate 16 _ rfl).trans (by simp only [Gate.val]; rw [g4, g10])
theorem g22 : V 22 = (s * (1 - c)) - (c * (e + (1 - (s * (1 - r))))) := (gate 17 _ rfl).trans (by simp only [Gate.val]; rw [g20, g21])
theorem g23 : V 23 = (s * (1 - r)) * (e + (1 - (s * (1 - r)))) := (gate 18 _ rfl).trans (by simp only [Gate.val]; rw [g8, g10])
theorem g24 : V 24 = e * (1 - (s * (1 - r))) := (gate 19 _ rfl).trans (by simp only [Gate.val]; rw [g3, g9])
theorem g25 : V 25 = ((s * (1 - r)) * (e + (1 - (s * (1 - r))))) + (e * (1 - (s * (1 - r)))) :=
    (gate 20 _ rfl).trans (by simp only [Gate.val]; rw [g23, g24])
theorem g26 : V 26 = (q + (s * r)) * (((s * (1 - r)) * (e + (1 - (s * (1 - r))))) + (e * (1 - (s * (1 - r))))) :=
    (gate 21 _ rfl).trans (by simp only [Gate.val]; rw [g12, g25])
theorem g27 : V 27 = (1 - c) * ((q + (s * r)) * (((s * (1 - r)) * (e + (1 - (s * (1 - r))))) + (e * (1 - (s * (1 - r)))))) :=
    (gate 22 _ rfl).trans (by simp only [Gate.val]; rw [g19, g26])
theorem g28 : V 28 = (1 - (s * (1 - r))) * (e + (1 - (s * (1 - r)))) := (gate 23 _ rfl).trans (by simp only [Gate.val]; rw [g9, g10])
theorem g29 : V 29 = r * (1 - (s * (1 - r))) := (gate 24 _ rfl).trans (by simp only [Gate.val]; rw [g1, g9])
theorem g30 : V 30 = c * (r * (1 - (s * (1 - r)))) := (gate 25 _ rfl).trans (by simp only [Gate.val]; rw [g4, g29])
theorem g31 : V 31 = (c * (r * (1 - (s * (1 - r))))) - (r + (q * (1 - r))) := (gate 26 _ rfl).trans (by simp only [Gate.val]; rw [g30, g14])
theorem g32 : V 32 = ((1 - (s * (1 - r))) * (e + (1 - (s * (1 - r))))) * ((c * (r * (1 - (s * (1 - r))))) - (r + (q * (1 - r)))) :=
    (gate 27 _ rfl).trans (by simp only [Gate.val]; rw [g28, g31])
theorem g33 : V 33 = ((1 - c) * ((q + (s * r)) * (((s * (1 - r)) * (e + (1 - (s * (1 - r))))) + (e * (1 - (s * (1 - r))))))) + (((1 - (s * (1 - r))) *
    (e + (1 - (s * (1 - r))))) * ((c * (r * (1 - (s * (1 - r))))) - (r + (q * (1 - r))))) :=
    (gate 28 _ rfl).trans (by simp only [Gate.val]; rw [g27, g32])
theorem g34 : V 34 = q - (s * (1 - r)) := (gate 29 _ rfl).trans (by simp only [Gate.val]; rw [g2, g8])
theorem g35 : V 35 = r * (q - (s * (1 - r))) := (gate 30 _ rfl).trans (by simp only [Gate.val]; rw [g1, g34])
theorem g36 : V 36 = (r * (q - (s * (1 - r)))) - (1 - s) := (gate 31 _ rfl).trans (by simp only [Gate.val]; rw [g35, g6])
theorem g37 : V 37 = s - e := (gate 32 _ rfl).trans (by simp only [Gate.val]; rw [g0, g3])
theorem g38 : V 38 = q - e := (gate 33 _ rfl).trans (by simp only [Gate.val]; rw [g2, g3])
theorem g39 : V 39 = (q - (s * (1 - r))) - (1 - s) := (gate 34 _ rfl).trans (by simp only [Gate.val]; rw [g34, g6])

end values

/-- **The seven inequalities have no solution.** -/
theorem no_solution {s r q e c : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (he : 0 ≤ e ∧ e ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (h0 : 0 ≤ e * c - s * q + (1 - s))
    (h1 : 0 ≤ s * (1 - c) - (1 - s * (1 - r) + e) * c)
    (h2 : 0 ≤ (r * s + q) * (s * (1 - s * (1 - r) + e) * (1 - r) + (1 - s * (1 - r)) * e) * (1 - c) +
      (1 - s * (1 - r) + e) * (1 - s * (1 - r)) * ((1 - s * (1 - r)) * r * c - (r + q * (1 - r))))
    (h3 : 0 ≤ r * (q - s * (1 - r)) - (1 - s)) (h4 : 0 ≤ s - e) (h5 : 0 ≤ q - e) (h6 : 0 ≤ q - s * (1 - r) - (1 - s)) : False := by
  refine closed.absurd (B := List.replicate 5 (0, 16777216)) (xs := [s, r, q, e, c]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl ?_ ?_ (fun _ h => nomatch h)
  · simp only [List.replicate, InBox, and_true]
    push_cast
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · refine List.forall_mem_cons.2 ⟨fun _ => ?_, List.forall_mem_cons.2 ⟨fun _ => ?_, List.forall_mem_cons.2 ⟨fun _ => ?_,
      List.forall_mem_cons.2 ⟨fun _ => ?_, List.forall_mem_cons.2 ⟨fun _ => ?_, List.forall_mem_cons.2 ⟨fun _ => ?_,
      List.forall_mem_cons.2 ⟨fun _ => ?_, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩
    · exact h0.trans_eq (by rw [g18]; ring)
    · exact h1.trans_eq (by rw [g22]; ring)
    · exact h2.trans_eq (by rw [g33]; ring)
    · exact h3.trans_eq (by rw [g36])
    · exact h4.trans_eq (by rw [g37])
    · exact h5.trans_eq (by rw [g38])
    · exact h6.trans_eq (by rw [g39])

end MinimalityExtra.TricappedShapeInequality.FiveLettersCover
