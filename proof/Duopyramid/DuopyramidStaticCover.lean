module
public import Duopyramid.DuopyramidCover
public import Duopyramid.cover.Static00
public import Duopyramid.cover.Static01
public import Duopyramid.cover.Static02
public import Duopyramid.cover.Static03
public import Duopyramid.cover.Static04
public import Duopyramid.cover.Static05
public import Duopyramid.cover.Static06
public import Duopyramid.cover.Static07
public import Duopyramid.cover.Static08
public import Duopyramid.cover.Static09
public import Duopyramid.cover.Static10
public import Duopyramid.cover.Static11
public import Duopyramid.cover.Static12
public import Duopyramid.cover.Static13
public import Duopyramid.cover.Static14
public import Duopyramid.cover.Static15
public import Duopyramid.cover.Static16
public import Duopyramid.cover.Static17
public import Duopyramid.cover.Static18
public import Duopyramid.cover.Static19
public import Duopyramid.cover.Static20
public import Duopyramid.cover.Static21
public import Duopyramid.cover.Static22
public import Duopyramid.cover.Static23
public import Duopyramid.cover.Static24
public import Duopyramid.cover.Static25
public import Duopyramid.cover.Static26
public import Duopyramid.cover.Static27
public import Duopyramid.cover.Static28
public import Duopyramid.cover.Static29
public import Duopyramid.cover.Static30
public import Duopyramid.cover.Static31
public import Duopyramid.cover.Static32
public import Duopyramid.cover.Static33
public import Duopyramid.cover.Static34
public import Duopyramid.cover.Static35
public import Duopyramid.cover.Static36
public import Duopyramid.cover.Static37

@[expose] public section
namespace TriangularDuopyramid.Packed.Static
set_option maxRecDepth 65536
theorem emptyAll : All [] := by simp [All]
theorem part0 : All ((Enum.heads 0).flatMap (specialCodes 0)) := by
  rw [eq_of_beq heads0]
  exact (merge Static00.proved (merge Static01.proved (merge Static02.proved (merge Static03.proved (merge Static04.proved (merge Static05.proved (merge Static06.proved (merge Static07.proved (merge Static08.proved (merge Static09.proved emptyAll))))))))))
theorem part1 : All ((Enum.heads 1).flatMap (specialCodes 1)) := by
  rw [eq_of_beq heads1]
  exact (merge Static10.proved (merge Static11.proved (merge Static12.proved (merge Static13.proved (merge Static14.proved (merge Static15.proved (merge Static16.proved (merge Static17.proved (merge Static18.proved (merge Static19.proved (merge Static20.proved (merge Static21.proved (merge Static22.proved (merge Static23.proved (merge Static24.proved (merge Static25.proved (merge Static26.proved (merge Static27.proved (merge Static28.proved (merge Static29.proved (merge Static30.proved (merge Static31.proved (merge Static32.proved (merge Static33.proved (merge Static34.proved (merge Static35.proved (merge Static36.proved (merge Static37.proved emptyAll))))))))))))))))))))))))))))
def codes := (List.range 2).flatMap fun i =>
  (Enum.heads i).flatMap fun t => specialCodes i t
theorem allStatic : All codes := merge part0 (merge part1 emptyAll)
end TriangularDuopyramid.Packed.Static
