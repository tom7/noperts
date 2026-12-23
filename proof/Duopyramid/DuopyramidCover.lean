module
public import Duopyramid.cover.Cover00
public import Duopyramid.cover.Cover01
public import Duopyramid.cover.Cover02
public import Duopyramid.cover.Cover03
public import Duopyramid.cover.Cover04
public import Duopyramid.cover.Cover05
public import Duopyramid.cover.Cover06
public import Duopyramid.cover.Cover07
public import Duopyramid.cover.Cover08
public import Duopyramid.cover.Cover09
public import Duopyramid.cover.Cover10
public import Duopyramid.cover.Cover11
public import Duopyramid.cover.Cover12
public import Duopyramid.cover.Cover13
public import Duopyramid.cover.Cover14
public import Duopyramid.cover.Cover15
public import Duopyramid.cover.Cover16
public import Duopyramid.cover.Cover17
public import Duopyramid.cover.Cover18
public import Duopyramid.cover.Cover19
public import Duopyramid.cover.Cover20
public import Duopyramid.cover.Cover21
public import Duopyramid.cover.Cover22
public import Duopyramid.cover.Cover23
public import Duopyramid.cover.Cover24
public import Duopyramid.cover.Cover25
public import Duopyramid.cover.Cover26
public import Duopyramid.cover.Cover27
public import Duopyramid.cover.Cover28
public import Duopyramid.cover.Cover29
public import Duopyramid.cover.Cover30
public import Duopyramid.cover.Cover31
public import Duopyramid.cover.Cover32
public import Duopyramid.cover.Cover33
public import Duopyramid.cover.Cover34
public import Duopyramid.cover.Cover35
public import Duopyramid.cover.Cover36
public import Duopyramid.cover.Cover37

@[expose] public section
namespace TriangularDuopyramid.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem emptyProved : Proved [] := by simp [Proved]
theorem heads0 : (Enum.heads 0 == [4161, 4162, 4168, 4228, 4232, 4616, 4624, 33288, 33296, 33824]) = true := by decide +kernel
theorem group0 : Proved ((Enum.heads 0).flatMap (Enum.suffixes 0)) := by
  rw [eq_of_beq heads0]
  exact (merge Cover00.proved (merge Cover01.proved (merge Cover02.proved (merge Cover03.proved (merge Cover04.proved (merge Cover05.proved (merge Cover06.proved (merge Cover07.proved (merge Cover08.proved (merge Cover09.proved emptyProved))))))))))
theorem heads1 : (Enum.heads 1 == [4163, 4166, 4169, 4170, 4184, 4227, 4229, 4233, 4236, 4248, 4617, 4618, 4625, 4626, 4632, 4656, 33289, 33297, 33304, 33328, 33816, 33825, 33832, 4296, 4488, 33360, 12808, 12816]) = true := by decide +kernel
theorem group1 : Proved ((Enum.heads 1).flatMap (Enum.suffixes 1)) := by
  rw [eq_of_beq heads1]
  exact (merge Cover10.proved (merge Cover11.proved (merge Cover12.proved (merge Cover13.proved (merge Cover14.proved (merge Cover15.proved (merge Cover16.proved (merge Cover17.proved (merge Cover18.proved (merge Cover19.proved (merge Cover20.proved (merge Cover21.proved (merge Cover22.proved (merge Cover23.proved (merge Cover24.proved (merge Cover25.proved (merge Cover26.proved (merge Cover27.proved (merge Cover28.proved (merge Cover29.proved (merge Cover30.proved (merge Cover31.proved (merge Cover32.proved (merge Cover33.proved (merge Cover34.proved (merge Cover35.proved (merge Cover36.proved (merge Cover37.proved emptyProved))))))))))))))))))))))))))))
theorem covered : Proved Enum.codes := merge group0 (merge group1 emptyProved)
end TriangularDuopyramid.Packed
