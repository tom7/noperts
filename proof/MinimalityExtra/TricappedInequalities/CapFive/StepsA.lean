module

public import MinimalityExtra.TricappedInequalities.CapFive.StepsA1
public import MinimalityExtra.TricappedInequalities.CapFive.StepsA2

/-!
# The steps for the system `sysA`
-/

@[expose] public section

namespace MinimalityExtra.TricappedCapFive

open MinimalityLibrary.EmptyBoxCertificate

set_option maxRecDepth 100000

def tabA : Tab sysA :=
  .node (.node (.node (.node (.node (.node (.node (.leaf pA0) (.leaf pA64)) (.node (.leaf pA32) (.leaf pA96))) (.node (.node (.leaf pA16) (.leaf
      pA80)) (.node (.leaf pA48) (.leaf pA112)))) (.node (.node (.node (.leaf pA8) (.leaf pA72)) (.node (.leaf pA40) (.leaf pA104))) (.node (.node
      (.leaf pA24) (.leaf pA88)) (.node (.leaf pA56) (.nil))))) (.node (.node (.node (.node (.leaf pA4) (.leaf pA68)) (.node (.leaf pA36) (.leaf
      pA100))) (.node (.node (.leaf pA20) (.leaf pA84)) (.node (.leaf pA52) (.leaf pA116)))) (.node (.node (.node (.leaf pA12) (.leaf pA76)) (.node
      (.leaf pA44) (.leaf pA108))) (.node (.node (.leaf pA28) (.leaf pA92)) (.node (.leaf pA60) (.nil)))))) (.node (.node (.node (.node (.node (.leaf
      pA2) (.leaf pA66)) (.node (.leaf pA34) (.leaf pA98))) (.node (.node (.leaf pA18) (.leaf pA82)) (.node (.leaf pA50) (.leaf pA114)))) (.node
      (.node (.node (.leaf pA10) (.leaf pA74)) (.node (.leaf pA42) (.leaf pA106))) (.node (.node (.leaf pA26) (.leaf pA90)) (.node (.leaf pA58)
      (.nil))))) (.node (.node (.node (.node (.leaf pA6) (.leaf pA70)) (.node (.leaf pA38) (.leaf pA102))) (.node (.node (.leaf pA22) (.leaf pA86))
      (.node (.leaf pA54) (.leaf pA118)))) (.node (.node (.node (.leaf pA14) (.leaf pA78)) (.node (.leaf pA46) (.leaf pA110))) (.node (.node (.leaf
      pA30) (.leaf pA94)) (.node (.leaf pA62) (.nil))))))) (.node (.node (.node (.node (.node (.node (.leaf pA1) (.leaf pA65)) (.node (.leaf pA33)
      (.leaf pA97))) (.node (.node (.leaf pA17) (.leaf pA81)) (.node (.leaf pA49) (.leaf pA113)))) (.node (.node (.node (.leaf pA9) (.leaf pA73))
      (.node (.leaf pA41) (.leaf pA105))) (.node (.node (.leaf pA25) (.leaf pA89)) (.node (.leaf pA57) (.nil))))) (.node (.node (.node (.node (.leaf
      pA5) (.leaf pA69)) (.node (.leaf pA37) (.leaf pA101))) (.node (.node (.leaf pA21) (.leaf pA85)) (.node (.leaf pA53) (.leaf pA117)))) (.node
      (.node (.node (.leaf pA13) (.leaf pA77)) (.node (.leaf pA45) (.leaf pA109))) (.node (.node (.leaf pA29) (.leaf pA93)) (.node (.leaf pA61)
      (.nil)))))) (.node (.node (.node (.node (.node (.leaf pA3) (.leaf pA67)) (.node (.leaf pA35) (.leaf pA99))) (.node (.node (.leaf pA19) (.leaf
      pA83)) (.node (.leaf pA51) (.leaf pA115)))) (.node (.node (.node (.leaf pA11) (.leaf pA75)) (.node (.leaf pA43) (.leaf pA107))) (.node (.node
      (.leaf pA27) (.leaf pA91)) (.node (.leaf pA59) (.nil))))) (.node (.node (.node (.node (.leaf pA7) (.leaf pA71)) (.node (.leaf pA39) (.leaf
      pA103))) (.node (.node (.leaf pA23) (.leaf pA87)) (.node (.leaf pA55) (.leaf pA119)))) (.node (.node (.node (.leaf pA15) (.leaf pA79)) (.node
      (.leaf pA47) (.leaf pA111))) (.node (.node (.leaf pA31) (.leaf pA95)) (.node (.leaf pA63) (.nil)))))))

end MinimalityExtra.TricappedCapFive
