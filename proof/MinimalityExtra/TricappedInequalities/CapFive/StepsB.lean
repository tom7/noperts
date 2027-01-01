module

public import MinimalityExtra.TricappedInequalities.CapFive.StepsB1
public import MinimalityExtra.TricappedInequalities.CapFive.StepsB2

/-!
# The steps for the system `sysB`
-/

@[expose] public section

namespace MinimalityExtra.TricappedCapFive

open MinimalityLibrary.EmptyBoxCertificate

set_option maxRecDepth 100000

def tabB : Tab sysB :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf pB0) (.leaf pB128)) (.node (.leaf pB64) (.nil))) (.node (.node (.leaf pB32) (.leaf
      pB160)) (.node (.leaf pB96) (.nil)))) (.node (.node (.node (.leaf pB16) (.leaf pB144)) (.node (.leaf pB80) (.nil))) (.node (.node (.leaf pB48)
      (.leaf pB176)) (.node (.leaf pB112) (.nil))))) (.node (.node (.node (.node (.leaf pB8) (.leaf pB136)) (.node (.leaf pB72) (.nil))) (.node (.node
      (.leaf pB40) (.leaf pB168)) (.node (.leaf pB104) (.nil)))) (.node (.node (.node (.leaf pB24) (.leaf pB152)) (.node (.leaf pB88) (.nil))) (.node
      (.node (.leaf pB56) (.leaf pB184)) (.node (.leaf pB120) (.nil)))))) (.node (.node (.node (.node (.node (.leaf pB4) (.leaf pB132)) (.node (.leaf
      pB68) (.nil))) (.node (.node (.leaf pB36) (.leaf pB164)) (.node (.leaf pB100) (.nil)))) (.node (.node (.node (.leaf pB20) (.leaf pB148)) (.node
      (.leaf pB84) (.nil))) (.node (.node (.leaf pB52) (.leaf pB180)) (.node (.leaf pB116) (.nil))))) (.node (.node (.node (.node (.leaf pB12) (.leaf
      pB140)) (.node (.leaf pB76) (.nil))) (.node (.node (.leaf pB44) (.leaf pB172)) (.node (.leaf pB108) (.nil)))) (.node (.node (.node (.leaf pB28)
      (.leaf pB156)) (.node (.leaf pB92) (.nil))) (.node (.node (.leaf pB60) (.nil)) (.node (.leaf pB124) (.nil))))))) (.node (.node (.node (.node
      (.node (.node (.leaf pB2) (.leaf pB130)) (.node (.leaf pB66) (.nil))) (.node (.node (.leaf pB34) (.leaf pB162)) (.node (.leaf pB98) (.nil))))
      (.node (.node (.node (.leaf pB18) (.leaf pB146)) (.node (.leaf pB82) (.nil))) (.node (.node (.leaf pB50) (.leaf pB178)) (.node (.leaf pB114)
      (.nil))))) (.node (.node (.node (.node (.leaf pB10) (.leaf pB138)) (.node (.leaf pB74) (.nil))) (.node (.node (.leaf pB42) (.leaf pB170)) (.node
      (.leaf pB106) (.nil)))) (.node (.node (.node (.leaf pB26) (.leaf pB154)) (.node (.leaf pB90) (.nil))) (.node (.node (.leaf pB58) (.leaf pB186))
      (.node (.leaf pB122) (.nil)))))) (.node (.node (.node (.node (.node (.leaf pB6) (.leaf pB134)) (.node (.leaf pB70) (.nil))) (.node (.node (.leaf
      pB38) (.leaf pB166)) (.node (.leaf pB102) (.nil)))) (.node (.node (.node (.leaf pB22) (.leaf pB150)) (.node (.leaf pB86) (.nil))) (.node (.node
      (.leaf pB54) (.leaf pB182)) (.node (.leaf pB118) (.nil))))) (.node (.node (.node (.node (.leaf pB14) (.leaf pB142)) (.node (.leaf pB78) (.nil)))
      (.node (.node (.leaf pB46) (.leaf pB174)) (.node (.leaf pB110) (.nil)))) (.node (.node (.node (.leaf pB30) (.leaf pB158)) (.node (.leaf pB94)
      (.nil))) (.node (.node (.leaf pB62) (.nil)) (.node (.leaf pB126) (.nil)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf pB1)
      (.leaf pB129)) (.node (.leaf pB65) (.nil))) (.node (.node (.leaf pB33) (.leaf pB161)) (.node (.leaf pB97) (.nil)))) (.node (.node (.node (.leaf
      pB17) (.leaf pB145)) (.node (.leaf pB81) (.nil))) (.node (.node (.leaf pB49) (.leaf pB177)) (.node (.leaf pB113) (.nil))))) (.node (.node (.node
      (.node (.leaf pB9) (.leaf pB137)) (.node (.leaf pB73) (.nil))) (.node (.node (.leaf pB41) (.leaf pB169)) (.node (.leaf pB105) (.nil)))) (.node
      (.node (.node (.leaf pB25) (.leaf pB153)) (.node (.leaf pB89) (.nil))) (.node (.node (.leaf pB57) (.leaf pB185)) (.node (.leaf pB121)
      (.nil)))))) (.node (.node (.node (.node (.node (.leaf pB5) (.leaf pB133)) (.node (.leaf pB69) (.nil))) (.node (.node (.leaf pB37) (.leaf pB165))
      (.node (.leaf pB101) (.nil)))) (.node (.node (.node (.leaf pB21) (.leaf pB149)) (.node (.leaf pB85) (.nil))) (.node (.node (.leaf pB53) (.leaf
      pB181)) (.node (.leaf pB117) (.nil))))) (.node (.node (.node (.node (.leaf pB13) (.leaf pB141)) (.node (.leaf pB77) (.nil))) (.node (.node
      (.leaf pB45) (.leaf pB173)) (.node (.leaf pB109) (.nil)))) (.node (.node (.node (.leaf pB29) (.leaf pB157)) (.node (.leaf pB93) (.nil))) (.node
      (.node (.leaf pB61) (.nil)) (.node (.leaf pB125) (.nil))))))) (.node (.node (.node (.node (.node (.node (.leaf pB3) (.leaf pB131)) (.node (.leaf
      pB67) (.nil))) (.node (.node (.leaf pB35) (.leaf pB163)) (.node (.leaf pB99) (.nil)))) (.node (.node (.node (.leaf pB19) (.leaf pB147)) (.node
      (.leaf pB83) (.nil))) (.node (.node (.leaf pB51) (.leaf pB179)) (.node (.leaf pB115) (.nil))))) (.node (.node (.node (.node (.leaf pB11) (.leaf
      pB139)) (.node (.leaf pB75) (.nil))) (.node (.node (.leaf pB43) (.leaf pB171)) (.node (.leaf pB107) (.nil)))) (.node (.node (.node (.leaf pB27)
      (.leaf pB155)) (.node (.leaf pB91) (.nil))) (.node (.node (.leaf pB59) (.leaf pB187)) (.node (.leaf pB123) (.nil)))))) (.node (.node (.node
      (.node (.node (.leaf pB7) (.leaf pB135)) (.node (.leaf pB71) (.nil))) (.node (.node (.leaf pB39) (.leaf pB167)) (.node (.leaf pB103) (.nil))))
      (.node (.node (.node (.leaf pB23) (.leaf pB151)) (.node (.leaf pB87) (.nil))) (.node (.node (.leaf pB55) (.leaf pB183)) (.node (.leaf pB119)
      (.nil))))) (.node (.node (.node (.node (.leaf pB15) (.leaf pB143)) (.node (.leaf pB79) (.nil))) (.node (.node (.leaf pB47) (.leaf pB175)) (.node
      (.leaf pB111) (.nil)))) (.node (.node (.node (.leaf pB31) (.leaf pB159)) (.node (.leaf pB95) (.nil))) (.node (.node (.leaf pB63) (.nil)) (.node
      (.leaf pB127) (.nil))))))))

end MinimalityExtra.TricappedCapFive
