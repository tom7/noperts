module

public import MinimalityExtra.TricappedInequalities.ShapeInequalityCoverTop
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover1
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover2
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover3
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover4
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover5
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover6
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover7
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover8
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover9
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover10
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover11
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover12
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover13
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover14
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover15
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover16
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover17
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover18
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover19
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover20
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover21
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover22
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover23
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover24
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover25
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover26
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover27
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover28
public import MinimalityExtra.TricappedInequalities.ShapeInequalityCover29

@[expose] public section

/-!
# `ShapeInequality` is true

The boxes of the parts `ShapeInequalityCover1` to `29` are put together (`shapeInequality`).
-/

namespace MinimalityExtra.TricappedShapeInequality.SevenLettersCover

set_option maxRecDepth 20000 in
theorem shapeInequality : ShapeInequality := shapeInequality_of_boxes (List.forall_mem_cons.2 ⟨t0.1, List.forall_mem_cons.2 ⟨t1.1,
    List.forall_mem_cons.2 ⟨t1.2.1, List.forall_mem_cons.2 ⟨t1.2.2.1, List.forall_mem_cons.2 ⟨t1.2.2.2.1, List.forall_mem_cons.2 ⟨t2.1,
    List.forall_mem_cons.2 ⟨t2.2.1, List.forall_mem_cons.2 ⟨t3.1, List.forall_mem_cons.2 ⟨t3.2.1, List.forall_mem_cons.2 ⟨t4.1,
    List.forall_mem_cons.2 ⟨t5.1, List.forall_mem_cons.2 ⟨t6.1, List.forall_mem_cons.2 ⟨t6.2.1, List.forall_mem_cons.2 ⟨t6.2.2.1,
    List.forall_mem_cons.2 ⟨t7.1, List.forall_mem_cons.2 ⟨t7.2.1, List.forall_mem_cons.2 ⟨t7.2.2.1, List.forall_mem_cons.2 ⟨t8.1,
    List.forall_mem_cons.2 ⟨t9.1, List.forall_mem_cons.2 ⟨t9.2.1, List.forall_mem_cons.2 ⟨t9.2.2.1, List.forall_mem_cons.2 ⟨t9.2.2.2.1,
    List.forall_mem_cons.2 ⟨t9.2.2.2.2.1, List.forall_mem_cons.2 ⟨t9.2.2.2.2.2.1, List.forall_mem_cons.2 ⟨t10.1, List.forall_mem_cons.2 ⟨t11.1,
    List.forall_mem_cons.2 ⟨t11.2.1, List.forall_mem_cons.2 ⟨t11.2.2.1, List.forall_mem_cons.2 ⟨t11.2.2.2.1, List.forall_mem_cons.2 ⟨t12.1,
    List.forall_mem_cons.2 ⟨t13.1, List.forall_mem_cons.2 ⟨t14.1, List.forall_mem_cons.2 ⟨t14.2.1, List.forall_mem_cons.2 ⟨t15.1,
    List.forall_mem_cons.2 ⟨t16.1, List.forall_mem_cons.2 ⟨t17.1, List.forall_mem_cons.2 ⟨t18.1, List.forall_mem_cons.2 ⟨t18.2.1,
    List.forall_mem_cons.2 ⟨t19.1, List.forall_mem_cons.2 ⟨t20.1, List.forall_mem_cons.2 ⟨t21.1, List.forall_mem_cons.2 ⟨t22.1,
    List.forall_mem_cons.2 ⟨t22.2.1, List.forall_mem_cons.2 ⟨t23.1, List.forall_mem_cons.2 ⟨t23.2.1, List.forall_mem_cons.2 ⟨t24.1,
    List.forall_mem_cons.2 ⟨t24.2.1, List.forall_mem_cons.2 ⟨t24.2.2.1, List.forall_mem_cons.2 ⟨t25.1, List.forall_mem_cons.2 ⟨t26.1,
    List.forall_mem_cons.2 ⟨t26.2.1, List.forall_mem_cons.2 ⟨t27.1, List.forall_mem_cons.2 ⟨t28.1, List.forall_mem_cons.2 ⟨t29.1,
    List.forall_mem_cons.2 ⟨t30.1, List.forall_mem_cons.2 ⟨t31.1, List.forall_mem_cons.2 ⟨t31.2.1, List.forall_mem_cons.2 ⟨t32.1,
    List.forall_mem_cons.2 ⟨t33.1, List.forall_mem_cons.2 ⟨t33.2.1, List.forall_mem_cons.2 ⟨t34.1, List.forall_mem_cons.2 ⟨t34.2.1,
    List.forall_mem_cons.2 ⟨t35.1, List.forall_mem_cons.2 ⟨t35.2.1, List.forall_mem_cons.2 ⟨t36.1, List.forall_mem_cons.2 ⟨t36.2.1,
    List.forall_mem_cons.2 ⟨t37.1, List.forall_mem_cons.2 ⟨t38.1, List.forall_mem_cons.2 ⟨t39.1, List.forall_mem_cons.2 ⟨t40.1,
    List.forall_mem_cons.2 ⟨t41.1, List.forall_mem_cons.2 ⟨t42.1, List.forall_mem_cons.2 ⟨t43.1, List.forall_mem_cons.2 ⟨t43.2.1,
    List.forall_mem_cons.2 ⟨t43.2.2.1, List.forall_mem_cons.2 ⟨t43.2.2.2.1, List.forall_mem_cons.2 ⟨t44.1, List.forall_mem_cons.2 ⟨t45.1,
    List.forall_mem_cons.2 ⟨t46.1, List.forall_mem_cons.2 ⟨t46.2.1, List.forall_mem_cons.2 ⟨t47.1, List.forall_mem_cons.2 ⟨t48.1,
    List.forall_mem_cons.2 ⟨t49.1, List.forall_mem_cons.2 ⟨t50.1, List.forall_mem_cons.2 ⟨t50.2.1, List.forall_mem_cons.2 ⟨t51.1,
    List.forall_mem_cons.2 ⟨t52.1, List.forall_mem_cons.2 ⟨t53.1, List.forall_mem_cons.2 ⟨t53.2.1, List.forall_mem_cons.2 ⟨t54.1,
    List.forall_mem_cons.2 ⟨t55.1, List.forall_mem_cons.2 ⟨t55.2.1, List.forall_mem_cons.2 ⟨t56.1, List.forall_mem_cons.2 ⟨t56.2.1,
    List.forall_mem_cons.2 ⟨t57.1, List.forall_mem_cons.2 ⟨t58.1, List.forall_mem_cons.2 ⟨t58.2.1, List.forall_mem_cons.2 ⟨t59.1,
    List.forall_mem_cons.2 ⟨t59.2.1, List.forall_mem_cons.2 ⟨t60.1, List.forall_mem_cons.2 ⟨t61.1, List.forall_mem_cons.2 ⟨t62.1,
    List.forall_mem_cons.2 ⟨t62.2.1, List.forall_mem_cons.2 ⟨t62.2.2.1, List.forall_mem_cons.2 ⟨t62.2.2.2.1, List.forall_mem_cons.2 ⟨t63.1,
    List.forall_mem_cons.2 ⟨t64.1, List.forall_mem_cons.2 ⟨t65.1, List.forall_mem_cons.2 ⟨t65.2.1, List.forall_mem_cons.2 ⟨t66.1,
    List.forall_mem_cons.2 ⟨t66.2.1, List.forall_mem_cons.2 ⟨t67.1, List.forall_mem_cons.2 ⟨t67.2.1, List.forall_mem_cons.2 ⟨t68.1,
    List.forall_mem_cons.2 ⟨t69.1, List.forall_mem_cons.2 ⟨t70.1, List.forall_mem_cons.2 ⟨t71.1, List.forall_mem_cons.2 ⟨t72.1,
    List.forall_mem_cons.2 ⟨t73.1, List.forall_mem_cons.2 ⟨t74.1, List.forall_mem_cons.2 ⟨t75.1, List.forall_mem_cons.2 ⟨t75.2.1,
    List.forall_mem_cons.2 ⟨t76.1, List.forall_mem_cons.2 ⟨t76.2.1, List.forall_mem_cons.2 ⟨t76.2.2.1, List.forall_mem_cons.2 ⟨t76.2.2.2.1,
    List.forall_mem_cons.2 ⟨t76.2.2.2.2.1, List.forall_mem_cons.2 ⟨t77.1, List.forall_mem_cons.2 ⟨t77.2.1, List.forall_mem_cons.2 ⟨t78.1,
    List.forall_mem_cons.2 ⟨t78.2.1, List.forall_mem_cons.2 ⟨t78.2.2.1, List.forall_mem_cons.2 ⟨t79.1, List.forall_mem_cons.2 ⟨t79.2.1,
    List.forall_mem_cons.2 ⟨t79.2.2.1, List.forall_mem_cons.2 ⟨t79.2.2.2.1, List.forall_mem_cons.2 ⟨t79.2.2.2.2.1, List.forall_mem_cons.2 ⟨t80.1,
    List.forall_mem_cons.2 ⟨t81.1, List.forall_mem_cons.2 ⟨t81.2.1, List.forall_mem_cons.2 ⟨t82.1, List.forall_mem_cons.2 ⟨t82.2.1,
    List.forall_mem_cons.2 ⟨t83.1, List.forall_mem_cons.2 ⟨t83.2.1, List.forall_mem_cons.2 ⟨t84.1, List.forall_mem_cons.2 ⟨t84.2.1,
    List.forall_mem_cons.2 ⟨t85.1, List.forall_mem_cons.2 ⟨t86.1, List.forall_mem_cons.2 ⟨t87.1, List.forall_mem_cons.2 ⟨t87.2.1,
    List.forall_mem_cons.2 ⟨t87.2.2.1, List.forall_mem_cons.2 ⟨t88.1, List.forall_mem_cons.2 ⟨t88.2.1, List.forall_mem_cons.2 ⟨t88.2.2.1,
    List.forall_mem_cons.2 ⟨t88.2.2.2.1, List.forall_mem_cons.2 ⟨t88.2.2.2.2.1, List.forall_mem_cons.2 ⟨t88.2.2.2.2.2.1,
    List.forall_mem_cons.2 ⟨t89.1, List.forall_mem_cons.2 ⟨t90.1, List.forall_mem_cons.2 ⟨t90.2.1, List.forall_mem_cons.2 ⟨t91.1,
    List.forall_mem_cons.2 ⟨t92.1, List.forall_mem_cons.2 ⟨t92.2.1, List.forall_mem_cons.2 ⟨t93.1, List.forall_mem_cons.2 ⟨t94.1,
    List.forall_mem_cons.2 ⟨t95.1, List.forall_mem_cons.2 ⟨t96.1, List.forall_mem_cons.2 ⟨t96.2.1, List.forall_mem_cons.2 ⟨t96.2.2.1,
    List.forall_mem_cons.2 ⟨t96.2.2.2.1, List.forall_mem_cons.2 ⟨t96.2.2.2.2.1, List.forall_mem_cons.2 ⟨t97.1, List.forall_mem_cons.2 ⟨t98.1,
    List.forall_mem_cons.2 ⟨t99.1, List.forall_mem_cons.2 ⟨t99.2.1, List.forall_mem_cons.2 ⟨t100.1, List.forall_mem_cons.2 ⟨t100.2.1,
    List.forall_mem_cons.2 ⟨t100.2.2.1, List.forall_mem_cons.2 ⟨t100.2.2.2.1, List.forall_mem_cons.2 ⟨t101.1, List.forall_mem_cons.2 ⟨t101.2.1,
    List.forall_mem_cons.2 ⟨t102.1, List.forall_mem_cons.2 ⟨t102.2.1, List.forall_mem_cons.2 ⟨t103.1, List.forall_mem_cons.2 ⟨t104.1,
    List.forall_mem_cons.2 ⟨t104.2.1, List.forall_mem_cons.2 ⟨t104.2.2.1, List.forall_mem_cons.2 ⟨t105.1, List.forall_mem_cons.2 ⟨t106.1,
    List.forall_mem_cons.2 ⟨t106.2.1, List.forall_mem_cons.2 ⟨t106.2.2.1, List.forall_mem_cons.2 ⟨t107.1, List.forall_mem_cons.2 ⟨t108.1,
    List.forall_mem_cons.2 ⟨t108.2.1, List.forall_mem_cons.2 ⟨t109.1, List.forall_mem_cons.2 ⟨t110.1, List.forall_mem_cons.2 ⟨t110.2.1,
    List.forall_mem_cons.2 ⟨t111.1, List.forall_mem_cons.2 ⟨t112.1, List.forall_mem_cons.2 ⟨t112.2.1, List.forall_mem_cons.2 ⟨t112.2.2.1,
    List.forall_mem_cons.2 ⟨t113.1, List.forall_mem_cons.2 ⟨t113.2.1, List.forall_mem_cons.2 ⟨t114.1, List.forall_mem_cons.2 ⟨t114.2.1,
    List.forall_mem_cons.2 ⟨t115.1, List.forall_mem_cons.2 ⟨t116.1, List.forall_mem_cons.2 ⟨t116.2.1, List.forall_mem_cons.2 ⟨t116.2.2.1,
    List.forall_mem_cons.2 ⟨t117.1, List.forall_mem_cons.2 ⟨t117.2.1, List.forall_mem_cons.2 ⟨t117.2.2.1, List.forall_mem_cons.2 ⟨t118.1,
    List.forall_mem_cons.2 ⟨t119.1, List.forall_mem_cons.2 ⟨t120.1, List.forall_mem_cons.2 ⟨t120.2.1, List.forall_mem_cons.2 ⟨t121.1,
    List.forall_mem_cons.2 ⟨t122.1, List.forall_mem_cons.2 ⟨t123.1, List.forall_mem_cons.2 ⟨t124.1, List.forall_mem_cons.2 ⟨t125.1,
    List.forall_mem_cons.2 ⟨t125.2.1, List.forall_mem_cons.2 ⟨t126.1, List.forall_mem_cons.2 ⟨t127.1, List.forall_mem_cons.2 ⟨t127.2.1,
    List.forall_mem_cons.2 ⟨t128.1, List.forall_mem_cons.2 ⟨t129.1, List.forall_mem_cons.2 ⟨t130.1, List.forall_mem_cons.2 ⟨t130.2.1,
    List.forall_mem_cons.2 ⟨t131.1, List.forall_mem_cons.2 ⟨t131.2.1, List.forall_mem_cons.2 ⟨t132.1, List.forall_mem_cons.2 ⟨t132.2.1,
    List.forall_mem_cons.2 ⟨t133.1, List.forall_mem_cons.2 ⟨t134.1, List.forall_mem_cons.2 ⟨t134.2.1, List.forall_mem_cons.2 ⟨t135.1,
    List.forall_mem_cons.2 ⟨t136.1, List.forall_mem_cons.2 ⟨t137.1, List.forall_mem_cons.2 ⟨t138.1, List.forall_mem_cons.2 ⟨t139.1,
    List.forall_mem_cons.2 ⟨t139.2.1, List.forall_mem_cons.2 ⟨t139.2.2.1, List.forall_mem_cons.2 ⟨t140.1, List.forall_mem_cons.2 ⟨t140.2.1,
    List.forall_mem_cons.2 ⟨t141.1, List.forall_mem_cons.2 ⟨t141.2.1, List.forall_mem_cons.2 ⟨t142.1, List.forall_mem_cons.2 ⟨t143.1,
    List.forall_mem_cons.2 ⟨t143.2.1, List.forall_mem_cons.2 ⟨t144.1, List.forall_mem_cons.2 ⟨t145.1, List.forall_mem_cons.2 ⟨t145.2.1,
    List.forall_mem_cons.2 ⟨t146.1, List.forall_mem_cons.2 ⟨t147.1, List.forall_mem_cons.2 ⟨t148.1, List.forall_mem_cons.2 ⟨t148.2.1,
    List.forall_mem_cons.2 ⟨t148.2.2.1, List.forall_mem_cons.2 ⟨t149.1, List.forall_mem_cons.2 ⟨t150.1, List.forall_mem_cons.2 ⟨t151.1,
    List.forall_mem_cons.2 ⟨t152.1, List.forall_mem_cons.2 ⟨t153.1, List.forall_mem_cons.2 ⟨t153.2.1, List.forall_mem_cons.2 ⟨t153.2.2.1,
    List.forall_mem_cons.2 ⟨t154.1, List.forall_mem_cons.2 ⟨t155.1, List.forall_mem_cons.2 ⟨t155.2.1, List.forall_mem_cons.2 ⟨t156.1,
    List.forall_mem_cons.2 ⟨t157.1, List.forall_mem_cons.2 ⟨t158.1, List.forall_mem_cons.2 ⟨t158.2.1, List.forall_mem_cons.2 ⟨t159.1,
    List.forall_mem_cons.2 ⟨t160.1, List.forall_mem_cons.2 ⟨t161.1, List.forall_mem_cons.2 ⟨t162.1, List.forall_mem_cons.2 ⟨t163.1,
    List.forall_mem_cons.2 ⟨t164.1, List.forall_mem_cons.2 ⟨t164.2.1, List.forall_mem_cons.2 ⟨t165.1, List.forall_mem_cons.2 ⟨t166.1,
    List.forall_mem_cons.2 ⟨t166.2.1, List.forall_mem_cons.2 ⟨t167.1, List.forall_mem_cons.2 ⟨t167.2.1, List.forall_mem_cons.2 ⟨t168.1,
    List.forall_mem_cons.2 ⟨t169.1, List.forall_mem_cons.2 ⟨t170.1, List.forall_mem_cons.2 ⟨t171.1, List.forall_mem_cons.2 ⟨t172.1,
    List.forall_mem_cons.2 ⟨t173.1, List.forall_mem_cons.2 ⟨t174.1, List.forall_mem_cons.2 ⟨t175.1, List.forall_mem_cons.2 ⟨t175.2.1,
    List.forall_mem_cons.2 ⟨t175.2.2.1, List.forall_mem_cons.2 ⟨t175.2.2.2.1, List.forall_mem_cons.2 ⟨t176.1, List.forall_mem_cons.2 ⟨t177.1,
    List.forall_mem_cons.2 ⟨t178.1, List.forall_mem_cons.2 ⟨t179.1, List.forall_mem_cons.2 ⟨t180.1, List.forall_mem_cons.2 ⟨t180.2.1,
    List.forall_mem_cons.2 ⟨t181.1, List.forall_mem_cons.2 ⟨t182.1, List.forall_mem_cons.2 ⟨t183.1, List.forall_mem_cons.2 ⟨t184.1,
    List.forall_mem_cons.2 ⟨t184.2.1, List.forall_mem_cons.2 ⟨t185.1, List.forall_mem_cons.2 ⟨t186.1, List.forall_mem_cons.2 ⟨t187.1,
    List.forall_mem_cons.2 ⟨t188.1, List.forall_mem_cons.2 ⟨t189.1, List.forall_mem_cons.2 ⟨t190.1, List.forall_mem_cons.2 ⟨t191.1,
    List.forall_mem_cons.2 ⟨t191.2.1, List.forall_mem_cons.2 ⟨t191.2.2.1, List.forall_mem_cons.2 ⟨t192.1, List.forall_mem_cons.2 ⟨t193.1,
    List.forall_mem_cons.2 ⟨t193.2.1, List.forall_mem_cons.2 ⟨t193.2.2.1, List.forall_mem_cons.2 ⟨t194.1, List.forall_mem_cons.2 ⟨t194.2.1,
    List.forall_mem_cons.2 ⟨t195.1, List.forall_mem_cons.2 ⟨t196.1, List.forall_mem_cons.2 ⟨t196.2.1, List.forall_mem_cons.2 ⟨t197.1,
    List.forall_mem_cons.2 ⟨t197.2.1, List.forall_mem_cons.2 ⟨t198.1, List.forall_mem_cons.2 ⟨t198.2.1, List.forall_mem_cons.2 ⟨t199.1,
    List.forall_mem_cons.2 ⟨t200.1, List.forall_mem_cons.2 ⟨t200.2.1, List.forall_mem_cons.2 ⟨t201.1, List.forall_mem_cons.2 ⟨t201.2.1,
    List.forall_mem_cons.2 ⟨t202.1, List.forall_mem_cons.2 ⟨t203.1, List.forall_mem_cons.2 ⟨t203.2.1, List.forall_mem_cons.2 ⟨t203.2.2.1,
    List.forall_mem_cons.2 ⟨t203.2.2.2.1, List.forall_mem_cons.2 ⟨t203.2.2.2.2.1, List.forall_mem_cons.2 ⟨t204.1, List.forall_mem_cons.2 ⟨t205.1,
    List.forall_mem_cons.2 ⟨t206.1, List.forall_mem_cons.2 ⟨t207.1, List.forall_mem_cons.2 ⟨t208.1, List.forall_mem_cons.2 ⟨t208.2.1,
    List.forall_mem_cons.2 ⟨t209.1, List.forall_mem_cons.2 ⟨t210.1, List.forall_mem_cons.2 ⟨t210.2.1, List.forall_mem_cons.2 ⟨t211.1,
    List.forall_mem_cons.2 ⟨t212.1, List.forall_mem_cons.2 ⟨t212.2.1, List.forall_mem_cons.2 ⟨t213.1, List.forall_mem_cons.2 ⟨t213.2.1,
    List.forall_mem_cons.2 ⟨t214.1, List.forall_mem_cons.2 ⟨t215.1, List.forall_mem_cons.2 ⟨t215.2.1, List.forall_mem_cons.2 ⟨t215.2.2.1,
    List.forall_mem_cons.2 ⟨t216.1, List.forall_mem_cons.2 ⟨t217.1, List.forall_mem_cons.2 ⟨t218.1, List.forall_mem_cons.2 ⟨t219.1,
    List.forall_mem_cons.2 ⟨t220.1, List.forall_mem_cons.2 ⟨t220.2.1, List.forall_mem_cons.2 ⟨t221.1, List.forall_mem_cons.2 ⟨t221.2.1,
    List.forall_mem_cons.2 ⟨t221.2.2.1, List.forall_mem_cons.2 ⟨t222.1, List.forall_mem_cons.2 ⟨t222.2.1, List.forall_mem_cons.2 ⟨t223.1,
    List.forall_mem_cons.2 ⟨t223.2.1, List.forall_mem_cons.2 ⟨t224.1, List.forall_mem_cons.2 ⟨t225.1, List.forall_mem_cons.2 ⟨t225.2.1,
    List.forall_mem_cons.2 ⟨t226.1, List.forall_mem_cons.2 ⟨t227.1, List.forall_mem_cons.2 ⟨t228.1, List.forall_mem_cons.2 ⟨t228.2.1,
    List.forall_mem_cons.2 ⟨t228.2.2.1, List.forall_mem_cons.2 ⟨t228.2.2.2.1, List.forall_mem_cons.2 ⟨t228.2.2.2.2.1,
    List.forall_mem_cons.2 ⟨t228.2.2.2.2.2.1, List.forall_mem_cons.2 ⟨t229.1, List.forall_mem_cons.2 ⟨t230.1, List.forall_mem_cons.2 ⟨t231.1,
    List.forall_mem_cons.2 ⟨t232.1, List.forall_mem_cons.2 ⟨t233.1, List.forall_mem_cons.2 ⟨t234.1, List.forall_mem_cons.2 ⟨t235.1,
    List.forall_mem_cons.2 ⟨t236.1, List.forall_mem_cons.2 ⟨t236.2.1, List.forall_mem_cons.2 ⟨t236.2.2.1, List.forall_mem_cons.2 ⟨t237.1,
    List.forall_mem_cons.2 ⟨t237.2.1, List.forall_mem_cons.2 ⟨t237.2.2.1, List.forall_mem_cons.2 ⟨t237.2.2.2.1, List.forall_mem_cons.2 ⟨t238.1,
    List.forall_mem_cons.2 ⟨t239.1, List.forall_mem_cons.2 ⟨t240.1, List.forall_mem_cons.2 ⟨t240.2.1, List.forall_mem_cons.2 ⟨t240.2.2.1,
    List.forall_mem_cons.2 ⟨t241.1, List.forall_mem_cons.2 ⟨t241.2.1, List.forall_mem_cons.2 ⟨t242.1, List.forall_mem_cons.2 ⟨t243.1,
    List.forall_mem_cons.2 ⟨t243.2.1, List.forall_mem_cons.2 ⟨t243.2.2.1, List.forall_mem_cons.2 ⟨t244.1, List.forall_mem_cons.2 ⟨t244.2.1,
    List.forall_mem_cons.2 ⟨t245.1, List.forall_mem_cons.2 ⟨t246.1, List.forall_mem_cons.2 ⟨t246.2.1, List.forall_mem_cons.2 ⟨t247.1,
    List.forall_mem_cons.2 ⟨t247.2.1, List.forall_mem_cons.2 ⟨t248.1, List.forall_mem_cons.2 ⟨t248.2.1, List.forall_mem_cons.2 ⟨t249.1,
    List.forall_mem_cons.2 ⟨t249.2.1, List.forall_mem_cons.2 ⟨t250.1, List.forall_mem_cons.2 ⟨t251.1, List.forall_mem_cons.2 ⟨t251.2.1,
    List.forall_mem_cons.2 ⟨t251.2.2.1, List.forall_mem_cons.2 ⟨t251.2.2.2.1, List.forall_mem_cons.2 ⟨t251.2.2.2.2.1, List.forall_mem_cons.2 ⟨t252.1,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      ⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      ⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

end MinimalityExtra.TricappedShapeInequality.SevenLettersCover
