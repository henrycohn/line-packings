module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box13.Bounds

/-! # Gram checks for row 30327 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30327_13_gram54_run : box30327_13_gram28_right.bind (run row30327Orientation.signs 0 0x0) = box30327_13_gram28_right :=
  run_from_zero row30327Orientation.signs 0 box30327_13_gram28_right

private def box30327_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram28_right 0 0 0 8 (163640562402261) false).map Grid.toRows)
private def box30327_13_gram54_left : Option (Grid 12) := box30327_13_gram54_leftRows.map Grid.ofRows
private theorem box30327_13_gram54_left_eq : splitChild? row30327Orientation.signs box30327_13_gram28_right 0 0 0 8 (163640562402261) false = box30327_13_gram54_left := by decide +kernel

private def box30327_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram28_right 0 0 0 8 (163640562402261) true).map Grid.toRows)
private def box30327_13_gram54_right : Option (Grid 12) := box30327_13_gram54_rightRows.map Grid.ofRows
private theorem box30327_13_gram54_right_eq : splitChild? row30327Orientation.signs box30327_13_gram28_right 0 0 0 8 (163640562402261) true = box30327_13_gram54_right := by decide +kernel

private theorem box30327_13_gram55_run : box30327_13_gram54_left.bind (run row30327Orientation.signs 0 0x0) = box30327_13_gram54_left :=
  run_from_zero row30327Orientation.signs 0 box30327_13_gram54_left

private def box30327_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram54_left 0 0 0 5 (186300274118917) false).map Grid.toRows)
private def box30327_13_gram55_left : Option (Grid 12) := box30327_13_gram55_leftRows.map Grid.ofRows
private theorem box30327_13_gram55_left_eq : splitChild? row30327Orientation.signs box30327_13_gram54_left 0 0 0 5 (186300274118917) false = box30327_13_gram55_left := by decide +kernel

private def box30327_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram54_left 0 0 0 5 (186300274118917) true).map Grid.toRows)
private def box30327_13_gram55_right : Option (Grid 12) := box30327_13_gram55_rightRows.map Grid.ofRows
private theorem box30327_13_gram55_right_eq : splitChild? row30327Orientation.signs box30327_13_gram54_left 0 0 0 5 (186300274118917) true = box30327_13_gram55_right := by decide +kernel

private def box30327_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram55_left.bind (run row30327Orientation.signs 7 0x405142a640a660a254a1a0852150))).map Grid.toRows)
private def box30327_13_gram56_run0 : Option (Grid 12) := box30327_13_gram56_run0Rows.map Grid.ofRows
private theorem box30327_13_gram56_run0_eq : (box30327_13_gram55_left.bind (run row30327Orientation.signs 7 0x405142a640a660a254a1a0852150)) = box30327_13_gram56_run0 := by decide +kernel

private theorem box30327_13_gram56_run : box30327_13_gram55_left.bind (run row30327Orientation.signs 7 0x405142a640a660a254a1a0852150) = box30327_13_gram56_run0 :=
  box30327_13_gram56_run0_eq

private def box30327_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram56_run0 0 0 0 8 (140980850685605) false).map Grid.toRows)
private def box30327_13_gram56_left : Option (Grid 12) := box30327_13_gram56_leftRows.map Grid.ofRows
private theorem box30327_13_gram56_left_eq : splitChild? row30327Orientation.signs box30327_13_gram56_run0 0 0 0 8 (140980850685605) false = box30327_13_gram56_left := by decide +kernel

private def box30327_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram56_run0 0 0 0 8 (140980850685605) true).map Grid.toRows)
private def box30327_13_gram56_right : Option (Grid 12) := box30327_13_gram56_rightRows.map Grid.ofRows
private theorem box30327_13_gram56_right_eq : splitChild? row30327Orientation.signs box30327_13_gram56_run0 0 0 0 8 (140980850685605) true = box30327_13_gram56_right := by decide +kernel

private def box30327_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram56_left.bind (run row30327Orientation.signs 32 0xa46064977496769464a24051a6b076a074a042a05410a4b842a640a67496b48560a4769470b34051a6b0b7a076a074a064a05410a4b840a67496b485a48570b364a260a2a4824051a6b076b0b7a076a0b4a042a05410b0a842a640a6a08570b364a260a2a482a082b052a052405142a0541042a640a6a2b582b5b28564a260a2a482a0824051825082104210b2a842a640a6a08564a254828152815082104210))).map Grid.toRows)
private def box30327_13_gram57_run0 : Option (Grid 12) := box30327_13_gram57_run0Rows.map Grid.ofRows
private theorem box30327_13_gram57_run0_eq : (box30327_13_gram56_left.bind (run row30327Orientation.signs 32 0xa46064977496769464a24051a6b076a074a042a05410a4b842a640a67496b48560a4769470b34051a6b0b7a076a074a064a05410a4b840a67496b485a48570b364a260a2a4824051a6b076b0b7a076a0b4a042a05410b0a842a640a6a08570b364a260a2a482a082b052a052405142a0541042a640a6a2b582b5b28564a260a2a482a0824051825082104210b2a842a640a6a08564a254828152815082104210)) = box30327_13_gram57_run0 := by decide +kernel

private def box30327_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram57_run0.bind (run row30327Orientation.signs 32 0xa46064977496769464a24051a6b076a074a042a05410a4b842a640a67496b48560a4769470b34051a6b0b7a076a074a064a05410a4b840a67496b485a48570b364a260a2a4824051a6b076b0b7a076a0b4a042a05410b0a842a640a6a08570b3))).map Grid.toRows)
private def box30327_13_gram57_run32 : Option (Grid 12) := box30327_13_gram57_run32Rows.map Grid.ofRows
private theorem box30327_13_gram57_run32_eq : (box30327_13_gram57_run0.bind (run row30327Orientation.signs 32 0xa46064977496769464a24051a6b076a074a042a05410a4b842a640a67496b48560a4769470b34051a6b0b7a076a074a064a05410a4b840a67496b485a48570b364a260a2a4824051a6b076b0b7a076a0b4a042a05410b0a842a640a6a08570b3)) = box30327_13_gram57_run32 := by decide +kernel

private def box30327_13_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram57_run32.bind (run row30327Orientation.signs 16 0xa46064977496769464a24051a6b076a074a042a05410a4b842a640a67496b485))).map Grid.toRows)
private def box30327_13_gram57_run64 : Option (Grid 12) := box30327_13_gram57_run64Rows.map Grid.ofRows
private theorem box30327_13_gram57_run64_eq : (box30327_13_gram57_run32.bind (run row30327Orientation.signs 16 0xa46064977496769464a24051a6b076a074a042a05410a4b842a640a67496b485)) = box30327_13_gram57_run64 := by decide +kernel

private theorem box30327_13_gram57_run : box30327_13_gram56_left.bind (run row30327Orientation.signs 80 0xa46064977496769464a24051a6b076a074a042a05410a4b842a640a67496b48560a4769470b34051a6b0b7a076a074a064a05410a4b840a67496b485a48570b364a260a2a4824051a6b076b0b7a076a0b4a042a05410b0a842a640a6a08570b364a260a2a482a082b052a052405142a0541042a640a6a2b582b5b28564a260a2a482a0824051825082104210b2a842a640a6a08564a254828152815082104210) = box30327_13_gram57_run64 :=
  run_from_eq row30327Orientation.signs 32 48 0xa46064977496769464a24051a6b076a074a042a05410a4b842a640a67496b48560a4769470b34051a6b0b7a076a074a064a05410a4b840a67496b485a48570b364a260a2a4824051a6b076b0b7a076a0b4a042a05410b0a842a640a6a08570b364a260a2a482a082b052a052405142a0541042a640a6a2b582b5b28564a260a2a482a0824051825082104210b2a842a640a6a08564a254828152815082104210 box30327_13_gram57_run0_eq (run_from_eq row30327Orientation.signs 32 16 0xa46064977496769464a24051a6b076a074a042a05410a4b842a640a67496b48560a4769470b34051a6b0b7a076a074a064a05410a4b840a67496b485a48570b364a260a2a4824051a6b076b0b7a076a0b4a042a05410b0a842a640a6a08570b3 box30327_13_gram57_run32_eq (box30327_13_gram57_run64_eq))

def box30327_13_gram57 : Tree 12 := .close 80 0xa46064977496769464a24051a6b076a074a042a05410a4b842a640a67496b48560a4769470b34051a6b0b7a076a074a064a05410a4b840a67496b485a48570b364a260a2a4824051a6b076b0b7a076a0b4a042a05410b0a842a640a6a08570b364a260a2a482a082b052a052405142a0541042a640a6a2b582b5b28564a260a2a482a0824051825082104210b2a842a640a6a08564a254828152815082104210
private theorem box30327_13_gram57_checked : box30327_13_gram57.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram57_run (by decide +kernel)

private def box30327_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram56_right.bind (run row30327Orientation.signs 6 0x64a240514380541042104085))).map Grid.toRows)
private def box30327_13_gram58_run0 : Option (Grid 12) := box30327_13_gram58_run0Rows.map Grid.ofRows
private theorem box30327_13_gram58_run0_eq : (box30327_13_gram56_right.bind (run row30327Orientation.signs 6 0x64a240514380541042104085)) = box30327_13_gram58_run0 := by decide +kernel

private theorem box30327_13_gram58_run : box30327_13_gram56_right.bind (run row30327Orientation.signs 6 0x64a240514380541042104085) = box30327_13_gram58_run0 :=
  box30327_13_gram58_run0_eq

private def box30327_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram58_run0 0 0 0 5 (174970418260589) false).map Grid.toRows)
private def box30327_13_gram58_left : Option (Grid 12) := box30327_13_gram58_leftRows.map Grid.ofRows
private theorem box30327_13_gram58_left_eq : splitChild? row30327Orientation.signs box30327_13_gram58_run0 0 0 0 5 (174970418260589) false = box30327_13_gram58_left := by decide +kernel

private def box30327_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram58_run0 0 0 0 5 (174970418260589) true).map Grid.toRows)
private def box30327_13_gram58_right : Option (Grid 12) := box30327_13_gram58_rightRows.map Grid.ofRows
private theorem box30327_13_gram58_right_eq : splitChild? row30327Orientation.signs box30327_13_gram58_run0 0 0 0 5 (174970418260589) true = box30327_13_gram58_right := by decide +kernel

private def box30327_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram58_left.bind (run row30327Orientation.signs 32 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a742a6b485a385b28590a4a964825470b364a260a29182b052405298428142405190415340814054104210a9b8a4b853a892b642a6a3b5a2b5b485b285b964825464a291824052984281424051534054104210a4b892b642a640a6a2b5b4854385b285b964825464a260a24051814054104210a4b842a640a6a2b5b485a485b28563a49864825486a264a260a2a0524051b4a04380632054104210a3b5a2b582b5b2853285b2a4825440215340421042a6b485a4854385b085a085405121505410))).map Grid.toRows)
private def box30327_13_gram59_run0 : Option (Grid 12) := box30327_13_gram59_run0Rows.map Grid.ofRows
private theorem box30327_13_gram59_run0_eq : (box30327_13_gram58_left.bind (run row30327Orientation.signs 32 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a742a6b485a385b28590a4a964825470b364a260a29182b052405298428142405190415340814054104210a9b8a4b853a892b642a6a3b5a2b5b485b285b964825464a291824052984281424051534054104210a4b892b642a640a6a2b5b4854385b285b964825464a260a24051814054104210a4b842a640a6a2b5b485a485b28563a49864825486a264a260a2a0524051b4a04380632054104210a3b5a2b582b5b2853285b2a4825440215340421042a6b485a4854385b085a085405121505410)) = box30327_13_gram59_run0 := by decide +kernel

private def box30327_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram59_run0.bind (run row30327Orientation.signs 32 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a742a6b485a385b28590a4a964825470b364a260a29182b052405298428142405190415340814054104210a9b8a4b853a892b642a6a3b5a2b5b485b285b964825464a291824052984281424051534054104210a4b892b642a640a6a2b5b4854385b285b964825464a260a24051814054104210a4b842a640a6a2b5b485a485b285))).map Grid.toRows)
private def box30327_13_gram59_run32 : Option (Grid 12) := box30327_13_gram59_run32Rows.map Grid.ofRows
private theorem box30327_13_gram59_run32_eq : (box30327_13_gram59_run0.bind (run row30327Orientation.signs 32 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a742a6b485a385b28590a4a964825470b364a260a29182b052405298428142405190415340814054104210a9b8a4b853a892b642a6a3b5a2b5b485b285b964825464a291824052984281424051534054104210a4b892b642a640a6a2b5b4854385b285b964825464a260a24051814054104210a4b842a640a6a2b5b485a485b285)) = box30327_13_gram59_run32 := by decide +kernel

private def box30327_13_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram59_run32.bind (run row30327Orientation.signs 32 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a742a6b485a385b28590a4a964825470b364a260a29182b052405298428142405190415340814054104210a9b8a4b853a892b642a6a3b5a2b5b485b285b9648254))).map Grid.toRows)
private def box30327_13_gram59_run64 : Option (Grid 12) := box30327_13_gram59_run64Rows.map Grid.ofRows
private theorem box30327_13_gram59_run64_eq : (box30327_13_gram59_run32.bind (run row30327Orientation.signs 32 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a742a6b485a385b28590a4a964825470b364a260a29182b052405298428142405190415340814054104210a9b8a4b853a892b642a6a3b5a2b5b485b285b9648254)) = box30327_13_gram59_run64 := by decide +kernel

private def box30327_13_gram59_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram59_run64.bind (run row30327Orientation.signs 32 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a7))).map Grid.toRows)
private def box30327_13_gram59_run96 : Option (Grid 12) := box30327_13_gram59_run96Rows.map Grid.ofRows
private theorem box30327_13_gram59_run96_eq : (box30327_13_gram59_run64.bind (run row30327Orientation.signs 32 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a7)) = box30327_13_gram59_run96 := by decide +kernel

private def box30327_13_gram59_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram59_run96.bind (run row30327Orientation.signs 6 0xb296b9a5b28595a492a48254))).map Grid.toRows)
private def box30327_13_gram59_run128 : Option (Grid 12) := box30327_13_gram59_run128Rows.map Grid.ofRows
private theorem box30327_13_gram59_run128_eq : (box30327_13_gram59_run96.bind (run row30327Orientation.signs 6 0xb296b9a5b28595a492a48254)) = box30327_13_gram59_run128 := by decide +kernel

private theorem box30327_13_gram59_run : box30327_13_gram58_left.bind (run row30327Orientation.signs 134 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a742a6b485a385b28590a4a964825470b364a260a29182b052405298428142405190415340814054104210a9b8a4b853a892b642a6a3b5a2b5b485b285b964825464a291824052984281424051534054104210a4b892b642a640a6a2b5b4854385b285b964825464a260a24051814054104210a4b842a640a6a2b5b485a485b28563a49864825486a264a260a2a0524051b4a04380632054104210a3b5a2b582b5b2853285b2a4825440215340421042a6b485a4854385b085a085405121505410) = box30327_13_gram59_run128 :=
  run_from_eq row30327Orientation.signs 32 102 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a742a6b485a385b28590a4a964825470b364a260a29182b052405298428142405190415340814054104210a9b8a4b853a892b642a6a3b5a2b5b485b285b964825464a291824052984281424051534054104210a4b892b642a640a6a2b5b4854385b285b964825464a260a24051814054104210a4b842a640a6a2b5b485a485b28563a49864825486a264a260a2a0524051b4a04380632054104210a3b5a2b582b5b2853285b2a4825440215340421042a6b485a4854385b085a085405121505410 box30327_13_gram59_run0_eq (run_from_eq row30327Orientation.signs 32 70 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a742a6b485a385b28590a4a964825470b364a260a29182b052405298428142405190415340814054104210a9b8a4b853a892b642a6a3b5a2b5b485b285b964825464a291824052984281424051534054104210a4b892b642a640a6a2b5b4854385b285b964825464a260a24051814054104210a4b842a640a6a2b5b485a485b285 box30327_13_gram59_run32_eq (run_from_eq row30327Orientation.signs 32 38 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a742a6b485a385b28590a4a964825470b364a260a29182b052405298428142405190415340814054104210a9b8a4b853a892b642a6a3b5a2b5b485b285b9648254 box30327_13_gram59_run64_eq (run_from_eq row30327Orientation.signs 32 6 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a7 box30327_13_gram59_run96_eq (box30327_13_gram59_run128_eq))))

def box30327_13_gram59 : Tree 12 := .close 134 0xb296b9a5b28595a492a48254a9429542a9705410421095b8a4b890b792b642a6a2b5b485b28595a48254a05490b370b3906364a2b05240524051904163b0b970b96054104210a4b8b3a893a742a6b485a385b28590a4a964825470b364a260a29182b052405298428142405190415340814054104210a9b8a4b853a892b642a6a3b5a2b5b485b285b964825464a291824052984281424051534054104210a4b892b642a640a6a2b5b4854385b285b964825464a260a24051814054104210a4b842a640a6a2b5b485a485b28563a49864825486a264a260a2a0524051b4a04380632054104210a3b5a2b582b5b2853285b2a4825440215340421042a6b485a4854385b085a085405121505410
private theorem box30327_13_gram59_checked : box30327_13_gram59.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram59_run (by decide +kernel)

private def box30327_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram58_right.bind (run row30327Orientation.signs 32 0xa970a960a62090a7709660a4a96470b3a04240519041a6b076b0a4b842a6b48564a260a29182b052a0524052a94298428142814054104210a4b892b642a6a2b582b5b485a485b285b9649864825470b386a264a24051b4a054104210b2a842a6b485a485b085a0854085a25482544251405121505410))).map Grid.toRows)
private def box30327_13_gram60_run0 : Option (Grid 12) := box30327_13_gram60_run0Rows.map Grid.ofRows
private theorem box30327_13_gram60_run0_eq : (box30327_13_gram58_right.bind (run row30327Orientation.signs 32 0xa970a960a62090a7709660a4a96470b3a04240519041a6b076b0a4b842a6b48564a260a29182b052a0524052a94298428142814054104210a4b892b642a6a2b582b5b485a485b285b9649864825470b386a264a24051b4a054104210b2a842a6b485a485b085a0854085a25482544251405121505410)) = box30327_13_gram60_run0 := by decide +kernel

private def box30327_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram60_run0.bind (run row30327Orientation.signs 27 0xa970a960a62090a7709660a4a96470b3a04240519041a6b076b0a4b842a6b48564a260a29182b052a0524052a9429842814281405410))).map Grid.toRows)
private def box30327_13_gram60_run32 : Option (Grid 12) := box30327_13_gram60_run32Rows.map Grid.ofRows
private theorem box30327_13_gram60_run32_eq : (box30327_13_gram60_run0.bind (run row30327Orientation.signs 27 0xa970a960a62090a7709660a4a96470b3a04240519041a6b076b0a4b842a6b48564a260a29182b052a0524052a9429842814281405410)) = box30327_13_gram60_run32 := by decide +kernel

private theorem box30327_13_gram60_run : box30327_13_gram58_right.bind (run row30327Orientation.signs 59 0xa970a960a62090a7709660a4a96470b3a04240519041a6b076b0a4b842a6b48564a260a29182b052a0524052a94298428142814054104210a4b892b642a6a2b582b5b485a485b285b9649864825470b386a264a24051b4a054104210b2a842a6b485a485b085a0854085a25482544251405121505410) = box30327_13_gram60_run32 :=
  run_from_eq row30327Orientation.signs 32 27 0xa970a960a62090a7709660a4a96470b3a04240519041a6b076b0a4b842a6b48564a260a29182b052a0524052a94298428142814054104210a4b892b642a6a2b582b5b485a485b285b9649864825470b386a264a24051b4a054104210b2a842a6b485a485b085a0854085a25482544251405121505410 box30327_13_gram60_run0_eq (box30327_13_gram60_run32_eq)

def box30327_13_gram60 : Tree 12 := .close 59 0xa970a960a62090a7709660a4a96470b3a04240519041a6b076b0a4b842a6b48564a260a29182b052a0524052a94298428142814054104210a4b892b642a6a2b582b5b485a485b285b9649864825470b386a264a24051b4a054104210b2a842a6b485a485b085a0854085a25482544251405121505410
private theorem box30327_13_gram60_checked : box30327_13_gram60.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram60_run (by decide +kernel)

def box30327_13_gram58 : Tree 12 := .split 6 0x64a240514380541042104085 0 5 (174970418260589) box30327_13_gram59 box30327_13_gram60
private theorem box30327_13_gram58_checked : box30327_13_gram58.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram58_run box30327_13_gram58_left_eq box30327_13_gram58_right_eq box30327_13_gram59_checked box30327_13_gram60_checked

def box30327_13_gram56 : Tree 12 := .split 7 0x405142a640a660a254a1a0852150 0 8 (140980850685605) box30327_13_gram57 box30327_13_gram58
private theorem box30327_13_gram56_checked : box30327_13_gram56.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram56_run box30327_13_gram56_left_eq box30327_13_gram56_right_eq box30327_13_gram57_checked box30327_13_gram58_checked

private def box30327_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram55_right.bind (run row30327Orientation.signs 28 0xa2b521a5b2858254a15454104210b2a842a621a5a2548254a15464a240515410421042a621a5a15440515410405154104085405154802150))).map Grid.toRows)
private def box30327_13_gram61_run0 : Option (Grid 12) := box30327_13_gram61_run0Rows.map Grid.ofRows
private theorem box30327_13_gram61_run0_eq : (box30327_13_gram55_right.bind (run row30327Orientation.signs 28 0xa2b521a5b2858254a15454104210b2a842a621a5a2548254a15464a240515410421042a621a5a15440515410405154104085405154802150)) = box30327_13_gram61_run0 := by decide +kernel

private theorem box30327_13_gram61_run : box30327_13_gram55_right.bind (run row30327Orientation.signs 28 0xa2b521a5b2858254a15454104210b2a842a621a5a2548254a15464a240515410421042a621a5a15440515410405154104085405154802150) = box30327_13_gram61_run0 :=
  box30327_13_gram61_run0_eq

private def box30327_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram61_run0 0 0 0 8 (140980850685605) false).map Grid.toRows)
private def box30327_13_gram61_left : Option (Grid 12) := box30327_13_gram61_leftRows.map Grid.ofRows
private theorem box30327_13_gram61_left_eq : splitChild? row30327Orientation.signs box30327_13_gram61_run0 0 0 0 8 (140980850685605) false = box30327_13_gram61_left := by decide +kernel

private def box30327_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram61_run0 0 0 0 8 (140980850685605) true).map Grid.toRows)
private def box30327_13_gram61_right : Option (Grid 12) := box30327_13_gram61_rightRows.map Grid.ofRows
private theorem box30327_13_gram61_right_eq : splitChild? row30327Orientation.signs box30327_13_gram61_run0 0 0 0 8 (140980850685605) true = box30327_13_gram61_right := by decide +kernel

private def box30327_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram61_left.bind (run row30327Orientation.signs 32 0xa2b5a485b285825440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a052405154104210a2b521a5b2858254a15440a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421040a2a085))).map Grid.toRows)
private def box30327_13_gram62_run0 : Option (Grid 12) := box30327_13_gram62_run0Rows.map Grid.ofRows
private theorem box30327_13_gram62_run0_eq : (box30327_13_gram61_left.bind (run row30327Orientation.signs 32 0xa2b5a485b285825440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a052405154104210a2b521a5b2858254a15440a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421040a2a085)) = box30327_13_gram62_run0 := by decide +kernel

private def box30327_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram62_run0.bind (run row30327Orientation.signs 32 0xa2b5a485b285825440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a052405154104210a2b5))).map Grid.toRows)
private def box30327_13_gram62_run32 : Option (Grid 12) := box30327_13_gram62_run32Rows.map Grid.ofRows
private theorem box30327_13_gram62_run32_eq : (box30327_13_gram62_run0.bind (run row30327Orientation.signs 32 0xa2b5a485b285825440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a052405154104210a2b5)) = box30327_13_gram62_run32 := by decide +kernel

private def box30327_13_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram62_run32.bind (run row30327Orientation.signs 32 0xa2b5a485b285825440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254))).map Grid.toRows)
private def box30327_13_gram62_run64 : Option (Grid 12) := box30327_13_gram62_run64Rows.map Grid.ofRows
private theorem box30327_13_gram62_run64_eq : (box30327_13_gram62_run32.bind (run row30327Orientation.signs 32 0xa2b5a485b285825440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254)) = box30327_13_gram62_run64 := by decide +kernel

private def box30327_13_gram62_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram62_run64.bind (run row30327Orientation.signs 22 0xa2b5a485b285825440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a052405154104210))).map Grid.toRows)
private def box30327_13_gram62_run96 : Option (Grid 12) := box30327_13_gram62_run96Rows.map Grid.ofRows
private theorem box30327_13_gram62_run96_eq : (box30327_13_gram62_run64.bind (run row30327Orientation.signs 22 0xa2b5a485b285825440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a052405154104210)) = box30327_13_gram62_run96 := by decide +kernel

private theorem box30327_13_gram62_run : box30327_13_gram61_left.bind (run row30327Orientation.signs 118 0xa2b5a485b285825440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a052405154104210a2b521a5b2858254a15440a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421040a2a085) = box30327_13_gram62_run96 :=
  run_from_eq row30327Orientation.signs 32 86 0xa2b5a485b285825440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a052405154104210a2b521a5b2858254a15440a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421040a2a085 box30327_13_gram62_run0_eq (run_from_eq row30327Orientation.signs 32 54 0xa2b5a485b285825440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a052405154104210a2b5 box30327_13_gram62_run32_eq (run_from_eq row30327Orientation.signs 32 22 0xa2b5a485b285825440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254 box30327_13_gram62_run64_eq (box30327_13_gram62_run96_eq)))

private def box30327_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram62_run96 0 0 0 5 (197630129977245) false).map Grid.toRows)
private def box30327_13_gram62_left : Option (Grid 12) := box30327_13_gram62_leftRows.map Grid.ofRows
private theorem box30327_13_gram62_left_eq : splitChild? row30327Orientation.signs box30327_13_gram62_run96 0 0 0 5 (197630129977245) false = box30327_13_gram62_left := by decide +kernel

private def box30327_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram62_run96 0 0 0 5 (197630129977245) true).map Grid.toRows)
private def box30327_13_gram62_right : Option (Grid 12) := box30327_13_gram62_rightRows.map Grid.ofRows
private theorem box30327_13_gram62_right_eq : splitChild? row30327Orientation.signs box30327_13_gram62_run96 0 0 0 5 (197630129977245) true = box30327_13_gram62_right := by decide +kernel

private def box30327_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram62_left.bind (run row30327Orientation.signs 11 0x5041542042a640a6a48564a260a2a052405142505410))).map Grid.toRows)
private def box30327_13_gram63_run0 : Option (Grid 12) := box30327_13_gram63_run0Rows.map Grid.ofRows
private theorem box30327_13_gram63_run0_eq : (box30327_13_gram62_left.bind (run row30327Orientation.signs 11 0x5041542042a640a6a48564a260a2a052405142505410)) = box30327_13_gram63_run0 := by decide +kernel

private theorem box30327_13_gram63_run : box30327_13_gram62_left.bind (run row30327Orientation.signs 11 0x5041542042a640a6a48564a260a2a052405142505410) = box30327_13_gram63_run0 :=
  box30327_13_gram63_run0_eq

def box30327_13_gram63 : Tree 12 := .close 11 0x5041542042a640a6a48564a260a2a052405142505410
private theorem box30327_13_gram63_checked : box30327_13_gram63.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram63_run (by decide +kernel)

private def box30327_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram62_right.bind (run row30327Orientation.signs 7 0x5420541042a6a485408540515410))).map Grid.toRows)
private def box30327_13_gram64_run0 : Option (Grid 12) := box30327_13_gram64_run0Rows.map Grid.ofRows
private theorem box30327_13_gram64_run0_eq : (box30327_13_gram62_right.bind (run row30327Orientation.signs 7 0x5420541042a6a485408540515410)) = box30327_13_gram64_run0 := by decide +kernel

private theorem box30327_13_gram64_run : box30327_13_gram62_right.bind (run row30327Orientation.signs 7 0x5420541042a6a485408540515410) = box30327_13_gram64_run0 :=
  box30327_13_gram64_run0_eq

def box30327_13_gram64 : Tree 12 := .close 7 0x5420541042a6a485408540515410
private theorem box30327_13_gram64_checked : box30327_13_gram64.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram64_run (by decide +kernel)

def box30327_13_gram62 : Tree 12 := .split 118 0xa2b5a485b285825440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a05240515410421042a6a2b521a5b2858254a15464a240a2a052405154104210a2b521a5b2858254a15440a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421040a2a085 0 5 (197630129977245) box30327_13_gram63 box30327_13_gram64
private theorem box30327_13_gram62_checked : box30327_13_gram62.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram62_run box30327_13_gram62_left_eq box30327_13_gram62_right_eq box30327_13_gram63_checked box30327_13_gram64_checked

private def box30327_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram61_right.bind (run row30327Orientation.signs 7 0x5420541042a6a485408540515480))).map Grid.toRows)
private def box30327_13_gram65_run0 : Option (Grid 12) := box30327_13_gram65_run0Rows.map Grid.ofRows
private theorem box30327_13_gram65_run0_eq : (box30327_13_gram61_right.bind (run row30327Orientation.signs 7 0x5420541042a6a485408540515480)) = box30327_13_gram65_run0 := by decide +kernel

private theorem box30327_13_gram65_run : box30327_13_gram61_right.bind (run row30327Orientation.signs 7 0x5420541042a6a485408540515480) = box30327_13_gram65_run0 :=
  box30327_13_gram65_run0_eq

def box30327_13_gram65 : Tree 12 := .close 7 0x5420541042a6a485408540515480
private theorem box30327_13_gram65_checked : box30327_13_gram65.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram65_run (by decide +kernel)

def box30327_13_gram61 : Tree 12 := .split 28 0xa2b521a5b2858254a15454104210b2a842a621a5a2548254a15464a240515410421042a621a5a15440515410405154104085405154802150 0 8 (140980850685605) box30327_13_gram62 box30327_13_gram65
private theorem box30327_13_gram61_checked : box30327_13_gram61.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram61_run box30327_13_gram61_left_eq box30327_13_gram61_right_eq box30327_13_gram62_checked box30327_13_gram65_checked

def box30327_13_gram55 : Tree 12 := .split 0 0x0 0 5 (186300274118917) box30327_13_gram56 box30327_13_gram61
private theorem box30327_13_gram55_checked : box30327_13_gram55.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram55_run box30327_13_gram55_left_eq box30327_13_gram55_right_eq box30327_13_gram56_checked box30327_13_gram61_checked

private def box30327_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram54_right.bind (run row30327Orientation.signs 32 0xb07660a4769464a260a2b052b7a076a074a0421074a9a4b842a6a2b5b485a485b285a085b2a48254a054805470b3b04364a260a2a9424051b4a04380425021505410b485a4854385b085a0854051504154104085425140515480))).map Grid.toRows)
private def box30327_13_gram66_run0 : Option (Grid 12) := box30327_13_gram66_run0Rows.map Grid.ofRows
private theorem box30327_13_gram66_run0_eq : (box30327_13_gram54_right.bind (run row30327Orientation.signs 32 0xb07660a4769464a260a2b052b7a076a074a0421074a9a4b842a6a2b5b485a485b285a085b2a48254a054805470b3b04364a260a2a9424051b4a04380425021505410b485a4854385b085a0854051504154104085425140515480)) = box30327_13_gram66_run0 := by decide +kernel

private def box30327_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram66_run0.bind (run row30327Orientation.signs 13 0xb07660a4769464a260a2b052b7a076a074a0421074a9a4b842a6))).map Grid.toRows)
private def box30327_13_gram66_run32 : Option (Grid 12) := box30327_13_gram66_run32Rows.map Grid.ofRows
private theorem box30327_13_gram66_run32_eq : (box30327_13_gram66_run0.bind (run row30327Orientation.signs 13 0xb07660a4769464a260a2b052b7a076a074a0421074a9a4b842a6)) = box30327_13_gram66_run32 := by decide +kernel

private theorem box30327_13_gram66_run : box30327_13_gram54_right.bind (run row30327Orientation.signs 45 0xb07660a4769464a260a2b052b7a076a074a0421074a9a4b842a6a2b5b485a485b285a085b2a48254a054805470b3b04364a260a2a9424051b4a04380425021505410b485a4854385b085a0854051504154104085425140515480) = box30327_13_gram66_run32 :=
  run_from_eq row30327Orientation.signs 32 13 0xb07660a4769464a260a2b052b7a076a074a0421074a9a4b842a6a2b5b485a485b285a085b2a48254a054805470b3b04364a260a2a9424051b4a04380425021505410b485a4854385b085a0854051504154104085425140515480 box30327_13_gram66_run0_eq (box30327_13_gram66_run32_eq)

def box30327_13_gram66 : Tree 12 := .close 45 0xb07660a4769464a260a2b052b7a076a074a0421074a9a4b842a6a2b5b485a485b285a085b2a48254a054805470b3b04364a260a2a9424051b4a04380425021505410b485a4854385b085a0854051504154104085425140515480
private theorem box30327_13_gram66_checked : box30327_13_gram66.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram66_run (by decide +kernel)

def box30327_13_gram54 : Tree 12 := .split 0 0x0 0 8 (163640562402261) box30327_13_gram55 box30327_13_gram66
theorem box30327_13_gram54_checked : box30327_13_gram54.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram54_run box30327_13_gram54_left_eq box30327_13_gram54_right_eq box30327_13_gram55_checked box30327_13_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
