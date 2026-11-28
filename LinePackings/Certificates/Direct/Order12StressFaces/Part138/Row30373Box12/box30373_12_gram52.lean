module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.Bounds

/-! # Gram checks for row 30373 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram51_left.bind (run row30373Orientation.signs 3 0x809395839870))).map Grid.toRows)
private def box30373_12_gram52_run0 : Option (Grid 12) := box30373_12_gram52_run0Rows.map Grid.ofRows
private theorem box30373_12_gram52_run0_eq : (box30373_12_gram51_left.bind (run row30373Orientation.signs 3 0x809395839870)) = box30373_12_gram52_run0 := by decide +kernel

private theorem box30373_12_gram52_run : box30373_12_gram51_left.bind (run row30373Orientation.signs 3 0x809395839870) = box30373_12_gram52_run0 :=
  box30373_12_gram52_run0_eq

private def box30373_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram52_run0 0 0 0 5 (119486143036555) false).map Grid.toRows)
private def box30373_12_gram52_left : Option (Grid 12) := box30373_12_gram52_leftRows.map Grid.ofRows
private theorem box30373_12_gram52_left_eq : splitChild? row30373Orientation.signs box30373_12_gram52_run0 0 0 0 5 (119486143036555) false = box30373_12_gram52_left := by decide +kernel

private def box30373_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram52_run0 0 0 0 5 (119486143036555) true).map Grid.toRows)
private def box30373_12_gram52_right : Option (Grid 12) := box30373_12_gram52_rightRows.map Grid.ofRows
private theorem box30373_12_gram52_right_eq : splitChild? row30373Orientation.signs box30373_12_gram52_run0 0 0 0 5 (119486143036555) true = box30373_12_gram52_right := by decide +kernel

private def box30373_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram52_left.bind (run row30373Orientation.signs 32 0x42a7a2b6a372a072a081ba80a2b6a194a98374924392a372a072a0814231ba80a2b6a194a9834392a372a072a0814231ba80a2b6a1944392a972a0724231ba80b097a2b6a072ba80b780b097a2b6a072a081ba80b780b097a2b6a194978398534392a972a0724231ba80b780927095109210b097a2b672858253a081ba80b78091303210b297b097a194a972a081b78092703150b097a2767285a194a98382533152b7803250a397b0977695328597839853705343913190b78071803180825091508150951092108210b0977085978398538053915242519250215095309510))).map Grid.toRows)
private def box30373_12_gram53_run0 : Option (Grid 12) := box30373_12_gram53_run0Rows.map Grid.ofRows
private theorem box30373_12_gram53_run0_eq : (box30373_12_gram52_left.bind (run row30373Orientation.signs 32 0x42a7a2b6a372a072a081ba80a2b6a194a98374924392a372a072a0814231ba80a2b6a194a9834392a372a072a0814231ba80a2b6a1944392a972a0724231ba80b097a2b6a072ba80b780b097a2b6a072a081ba80b780b097a2b6a194978398534392a972a0724231ba80b780927095109210b097a2b672858253a081ba80b78091303210b297b097a194a972a081b78092703150b097a2767285a194a98382533152b7803250a397b0977695328597839853705343913190b78071803180825091508150951092108210b0977085978398538053915242519250215095309510)) = box30373_12_gram53_run0 := by decide +kernel

private def box30373_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram53_run0.bind (run row30373Orientation.signs 32 0x42a7a2b6a372a072a081ba80a2b6a194a98374924392a372a072a0814231ba80a2b6a194a9834392a372a072a0814231ba80a2b6a1944392a972a0724231ba80b097a2b6a072ba80b780b097a2b6a072a081ba80b780b097a2b6a194978398534392a972a0724231ba80b780927095109210b097a2b672858253a081ba80b78091303210b297b097a194a972a081b78092703150b097a2767285a194a9838253))).map Grid.toRows)
private def box30373_12_gram53_run32 : Option (Grid 12) := box30373_12_gram53_run32Rows.map Grid.ofRows
private theorem box30373_12_gram53_run32_eq : (box30373_12_gram53_run0.bind (run row30373Orientation.signs 32 0x42a7a2b6a372a072a081ba80a2b6a194a98374924392a372a072a0814231ba80a2b6a194a9834392a372a072a0814231ba80a2b6a1944392a972a0724231ba80b097a2b6a072ba80b780b097a2b6a072a081ba80b780b097a2b6a194978398534392a972a0724231ba80b780927095109210b097a2b672858253a081ba80b78091303210b297b097a194a972a081b78092703150b097a2767285a194a9838253)) = box30373_12_gram53_run32 := by decide +kernel

private def box30373_12_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram53_run32.bind (run row30373Orientation.signs 32 0x42a7a2b6a372a072a081ba80a2b6a194a98374924392a372a072a0814231ba80a2b6a194a9834392a372a072a0814231ba80a2b6a1944392a972a0724231ba80b097a2b6a072ba80b780b097a2b6a072a081ba80b780b097a2b6a19497839853))).map Grid.toRows)
private def box30373_12_gram53_run64 : Option (Grid 12) := box30373_12_gram53_run64Rows.map Grid.ofRows
private theorem box30373_12_gram53_run64_eq : (box30373_12_gram53_run32.bind (run row30373Orientation.signs 32 0x42a7a2b6a372a072a081ba80a2b6a194a98374924392a372a072a0814231ba80a2b6a194a9834392a372a072a0814231ba80a2b6a1944392a972a0724231ba80b097a2b6a072ba80b780b097a2b6a072a081ba80b780b097a2b6a19497839853)) = box30373_12_gram53_run64 := by decide +kernel

private def box30373_12_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram53_run64.bind (run row30373Orientation.signs 16 0x42a7a2b6a372a072a081ba80a2b6a194a98374924392a372a072a0814231ba80))).map Grid.toRows)
private def box30373_12_gram53_run96 : Option (Grid 12) := box30373_12_gram53_run96Rows.map Grid.ofRows
private theorem box30373_12_gram53_run96_eq : (box30373_12_gram53_run64.bind (run row30373Orientation.signs 16 0x42a7a2b6a372a072a081ba80a2b6a194a98374924392a372a072a0814231ba80)) = box30373_12_gram53_run96 := by decide +kernel

private theorem box30373_12_gram53_run : box30373_12_gram52_left.bind (run row30373Orientation.signs 112 0x42a7a2b6a372a072a081ba80a2b6a194a98374924392a372a072a0814231ba80a2b6a194a9834392a372a072a0814231ba80a2b6a1944392a972a0724231ba80b097a2b6a072ba80b780b097a2b6a072a081ba80b780b097a2b6a194978398534392a972a0724231ba80b780927095109210b097a2b672858253a081ba80b78091303210b297b097a194a972a081b78092703150b097a2767285a194a98382533152b7803250a397b0977695328597839853705343913190b78071803180825091508150951092108210b0977085978398538053915242519250215095309510) = box30373_12_gram53_run96 :=
  run_from_eq row30373Orientation.signs 32 80 0x42a7a2b6a372a072a081ba80a2b6a194a98374924392a372a072a0814231ba80a2b6a194a9834392a372a072a0814231ba80a2b6a1944392a972a0724231ba80b097a2b6a072ba80b780b097a2b6a072a081ba80b780b097a2b6a194978398534392a972a0724231ba80b780927095109210b097a2b672858253a081ba80b78091303210b297b097a194a972a081b78092703150b097a2767285a194a98382533152b7803250a397b0977695328597839853705343913190b78071803180825091508150951092108210b0977085978398538053915242519250215095309510 box30373_12_gram53_run0_eq (run_from_eq row30373Orientation.signs 32 48 0x42a7a2b6a372a072a081ba80a2b6a194a98374924392a372a072a0814231ba80a2b6a194a9834392a372a072a0814231ba80a2b6a1944392a972a0724231ba80b097a2b6a072ba80b780b097a2b6a072a081ba80b780b097a2b6a194978398534392a972a0724231ba80b780927095109210b097a2b672858253a081ba80b78091303210b297b097a194a972a081b78092703150b097a2767285a194a9838253 box30373_12_gram53_run32_eq (run_from_eq row30373Orientation.signs 32 16 0x42a7a2b6a372a072a081ba80a2b6a194a98374924392a372a072a0814231ba80a2b6a194a9834392a372a072a0814231ba80a2b6a1944392a972a0724231ba80b097a2b6a072ba80b780b097a2b6a072a081ba80b780b097a2b6a19497839853 box30373_12_gram53_run64_eq (box30373_12_gram53_run96_eq)))

private def box30373_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram53_run96 0 0 0 9 (178078725948002) false).map Grid.toRows)
private def box30373_12_gram53_left : Option (Grid 12) := box30373_12_gram53_leftRows.map Grid.ofRows
private theorem box30373_12_gram53_left_eq : splitChild? row30373Orientation.signs box30373_12_gram53_run96 0 0 0 9 (178078725948002) false = box30373_12_gram53_left := by decide +kernel

private def box30373_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram53_run96 0 0 0 9 (178078725948002) true).map Grid.toRows)
private def box30373_12_gram53_right : Option (Grid 12) := box30373_12_gram53_rightRows.map Grid.ofRows
private theorem box30373_12_gram53_right_eq : splitChild? row30373Orientation.signs box30373_12_gram53_run96 0 0 0 9 (178078725948002) true = box30373_12_gram53_right := by decide +kernel

private def box30373_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram53_left.bind (run row30373Orientation.signs 23 0xa972a942921042a721a74297a2b6a19497839853715374a27492a972a942a13242313190ba809530913095109210))).map Grid.toRows)
private def box30373_12_gram54_run0 : Option (Grid 12) := box30373_12_gram54_run0Rows.map Grid.ofRows
private theorem box30373_12_gram54_run0_eq : (box30373_12_gram53_left.bind (run row30373Orientation.signs 23 0xa972a942921042a721a74297a2b6a19497839853715374a27492a972a942a13242313190ba809530913095109210)) = box30373_12_gram54_run0 := by decide +kernel

private theorem box30373_12_gram54_run : box30373_12_gram53_left.bind (run row30373Orientation.signs 23 0xa972a942921042a721a74297a2b6a19497839853715374a27492a972a942a13242313190ba809530913095109210) = box30373_12_gram54_run0 :=
  box30373_12_gram54_run0_eq

def box30373_12_gram54 : Tree 12 := .close 23 0xa972a942921042a721a74297a2b6a19497839853715374a27492a972a942a13242313190ba809530913095109210
private theorem box30373_12_gram54_checked : box30373_12_gram54.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram54_run (by decide +kernel)

private def box30373_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram53_right.bind (run row30373Orientation.signs 32 0xa94292a1a251a941a531a180a870921042a721a7a5974297a097a2b68175a194709480934093978398537153215374a2a5927492a972a372a072a942a1324391409142313190ba8092709530913095109210))).map Grid.toRows)
private def box30373_12_gram55_run0 : Option (Grid 12) := box30373_12_gram55_run0Rows.map Grid.ofRows
private theorem box30373_12_gram55_run0_eq : (box30373_12_gram53_right.bind (run row30373Orientation.signs 32 0xa94292a1a251a941a531a180a870921042a721a7a5974297a097a2b68175a194709480934093978398537153215374a2a5927492a972a372a072a942a1324391409142313190ba8092709530913095109210)) = box30373_12_gram55_run0 := by decide +kernel

private def box30373_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram55_run0.bind (run row30373Orientation.signs 9 0xa94292a1a251a941a531a180a870921042a7))).map Grid.toRows)
private def box30373_12_gram55_run32 : Option (Grid 12) := box30373_12_gram55_run32Rows.map Grid.ofRows
private theorem box30373_12_gram55_run32_eq : (box30373_12_gram55_run0.bind (run row30373Orientation.signs 9 0xa94292a1a251a941a531a180a870921042a7)) = box30373_12_gram55_run32 := by decide +kernel

private theorem box30373_12_gram55_run : box30373_12_gram53_right.bind (run row30373Orientation.signs 41 0xa94292a1a251a941a531a180a870921042a721a7a5974297a097a2b68175a194709480934093978398537153215374a2a5927492a972a372a072a942a1324391409142313190ba8092709530913095109210) = box30373_12_gram55_run32 :=
  run_from_eq row30373Orientation.signs 32 9 0xa94292a1a251a941a531a180a870921042a721a7a5974297a097a2b68175a194709480934093978398537153215374a2a5927492a972a372a072a942a1324391409142313190ba8092709530913095109210 box30373_12_gram55_run0_eq (box30373_12_gram55_run32_eq)

def box30373_12_gram55 : Tree 12 := .close 41 0xa94292a1a251a941a531a180a870921042a721a7a5974297a097a2b68175a194709480934093978398537153215374a2a5927492a972a372a072a942a1324391409142313190ba8092709530913095109210
private theorem box30373_12_gram55_checked : box30373_12_gram55.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram55_run (by decide +kernel)

def box30373_12_gram53 : Tree 12 := .split 112 0x42a7a2b6a372a072a081ba80a2b6a194a98374924392a372a072a0814231ba80a2b6a194a9834392a372a072a0814231ba80a2b6a1944392a972a0724231ba80b097a2b6a072ba80b780b097a2b6a072a081ba80b780b097a2b6a194978398534392a972a0724231ba80b780927095109210b097a2b672858253a081ba80b78091303210b297b097a194a972a081b78092703150b097a2767285a194a98382533152b7803250a397b0977695328597839853705343913190b78071803180825091508150951092108210b0977085978398538053915242519250215095309510 0 9 (178078725948002) box30373_12_gram54 box30373_12_gram55
private theorem box30373_12_gram53_checked : box30373_12_gram53.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram53_run box30373_12_gram53_left_eq box30373_12_gram53_right_eq box30373_12_gram54_checked box30373_12_gram55_checked

private def box30373_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram52_right.bind (run row30373Orientation.signs 13 0xa972917292708270712092108210a27697839853705321509530))).map Grid.toRows)
private def box30373_12_gram56_run0 : Option (Grid 12) := box30373_12_gram56_run0Rows.map Grid.ofRows
private theorem box30373_12_gram56_run0_eq : (box30373_12_gram52_right.bind (run row30373Orientation.signs 13 0xa972917292708270712092108210a27697839853705321509530)) = box30373_12_gram56_run0 := by decide +kernel

private theorem box30373_12_gram56_run : box30373_12_gram52_right.bind (run row30373Orientation.signs 13 0xa972917292708270712092108210a27697839853705321509530) = box30373_12_gram56_run0 :=
  box30373_12_gram56_run0_eq

private def box30373_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram56_run0 0 0 0 9 (178078725948002) false).map Grid.toRows)
private def box30373_12_gram56_left : Option (Grid 12) := box30373_12_gram56_leftRows.map Grid.ofRows
private theorem box30373_12_gram56_left_eq : splitChild? row30373Orientation.signs box30373_12_gram56_run0 0 0 0 9 (178078725948002) false = box30373_12_gram56_left := by decide +kernel

private def box30373_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram56_run0 0 0 0 9 (178078725948002) true).map Grid.toRows)
private def box30373_12_gram56_right : Option (Grid 12) := box30373_12_gram56_rightRows.map Grid.ofRows
private theorem box30373_12_gram56_right_eq : splitChild? row30373Orientation.signs box30373_12_gram56_run0 0 0 0 9 (178078725948002) true = box30373_12_gram56_right := by decide +kernel

private def box30373_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram56_left.bind (run row30373Orientation.signs 32 0xa072a051a580a870a520a120a2b6b2a67285a194a972a072ba6282a1a281a081ba70a870a120b297a2b6a194a972a072a081ba70a2b6a194a972a072ba70a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b67285a081ba80b7808250b297b097a194a972a081b780827092108210b097a097a2767695a194809370939783985391509530))).map Grid.toRows)
private def box30373_12_gram57_run0 : Option (Grid 12) := box30373_12_gram57_run0Rows.map Grid.ofRows
private theorem box30373_12_gram57_run0_eq : (box30373_12_gram56_left.bind (run row30373Orientation.signs 32 0xa072a051a580a870a520a120a2b6b2a67285a194a972a072ba6282a1a281a081ba70a870a120b297a2b6a194a972a072a081ba70a2b6a194a972a072ba70a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b67285a081ba80b7808250b297b097a194a972a081b780827092108210b097a097a2767695a194809370939783985391509530)) = box30373_12_gram57_run0 := by decide +kernel

private def box30373_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram57_run0.bind (run row30373Orientation.signs 32 0xa072a051a580a870a520a120a2b6b2a67285a194a972a072ba6282a1a281a081ba70a870a120b297a2b6a194a972a072a081ba70a2b6a194a972a072ba70a2b6a072ba80b780a2b6a072ba80))).map Grid.toRows)
private def box30373_12_gram57_run32 : Option (Grid 12) := box30373_12_gram57_run32Rows.map Grid.ofRows
private theorem box30373_12_gram57_run32_eq : (box30373_12_gram57_run0.bind (run row30373Orientation.signs 32 0xa072a051a580a870a520a120a2b6b2a67285a194a972a072ba6282a1a281a081ba70a870a120b297a2b6a194a972a072a081ba70a2b6a194a972a072ba70a2b6a072ba80b780a2b6a072ba80)) = box30373_12_gram57_run32 := by decide +kernel

private def box30373_12_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram57_run32.bind (run row30373Orientation.signs 6 0xa072a051a580a870a520a120))).map Grid.toRows)
private def box30373_12_gram57_run64 : Option (Grid 12) := box30373_12_gram57_run64Rows.map Grid.ofRows
private theorem box30373_12_gram57_run64_eq : (box30373_12_gram57_run32.bind (run row30373Orientation.signs 6 0xa072a051a580a870a520a120)) = box30373_12_gram57_run64 := by decide +kernel

private theorem box30373_12_gram57_run : box30373_12_gram56_left.bind (run row30373Orientation.signs 70 0xa072a051a580a870a520a120a2b6b2a67285a194a972a072ba6282a1a281a081ba70a870a120b297a2b6a194a972a072a081ba70a2b6a194a972a072ba70a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b67285a081ba80b7808250b297b097a194a972a081b780827092108210b097a097a2767695a194809370939783985391509530) = box30373_12_gram57_run64 :=
  run_from_eq row30373Orientation.signs 32 38 0xa072a051a580a870a520a120a2b6b2a67285a194a972a072ba6282a1a281a081ba70a870a120b297a2b6a194a972a072a081ba70a2b6a194a972a072ba70a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b67285a081ba80b7808250b297b097a194a972a081b780827092108210b097a097a2767695a194809370939783985391509530 box30373_12_gram57_run0_eq (run_from_eq row30373Orientation.signs 32 6 0xa072a051a580a870a520a120a2b6b2a67285a194a972a072ba6282a1a281a081ba70a870a120b297a2b6a194a972a072a081ba70a2b6a194a972a072ba70a2b6a072ba80b780a2b6a072ba80 box30373_12_gram57_run32_eq (box30373_12_gram57_run64_eq))

def box30373_12_gram57 : Tree 12 := .close 70 0xa072a051a580a870a520a120a2b6b2a67285a194a972a072ba6282a1a281a081ba70a870a120b297a2b6a194a972a072a081ba70a2b6a194a972a072ba70a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b67285a081ba80b7808250b297b097a194a972a081b780827092108210b097a097a2767695a194809370939783985391509530
private theorem box30373_12_gram57_checked : box30373_12_gram57.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram57_run (by decide +kernel)

private def box30373_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram56_right.bind (run row30373Orientation.signs 29 0xa2b6a972ba80b780b097a2b64390ba80b780b297b097b780b097a081b78092104210b097a097a194b19340939783985340914390319091509510))).map Grid.toRows)
private def box30373_12_gram58_run0 : Option (Grid 12) := box30373_12_gram58_run0Rows.map Grid.ofRows
private theorem box30373_12_gram58_run0_eq : (box30373_12_gram56_right.bind (run row30373Orientation.signs 29 0xa2b6a972ba80b780b097a2b64390ba80b780b297b097b780b097a081b78092104210b097a097a194b19340939783985340914390319091509510)) = box30373_12_gram58_run0 := by decide +kernel

private theorem box30373_12_gram58_run : box30373_12_gram56_right.bind (run row30373Orientation.signs 29 0xa2b6a972ba80b780b097a2b64390ba80b780b297b097b780b097a081b78092104210b097a097a194b19340939783985340914390319091509510) = box30373_12_gram58_run0 :=
  box30373_12_gram58_run0_eq

private def box30373_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram58_run0 0 0 0 5 (127707625400597) false).map Grid.toRows)
private def box30373_12_gram58_left : Option (Grid 12) := box30373_12_gram58_leftRows.map Grid.ofRows
private theorem box30373_12_gram58_left_eq : splitChild? row30373Orientation.signs box30373_12_gram58_run0 0 0 0 5 (127707625400597) false = box30373_12_gram58_left := by decide +kernel

private def box30373_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram58_run0 0 0 0 5 (127707625400597) true).map Grid.toRows)
private def box30373_12_gram58_right : Option (Grid 12) := box30373_12_gram58_rightRows.map Grid.ofRows
private theorem box30373_12_gram58_right_eq : splitChild? row30373Orientation.signs box30373_12_gram58_run0 0 0 0 5 (127707625400597) true = box30373_12_gram58_right := by decide +kernel

private def box30373_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram58_left.bind (run row30373Orientation.signs 32 0xa821a870a120a2b6b2a6a194a972a072ba62a281a081ba70a120b297a2b6a194a972a072a081ba70a120b097a2b6a072ba80b780ba70b097a2b6a072ba80b780a2b6a072a081ba80b097a2b67285a194a972a072a081ba80b7808250815092108210b097a0977285a194809397839853a08182509150815021509510))).map Grid.toRows)
private def box30373_12_gram59_run0 : Option (Grid 12) := box30373_12_gram59_run0Rows.map Grid.ofRows
private theorem box30373_12_gram59_run0_eq : (box30373_12_gram58_left.bind (run row30373Orientation.signs 32 0xa821a870a120a2b6b2a6a194a972a072ba62a281a081ba70a120b297a2b6a194a972a072a081ba70a120b097a2b6a072ba80b780ba70b097a2b6a072ba80b780a2b6a072a081ba80b097a2b67285a194a972a072a081ba80b7808250815092108210b097a0977285a194809397839853a08182509150815021509510)) = box30373_12_gram59_run0 := by decide +kernel

private def box30373_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram59_run0.bind (run row30373Orientation.signs 30 0xa821a870a120a2b6b2a6a194a972a072ba62a281a081ba70a120b297a2b6a194a972a072a081ba70a120b097a2b6a072ba80b780ba70b097a2b6a072))).map Grid.toRows)
private def box30373_12_gram59_run32 : Option (Grid 12) := box30373_12_gram59_run32Rows.map Grid.ofRows
private theorem box30373_12_gram59_run32_eq : (box30373_12_gram59_run0.bind (run row30373Orientation.signs 30 0xa821a870a120a2b6b2a6a194a972a072ba62a281a081ba70a120b297a2b6a194a972a072a081ba70a120b097a2b6a072ba80b780ba70b097a2b6a072)) = box30373_12_gram59_run32 := by decide +kernel

private theorem box30373_12_gram59_run : box30373_12_gram58_left.bind (run row30373Orientation.signs 62 0xa821a870a120a2b6b2a6a194a972a072ba62a281a081ba70a120b297a2b6a194a972a072a081ba70a120b097a2b6a072ba80b780ba70b097a2b6a072ba80b780a2b6a072a081ba80b097a2b67285a194a972a072a081ba80b7808250815092108210b097a0977285a194809397839853a08182509150815021509510) = box30373_12_gram59_run32 :=
  run_from_eq row30373Orientation.signs 32 30 0xa821a870a120a2b6b2a6a194a972a072ba62a281a081ba70a120b297a2b6a194a972a072a081ba70a120b097a2b6a072ba80b780ba70b097a2b6a072ba80b780a2b6a072a081ba80b097a2b67285a194a972a072a081ba80b7808250815092108210b097a0977285a194809397839853a08182509150815021509510 box30373_12_gram59_run0_eq (box30373_12_gram59_run32_eq)

def box30373_12_gram59 : Tree 12 := .close 62 0xa821a870a120a2b6b2a6a194a972a072ba62a281a081ba70a120b297a2b6a194a972a072a081ba70a120b097a2b6a072ba80b780ba70b097a2b6a072ba80b780a2b6a072a081ba80b097a2b67285a194a972a072a081ba80b7808250815092108210b097a0977285a194809397839853a08182509150815021509510
private theorem box30373_12_gram59_checked : box30373_12_gram59.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram59_run (by decide +kernel)

private def box30373_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram58_right.bind (run row30373Orientation.signs 32 0x74a2423174b942a7a2b6439572857492b4315431b780b180ba70541092108210b398b397b097a097728540939783985382538153805370534392b1724091423132509150315021509530))).map Grid.toRows)
private def box30373_12_gram60_run0 : Option (Grid 12) := box30373_12_gram60_run0Rows.map Grid.ofRows
private theorem box30373_12_gram60_run0_eq : (box30373_12_gram58_right.bind (run row30373Orientation.signs 32 0x74a2423174b942a7a2b6439572857492b4315431b780b180ba70541092108210b398b397b097a097728540939783985382538153805370534392b1724091423132509150315021509530)) = box30373_12_gram60_run0 := by decide +kernel

private def box30373_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram60_run0.bind (run row30373Orientation.signs 5 0x74a2423174b942a7a2b6))).map Grid.toRows)
private def box30373_12_gram60_run32 : Option (Grid 12) := box30373_12_gram60_run32Rows.map Grid.ofRows
private theorem box30373_12_gram60_run32_eq : (box30373_12_gram60_run0.bind (run row30373Orientation.signs 5 0x74a2423174b942a7a2b6)) = box30373_12_gram60_run32 := by decide +kernel

private theorem box30373_12_gram60_run : box30373_12_gram58_right.bind (run row30373Orientation.signs 37 0x74a2423174b942a7a2b6439572857492b4315431b780b180ba70541092108210b398b397b097a097728540939783985382538153805370534392b1724091423132509150315021509530) = box30373_12_gram60_run32 :=
  run_from_eq row30373Orientation.signs 32 5 0x74a2423174b942a7a2b6439572857492b4315431b780b180ba70541092108210b398b397b097a097728540939783985382538153805370534392b1724091423132509150315021509530 box30373_12_gram60_run0_eq (box30373_12_gram60_run32_eq)

def box30373_12_gram60 : Tree 12 := .close 37 0x74a2423174b942a7a2b6439572857492b4315431b780b180ba70541092108210b398b397b097a097728540939783985382538153805370534392b1724091423132509150315021509530
private theorem box30373_12_gram60_checked : box30373_12_gram60.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram60_run (by decide +kernel)

def box30373_12_gram58 : Tree 12 := .split 29 0xa2b6a972ba80b780b097a2b64390ba80b780b297b097b780b097a081b78092104210b097a097a194b19340939783985340914390319091509510 0 5 (127707625400597) box30373_12_gram59 box30373_12_gram60
private theorem box30373_12_gram58_checked : box30373_12_gram58.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram56_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram58_run box30373_12_gram58_left_eq box30373_12_gram58_right_eq box30373_12_gram59_checked box30373_12_gram60_checked

def box30373_12_gram56 : Tree 12 := .split 13 0xa972917292708270712092108210a27697839853705321509530 0 9 (178078725948002) box30373_12_gram57 box30373_12_gram58
private theorem box30373_12_gram56_checked : box30373_12_gram56.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram56_run box30373_12_gram56_left_eq box30373_12_gram56_right_eq box30373_12_gram57_checked box30373_12_gram58_checked

def box30373_12_gram52 : Tree 12 := .split 3 0x809395839870 0 5 (119486143036555) box30373_12_gram53 box30373_12_gram56
theorem box30373_12_gram52_checked : box30373_12_gram52.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram52_run box30373_12_gram52_left_eq box30373_12_gram52_right_eq box30373_12_gram53_checked box30373_12_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
