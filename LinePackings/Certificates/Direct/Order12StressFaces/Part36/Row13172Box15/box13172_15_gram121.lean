module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds

/-! # Gram checks for row 13172 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram17_right.bind (run row13172Orientation.signs 2 0x703232a7))).map Grid.toRows)
private def box13172_15_gram121_run0 : Option (Grid 12) := box13172_15_gram121_run0Rows.map Grid.ofRows
private theorem box13172_15_gram121_run0_eq : (box13172_15_gram17_right.bind (run row13172Orientation.signs 2 0x703232a7)) = box13172_15_gram121_run0 := by decide +kernel

private theorem box13172_15_gram121_run : box13172_15_gram17_right.bind (run row13172Orientation.signs 2 0x703232a7) = box13172_15_gram121_run0 :=
  box13172_15_gram121_run0_eq

private def box13172_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram121_run0 0 0 3 4 (69048030171079) false).map Grid.toRows)
private def box13172_15_gram121_left : Option (Grid 12) := box13172_15_gram121_leftRows.map Grid.ofRows
private theorem box13172_15_gram121_left_eq : splitChild? row13172Orientation.signs box13172_15_gram121_run0 0 0 3 4 (69048030171079) false = box13172_15_gram121_left := by decide +kernel

private def box13172_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram121_run0 0 0 3 4 (69048030171079) true).map Grid.toRows)
private def box13172_15_gram121_right : Option (Grid 12) := box13172_15_gram121_rightRows.map Grid.ofRows
private theorem box13172_15_gram121_right_eq : splitChild? row13172Orientation.signs box13172_15_gram121_run0 0 0 3 4 (69048030171079) true = box13172_15_gram121_right := by decide +kernel

private def box13172_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram121_left.bind (run row13172Orientation.signs 11 0x30a1a031a073a072a2312170213021a3a27370434071))).map Grid.toRows)
private def box13172_15_gram122_run0 : Option (Grid 12) := box13172_15_gram122_run0Rows.map Grid.ofRows
private theorem box13172_15_gram122_run0_eq : (box13172_15_gram121_left.bind (run row13172Orientation.signs 11 0x30a1a031a073a072a2312170213021a3a27370434071)) = box13172_15_gram122_run0 := by decide +kernel

private theorem box13172_15_gram122_run : box13172_15_gram121_left.bind (run row13172Orientation.signs 11 0x30a1a031a073a072a2312170213021a3a27370434071) = box13172_15_gram122_run0 :=
  box13172_15_gram122_run0_eq

def box13172_15_gram122 : Tree 12 := .close 11 0x30a1a031a073a072a2312170213021a3a27370434071
private theorem box13172_15_gram122_checked : box13172_15_gram122.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram121_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram122_run (by decide +kernel)

private def box13172_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram121_right.bind (run row13172Orientation.signs 22 0x21a3a273321021a3a2732130321021a3a2732130321021a3a273321021a3a273321021a3a273a04140312130))).map Grid.toRows)
private def box13172_15_gram123_run0 : Option (Grid 12) := box13172_15_gram123_run0Rows.map Grid.ofRows
private theorem box13172_15_gram123_run0_eq : (box13172_15_gram121_right.bind (run row13172Orientation.signs 22 0x21a3a273321021a3a2732130321021a3a2732130321021a3a273321021a3a273321021a3a273a04140312130)) = box13172_15_gram123_run0 := by decide +kernel

private theorem box13172_15_gram123_run : box13172_15_gram121_right.bind (run row13172Orientation.signs 22 0x21a3a273321021a3a2732130321021a3a2732130321021a3a273321021a3a273321021a3a273a04140312130) = box13172_15_gram123_run0 :=
  box13172_15_gram123_run0_eq

private def box13172_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram123_run0 0 0 3 10 (-69419402399063) false).map Grid.toRows)
private def box13172_15_gram123_left : Option (Grid 12) := box13172_15_gram123_leftRows.map Grid.ofRows
private theorem box13172_15_gram123_left_eq : splitChild? row13172Orientation.signs box13172_15_gram123_run0 0 0 3 10 (-69419402399063) false = box13172_15_gram123_left := by decide +kernel

private def box13172_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram123_run0 0 0 3 10 (-69419402399063) true).map Grid.toRows)
private def box13172_15_gram123_right : Option (Grid 12) := box13172_15_gram123_rightRows.map Grid.ofRows
private theorem box13172_15_gram123_right_eq : splitChild? row13172Orientation.signs box13172_15_gram123_run0 0 0 3 10 (-69419402399063) true = box13172_15_gram123_right := by decide +kernel

private def box13172_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram123_left.bind (run row13172Orientation.signs 1 0xa031))).map Grid.toRows)
private def box13172_15_gram124_run0 : Option (Grid 12) := box13172_15_gram124_run0Rows.map Grid.ofRows
private theorem box13172_15_gram124_run0_eq : (box13172_15_gram123_left.bind (run row13172Orientation.signs 1 0xa031)) = box13172_15_gram124_run0 := by decide +kernel

private theorem box13172_15_gram124_run : box13172_15_gram123_left.bind (run row13172Orientation.signs 1 0xa031) = box13172_15_gram124_run0 :=
  box13172_15_gram124_run0_eq

private def box13172_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram124_run0 0 0 3 4 (88633859279817) false).map Grid.toRows)
private def box13172_15_gram124_left : Option (Grid 12) := box13172_15_gram124_leftRows.map Grid.ofRows
private theorem box13172_15_gram124_left_eq : splitChild? row13172Orientation.signs box13172_15_gram124_run0 0 0 3 4 (88633859279817) false = box13172_15_gram124_left := by decide +kernel

private def box13172_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram124_run0 0 0 3 4 (88633859279817) true).map Grid.toRows)
private def box13172_15_gram124_right : Option (Grid 12) := box13172_15_gram124_rightRows.map Grid.ofRows
private theorem box13172_15_gram124_right_eq : splitChild? row13172Orientation.signs box13172_15_gram124_run0 0 0 3 4 (88633859279817) true = box13172_15_gram124_right := by decide +kernel

private def box13172_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram124_left.bind (run row13172Orientation.signs 4 0xa073a04370434031))).map Grid.toRows)
private def box13172_15_gram125_run0 : Option (Grid 12) := box13172_15_gram125_run0Rows.map Grid.ofRows
private theorem box13172_15_gram125_run0_eq : (box13172_15_gram124_left.bind (run row13172Orientation.signs 4 0xa073a04370434031)) = box13172_15_gram125_run0 := by decide +kernel

private theorem box13172_15_gram125_run : box13172_15_gram124_left.bind (run row13172Orientation.signs 4 0xa073a04370434031) = box13172_15_gram125_run0 :=
  box13172_15_gram125_run0_eq

def box13172_15_gram125 : Tree 12 := .close 4 0xa073a04370434031
private theorem box13172_15_gram125_checked : box13172_15_gram125.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram124_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram125_run (by decide +kernel)

private def box13172_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram124_right.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_15_gram126_run0 : Option (Grid 12) := box13172_15_gram126_run0Rows.map Grid.ofRows
private theorem box13172_15_gram126_run0_eq : (box13172_15_gram124_right.bind (run row13172Orientation.signs 1 0x4031)) = box13172_15_gram126_run0 := by decide +kernel

private theorem box13172_15_gram126_run : box13172_15_gram124_right.bind (run row13172Orientation.signs 1 0x4031) = box13172_15_gram126_run0 :=
  box13172_15_gram126_run0_eq

private def box13172_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram126_run0 0 0 3 10 (-79439363488376) false).map Grid.toRows)
private def box13172_15_gram126_left : Option (Grid 12) := box13172_15_gram126_leftRows.map Grid.ofRows
private theorem box13172_15_gram126_left_eq : splitChild? row13172Orientation.signs box13172_15_gram126_run0 0 0 3 10 (-79439363488376) false = box13172_15_gram126_left := by decide +kernel

private def box13172_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram126_run0 0 0 3 10 (-79439363488376) true).map Grid.toRows)
private def box13172_15_gram126_right : Option (Grid 12) := box13172_15_gram126_rightRows.map Grid.ofRows
private theorem box13172_15_gram126_right_eq : splitChild? row13172Orientation.signs box13172_15_gram126_run0 0 0 3 10 (-79439363488376) true = box13172_15_gram126_right := by decide +kernel

private def box13172_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram126_left.bind (run row13172Orientation.signs 3 0x71a321a3a031))).map Grid.toRows)
private def box13172_15_gram127_run0 : Option (Grid 12) := box13172_15_gram127_run0Rows.map Grid.ofRows
private theorem box13172_15_gram127_run0_eq : (box13172_15_gram126_left.bind (run row13172Orientation.signs 3 0x71a321a3a031)) = box13172_15_gram127_run0 := by decide +kernel

private theorem box13172_15_gram127_run : box13172_15_gram126_left.bind (run row13172Orientation.signs 3 0x71a321a3a031) = box13172_15_gram127_run0 :=
  box13172_15_gram127_run0_eq

private def box13172_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram127_run0 0 0 3 4 (98426773834186) false).map Grid.toRows)
private def box13172_15_gram127_left : Option (Grid 12) := box13172_15_gram127_leftRows.map Grid.ofRows
private theorem box13172_15_gram127_left_eq : splitChild? row13172Orientation.signs box13172_15_gram127_run0 0 0 3 4 (98426773834186) false = box13172_15_gram127_left := by decide +kernel

private def box13172_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram127_run0 0 0 3 4 (98426773834186) true).map Grid.toRows)
private def box13172_15_gram127_right : Option (Grid 12) := box13172_15_gram127_rightRows.map Grid.ofRows
private theorem box13172_15_gram127_right_eq : splitChild? row13172Orientation.signs box13172_15_gram127_run0 0 0 3 4 (98426773834186) true = box13172_15_gram127_right := by decide +kernel

private def box13172_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram127_left.bind (run row13172Orientation.signs 4 0xa073a04370434031))).map Grid.toRows)
private def box13172_15_gram128_run0 : Option (Grid 12) := box13172_15_gram128_run0Rows.map Grid.ofRows
private theorem box13172_15_gram128_run0_eq : (box13172_15_gram127_left.bind (run row13172Orientation.signs 4 0xa073a04370434031)) = box13172_15_gram128_run0 := by decide +kernel

private theorem box13172_15_gram128_run : box13172_15_gram127_left.bind (run row13172Orientation.signs 4 0xa073a04370434031) = box13172_15_gram128_run0 :=
  box13172_15_gram128_run0_eq

def box13172_15_gram128 : Tree 12 := .close 4 0xa073a04370434031
private theorem box13172_15_gram128_checked : box13172_15_gram128.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram127_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram128_run (by decide +kernel)

private def box13172_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram127_right.bind (run row13172Orientation.signs 32 0xb1a7b74021303210b0a8a8b321a3a873a273b341b3a7b1a7b74087403210b0a421a3a273a073704343104031431040314310b04242314031213043104210321021a3a273403121304310321021a3a273403121303210))).map Grid.toRows)
private def box13172_15_gram129_run0 : Option (Grid 12) := box13172_15_gram129_run0Rows.map Grid.ofRows
private theorem box13172_15_gram129_run0_eq : (box13172_15_gram127_right.bind (run row13172Orientation.signs 32 0xb1a7b74021303210b0a8a8b321a3a873a273b341b3a7b1a7b74087403210b0a421a3a273a073704343104031431040314310b04242314031213043104210321021a3a273403121304310321021a3a273403121303210)) = box13172_15_gram129_run0 := by decide +kernel

private def box13172_15_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram129_run0.bind (run row13172Orientation.signs 11 0xb1a7b74021303210b0a8a8b321a3a873a273b341b3a7))).map Grid.toRows)
private def box13172_15_gram129_run32 : Option (Grid 12) := box13172_15_gram129_run32Rows.map Grid.ofRows
private theorem box13172_15_gram129_run32_eq : (box13172_15_gram129_run0.bind (run row13172Orientation.signs 11 0xb1a7b74021303210b0a8a8b321a3a873a273b341b3a7)) = box13172_15_gram129_run32 := by decide +kernel

private theorem box13172_15_gram129_run : box13172_15_gram127_right.bind (run row13172Orientation.signs 43 0xb1a7b74021303210b0a8a8b321a3a873a273b341b3a7b1a7b74087403210b0a421a3a273a073704343104031431040314310b04242314031213043104210321021a3a273403121304310321021a3a273403121303210) = box13172_15_gram129_run32 :=
  run_from_eq row13172Orientation.signs 32 11 0xb1a7b74021303210b0a8a8b321a3a873a273b341b3a7b1a7b74087403210b0a421a3a273a073704343104031431040314310b04242314031213043104210321021a3a273403121304310321021a3a273403121303210 box13172_15_gram129_run0_eq (box13172_15_gram129_run32_eq)

private def box13172_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram129_run32 0 0 3 10 (-84449344033032) false).map Grid.toRows)
private def box13172_15_gram129_left : Option (Grid 12) := box13172_15_gram129_leftRows.map Grid.ofRows
private theorem box13172_15_gram129_left_eq : splitChild? row13172Orientation.signs box13172_15_gram129_run32 0 0 3 10 (-84449344033032) false = box13172_15_gram129_left := by decide +kernel

private def box13172_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_15_gram129_run32 0 0 3 10 (-84449344033032) true).map Grid.toRows)
private def box13172_15_gram129_right : Option (Grid 12) := box13172_15_gram129_rightRows.map Grid.ofRows
private theorem box13172_15_gram129_right_eq : splitChild? row13172Orientation.signs box13172_15_gram129_run32 0 0 3 10 (-84449344033032) true = box13172_15_gram129_right := by decide +kernel

private def box13172_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram129_left.bind (run row13172Orientation.signs 32 0x312032a621a3a23163a021303210a296a9b321a360a3a07392437032a2312130321063b993b8b3a7a296a9b321a39243b741b341423163a0b1402130321093b8b3a7a296a9b321a3a2739243b0436072b3414231b740a23021304210321093b8b0a8b3a7b1a7b0a4a8b371a321a370a3b341a03121303210))).map Grid.toRows)
private def box13172_15_gram130_run0 : Option (Grid 12) := box13172_15_gram130_run0Rows.map Grid.ofRows
private theorem box13172_15_gram130_run0_eq : (box13172_15_gram129_left.bind (run row13172Orientation.signs 32 0x312032a621a3a23163a021303210a296a9b321a360a3a07392437032a2312130321063b993b8b3a7a296a9b321a39243b741b341423163a0b1402130321093b8b3a7a296a9b321a3a2739243b0436072b3414231b740a23021304210321093b8b0a8b3a7b1a7b0a4a8b371a321a370a3b341a03121303210)) = box13172_15_gram130_run0 := by decide +kernel

private def box13172_15_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram130_run0.bind (run row13172Orientation.signs 28 0x312032a621a3a23163a021303210a296a9b321a360a3a07392437032a2312130321063b993b8b3a7a296a9b321a39243b741b341423163a0))).map Grid.toRows)
private def box13172_15_gram130_run32 : Option (Grid 12) := box13172_15_gram130_run32Rows.map Grid.ofRows
private theorem box13172_15_gram130_run32_eq : (box13172_15_gram130_run0.bind (run row13172Orientation.signs 28 0x312032a621a3a23163a021303210a296a9b321a360a3a07392437032a2312130321063b993b8b3a7a296a9b321a39243b741b341423163a0)) = box13172_15_gram130_run32 := by decide +kernel

private theorem box13172_15_gram130_run : box13172_15_gram129_left.bind (run row13172Orientation.signs 60 0x312032a621a3a23163a021303210a296a9b321a360a3a07392437032a2312130321063b993b8b3a7a296a9b321a39243b741b341423163a0b1402130321093b8b3a7a296a9b321a3a2739243b0436072b3414231b740a23021304210321093b8b0a8b3a7b1a7b0a4a8b371a321a370a3b341a03121303210) = box13172_15_gram130_run32 :=
  run_from_eq row13172Orientation.signs 32 28 0x312032a621a3a23163a021303210a296a9b321a360a3a07392437032a2312130321063b993b8b3a7a296a9b321a39243b741b341423163a0b1402130321093b8b3a7a296a9b321a3a2739243b0436072b3414231b740a23021304210321093b8b0a8b3a7b1a7b0a4a8b371a321a370a3b341a03121303210 box13172_15_gram130_run0_eq (box13172_15_gram130_run32_eq)

def box13172_15_gram130 : Tree 12 := .close 60 0x312032a621a3a23163a021303210a296a9b321a360a3a07392437032a2312130321063b993b8b3a7a296a9b321a39243b741b341423163a0b1402130321093b8b3a7a296a9b321a3a2739243b0436072b3414231b740a23021304210321093b8b0a8b3a7b1a7b0a4a8b371a321a370a3b341a03121303210
private theorem box13172_15_gram130_checked : box13172_15_gram130.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram129_left = true :=
  Tree.checkToFrom_close_eq box13172_15_gram130_run (by decide +kernel)

private def box13172_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram129_right.bind (run row13172Orientation.signs 4 0xa320a273a0433210))).map Grid.toRows)
private def box13172_15_gram131_run0 : Option (Grid 12) := box13172_15_gram131_run0Rows.map Grid.ofRows
private theorem box13172_15_gram131_run0_eq : (box13172_15_gram129_right.bind (run row13172Orientation.signs 4 0xa320a273a0433210)) = box13172_15_gram131_run0 := by decide +kernel

private theorem box13172_15_gram131_run : box13172_15_gram129_right.bind (run row13172Orientation.signs 4 0xa320a273a0433210) = box13172_15_gram131_run0 :=
  box13172_15_gram131_run0_eq

def box13172_15_gram131 : Tree 12 := .close 4 0xa320a273a0433210
private theorem box13172_15_gram131_checked : box13172_15_gram131.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram129_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram131_run (by decide +kernel)

def box13172_15_gram129 : Tree 12 := .split 43 0xb1a7b74021303210b0a8a8b321a3a873a273b341b3a7b1a7b74087403210b0a421a3a273a073704343104031431040314310b04242314031213043104210321021a3a273403121304310321021a3a273403121303210 3 10 (-84449344033032) box13172_15_gram130 box13172_15_gram131
private theorem box13172_15_gram129_checked : box13172_15_gram129.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram127_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram129_run box13172_15_gram129_left_eq box13172_15_gram129_right_eq box13172_15_gram130_checked box13172_15_gram131_checked

def box13172_15_gram127 : Tree 12 := .split 3 0x71a321a3a031 3 4 (98426773834186) box13172_15_gram128 box13172_15_gram129
private theorem box13172_15_gram127_checked : box13172_15_gram127.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram126_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram127_run box13172_15_gram127_left_eq box13172_15_gram127_right_eq box13172_15_gram128_checked box13172_15_gram129_checked

private def box13172_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram126_right.bind (run row13172Orientation.signs 3 0xa372a230a043))).map Grid.toRows)
private def box13172_15_gram132_run0 : Option (Grid 12) := box13172_15_gram132_run0Rows.map Grid.ofRows
private theorem box13172_15_gram132_run0_eq : (box13172_15_gram126_right.bind (run row13172Orientation.signs 3 0xa372a230a043)) = box13172_15_gram132_run0 := by decide +kernel

private theorem box13172_15_gram132_run : box13172_15_gram126_right.bind (run row13172Orientation.signs 3 0xa372a230a043) = box13172_15_gram132_run0 :=
  box13172_15_gram132_run0_eq

def box13172_15_gram132 : Tree 12 := .close 3 0xa372a230a043
private theorem box13172_15_gram132_checked : box13172_15_gram132.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram126_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram132_run (by decide +kernel)

def box13172_15_gram126 : Tree 12 := .split 1 0x4031 3 10 (-79439363488376) box13172_15_gram127 box13172_15_gram132
private theorem box13172_15_gram126_checked : box13172_15_gram126.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram124_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram126_run box13172_15_gram126_left_eq box13172_15_gram126_right_eq box13172_15_gram127_checked box13172_15_gram132_checked

def box13172_15_gram124 : Tree 12 := .split 1 0xa031 3 4 (88633859279817) box13172_15_gram125 box13172_15_gram126
private theorem box13172_15_gram124_checked : box13172_15_gram124.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram123_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram124_run box13172_15_gram124_left_eq box13172_15_gram124_right_eq box13172_15_gram125_checked box13172_15_gram126_checked

private def box13172_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_15_gram123_right.bind (run row13172Orientation.signs 8 0x312021a3a273a37232a1a23121303210))).map Grid.toRows)
private def box13172_15_gram133_run0 : Option (Grid 12) := box13172_15_gram133_run0Rows.map Grid.ofRows
private theorem box13172_15_gram133_run0_eq : (box13172_15_gram123_right.bind (run row13172Orientation.signs 8 0x312021a3a273a37232a1a23121303210)) = box13172_15_gram133_run0 := by decide +kernel

private theorem box13172_15_gram133_run : box13172_15_gram123_right.bind (run row13172Orientation.signs 8 0x312021a3a273a37232a1a23121303210) = box13172_15_gram133_run0 :=
  box13172_15_gram133_run0_eq

def box13172_15_gram133 : Tree 12 := .close 8 0x312021a3a273a37232a1a23121303210
private theorem box13172_15_gram133_checked : box13172_15_gram133.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram123_right = true :=
  Tree.checkToFrom_close_eq box13172_15_gram133_run (by decide +kernel)

def box13172_15_gram123 : Tree 12 := .split 22 0x21a3a273321021a3a2732130321021a3a2732130321021a3a273321021a3a273321021a3a273a04140312130 3 10 (-69419402399063) box13172_15_gram124 box13172_15_gram133
private theorem box13172_15_gram123_checked : box13172_15_gram123.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram121_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram123_run box13172_15_gram123_left_eq box13172_15_gram123_right_eq box13172_15_gram124_checked box13172_15_gram133_checked

def box13172_15_gram121 : Tree 12 := .split 2 0x703232a7 3 4 (69048030171079) box13172_15_gram122 box13172_15_gram123
theorem box13172_15_gram121_checked : box13172_15_gram121.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram121_run box13172_15_gram121_left_eq box13172_15_gram121_right_eq box13172_15_gram122_checked box13172_15_gram123_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
