module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15.Bounds

/-! # Gram checks for row 12263 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12263_15_gram61_run : box12263_15_gram23_right.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram23_right :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram23_right

private def box12263_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram23_right 0 0 8 11 (-164743236225480) false).map Grid.toRows)
private def box12263_15_gram61_left : Option (Grid 12) := box12263_15_gram61_leftRows.map Grid.ofRows
private theorem box12263_15_gram61_left_eq : splitChild? row12263Orientation.signs box12263_15_gram23_right 0 0 8 11 (-164743236225480) false = box12263_15_gram61_left := by decide +kernel

private def box12263_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram23_right 0 0 8 11 (-164743236225480) true).map Grid.toRows)
private def box12263_15_gram61_right : Option (Grid 12) := box12263_15_gram61_rightRows.map Grid.ofRows
private theorem box12263_15_gram61_right_eq : splitChild? row12263Orientation.signs box12263_15_gram23_right 0 0 8 11 (-164743236225480) true = box12263_15_gram61_right := by decide +kernel

private theorem box12263_15_gram62_run : box12263_15_gram61_left.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram61_left :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram61_left

private def box12263_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram61_left 0 0 6 8 (-52354182665582) false).map Grid.toRows)
private def box12263_15_gram62_left : Option (Grid 12) := box12263_15_gram62_leftRows.map Grid.ofRows
private theorem box12263_15_gram62_left_eq : splitChild? row12263Orientation.signs box12263_15_gram61_left 0 0 6 8 (-52354182665582) false = box12263_15_gram62_left := by decide +kernel

private def box12263_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram61_left 0 0 6 8 (-52354182665582) true).map Grid.toRows)
private def box12263_15_gram62_right : Option (Grid 12) := box12263_15_gram62_rightRows.map Grid.ofRows
private theorem box12263_15_gram62_right_eq : splitChild? row12263Orientation.signs box12263_15_gram61_left 0 0 6 8 (-52354182665582) true = box12263_15_gram62_right := by decide +kernel

private theorem box12263_15_gram63_run : box12263_15_gram62_left.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram62_left :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram62_left

private def box12263_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram62_left 0 0 8 11 (-187221046937460) false).map Grid.toRows)
private def box12263_15_gram63_left : Option (Grid 12) := box12263_15_gram63_leftRows.map Grid.ofRows
private theorem box12263_15_gram63_left_eq : splitChild? row12263Orientation.signs box12263_15_gram62_left 0 0 8 11 (-187221046937460) false = box12263_15_gram63_left := by decide +kernel

private def box12263_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram62_left 0 0 8 11 (-187221046937460) true).map Grid.toRows)
private def box12263_15_gram63_right : Option (Grid 12) := box12263_15_gram63_rightRows.map Grid.ofRows
private theorem box12263_15_gram63_right_eq : splitChild? row12263Orientation.signs box12263_15_gram62_left 0 0 8 11 (-187221046937460) true = box12263_15_gram63_right := by decide +kernel

private def box12263_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram63_left.bind (run row12263Orientation.signs 3 0x87b575b665b8))).map Grid.toRows)
private def box12263_15_gram64_run0 : Option (Grid 12) := box12263_15_gram64_run0Rows.map Grid.ofRows
private theorem box12263_15_gram64_run0_eq : (box12263_15_gram63_left.bind (run row12263Orientation.signs 3 0x87b575b665b8)) = box12263_15_gram64_run0 := by decide +kernel

private theorem box12263_15_gram64_run : box12263_15_gram63_left.bind (run row12263Orientation.signs 3 0x87b575b665b8) = box12263_15_gram64_run0 :=
  box12263_15_gram64_run0_eq

private def box12263_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram64_run0 0 0 6 8 (-63593088021572) false).map Grid.toRows)
private def box12263_15_gram64_left : Option (Grid 12) := box12263_15_gram64_leftRows.map Grid.ofRows
private theorem box12263_15_gram64_left_eq : splitChild? row12263Orientation.signs box12263_15_gram64_run0 0 0 6 8 (-63593088021572) false = box12263_15_gram64_left := by decide +kernel

private def box12263_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram64_run0 0 0 6 8 (-63593088021572) true).map Grid.toRows)
private def box12263_15_gram64_right : Option (Grid 12) := box12263_15_gram64_rightRows.map Grid.ofRows
private theorem box12263_15_gram64_right_eq : splitChild? row12263Orientation.signs box12263_15_gram64_run0 0 0 6 8 (-63593088021572) true = box12263_15_gram64_right := by decide +kernel

private def box12263_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram64_left.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_15_gram65_run0 : Option (Grid 12) := box12263_15_gram65_run0Rows.map Grid.ofRows
private theorem box12263_15_gram65_run0_eq : (box12263_15_gram64_left.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_15_gram65_run0 := by decide +kernel

private theorem box12263_15_gram65_run : box12263_15_gram64_left.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_15_gram65_run0 :=
  box12263_15_gram65_run0_eq

private def box12263_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram65_run0 0 0 8 11 (-198459952293450) false).map Grid.toRows)
private def box12263_15_gram65_left : Option (Grid 12) := box12263_15_gram65_leftRows.map Grid.ofRows
private theorem box12263_15_gram65_left_eq : splitChild? row12263Orientation.signs box12263_15_gram65_run0 0 0 8 11 (-198459952293450) false = box12263_15_gram65_left := by decide +kernel

private def box12263_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram65_run0 0 0 8 11 (-198459952293450) true).map Grid.toRows)
private def box12263_15_gram65_right : Option (Grid 12) := box12263_15_gram65_rightRows.map Grid.ofRows
private theorem box12263_15_gram65_right_eq : splitChild? row12263Orientation.signs box12263_15_gram65_run0 0 0 8 11 (-198459952293450) true = box12263_15_gram65_right := by decide +kernel

private def box12263_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram65_left.bind (run row12263Orientation.signs 22 0x321032a82197a2869286917482a32130321072a891a4a13221303210213032a8826565b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_15_gram66_run0 : Option (Grid 12) := box12263_15_gram66_run0Rows.map Grid.ofRows
private theorem box12263_15_gram66_run0_eq : (box12263_15_gram65_left.bind (run row12263Orientation.signs 22 0x321032a82197a2869286917482a32130321072a891a4a13221303210213032a8826565b8a3b7b387a8b687b6)) = box12263_15_gram66_run0 := by decide +kernel

private theorem box12263_15_gram66_run : box12263_15_gram65_left.bind (run row12263Orientation.signs 22 0x321032a82197a2869286917482a32130321072a891a4a13221303210213032a8826565b8a3b7b387a8b687b6) = box12263_15_gram66_run0 :=
  box12263_15_gram66_run0_eq

def box12263_15_gram66 : Tree 12 := .close 22 0x321032a82197a2869286917482a32130321072a891a4a13221303210213032a8826565b8a3b7b387a8b687b6
private theorem box12263_15_gram66_checked : box12263_15_gram66.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram66_run (by decide +kernel)

private def box12263_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram65_right.bind (run row12263Orientation.signs 27 0x9174718391b281a2b19797b6b986b985a1947194a9829172213032a872969586b286a28692868265b183817365b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_15_gram67_run0 : Option (Grid 12) := box12263_15_gram67_run0Rows.map Grid.ofRows
private theorem box12263_15_gram67_run0_eq : (box12263_15_gram65_right.bind (run row12263Orientation.signs 27 0x9174718391b281a2b19797b6b986b985a1947194a9829172213032a872969586b286a28692868265b183817365b8a3b7b387a8b687b6)) = box12263_15_gram67_run0 := by decide +kernel

private theorem box12263_15_gram67_run : box12263_15_gram65_right.bind (run row12263Orientation.signs 27 0x9174718391b281a2b19797b6b986b985a1947194a9829172213032a872969586b286a28692868265b183817365b8a3b7b387a8b687b6) = box12263_15_gram67_run0 :=
  box12263_15_gram67_run0_eq

def box12263_15_gram67 : Tree 12 := .close 27 0x9174718391b281a2b19797b6b986b985a1947194a9829172213032a872969586b286a28692868265b183817365b8a3b7b387a8b687b6
private theorem box12263_15_gram67_checked : box12263_15_gram67.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram67_run (by decide +kernel)

def box12263_15_gram65 : Tree 12 := .split 2 0xa8b787b6 8 11 (-198459952293450) box12263_15_gram66 box12263_15_gram67
private theorem box12263_15_gram65_checked : box12263_15_gram65.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram65_run box12263_15_gram65_left_eq box12263_15_gram65_right_eq box12263_15_gram66_checked box12263_15_gram67_checked

private def box12263_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram64_right.bind (run row12263Orientation.signs 5 0xa8b787b687b575b665b8))).map Grid.toRows)
private def box12263_15_gram68_run0 : Option (Grid 12) := box12263_15_gram68_run0Rows.map Grid.ofRows
private theorem box12263_15_gram68_run0_eq : (box12263_15_gram64_right.bind (run row12263Orientation.signs 5 0xa8b787b687b575b665b8)) = box12263_15_gram68_run0 := by decide +kernel

private theorem box12263_15_gram68_run : box12263_15_gram64_right.bind (run row12263Orientation.signs 5 0xa8b787b687b575b665b8) = box12263_15_gram68_run0 :=
  box12263_15_gram68_run0_eq

private def box12263_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram68_run0 0 0 8 11 (-198459952293450) false).map Grid.toRows)
private def box12263_15_gram68_left : Option (Grid 12) := box12263_15_gram68_leftRows.map Grid.ofRows
private theorem box12263_15_gram68_left_eq : splitChild? row12263Orientation.signs box12263_15_gram68_run0 0 0 8 11 (-198459952293450) false = box12263_15_gram68_left := by decide +kernel

private def box12263_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram68_run0 0 0 8 11 (-198459952293450) true).map Grid.toRows)
private def box12263_15_gram68_right : Option (Grid 12) := box12263_15_gram68_rightRows.map Grid.ofRows
private theorem box12263_15_gram68_right_eq : splitChild? row12263Orientation.signs box12263_15_gram68_run0 0 0 8 11 (-198459952293450) true = box12263_15_gram68_right := by decide +kernel

private def box12263_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram68_left.bind (run row12263Orientation.signs 32 0x917491b2b1a2b132a13292712130321032a882b6a286b285b1a491a4a19482a39172a13221303210b985213032a89586a2869286826565b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_15_gram69_run0 : Option (Grid 12) := box12263_15_gram69_run0Rows.map Grid.ofRows
private theorem box12263_15_gram69_run0_eq : (box12263_15_gram68_left.bind (run row12263Orientation.signs 32 0x917491b2b1a2b132a13292712130321032a882b6a286b285b1a491a4a19482a39172a13221303210b985213032a89586a2869286826565b8a3b7b387a8b687b6)) = box12263_15_gram69_run0 := by decide +kernel

private theorem box12263_15_gram69_run : box12263_15_gram68_left.bind (run row12263Orientation.signs 32 0x917491b2b1a2b132a13292712130321032a882b6a286b285b1a491a4a19482a39172a13221303210b985213032a89586a2869286826565b8a3b7b387a8b687b6) = box12263_15_gram69_run0 :=
  box12263_15_gram69_run0_eq

def box12263_15_gram69 : Tree 12 := .close 32 0x917491b2b1a2b132a13292712130321032a882b6a286b285b1a491a4a19482a39172a13221303210b985213032a89586a2869286826565b8a3b7b387a8b687b6
private theorem box12263_15_gram69_checked : box12263_15_gram69.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram69_run (by decide +kernel)

private def box12263_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram68_right.bind (run row12263Orientation.signs 28 0x817381a2a24121303210429797b6b986b985a1947194a18381a29172213072a832a842969586a28692868265a18365b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_15_gram70_run0 : Option (Grid 12) := box12263_15_gram70_run0Rows.map Grid.ofRows
private theorem box12263_15_gram70_run0_eq : (box12263_15_gram68_right.bind (run row12263Orientation.signs 28 0x817381a2a24121303210429797b6b986b985a1947194a18381a29172213072a832a842969586a28692868265a18365b8a3b7b387a8b687b6)) = box12263_15_gram70_run0 := by decide +kernel

private theorem box12263_15_gram70_run : box12263_15_gram68_right.bind (run row12263Orientation.signs 28 0x817381a2a24121303210429797b6b986b985a1947194a18381a29172213072a832a842969586a28692868265a18365b8a3b7b387a8b687b6) = box12263_15_gram70_run0 :=
  box12263_15_gram70_run0_eq

def box12263_15_gram70 : Tree 12 := .close 28 0x817381a2a24121303210429797b6b986b985a1947194a18381a29172213072a832a842969586a28692868265a18365b8a3b7b387a8b687b6
private theorem box12263_15_gram70_checked : box12263_15_gram70.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram70_run (by decide +kernel)

def box12263_15_gram68 : Tree 12 := .split 5 0xa8b787b687b575b665b8 8 11 (-198459952293450) box12263_15_gram69 box12263_15_gram70
private theorem box12263_15_gram68_checked : box12263_15_gram68.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram64_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram68_run box12263_15_gram68_left_eq box12263_15_gram68_right_eq box12263_15_gram69_checked box12263_15_gram70_checked

def box12263_15_gram64 : Tree 12 := .split 3 0x87b575b665b8 6 8 (-63593088021572) box12263_15_gram65 box12263_15_gram68
private theorem box12263_15_gram64_checked : box12263_15_gram64.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram64_run box12263_15_gram64_left_eq box12263_15_gram64_right_eq box12263_15_gram65_checked box12263_15_gram68_checked

private def box12263_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram63_right.bind (run row12263Orientation.signs 5 0x65a775b865b8a8b787b6))).map Grid.toRows)
private def box12263_15_gram71_run0 : Option (Grid 12) := box12263_15_gram71_run0Rows.map Grid.ofRows
private theorem box12263_15_gram71_run0_eq : (box12263_15_gram63_right.bind (run row12263Orientation.signs 5 0x65a775b865b8a8b787b6)) = box12263_15_gram71_run0 := by decide +kernel

private theorem box12263_15_gram71_run : box12263_15_gram63_right.bind (run row12263Orientation.signs 5 0x65a775b865b8a8b787b6) = box12263_15_gram71_run0 :=
  box12263_15_gram71_run0_eq

private def box12263_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram71_run0 0 0 6 8 (-63593088021572) false).map Grid.toRows)
private def box12263_15_gram71_left : Option (Grid 12) := box12263_15_gram71_leftRows.map Grid.ofRows
private theorem box12263_15_gram71_left_eq : splitChild? row12263Orientation.signs box12263_15_gram71_run0 0 0 6 8 (-63593088021572) false = box12263_15_gram71_left := by decide +kernel

private def box12263_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram71_run0 0 0 6 8 (-63593088021572) true).map Grid.toRows)
private def box12263_15_gram71_right : Option (Grid 12) := box12263_15_gram71_rightRows.map Grid.ofRows
private theorem box12263_15_gram71_right_eq : splitChild? row12263Orientation.signs box12263_15_gram71_run0 0 0 6 8 (-63593088021572) true = box12263_15_gram71_right := by decide +kernel

private def box12263_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram71_left.bind (run row12263Orientation.signs 29 0x71627291927197212130321061b9b197219797a6729661949174a9b697a6a98691a4a9b7b9869286b9858265b183817365b865a8b387a8b69586))).map Grid.toRows)
private def box12263_15_gram72_run0 : Option (Grid 12) := box12263_15_gram72_run0Rows.map Grid.ofRows
private theorem box12263_15_gram72_run0_eq : (box12263_15_gram71_left.bind (run row12263Orientation.signs 29 0x71627291927197212130321061b9b197219797a6729661949174a9b697a6a98691a4a9b7b9869286b9858265b183817365b865a8b387a8b69586)) = box12263_15_gram72_run0 := by decide +kernel

private theorem box12263_15_gram72_run : box12263_15_gram71_left.bind (run row12263Orientation.signs 29 0x71627291927197212130321061b9b197219797a6729661949174a9b697a6a98691a4a9b7b9869286b9858265b183817365b865a8b387a8b69586) = box12263_15_gram72_run0 :=
  box12263_15_gram72_run0_eq

def box12263_15_gram72 : Tree 12 := .close 29 0x71627291927197212130321061b9b197219797a6729661949174a9b697a6a98691a4a9b7b9869286b9858265b183817365b865a8b387a8b69586
private theorem box12263_15_gram72_checked : box12263_15_gram72.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram72_run (by decide +kernel)

private def box12263_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram71_right.bind (run row12263Orientation.signs 18 0x97212130321021979174213091a432a8a9b7b986a2869286b985826565b865a8a8b69586))).map Grid.toRows)
private def box12263_15_gram73_run0 : Option (Grid 12) := box12263_15_gram73_run0Rows.map Grid.ofRows
private theorem box12263_15_gram73_run0_eq : (box12263_15_gram71_right.bind (run row12263Orientation.signs 18 0x97212130321021979174213091a432a8a9b7b986a2869286b985826565b865a8a8b69586)) = box12263_15_gram73_run0 := by decide +kernel

private theorem box12263_15_gram73_run : box12263_15_gram71_right.bind (run row12263Orientation.signs 18 0x97212130321021979174213091a432a8a9b7b986a2869286b985826565b865a8a8b69586) = box12263_15_gram73_run0 :=
  box12263_15_gram73_run0_eq

def box12263_15_gram73 : Tree 12 := .close 18 0x97212130321021979174213091a432a8a9b7b986a2869286b985826565b865a8a8b69586
private theorem box12263_15_gram73_checked : box12263_15_gram73.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram73_run (by decide +kernel)

def box12263_15_gram71 : Tree 12 := .split 5 0x65a775b865b8a8b787b6 6 8 (-63593088021572) box12263_15_gram72 box12263_15_gram73
private theorem box12263_15_gram71_checked : box12263_15_gram71.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram71_run box12263_15_gram71_left_eq box12263_15_gram71_right_eq box12263_15_gram72_checked box12263_15_gram73_checked

def box12263_15_gram63 : Tree 12 := .split 0 0x0 8 11 (-187221046937460) box12263_15_gram64 box12263_15_gram71
private theorem box12263_15_gram63_checked : box12263_15_gram63.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram63_run box12263_15_gram63_left_eq box12263_15_gram63_right_eq box12263_15_gram64_checked box12263_15_gram71_checked

private theorem box12263_15_gram74_run : box12263_15_gram62_right.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram62_right :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram62_right

private def box12263_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram62_right 0 0 8 11 (-187221046937460) false).map Grid.toRows)
private def box12263_15_gram74_left : Option (Grid 12) := box12263_15_gram74_leftRows.map Grid.ofRows
private theorem box12263_15_gram74_left_eq : splitChild? row12263Orientation.signs box12263_15_gram62_right 0 0 8 11 (-187221046937460) false = box12263_15_gram74_left := by decide +kernel

private def box12263_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram62_right 0 0 8 11 (-187221046937460) true).map Grid.toRows)
private def box12263_15_gram74_right : Option (Grid 12) := box12263_15_gram74_rightRows.map Grid.ofRows
private theorem box12263_15_gram74_right_eq : splitChild? row12263Orientation.signs box12263_15_gram62_right 0 0 8 11 (-187221046937460) true = box12263_15_gram74_right := by decide +kernel

private theorem box12263_15_gram75_run : box12263_15_gram74_left.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram74_left :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram74_left

private def box12263_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram74_left 0 0 6 8 (-41115277309592) false).map Grid.toRows)
private def box12263_15_gram75_left : Option (Grid 12) := box12263_15_gram75_leftRows.map Grid.ofRows
private theorem box12263_15_gram75_left_eq : splitChild? row12263Orientation.signs box12263_15_gram74_left 0 0 6 8 (-41115277309592) false = box12263_15_gram75_left := by decide +kernel

private def box12263_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram74_left 0 0 6 8 (-41115277309592) true).map Grid.toRows)
private def box12263_15_gram75_right : Option (Grid 12) := box12263_15_gram75_rightRows.map Grid.ofRows
private theorem box12263_15_gram75_right_eq : splitChild? row12263Orientation.signs box12263_15_gram74_left 0 0 6 8 (-41115277309592) true = box12263_15_gram75_right := by decide +kernel

private def box12263_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram75_left.bind (run row12263Orientation.signs 4 0x87b575b665b8a8b6))).map Grid.toRows)
private def box12263_15_gram76_run0 : Option (Grid 12) := box12263_15_gram76_run0Rows.map Grid.ofRows
private theorem box12263_15_gram76_run0_eq : (box12263_15_gram75_left.bind (run row12263Orientation.signs 4 0x87b575b665b8a8b6)) = box12263_15_gram76_run0 := by decide +kernel

private theorem box12263_15_gram76_run : box12263_15_gram75_left.bind (run row12263Orientation.signs 4 0x87b575b665b8a8b6) = box12263_15_gram76_run0 :=
  box12263_15_gram76_run0_eq

private def box12263_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram76_run0 0 0 8 11 (-198459952293450) false).map Grid.toRows)
private def box12263_15_gram76_left : Option (Grid 12) := box12263_15_gram76_leftRows.map Grid.ofRows
private theorem box12263_15_gram76_left_eq : splitChild? row12263Orientation.signs box12263_15_gram76_run0 0 0 8 11 (-198459952293450) false = box12263_15_gram76_left := by decide +kernel

private def box12263_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram76_run0 0 0 8 11 (-198459952293450) true).map Grid.toRows)
private def box12263_15_gram76_right : Option (Grid 12) := box12263_15_gram76_rightRows.map Grid.ofRows
private theorem box12263_15_gram76_right_eq : splitChild? row12263Orientation.signs box12263_15_gram76_run0 0 0 8 11 (-198459952293450) true = box12263_15_gram76_right := by decide +kernel

private def box12263_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram76_left.bind (run row12263Orientation.signs 32 0x9174718391b2b1a281a2b132a1322130321032a882b6b386b286a2869286b285b1a482a3a18381a2a1322130321063a8a286b985a183213032a8a8b69586a286826565b8a8b787b687b5))).map Grid.toRows)
private def box12263_15_gram77_run0 : Option (Grid 12) := box12263_15_gram77_run0Rows.map Grid.ofRows
private theorem box12263_15_gram77_run0_eq : (box12263_15_gram76_left.bind (run row12263Orientation.signs 32 0x9174718391b2b1a281a2b132a1322130321032a882b6b386b286a2869286b285b1a482a3a18381a2a1322130321063a8a286b985a183213032a8a8b69586a286826565b8a8b787b687b5)) = box12263_15_gram77_run0 := by decide +kernel

private def box12263_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram77_run0.bind (run row12263Orientation.signs 5 0x9174718391b2b1a281a2))).map Grid.toRows)
private def box12263_15_gram77_run32 : Option (Grid 12) := box12263_15_gram77_run32Rows.map Grid.ofRows
private theorem box12263_15_gram77_run32_eq : (box12263_15_gram77_run0.bind (run row12263Orientation.signs 5 0x9174718391b2b1a281a2)) = box12263_15_gram77_run32 := by decide +kernel

private theorem box12263_15_gram77_run : box12263_15_gram76_left.bind (run row12263Orientation.signs 37 0x9174718391b2b1a281a2b132a1322130321032a882b6b386b286a2869286b285b1a482a3a18381a2a1322130321063a8a286b985a183213032a8a8b69586a286826565b8a8b787b687b5) = box12263_15_gram77_run32 :=
  run_from_eq row12263Orientation.signs 32 5 0x9174718391b2b1a281a2b132a1322130321032a882b6b386b286a2869286b285b1a482a3a18381a2a1322130321063a8a286b985a183213032a8a8b69586a286826565b8a8b787b687b5 box12263_15_gram77_run0_eq (box12263_15_gram77_run32_eq)

def box12263_15_gram77 : Tree 12 := .close 37 0x9174718391b2b1a281a2b132a1322130321032a882b6b386b286a2869286b285b1a482a3a18381a2a1322130321063a8a286b985a183213032a8a8b69586a286826565b8a8b787b687b5
private theorem box12263_15_gram77_checked : box12263_15_gram77.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram76_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram77_run (by decide +kernel)

private def box12263_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram76_right.bind (run row12263Orientation.signs 18 0x321021979174718381a2213032a8a8b6a28692868265a183817365b8a8b7a3b7b38787b6))).map Grid.toRows)
private def box12263_15_gram78_run0 : Option (Grid 12) := box12263_15_gram78_run0Rows.map Grid.ofRows
private theorem box12263_15_gram78_run0_eq : (box12263_15_gram76_right.bind (run row12263Orientation.signs 18 0x321021979174718381a2213032a8a8b6a28692868265a183817365b8a8b7a3b7b38787b6)) = box12263_15_gram78_run0 := by decide +kernel

private theorem box12263_15_gram78_run : box12263_15_gram76_right.bind (run row12263Orientation.signs 18 0x321021979174718381a2213032a8a8b6a28692868265a183817365b8a8b7a3b7b38787b6) = box12263_15_gram78_run0 :=
  box12263_15_gram78_run0_eq

def box12263_15_gram78 : Tree 12 := .close 18 0x321021979174718381a2213032a8a8b6a28692868265a183817365b8a8b7a3b7b38787b6
private theorem box12263_15_gram78_checked : box12263_15_gram78.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram78_run (by decide +kernel)

def box12263_15_gram76 : Tree 12 := .split 4 0x87b575b665b8a8b6 8 11 (-198459952293450) box12263_15_gram77 box12263_15_gram78
private theorem box12263_15_gram76_checked : box12263_15_gram76.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram75_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram76_run box12263_15_gram76_left_eq box12263_15_gram76_right_eq box12263_15_gram77_checked box12263_15_gram78_checked

private def box12263_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram75_right.bind (run row12263Orientation.signs 6 0x75b6958687a365b8a8b6b986))).map Grid.toRows)
private def box12263_15_gram79_run0 : Option (Grid 12) := box12263_15_gram79_run0Rows.map Grid.ofRows
private theorem box12263_15_gram79_run0_eq : (box12263_15_gram75_right.bind (run row12263Orientation.signs 6 0x75b6958687a365b8a8b6b986)) = box12263_15_gram79_run0 := by decide +kernel

private theorem box12263_15_gram79_run : box12263_15_gram75_right.bind (run row12263Orientation.signs 6 0x75b6958687a365b8a8b6b986) = box12263_15_gram79_run0 :=
  box12263_15_gram79_run0_eq

private def box12263_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram79_run0 0 0 8 11 (-198459952293450) false).map Grid.toRows)
private def box12263_15_gram79_left : Option (Grid 12) := box12263_15_gram79_leftRows.map Grid.ofRows
private theorem box12263_15_gram79_left_eq : splitChild? row12263Orientation.signs box12263_15_gram79_run0 0 0 8 11 (-198459952293450) false = box12263_15_gram79_left := by decide +kernel

private def box12263_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram79_run0 0 0 8 11 (-198459952293450) true).map Grid.toRows)
private def box12263_15_gram79_right : Option (Grid 12) := box12263_15_gram79_rightRows.map Grid.ofRows
private theorem box12263_15_gram79_right_eq : splitChild? row12263Orientation.signs box12263_15_gram79_run0 0 0 8 11 (-198459952293450) true = box12263_15_gram79_right := by decide +kernel

private def box12263_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram79_left.bind (run row12263Orientation.signs 27 0x21766194917461a271929172a13272919271213032109174213064b932a8a8b69786a286b985826565b8a8b7a3b7b38787b6b98687b5))).map Grid.toRows)
private def box12263_15_gram80_run0 : Option (Grid 12) := box12263_15_gram80_run0Rows.map Grid.ofRows
private theorem box12263_15_gram80_run0_eq : (box12263_15_gram79_left.bind (run row12263Orientation.signs 27 0x21766194917461a271929172a13272919271213032109174213064b932a8a8b69786a286b985826565b8a8b7a3b7b38787b6b98687b5)) = box12263_15_gram80_run0 := by decide +kernel

private theorem box12263_15_gram80_run : box12263_15_gram79_left.bind (run row12263Orientation.signs 27 0x21766194917461a271929172a13272919271213032109174213064b932a8a8b69786a286b985826565b8a8b7a3b7b38787b6b98687b5) = box12263_15_gram80_run0 :=
  box12263_15_gram80_run0_eq

def box12263_15_gram80 : Tree 12 := .close 27 0x21766194917461a271929172a13272919271213032109174213064b932a8a8b69786a286b985826565b8a8b7a3b7b38787b6b98687b5
private theorem box12263_15_gram80_checked : box12263_15_gram80.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram80_run (by decide +kernel)

private def box12263_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram79_right.bind (run row12263Orientation.signs 20 0x71947192917272919271213032a8a8b672b6b286a2868265917465b8a8b7a3b7b38797b687b6b985))).map Grid.toRows)
private def box12263_15_gram81_run0 : Option (Grid 12) := box12263_15_gram81_run0Rows.map Grid.ofRows
private theorem box12263_15_gram81_run0_eq : (box12263_15_gram79_right.bind (run row12263Orientation.signs 20 0x71947192917272919271213032a8a8b672b6b286a2868265917465b8a8b7a3b7b38797b687b6b985)) = box12263_15_gram81_run0 := by decide +kernel

private theorem box12263_15_gram81_run : box12263_15_gram79_right.bind (run row12263Orientation.signs 20 0x71947192917272919271213032a8a8b672b6b286a2868265917465b8a8b7a3b7b38797b687b6b985) = box12263_15_gram81_run0 :=
  box12263_15_gram81_run0_eq

def box12263_15_gram81 : Tree 12 := .close 20 0x71947192917272919271213032a8a8b672b6b286a2868265917465b8a8b7a3b7b38797b687b6b985
private theorem box12263_15_gram81_checked : box12263_15_gram81.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram81_run (by decide +kernel)

def box12263_15_gram79 : Tree 12 := .split 6 0x75b6958687a365b8a8b6b986 8 11 (-198459952293450) box12263_15_gram80 box12263_15_gram81
private theorem box12263_15_gram79_checked : box12263_15_gram79.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram75_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram79_run box12263_15_gram79_left_eq box12263_15_gram79_right_eq box12263_15_gram80_checked box12263_15_gram81_checked

def box12263_15_gram75 : Tree 12 := .split 0 0x0 6 8 (-41115277309592) box12263_15_gram76 box12263_15_gram79
private theorem box12263_15_gram75_checked : box12263_15_gram75.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram74_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram75_run box12263_15_gram75_left_eq box12263_15_gram75_right_eq box12263_15_gram76_checked box12263_15_gram79_checked

private def box12263_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram74_right.bind (run row12263Orientation.signs 6 0xb985a8b6958665b8a8b787b6))).map Grid.toRows)
private def box12263_15_gram82_run0 : Option (Grid 12) := box12263_15_gram82_run0Rows.map Grid.ofRows
private theorem box12263_15_gram82_run0_eq : (box12263_15_gram74_right.bind (run row12263Orientation.signs 6 0xb985a8b6958665b8a8b787b6)) = box12263_15_gram82_run0 := by decide +kernel

private theorem box12263_15_gram82_run : box12263_15_gram74_right.bind (run row12263Orientation.signs 6 0xb985a8b6958665b8a8b787b6) = box12263_15_gram82_run0 :=
  box12263_15_gram82_run0_eq

private def box12263_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram82_run0 0 0 6 8 (-41115277309592) false).map Grid.toRows)
private def box12263_15_gram82_left : Option (Grid 12) := box12263_15_gram82_leftRows.map Grid.ofRows
private theorem box12263_15_gram82_left_eq : splitChild? row12263Orientation.signs box12263_15_gram82_run0 0 0 6 8 (-41115277309592) false = box12263_15_gram82_left := by decide +kernel

private def box12263_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram82_run0 0 0 6 8 (-41115277309592) true).map Grid.toRows)
private def box12263_15_gram82_right : Option (Grid 12) := box12263_15_gram82_rightRows.map Grid.ofRows
private theorem box12263_15_gram82_right_eq : splitChild? row12263Orientation.signs box12263_15_gram82_run0 0 0 6 8 (-41115277309592) true = box12263_15_gram82_right := by decide +kernel

private def box12263_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram82_left.bind (run row12263Orientation.signs 19 0x97212130321032a8219772b697a6b286a28692869174a9b6826591a465b865a8a9b7a8b6b986))).map Grid.toRows)
private def box12263_15_gram83_run0 : Option (Grid 12) := box12263_15_gram83_run0Rows.map Grid.ofRows
private theorem box12263_15_gram83_run0_eq : (box12263_15_gram82_left.bind (run row12263Orientation.signs 19 0x97212130321032a8219772b697a6b286a28692869174a9b6826591a465b865a8a9b7a8b6b986)) = box12263_15_gram83_run0 := by decide +kernel

private theorem box12263_15_gram83_run : box12263_15_gram82_left.bind (run row12263Orientation.signs 19 0x97212130321032a8219772b697a6b286a28692869174a9b6826591a465b865a8a9b7a8b6b986) = box12263_15_gram83_run0 :=
  box12263_15_gram83_run0_eq

def box12263_15_gram83 : Tree 12 := .close 19 0x97212130321032a8219772b697a6b286a28692869174a9b6826591a465b865a8a9b7a8b6b986
private theorem box12263_15_gram83_checked : box12263_15_gram83.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram82_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram83_run (by decide +kernel)

private def box12263_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram82_right.bind (run row12263Orientation.signs 21 0x97212130321032a872b6b286a28682b5b2a59174213032a897a6a586b286826565b865a8a9b6b986a986))).map Grid.toRows)
private def box12263_15_gram84_run0 : Option (Grid 12) := box12263_15_gram84_run0Rows.map Grid.ofRows
private theorem box12263_15_gram84_run0_eq : (box12263_15_gram82_right.bind (run row12263Orientation.signs 21 0x97212130321032a872b6b286a28682b5b2a59174213032a897a6a586b286826565b865a8a9b6b986a986)) = box12263_15_gram84_run0 := by decide +kernel

private theorem box12263_15_gram84_run : box12263_15_gram82_right.bind (run row12263Orientation.signs 21 0x97212130321032a872b6b286a28682b5b2a59174213032a897a6a586b286826565b865a8a9b6b986a986) = box12263_15_gram84_run0 :=
  box12263_15_gram84_run0_eq

def box12263_15_gram84 : Tree 12 := .close 21 0x97212130321032a872b6b286a28682b5b2a59174213032a897a6a586b286826565b865a8a9b6b986a986
private theorem box12263_15_gram84_checked : box12263_15_gram84.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram84_run (by decide +kernel)

def box12263_15_gram82 : Tree 12 := .split 6 0xb985a8b6958665b8a8b787b6 6 8 (-41115277309592) box12263_15_gram83 box12263_15_gram84
private theorem box12263_15_gram82_checked : box12263_15_gram82.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram82_run box12263_15_gram82_left_eq box12263_15_gram82_right_eq box12263_15_gram83_checked box12263_15_gram84_checked

def box12263_15_gram74 : Tree 12 := .split 0 0x0 8 11 (-187221046937460) box12263_15_gram75 box12263_15_gram82
private theorem box12263_15_gram74_checked : box12263_15_gram74.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram74_run box12263_15_gram74_left_eq box12263_15_gram74_right_eq box12263_15_gram75_checked box12263_15_gram82_checked

def box12263_15_gram62 : Tree 12 := .split 0 0x0 6 8 (-52354182665582) box12263_15_gram63 box12263_15_gram74
private theorem box12263_15_gram62_checked : box12263_15_gram62.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram62_run box12263_15_gram62_left_eq box12263_15_gram62_right_eq box12263_15_gram63_checked box12263_15_gram74_checked

private def box12263_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram61_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_15_gram85_run0 : Option (Grid 12) := box12263_15_gram85_run0Rows.map Grid.ofRows
private theorem box12263_15_gram85_run0_eq : (box12263_15_gram61_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_15_gram85_run0 := by decide +kernel

private theorem box12263_15_gram85_run : box12263_15_gram61_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_15_gram85_run0 :=
  box12263_15_gram85_run0_eq

private def box12263_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram85_run0 0 0 6 8 (-52354182665582) false).map Grid.toRows)
private def box12263_15_gram85_left : Option (Grid 12) := box12263_15_gram85_leftRows.map Grid.ofRows
private theorem box12263_15_gram85_left_eq : splitChild? row12263Orientation.signs box12263_15_gram85_run0 0 0 6 8 (-52354182665582) false = box12263_15_gram85_left := by decide +kernel

private def box12263_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram85_run0 0 0 6 8 (-52354182665582) true).map Grid.toRows)
private def box12263_15_gram85_right : Option (Grid 12) := box12263_15_gram85_rightRows.map Grid.ofRows
private theorem box12263_15_gram85_right_eq : splitChild? row12263Orientation.signs box12263_15_gram85_run0 0 0 6 8 (-52354182665582) true = box12263_15_gram85_right := by decide +kernel

private theorem box12263_15_gram86_run : box12263_15_gram85_left.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram85_left :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram85_left

private def box12263_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram85_left 0 0 8 11 (-142265425513501) false).map Grid.toRows)
private def box12263_15_gram86_left : Option (Grid 12) := box12263_15_gram86_leftRows.map Grid.ofRows
private theorem box12263_15_gram86_left_eq : splitChild? row12263Orientation.signs box12263_15_gram85_left 0 0 8 11 (-142265425513501) false = box12263_15_gram86_left := by decide +kernel

private def box12263_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram85_left 0 0 8 11 (-142265425513501) true).map Grid.toRows)
private def box12263_15_gram86_right : Option (Grid 12) := box12263_15_gram86_rightRows.map Grid.ofRows
private theorem box12263_15_gram86_right_eq : splitChild? row12263Orientation.signs box12263_15_gram85_left 0 0 8 11 (-142265425513501) true = box12263_15_gram86_right := by decide +kernel

private def box12263_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram86_left.bind (run row12263Orientation.signs 18 0x9271917497a6a9b691a4a9b7b986b98561b7b1879586b183817365b865a8b387a8b687b6))).map Grid.toRows)
private def box12263_15_gram87_run0 : Option (Grid 12) := box12263_15_gram87_run0Rows.map Grid.ofRows
private theorem box12263_15_gram87_run0_eq : (box12263_15_gram86_left.bind (run row12263Orientation.signs 18 0x9271917497a6a9b691a4a9b7b986b98561b7b1879586b183817365b865a8b387a8b687b6)) = box12263_15_gram87_run0 := by decide +kernel

private theorem box12263_15_gram87_run : box12263_15_gram86_left.bind (run row12263Orientation.signs 18 0x9271917497a6a9b691a4a9b7b986b98561b7b1879586b183817365b865a8b387a8b687b6) = box12263_15_gram87_run0 :=
  box12263_15_gram87_run0_eq

private def box12263_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram87_run0 0 0 6 8 (-63593088021572) false).map Grid.toRows)
private def box12263_15_gram87_left : Option (Grid 12) := box12263_15_gram87_leftRows.map Grid.ofRows
private theorem box12263_15_gram87_left_eq : splitChild? row12263Orientation.signs box12263_15_gram87_run0 0 0 6 8 (-63593088021572) false = box12263_15_gram87_left := by decide +kernel

private def box12263_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram87_run0 0 0 6 8 (-63593088021572) true).map Grid.toRows)
private def box12263_15_gram87_right : Option (Grid 12) := box12263_15_gram87_rightRows.map Grid.ofRows
private theorem box12263_15_gram87_right_eq : splitChild? row12263Orientation.signs box12263_15_gram87_run0 0 0 6 8 (-63593088021572) true = box12263_15_gram87_right := by decide +kernel

private def box12263_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram87_left.bind (run row12263Orientation.signs 15 0x7162729192712130321061b9b1976197219797b672b6b296b98692868265))).map Grid.toRows)
private def box12263_15_gram88_run0 : Option (Grid 12) := box12263_15_gram88_run0Rows.map Grid.ofRows
private theorem box12263_15_gram88_run0_eq : (box12263_15_gram87_left.bind (run row12263Orientation.signs 15 0x7162729192712130321061b9b1976197219797b672b6b296b98692868265)) = box12263_15_gram88_run0 := by decide +kernel

private theorem box12263_15_gram88_run : box12263_15_gram87_left.bind (run row12263Orientation.signs 15 0x7162729192712130321061b9b1976197219797b672b6b296b98692868265) = box12263_15_gram88_run0 :=
  box12263_15_gram88_run0_eq

def box12263_15_gram88 : Tree 12 := .close 15 0x7162729192712130321061b9b1976197219797b672b6b296b98692868265
private theorem box12263_15_gram88_checked : box12263_15_gram88.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram88_run (by decide +kernel)

private def box12263_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram87_right.bind (run row12263Orientation.signs 18 0x321032a8219792b682b69286b285826582a32130321065b8219772b6b296b98692868265))).map Grid.toRows)
private def box12263_15_gram89_run0 : Option (Grid 12) := box12263_15_gram89_run0Rows.map Grid.ofRows
private theorem box12263_15_gram89_run0_eq : (box12263_15_gram87_right.bind (run row12263Orientation.signs 18 0x321032a8219792b682b69286b285826582a32130321065b8219772b6b296b98692868265)) = box12263_15_gram89_run0 := by decide +kernel

private theorem box12263_15_gram89_run : box12263_15_gram87_right.bind (run row12263Orientation.signs 18 0x321032a8219792b682b69286b285826582a32130321065b8219772b6b296b98692868265) = box12263_15_gram89_run0 :=
  box12263_15_gram89_run0_eq

def box12263_15_gram89 : Tree 12 := .close 18 0x321032a8219792b682b69286b285826582a32130321065b8219772b6b296b98692868265
private theorem box12263_15_gram89_checked : box12263_15_gram89.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram89_run (by decide +kernel)

def box12263_15_gram87 : Tree 12 := .split 18 0x9271917497a6a9b691a4a9b7b986b98561b7b1879586b183817365b865a8b387a8b687b6 6 8 (-63593088021572) box12263_15_gram88 box12263_15_gram89
private theorem box12263_15_gram87_checked : box12263_15_gram87.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram87_run box12263_15_gram87_left_eq box12263_15_gram87_right_eq box12263_15_gram88_checked box12263_15_gram89_checked

private def box12263_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram86_right.bind (run row12263Orientation.signs 32 0x7291927121303210219772b6b296917492712130321074ba2197b4a6917491a464baa9b7b497649797b672b6b986b286928682b5b2a5b9859586826565b865a8a8b6))).map Grid.toRows)
private def box12263_15_gram90_run0 : Option (Grid 12) := box12263_15_gram90_run0Rows.map Grid.ofRows
private theorem box12263_15_gram90_run0_eq : (box12263_15_gram86_right.bind (run row12263Orientation.signs 32 0x7291927121303210219772b6b296917492712130321074ba2197b4a6917491a464baa9b7b497649797b672b6b986b286928682b5b2a5b9859586826565b865a8a8b6)) = box12263_15_gram90_run0 := by decide +kernel

private def box12263_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram90_run0.bind (run row12263Orientation.signs 1 0x7291))).map Grid.toRows)
private def box12263_15_gram90_run32 : Option (Grid 12) := box12263_15_gram90_run32Rows.map Grid.ofRows
private theorem box12263_15_gram90_run32_eq : (box12263_15_gram90_run0.bind (run row12263Orientation.signs 1 0x7291)) = box12263_15_gram90_run32 := by decide +kernel

private theorem box12263_15_gram90_run : box12263_15_gram86_right.bind (run row12263Orientation.signs 33 0x7291927121303210219772b6b296917492712130321074ba2197b4a6917491a464baa9b7b497649797b672b6b986b286928682b5b2a5b9859586826565b865a8a8b6) = box12263_15_gram90_run32 :=
  run_from_eq row12263Orientation.signs 32 1 0x7291927121303210219772b6b296917492712130321074ba2197b4a6917491a464baa9b7b497649797b672b6b986b286928682b5b2a5b9859586826565b865a8a8b6 box12263_15_gram90_run0_eq (box12263_15_gram90_run32_eq)

def box12263_15_gram90 : Tree 12 := .close 33 0x7291927121303210219772b6b296917492712130321074ba2197b4a6917491a464baa9b7b497649797b672b6b986b286928682b5b2a5b9859586826565b865a8a8b6
private theorem box12263_15_gram90_checked : box12263_15_gram90.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram86_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram90_run (by decide +kernel)

def box12263_15_gram86 : Tree 12 := .split 0 0x0 8 11 (-142265425513501) box12263_15_gram87 box12263_15_gram90
private theorem box12263_15_gram86_checked : box12263_15_gram86.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram85_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram86_run box12263_15_gram86_left_eq box12263_15_gram86_right_eq box12263_15_gram87_checked box12263_15_gram90_checked

private def box12263_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram85_right.bind (run row12263Orientation.signs 7 0xa9b7b985a586958665b865a8a8b6))).map Grid.toRows)
private def box12263_15_gram91_run0 : Option (Grid 12) := box12263_15_gram91_run0Rows.map Grid.ofRows
private theorem box12263_15_gram91_run0_eq : (box12263_15_gram85_right.bind (run row12263Orientation.signs 7 0xa9b7b985a586958665b865a8a8b6)) = box12263_15_gram91_run0 := by decide +kernel

private theorem box12263_15_gram91_run : box12263_15_gram85_right.bind (run row12263Orientation.signs 7 0xa9b7b985a586958665b865a8a8b6) = box12263_15_gram91_run0 :=
  box12263_15_gram91_run0_eq

private def box12263_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram91_run0 0 0 8 11 (-142265425513501) false).map Grid.toRows)
private def box12263_15_gram91_left : Option (Grid 12) := box12263_15_gram91_leftRows.map Grid.ofRows
private theorem box12263_15_gram91_left_eq : splitChild? row12263Orientation.signs box12263_15_gram91_run0 0 0 8 11 (-142265425513501) false = box12263_15_gram91_left := by decide +kernel

private def box12263_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram91_run0 0 0 8 11 (-142265425513501) true).map Grid.toRows)
private def box12263_15_gram91_right : Option (Grid 12) := box12263_15_gram91_rightRows.map Grid.ofRows
private theorem box12263_15_gram91_right_eq : splitChild? row12263Orientation.signs box12263_15_gram91_run0 0 0 8 11 (-142265425513501) true = box12263_15_gram91_right := by decide +kernel

private def box12263_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram91_left.bind (run row12263Orientation.signs 32 0x219792b672b6b296b276b985729192712130321032a872b6b286a28682b5213032a8b286a28682b5917497a69586b286826591a465b865a8a9b6a8b6b986b985))).map Grid.toRows)
private def box12263_15_gram92_run0 : Option (Grid 12) := box12263_15_gram92_run0Rows.map Grid.ofRows
private theorem box12263_15_gram92_run0_eq : (box12263_15_gram91_left.bind (run row12263Orientation.signs 32 0x219792b672b6b296b276b985729192712130321032a872b6b286a28682b5213032a8b286a28682b5917497a69586b286826591a465b865a8a9b6a8b6b986b985)) = box12263_15_gram92_run0 := by decide +kernel

private theorem box12263_15_gram92_run : box12263_15_gram91_left.bind (run row12263Orientation.signs 32 0x219792b672b6b296b276b985729192712130321032a872b6b286a28682b5213032a8b286a28682b5917497a69586b286826591a465b865a8a9b6a8b6b986b985) = box12263_15_gram92_run0 :=
  box12263_15_gram92_run0_eq

def box12263_15_gram92 : Tree 12 := .close 32 0x219792b672b6b296b276b985729192712130321032a872b6b286a28682b5213032a8b286a28682b5917497a69586b286826591a465b865a8a9b6a8b6b986b985
private theorem box12263_15_gram92_checked : box12263_15_gram92.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram91_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram92_run (by decide +kernel)

private def box12263_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram91_right.bind (run row12263Orientation.signs 32 0x7291927197212130321032a8219772b6b286a28682b591749271213032a872b697a6b286a28682b59174a9b6b28682b5b2a5826591a4a5b365b853b865a8a9b7b387a8b687b6b985))).map Grid.toRows)
private def box12263_15_gram93_run0 : Option (Grid 12) := box12263_15_gram93_run0Rows.map Grid.ofRows
private theorem box12263_15_gram93_run0_eq : (box12263_15_gram91_right.bind (run row12263Orientation.signs 32 0x7291927197212130321032a8219772b6b286a28682b591749271213032a872b697a6b286a28682b59174a9b6b28682b5b2a5826591a4a5b365b853b865a8a9b7b387a8b687b6b985)) = box12263_15_gram93_run0 := by decide +kernel

private def box12263_15_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram93_run0.bind (run row12263Orientation.signs 4 0x7291927197212130))).map Grid.toRows)
private def box12263_15_gram93_run32 : Option (Grid 12) := box12263_15_gram93_run32Rows.map Grid.ofRows
private theorem box12263_15_gram93_run32_eq : (box12263_15_gram93_run0.bind (run row12263Orientation.signs 4 0x7291927197212130)) = box12263_15_gram93_run32 := by decide +kernel

private theorem box12263_15_gram93_run : box12263_15_gram91_right.bind (run row12263Orientation.signs 36 0x7291927197212130321032a8219772b6b286a28682b591749271213032a872b697a6b286a28682b59174a9b6b28682b5b2a5826591a4a5b365b853b865a8a9b7b387a8b687b6b985) = box12263_15_gram93_run32 :=
  run_from_eq row12263Orientation.signs 32 4 0x7291927197212130321032a8219772b6b286a28682b591749271213032a872b697a6b286a28682b59174a9b6b28682b5b2a5826591a4a5b365b853b865a8a9b7b387a8b687b6b985 box12263_15_gram93_run0_eq (box12263_15_gram93_run32_eq)

def box12263_15_gram93 : Tree 12 := .close 36 0x7291927197212130321032a8219772b6b286a28682b591749271213032a872b697a6b286a28682b59174a9b6b28682b5b2a5826591a4a5b365b853b865a8a9b7b387a8b687b6b985
private theorem box12263_15_gram93_checked : box12263_15_gram93.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram91_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram93_run (by decide +kernel)

def box12263_15_gram91 : Tree 12 := .split 7 0xa9b7b985a586958665b865a8a8b6 8 11 (-142265425513501) box12263_15_gram92 box12263_15_gram93
private theorem box12263_15_gram91_checked : box12263_15_gram91.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram91_run box12263_15_gram91_left_eq box12263_15_gram91_right_eq box12263_15_gram92_checked box12263_15_gram93_checked

def box12263_15_gram85 : Tree 12 := .split 2 0xa8b787b6 6 8 (-52354182665582) box12263_15_gram86 box12263_15_gram91
private theorem box12263_15_gram85_checked : box12263_15_gram85.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram85_run box12263_15_gram85_left_eq box12263_15_gram85_right_eq box12263_15_gram86_checked box12263_15_gram91_checked

def box12263_15_gram61 : Tree 12 := .split 0 0x0 8 11 (-164743236225480) box12263_15_gram62 box12263_15_gram85
theorem box12263_15_gram61_checked : box12263_15_gram61.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram61_run box12263_15_gram61_left_eq box12263_15_gram61_right_eq box12263_15_gram62_checked box12263_15_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
