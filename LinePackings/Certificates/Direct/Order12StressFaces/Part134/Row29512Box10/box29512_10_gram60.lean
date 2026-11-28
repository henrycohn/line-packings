module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.Bounds

/-! # Gram checks for row 29512 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram59_left.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
private def box29512_10_gram60_run0 : Option (Grid 12) := box29512_10_gram60_run0Rows.map Grid.ofRows
private theorem box29512_10_gram60_run0_eq : (box29512_10_gram59_left.bind (run row29512Orientation.signs 1 0x8340)) = box29512_10_gram60_run0 := by decide +kernel

private theorem box29512_10_gram60_run : box29512_10_gram59_left.bind (run row29512Orientation.signs 1 0x8340) = box29512_10_gram60_run0 :=
  box29512_10_gram60_run0_eq

private def box29512_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram60_run0 0 0 0 8 (185444990900470) false).map Grid.toRows)
private def box29512_10_gram60_left : Option (Grid 12) := box29512_10_gram60_leftRows.map Grid.ofRows
private theorem box29512_10_gram60_left_eq : splitChild? row29512Orientation.signs box29512_10_gram60_run0 0 0 0 8 (185444990900470) false = box29512_10_gram60_left := by decide +kernel

private def box29512_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram60_run0 0 0 0 8 (185444990900470) true).map Grid.toRows)
private def box29512_10_gram60_right : Option (Grid 12) := box29512_10_gram60_rightRows.map Grid.ofRows
private theorem box29512_10_gram60_right_eq : splitChild? row29512Orientation.signs box29512_10_gram60_run0 0 0 0 8 (185444990900470) true = box29512_10_gram60_right := by decide +kernel

private def box29512_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram60_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_10_gram61_run0 : Option (Grid 12) := box29512_10_gram61_run0Rows.map Grid.ofRows
private theorem box29512_10_gram61_run0_eq : (box29512_10_gram60_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_10_gram61_run0 := by decide +kernel

private theorem box29512_10_gram61_run : box29512_10_gram60_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_10_gram61_run0 :=
  box29512_10_gram61_run0_eq

private def box29512_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram61_run0 0 0 4 8 (-104663326036355) false).map Grid.toRows)
private def box29512_10_gram61_left : Option (Grid 12) := box29512_10_gram61_leftRows.map Grid.ofRows
private theorem box29512_10_gram61_left_eq : splitChild? row29512Orientation.signs box29512_10_gram61_run0 0 0 4 8 (-104663326036355) false = box29512_10_gram61_left := by decide +kernel

private def box29512_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram61_run0 0 0 4 8 (-104663326036355) true).map Grid.toRows)
private def box29512_10_gram61_right : Option (Grid 12) := box29512_10_gram61_rightRows.map Grid.ofRows
private theorem box29512_10_gram61_right_eq : splitChild? row29512Orientation.signs box29512_10_gram61_run0 0 0 4 8 (-104663326036355) true = box29512_10_gram61_right := by decide +kernel

private def box29512_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram61_left.bind (run row29512Orientation.signs 8 0xa2832130a28487914280328083408140))).map Grid.toRows)
private def box29512_10_gram62_run0 : Option (Grid 12) := box29512_10_gram62_run0Rows.map Grid.ofRows
private theorem box29512_10_gram62_run0_eq : (box29512_10_gram61_left.bind (run row29512Orientation.signs 8 0xa2832130a28487914280328083408140)) = box29512_10_gram62_run0 := by decide +kernel

private theorem box29512_10_gram62_run : box29512_10_gram61_left.bind (run row29512Orientation.signs 8 0xa2832130a28487914280328083408140) = box29512_10_gram62_run0 :=
  box29512_10_gram62_run0_eq

private def box29512_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram62_run0 0 0 0 8 (174241647293318) false).map Grid.toRows)
private def box29512_10_gram62_left : Option (Grid 12) := box29512_10_gram62_leftRows.map Grid.ofRows
private theorem box29512_10_gram62_left_eq : splitChild? row29512Orientation.signs box29512_10_gram62_run0 0 0 0 8 (174241647293318) false = box29512_10_gram62_left := by decide +kernel

private def box29512_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram62_run0 0 0 0 8 (174241647293318) true).map Grid.toRows)
private def box29512_10_gram62_right : Option (Grid 12) := box29512_10_gram62_rightRows.map Grid.ofRows
private theorem box29512_10_gram62_right_eq : splitChild? row29512Orientation.signs box29512_10_gram62_run0 0 0 0 8 (174241647293318) true = box29512_10_gram62_right := by decide +kernel

private def box29512_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram62_left.bind (run row29512Orientation.signs 19 0xa165a6846184648161a564727681a651618761a5a68581a4a184a13276814280328087408140))).map Grid.toRows)
private def box29512_10_gram63_run0 : Option (Grid 12) := box29512_10_gram63_run0Rows.map Grid.ofRows
private theorem box29512_10_gram63_run0_eq : (box29512_10_gram62_left.bind (run row29512Orientation.signs 19 0xa165a6846184648161a564727681a651618761a5a68581a4a184a13276814280328087408140)) = box29512_10_gram63_run0 := by decide +kernel

private theorem box29512_10_gram63_run : box29512_10_gram62_left.bind (run row29512Orientation.signs 19 0xa165a6846184648161a564727681a651618761a5a68581a4a184a13276814280328087408140) = box29512_10_gram63_run0 :=
  box29512_10_gram63_run0_eq

def box29512_10_gram63 : Tree 12 := .close 19 0xa165a6846184648161a564727681a651618761a5a68581a4a184a13276814280328087408140
private theorem box29512_10_gram63_checked : box29512_10_gram63.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram63_run (by decide +kernel)

private def box29512_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram62_right.bind (run row29512Orientation.signs 10 0x6420618761a5a685a1848742a132428032808340))).map Grid.toRows)
private def box29512_10_gram64_run0 : Option (Grid 12) := box29512_10_gram64_run0Rows.map Grid.ofRows
private theorem box29512_10_gram64_run0_eq : (box29512_10_gram62_right.bind (run row29512Orientation.signs 10 0x6420618761a5a685a1848742a132428032808340)) = box29512_10_gram64_run0 := by decide +kernel

private theorem box29512_10_gram64_run : box29512_10_gram62_right.bind (run row29512Orientation.signs 10 0x6420618761a5a685a1848742a132428032808340) = box29512_10_gram64_run0 :=
  box29512_10_gram64_run0_eq

private def box29512_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram64_run0 0 0 4 8 (-110396012262934) false).map Grid.toRows)
private def box29512_10_gram64_left : Option (Grid 12) := box29512_10_gram64_leftRows.map Grid.ofRows
private theorem box29512_10_gram64_left_eq : splitChild? row29512Orientation.signs box29512_10_gram64_run0 0 0 4 8 (-110396012262934) false = box29512_10_gram64_left := by decide +kernel

private def box29512_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram64_run0 0 0 4 8 (-110396012262934) true).map Grid.toRows)
private def box29512_10_gram64_right : Option (Grid 12) := box29512_10_gram64_rightRows.map Grid.ofRows
private theorem box29512_10_gram64_right_eq : splitChild? row29512Orientation.signs box29512_10_gram64_run0 0 0 4 8 (-110396012262934) true = box29512_10_gram64_right := by decide +kernel

private def box29512_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram64_left.bind (run row29512Orientation.signs 8 0xa165a684618464727681648142808140))).map Grid.toRows)
private def box29512_10_gram65_run0 : Option (Grid 12) := box29512_10_gram65_run0Rows.map Grid.ofRows
private theorem box29512_10_gram65_run0_eq : (box29512_10_gram64_left.bind (run row29512Orientation.signs 8 0xa165a684618464727681648142808140)) = box29512_10_gram65_run0 := by decide +kernel

private theorem box29512_10_gram65_run : box29512_10_gram64_left.bind (run row29512Orientation.signs 8 0xa165a684618464727681648142808140) = box29512_10_gram65_run0 :=
  box29512_10_gram65_run0_eq

def box29512_10_gram65 : Tree 12 := .close 8 0xa165a684618464727681648142808140
private theorem box29512_10_gram65_checked : box29512_10_gram65.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram64_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram65_run (by decide +kernel)

private def box29512_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram64_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464727681648142808140))).map Grid.toRows)
private def box29512_10_gram66_run0 : Option (Grid 12) := box29512_10_gram66_run0Rows.map Grid.ofRows
private theorem box29512_10_gram66_run0_eq : (box29512_10_gram64_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464727681648142808140)) = box29512_10_gram66_run0 := by decide +kernel

private theorem box29512_10_gram66_run : box29512_10_gram64_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464727681648142808140) = box29512_10_gram66_run0 :=
  box29512_10_gram66_run0_eq

def box29512_10_gram66 : Tree 12 := .close 9 0xa165a684a184618464727681648142808140
private theorem box29512_10_gram66_checked : box29512_10_gram66.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram66_run (by decide +kernel)

def box29512_10_gram64 : Tree 12 := .split 10 0x6420618761a5a685a1848742a132428032808340 4 8 (-110396012262934) box29512_10_gram65 box29512_10_gram66
private theorem box29512_10_gram64_checked : box29512_10_gram64.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram62_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram64_run box29512_10_gram64_left_eq box29512_10_gram64_right_eq box29512_10_gram65_checked box29512_10_gram66_checked

def box29512_10_gram62 : Tree 12 := .split 8 0xa2832130a28487914280328083408140 0 8 (174241647293318) box29512_10_gram63 box29512_10_gram64
private theorem box29512_10_gram62_checked : box29512_10_gram62.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram61_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram62_run box29512_10_gram62_left_eq box29512_10_gram62_right_eq box29512_10_gram63_checked box29512_10_gram64_checked

private def box29512_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram61_right.bind (run row29512Orientation.signs 3 0xa28487424280))).map Grid.toRows)
private def box29512_10_gram67_run0 : Option (Grid 12) := box29512_10_gram67_run0Rows.map Grid.ofRows
private theorem box29512_10_gram67_run0_eq : (box29512_10_gram61_right.bind (run row29512Orientation.signs 3 0xa28487424280)) = box29512_10_gram67_run0 := by decide +kernel

private theorem box29512_10_gram67_run : box29512_10_gram61_right.bind (run row29512Orientation.signs 3 0xa28487424280) = box29512_10_gram67_run0 :=
  box29512_10_gram67_run0_eq

private def box29512_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram67_run0 0 0 0 8 (174241647293318) false).map Grid.toRows)
private def box29512_10_gram67_left : Option (Grid 12) := box29512_10_gram67_leftRows.map Grid.ofRows
private theorem box29512_10_gram67_left_eq : splitChild? row29512Orientation.signs box29512_10_gram67_run0 0 0 0 8 (174241647293318) false = box29512_10_gram67_left := by decide +kernel

private def box29512_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram67_run0 0 0 0 8 (174241647293318) true).map Grid.toRows)
private def box29512_10_gram67_right : Option (Grid 12) := box29512_10_gram67_rightRows.map Grid.ofRows
private theorem box29512_10_gram67_right_eq : splitChild? row29512Orientation.signs box29512_10_gram67_run0 0 0 0 8 (174241647293318) true = box29512_10_gram67_right := by decide +kernel

private def box29512_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram67_left.bind (run row29512Orientation.signs 28 0x41a8817661a5a16581a47681a651618761a5a16581a4a65376816381a140a13063206187a6857184a084a082872176803280874083408140))).map Grid.toRows)
private def box29512_10_gram68_run0 : Option (Grid 12) := box29512_10_gram68_run0Rows.map Grid.ofRows
private theorem box29512_10_gram68_run0_eq : (box29512_10_gram67_left.bind (run row29512Orientation.signs 28 0x41a8817661a5a16581a47681a651618761a5a16581a4a65376816381a140a13063206187a6857184a084a082872176803280874083408140)) = box29512_10_gram68_run0 := by decide +kernel

private theorem box29512_10_gram68_run : box29512_10_gram67_left.bind (run row29512Orientation.signs 28 0x41a8817661a5a16581a47681a651618761a5a16581a4a65376816381a140a13063206187a6857184a084a082872176803280874083408140) = box29512_10_gram68_run0 :=
  box29512_10_gram68_run0_eq

def box29512_10_gram68 : Tree 12 := .close 28 0x41a8817661a5a16581a47681a651618761a5a16581a4a65376816381a140a13063206187a6857184a084a082872176803280874083408140
private theorem box29512_10_gram68_checked : box29512_10_gram68.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram68_run (by decide +kernel)

private def box29512_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram67_right.bind (run row29512Orientation.signs 14 0xa65161a5a65161a5a651618761a5a18476816420a187a78487408140))).map Grid.toRows)
private def box29512_10_gram69_run0 : Option (Grid 12) := box29512_10_gram69_run0Rows.map Grid.ofRows
private theorem box29512_10_gram69_run0_eq : (box29512_10_gram67_right.bind (run row29512Orientation.signs 14 0xa65161a5a65161a5a651618761a5a18476816420a187a78487408140)) = box29512_10_gram69_run0 := by decide +kernel

private theorem box29512_10_gram69_run : box29512_10_gram67_right.bind (run row29512Orientation.signs 14 0xa65161a5a65161a5a651618761a5a18476816420a187a78487408140) = box29512_10_gram69_run0 :=
  box29512_10_gram69_run0_eq

private def box29512_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram69_run0 0 0 4 8 (-98930639809776) false).map Grid.toRows)
private def box29512_10_gram69_left : Option (Grid 12) := box29512_10_gram69_leftRows.map Grid.ofRows
private theorem box29512_10_gram69_left_eq : splitChild? row29512Orientation.signs box29512_10_gram69_run0 0 0 4 8 (-98930639809776) false = box29512_10_gram69_left := by decide +kernel

private def box29512_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram69_run0 0 0 4 8 (-98930639809776) true).map Grid.toRows)
private def box29512_10_gram69_right : Option (Grid 12) := box29512_10_gram69_rightRows.map Grid.ofRows
private theorem box29512_10_gram69_right_eq : splitChild? row29512Orientation.signs box29512_10_gram69_run0 0 0 4 8 (-98930639809776) true = box29512_10_gram69_right := by decide +kernel

private def box29512_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram69_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140))).map Grid.toRows)
private def box29512_10_gram70_run0 : Option (Grid 12) := box29512_10_gram70_run0Rows.map Grid.ofRows
private theorem box29512_10_gram70_run0_eq : (box29512_10_gram69_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140)) = box29512_10_gram70_run0 := by decide +kernel

private theorem box29512_10_gram70_run : box29512_10_gram69_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140) = box29512_10_gram70_run0 :=
  box29512_10_gram70_run0_eq

def box29512_10_gram70 : Tree 12 := .close 8 0xa165a684a18461846472648142808140
private theorem box29512_10_gram70_checked : box29512_10_gram70.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram70_run (by decide +kernel)

private def box29512_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram69_right.bind (run row29512Orientation.signs 23 0x817661a5a16581a4a684768471846481a65187212140718661a5a165a6847684a184618464726481428087408140))).map Grid.toRows)
private def box29512_10_gram71_run0 : Option (Grid 12) := box29512_10_gram71_run0Rows.map Grid.ofRows
private theorem box29512_10_gram71_run0_eq : (box29512_10_gram69_right.bind (run row29512Orientation.signs 23 0x817661a5a16581a4a684768471846481a65187212140718661a5a165a6847684a184618464726481428087408140)) = box29512_10_gram71_run0 := by decide +kernel

private theorem box29512_10_gram71_run : box29512_10_gram69_right.bind (run row29512Orientation.signs 23 0x817661a5a16581a4a684768471846481a65187212140718661a5a165a6847684a184618464726481428087408140) = box29512_10_gram71_run0 :=
  box29512_10_gram71_run0_eq

def box29512_10_gram71 : Tree 12 := .close 23 0x817661a5a16581a4a684768471846481a65187212140718661a5a165a6847684a184618464726481428087408140
private theorem box29512_10_gram71_checked : box29512_10_gram71.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram71_run (by decide +kernel)

def box29512_10_gram69 : Tree 12 := .split 14 0xa65161a5a65161a5a651618761a5a18476816420a187a78487408140 4 8 (-98930639809776) box29512_10_gram70 box29512_10_gram71
private theorem box29512_10_gram69_checked : box29512_10_gram69.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram67_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram69_run box29512_10_gram69_left_eq box29512_10_gram69_right_eq box29512_10_gram70_checked box29512_10_gram71_checked

def box29512_10_gram67 : Tree 12 := .split 3 0xa28487424280 0 8 (174241647293318) box29512_10_gram68 box29512_10_gram69
private theorem box29512_10_gram67_checked : box29512_10_gram67.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram61_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram67_run box29512_10_gram67_left_eq box29512_10_gram67_right_eq box29512_10_gram68_checked box29512_10_gram69_checked

def box29512_10_gram61 : Tree 12 := .split 1 0x8130 4 8 (-104663326036355) box29512_10_gram62 box29512_10_gram67
private theorem box29512_10_gram61_checked : box29512_10_gram61.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram61_run box29512_10_gram61_left_eq box29512_10_gram61_right_eq box29512_10_gram62_checked box29512_10_gram67_checked

private def box29512_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram60_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_10_gram72_run0 : Option (Grid 12) := box29512_10_gram72_run0Rows.map Grid.ofRows
private theorem box29512_10_gram72_run0_eq : (box29512_10_gram60_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_10_gram72_run0 := by decide +kernel

private theorem box29512_10_gram72_run : box29512_10_gram60_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_10_gram72_run0 :=
  box29512_10_gram72_run0_eq

private def box29512_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram72_run0 0 0 4 8 (-104663326036355) false).map Grid.toRows)
private def box29512_10_gram72_left : Option (Grid 12) := box29512_10_gram72_leftRows.map Grid.ofRows
private theorem box29512_10_gram72_left_eq : splitChild? row29512Orientation.signs box29512_10_gram72_run0 0 0 4 8 (-104663326036355) false = box29512_10_gram72_left := by decide +kernel

private def box29512_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram72_run0 0 0 4 8 (-104663326036355) true).map Grid.toRows)
private def box29512_10_gram72_right : Option (Grid 12) := box29512_10_gram72_rightRows.map Grid.ofRows
private theorem box29512_10_gram72_right_eq : splitChild? row29512Orientation.signs box29512_10_gram72_run0 0 0 4 8 (-104663326036355) true = box29512_10_gram72_right := by decide +kernel

private def box29512_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram72_left.bind (run row29512Orientation.signs 2 0x8130a284))).map Grid.toRows)
private def box29512_10_gram73_run0 : Option (Grid 12) := box29512_10_gram73_run0Rows.map Grid.ofRows
private theorem box29512_10_gram73_run0_eq : (box29512_10_gram72_left.bind (run row29512Orientation.signs 2 0x8130a284)) = box29512_10_gram73_run0 := by decide +kernel

private theorem box29512_10_gram73_run : box29512_10_gram72_left.bind (run row29512Orientation.signs 2 0x8130a284) = box29512_10_gram73_run0 :=
  box29512_10_gram73_run0_eq

private def box29512_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram73_run0 0 0 0 8 (196648334507622) false).map Grid.toRows)
private def box29512_10_gram73_left : Option (Grid 12) := box29512_10_gram73_leftRows.map Grid.ofRows
private theorem box29512_10_gram73_left_eq : splitChild? row29512Orientation.signs box29512_10_gram73_run0 0 0 0 8 (196648334507622) false = box29512_10_gram73_left := by decide +kernel

private def box29512_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram73_run0 0 0 0 8 (196648334507622) true).map Grid.toRows)
private def box29512_10_gram73_right : Option (Grid 12) := box29512_10_gram73_rightRows.map Grid.ofRows
private theorem box29512_10_gram73_right_eq : splitChild? row29512Orientation.signs box29512_10_gram73_run0 0 0 0 8 (196648334507622) true = box29512_10_gram73_right := by decide +kernel

private def box29512_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram73_left.bind (run row29512Orientation.signs 12 0x6432638161a5a184a13221306320a2844280328083408140))).map Grid.toRows)
private def box29512_10_gram74_run0 : Option (Grid 12) := box29512_10_gram74_run0Rows.map Grid.ofRows
private theorem box29512_10_gram74_run0_eq : (box29512_10_gram73_left.bind (run row29512Orientation.signs 12 0x6432638161a5a184a13221306320a2844280328083408140)) = box29512_10_gram74_run0 := by decide +kernel

private theorem box29512_10_gram74_run : box29512_10_gram73_left.bind (run row29512Orientation.signs 12 0x6432638161a5a184a13221306320a2844280328083408140) = box29512_10_gram74_run0 :=
  box29512_10_gram74_run0_eq

private def box29512_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram74_run0 0 0 4 8 (-110396012262934) false).map Grid.toRows)
private def box29512_10_gram74_left : Option (Grid 12) := box29512_10_gram74_leftRows.map Grid.ofRows
private theorem box29512_10_gram74_left_eq : splitChild? row29512Orientation.signs box29512_10_gram74_run0 0 0 4 8 (-110396012262934) false = box29512_10_gram74_left := by decide +kernel

private def box29512_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram74_run0 0 0 4 8 (-110396012262934) true).map Grid.toRows)
private def box29512_10_gram74_right : Option (Grid 12) := box29512_10_gram74_rightRows.map Grid.ofRows
private theorem box29512_10_gram74_right_eq : splitChild? row29512Orientation.signs box29512_10_gram74_run0 0 0 4 8 (-110396012262934) true = box29512_10_gram74_right := by decide +kernel

private def box29512_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram74_left.bind (run row29512Orientation.signs 3 0x61a5a6857681))).map Grid.toRows)
private def box29512_10_gram75_run0 : Option (Grid 12) := box29512_10_gram75_run0Rows.map Grid.ofRows
private theorem box29512_10_gram75_run0_eq : (box29512_10_gram74_left.bind (run row29512Orientation.signs 3 0x61a5a6857681)) = box29512_10_gram75_run0 := by decide +kernel

private theorem box29512_10_gram75_run : box29512_10_gram74_left.bind (run row29512Orientation.signs 3 0x61a5a6857681) = box29512_10_gram75_run0 :=
  box29512_10_gram75_run0_eq

private def box29512_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram75_run0 0 0 0 8 (191046662704046) false).map Grid.toRows)
private def box29512_10_gram75_left : Option (Grid 12) := box29512_10_gram75_leftRows.map Grid.ofRows
private theorem box29512_10_gram75_left_eq : splitChild? row29512Orientation.signs box29512_10_gram75_run0 0 0 0 8 (191046662704046) false = box29512_10_gram75_left := by decide +kernel

private def box29512_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram75_run0 0 0 0 8 (191046662704046) true).map Grid.toRows)
private def box29512_10_gram75_right : Option (Grid 12) := box29512_10_gram75_rightRows.map Grid.ofRows
private theorem box29512_10_gram75_right_eq : splitChild? row29512Orientation.signs box29512_10_gram75_run0 0 0 0 8 (191046662704046) true = box29512_10_gram75_right := by decide +kernel

private def box29512_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram75_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140))).map Grid.toRows)
private def box29512_10_gram76_run0 : Option (Grid 12) := box29512_10_gram76_run0Rows.map Grid.ofRows
private theorem box29512_10_gram76_run0_eq : (box29512_10_gram75_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140)) = box29512_10_gram76_run0 := by decide +kernel

private theorem box29512_10_gram76_run : box29512_10_gram75_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140) = box29512_10_gram76_run0 :=
  box29512_10_gram76_run0_eq

def box29512_10_gram76 : Tree 12 := .close 7 0xa165a68461846472648142808140
private theorem box29512_10_gram76_checked : box29512_10_gram76.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram75_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram76_run (by decide +kernel)

private def box29512_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram75_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140))).map Grid.toRows)
private def box29512_10_gram77_run0 : Option (Grid 12) := box29512_10_gram77_run0Rows.map Grid.ofRows
private theorem box29512_10_gram77_run0_eq : (box29512_10_gram75_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140)) = box29512_10_gram77_run0 := by decide +kernel

private theorem box29512_10_gram77_run : box29512_10_gram75_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140) = box29512_10_gram77_run0 :=
  box29512_10_gram77_run0_eq

def box29512_10_gram77 : Tree 12 := .close 8 0xa165a684a18461846472648142808140
private theorem box29512_10_gram77_checked : box29512_10_gram77.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram75_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram77_run (by decide +kernel)

def box29512_10_gram75 : Tree 12 := .split 3 0x61a5a6857681 0 8 (191046662704046) box29512_10_gram76 box29512_10_gram77
private theorem box29512_10_gram75_checked : box29512_10_gram75.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram74_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram75_run box29512_10_gram75_left_eq box29512_10_gram75_right_eq box29512_10_gram76_checked box29512_10_gram77_checked

private def box29512_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram74_right.bind (run row29512Orientation.signs 5 0x61a5a651618464727681))).map Grid.toRows)
private def box29512_10_gram78_run0 : Option (Grid 12) := box29512_10_gram78_run0Rows.map Grid.ofRows
private theorem box29512_10_gram78_run0_eq : (box29512_10_gram74_right.bind (run row29512Orientation.signs 5 0x61a5a651618464727681)) = box29512_10_gram78_run0 := by decide +kernel

private theorem box29512_10_gram78_run : box29512_10_gram74_right.bind (run row29512Orientation.signs 5 0x61a5a651618464727681) = box29512_10_gram78_run0 :=
  box29512_10_gram78_run0_eq

private def box29512_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram78_run0 0 0 0 8 (191046662704046) false).map Grid.toRows)
private def box29512_10_gram78_left : Option (Grid 12) := box29512_10_gram78_leftRows.map Grid.ofRows
private theorem box29512_10_gram78_left_eq : splitChild? row29512Orientation.signs box29512_10_gram78_run0 0 0 0 8 (191046662704046) false = box29512_10_gram78_left := by decide +kernel

private def box29512_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram78_run0 0 0 0 8 (191046662704046) true).map Grid.toRows)
private def box29512_10_gram78_right : Option (Grid 12) := box29512_10_gram78_rightRows.map Grid.ofRows
private theorem box29512_10_gram78_right_eq : splitChild? row29512Orientation.signs box29512_10_gram78_run0 0 0 0 8 (191046662704046) true = box29512_10_gram78_right := by decide +kernel

private def box29512_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram78_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140))).map Grid.toRows)
private def box29512_10_gram79_run0 : Option (Grid 12) := box29512_10_gram79_run0Rows.map Grid.ofRows
private theorem box29512_10_gram79_run0_eq : (box29512_10_gram78_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140)) = box29512_10_gram79_run0 := by decide +kernel

private theorem box29512_10_gram79_run : box29512_10_gram78_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140) = box29512_10_gram79_run0 :=
  box29512_10_gram79_run0_eq

def box29512_10_gram79 : Tree 12 := .close 7 0xa165a68461846472648142808140
private theorem box29512_10_gram79_checked : box29512_10_gram79.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram78_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram79_run (by decide +kernel)

private def box29512_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram78_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140))).map Grid.toRows)
private def box29512_10_gram80_run0 : Option (Grid 12) := box29512_10_gram80_run0Rows.map Grid.ofRows
private theorem box29512_10_gram80_run0_eq : (box29512_10_gram78_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140)) = box29512_10_gram80_run0 := by decide +kernel

private theorem box29512_10_gram80_run : box29512_10_gram78_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140) = box29512_10_gram80_run0 :=
  box29512_10_gram80_run0_eq

def box29512_10_gram80 : Tree 12 := .close 8 0xa165a684a18461846472648142808140
private theorem box29512_10_gram80_checked : box29512_10_gram80.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram80_run (by decide +kernel)

def box29512_10_gram78 : Tree 12 := .split 5 0x61a5a651618464727681 0 8 (191046662704046) box29512_10_gram79 box29512_10_gram80
private theorem box29512_10_gram78_checked : box29512_10_gram78.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram74_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram78_run box29512_10_gram78_left_eq box29512_10_gram78_right_eq box29512_10_gram79_checked box29512_10_gram80_checked

def box29512_10_gram74 : Tree 12 := .split 12 0x6432638161a5a184a13221306320a2844280328083408140 4 8 (-110396012262934) box29512_10_gram75 box29512_10_gram78
private theorem box29512_10_gram74_checked : box29512_10_gram74.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram73_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram74_run box29512_10_gram74_left_eq box29512_10_gram74_right_eq box29512_10_gram75_checked box29512_10_gram78_checked

private def box29512_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram73_right.bind (run row29512Orientation.signs 17 0x7082872187a4a740a084a04161a5a184a1322130a283328087408340814081308320))).map Grid.toRows)
private def box29512_10_gram81_run0 : Option (Grid 12) := box29512_10_gram81_run0Rows.map Grid.ofRows
private theorem box29512_10_gram81_run0_eq : (box29512_10_gram73_right.bind (run row29512Orientation.signs 17 0x7082872187a4a740a084a04161a5a184a1322130a283328087408340814081308320)) = box29512_10_gram81_run0 := by decide +kernel

private theorem box29512_10_gram81_run : box29512_10_gram73_right.bind (run row29512Orientation.signs 17 0x7082872187a4a740a084a04161a5a184a1322130a283328087408340814081308320) = box29512_10_gram81_run0 :=
  box29512_10_gram81_run0_eq

private def box29512_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram81_run0 0 0 4 8 (-110396012262934) false).map Grid.toRows)
private def box29512_10_gram81_left : Option (Grid 12) := box29512_10_gram81_leftRows.map Grid.ofRows
private theorem box29512_10_gram81_left_eq : splitChild? row29512Orientation.signs box29512_10_gram81_run0 0 0 4 8 (-110396012262934) false = box29512_10_gram81_left := by decide +kernel

private def box29512_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram81_run0 0 0 4 8 (-110396012262934) true).map Grid.toRows)
private def box29512_10_gram81_right : Option (Grid 12) := box29512_10_gram81_rightRows.map Grid.ofRows
private theorem box29512_10_gram81_right_eq : splitChild? row29512Orientation.signs box29512_10_gram81_run0 0 0 4 8 (-110396012262934) true = box29512_10_gram81_right := by decide +kernel

private def box29512_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram81_left.bind (run row29512Orientation.signs 32 0xa165a68486726172768164818671876187217621714021303210648761a5a684708286726172768164818721714021303210648770828672617276816481872171402130321061a5a685a1842183708287218740834081407140))).map Grid.toRows)
private def box29512_10_gram82_run0 : Option (Grid 12) := box29512_10_gram82_run0Rows.map Grid.ofRows
private theorem box29512_10_gram82_run0_eq : (box29512_10_gram81_left.bind (run row29512Orientation.signs 32 0xa165a68486726172768164818671876187217621714021303210648761a5a684708286726172768164818721714021303210648770828672617276816481872171402130321061a5a685a1842183708287218740834081407140)) = box29512_10_gram82_run0 := by decide +kernel

private def box29512_10_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram82_run0.bind (run row29512Orientation.signs 13 0xa165a68486726172768164818671876187217621714021303210))).map Grid.toRows)
private def box29512_10_gram82_run32 : Option (Grid 12) := box29512_10_gram82_run32Rows.map Grid.ofRows
private theorem box29512_10_gram82_run32_eq : (box29512_10_gram82_run0.bind (run row29512Orientation.signs 13 0xa165a68486726172768164818671876187217621714021303210)) = box29512_10_gram82_run32 := by decide +kernel

private theorem box29512_10_gram82_run : box29512_10_gram81_left.bind (run row29512Orientation.signs 45 0xa165a68486726172768164818671876187217621714021303210648761a5a684708286726172768164818721714021303210648770828672617276816481872171402130321061a5a685a1842183708287218740834081407140) = box29512_10_gram82_run32 :=
  run_from_eq row29512Orientation.signs 32 13 0xa165a68486726172768164818671876187217621714021303210648761a5a684708286726172768164818721714021303210648770828672617276816481872171402130321061a5a685a1842183708287218740834081407140 box29512_10_gram82_run0_eq (box29512_10_gram82_run32_eq)

def box29512_10_gram82 : Tree 12 := .close 45 0xa165a68486726172768164818671876187217621714021303210648761a5a684708286726172768164818721714021303210648770828672617276816481872171402130321061a5a685a1842183708287218740834081407140
private theorem box29512_10_gram82_checked : box29512_10_gram82.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram81_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram82_run (by decide +kernel)

private def box29512_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram81_right.bind (run row29512Orientation.signs 18 0x768464818740648761a5a685708261728740a18461842183708264727681428087408140))).map Grid.toRows)
private def box29512_10_gram83_run0 : Option (Grid 12) := box29512_10_gram83_run0Rows.map Grid.ofRows
private theorem box29512_10_gram83_run0_eq : (box29512_10_gram81_right.bind (run row29512Orientation.signs 18 0x768464818740648761a5a685708261728740a18461842183708264727681428087408140)) = box29512_10_gram83_run0 := by decide +kernel

private theorem box29512_10_gram83_run : box29512_10_gram81_right.bind (run row29512Orientation.signs 18 0x768464818740648761a5a685708261728740a18461842183708264727681428087408140) = box29512_10_gram83_run0 :=
  box29512_10_gram83_run0_eq

private def box29512_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram83_run0 0 0 0 8 (202250006311198) false).map Grid.toRows)
private def box29512_10_gram83_left : Option (Grid 12) := box29512_10_gram83_leftRows.map Grid.ofRows
private theorem box29512_10_gram83_left_eq : splitChild? row29512Orientation.signs box29512_10_gram83_run0 0 0 0 8 (202250006311198) false = box29512_10_gram83_left := by decide +kernel

private def box29512_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram83_run0 0 0 0 8 (202250006311198) true).map Grid.toRows)
private def box29512_10_gram83_right : Option (Grid 12) := box29512_10_gram83_rightRows.map Grid.ofRows
private theorem box29512_10_gram83_right_eq : splitChild? row29512Orientation.signs box29512_10_gram83_run0 0 0 0 8 (202250006311198) true = box29512_10_gram83_right := by decide +kernel

private def box29512_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram83_left.bind (run row29512Orientation.signs 7 0xa165a684a1846184647242808140))).map Grid.toRows)
private def box29512_10_gram84_run0 : Option (Grid 12) := box29512_10_gram84_run0Rows.map Grid.ofRows
private theorem box29512_10_gram84_run0_eq : (box29512_10_gram83_left.bind (run row29512Orientation.signs 7 0xa165a684a1846184647242808140)) = box29512_10_gram84_run0 := by decide +kernel

private theorem box29512_10_gram84_run : box29512_10_gram83_left.bind (run row29512Orientation.signs 7 0xa165a684a1846184647242808140) = box29512_10_gram84_run0 :=
  box29512_10_gram84_run0_eq

def box29512_10_gram84 : Tree 12 := .close 7 0xa165a684a1846184647242808140
private theorem box29512_10_gram84_checked : box29512_10_gram84.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram83_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram84_run (by decide +kernel)

private def box29512_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram83_right.bind (run row29512Orientation.signs 21 0xa761a651a641a7407140718661a5a165a6847684a1846184a08470828672647287426481428087408140))).map Grid.toRows)
private def box29512_10_gram85_run0 : Option (Grid 12) := box29512_10_gram85_run0Rows.map Grid.ofRows
private theorem box29512_10_gram85_run0_eq : (box29512_10_gram83_right.bind (run row29512Orientation.signs 21 0xa761a651a641a7407140718661a5a165a6847684a1846184a08470828672647287426481428087408140)) = box29512_10_gram85_run0 := by decide +kernel

private theorem box29512_10_gram85_run : box29512_10_gram83_right.bind (run row29512Orientation.signs 21 0xa761a651a641a7407140718661a5a165a6847684a1846184a08470828672647287426481428087408140) = box29512_10_gram85_run0 :=
  box29512_10_gram85_run0_eq

def box29512_10_gram85 : Tree 12 := .close 21 0xa761a651a641a7407140718661a5a165a6847684a1846184a08470828672647287426481428087408140
private theorem box29512_10_gram85_checked : box29512_10_gram85.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram83_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram85_run (by decide +kernel)

def box29512_10_gram83 : Tree 12 := .split 18 0x768464818740648761a5a685708261728740a18461842183708264727681428087408140 0 8 (202250006311198) box29512_10_gram84 box29512_10_gram85
private theorem box29512_10_gram83_checked : box29512_10_gram83.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram81_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram83_run box29512_10_gram83_left_eq box29512_10_gram83_right_eq box29512_10_gram84_checked box29512_10_gram85_checked

def box29512_10_gram81 : Tree 12 := .split 17 0x7082872187a4a740a084a04161a5a184a1322130a283328087408340814081308320 4 8 (-110396012262934) box29512_10_gram82 box29512_10_gram83
private theorem box29512_10_gram81_checked : box29512_10_gram81.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram73_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram81_run box29512_10_gram81_left_eq box29512_10_gram81_right_eq box29512_10_gram82_checked box29512_10_gram83_checked

def box29512_10_gram73 : Tree 12 := .split 2 0x8130a284 0 8 (196648334507622) box29512_10_gram74 box29512_10_gram81
private theorem box29512_10_gram73_checked : box29512_10_gram73.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram73_run box29512_10_gram73_left_eq box29512_10_gram73_right_eq box29512_10_gram74_checked box29512_10_gram81_checked

private theorem box29512_10_gram86_run : box29512_10_gram72_right.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram72_right :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram72_right

private def box29512_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram72_right 0 0 0 8 (196648334507622) false).map Grid.toRows)
private def box29512_10_gram86_left : Option (Grid 12) := box29512_10_gram86_leftRows.map Grid.ofRows
private theorem box29512_10_gram86_left_eq : splitChild? row29512Orientation.signs box29512_10_gram72_right 0 0 0 8 (196648334507622) false = box29512_10_gram86_left := by decide +kernel

private def box29512_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram72_right 0 0 0 8 (196648334507622) true).map Grid.toRows)
private def box29512_10_gram86_right : Option (Grid 12) := box29512_10_gram86_rightRows.map Grid.ofRows
private theorem box29512_10_gram86_right_eq : splitChild? row29512Orientation.signs box29512_10_gram72_right 0 0 0 8 (196648334507622) true = box29512_10_gram86_right := by decide +kernel

private def box29512_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram86_left.bind (run row29512Orientation.signs 19 0x61a5a65161a5a651a140618761a5a685a184a084a174a07487406420a7848742428081408130))).map Grid.toRows)
private def box29512_10_gram87_run0 : Option (Grid 12) := box29512_10_gram87_run0Rows.map Grid.ofRows
private theorem box29512_10_gram87_run0_eq : (box29512_10_gram86_left.bind (run row29512Orientation.signs 19 0x61a5a65161a5a651a140618761a5a685a184a084a174a07487406420a7848742428081408130)) = box29512_10_gram87_run0 := by decide +kernel

private theorem box29512_10_gram87_run : box29512_10_gram86_left.bind (run row29512Orientation.signs 19 0x61a5a65161a5a651a140618761a5a685a184a084a174a07487406420a7848742428081408130) = box29512_10_gram87_run0 :=
  box29512_10_gram87_run0_eq

private def box29512_10_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram87_run0 0 0 4 8 (-98930639809776) false).map Grid.toRows)
private def box29512_10_gram87_left : Option (Grid 12) := box29512_10_gram87_leftRows.map Grid.ofRows
private theorem box29512_10_gram87_left_eq : splitChild? row29512Orientation.signs box29512_10_gram87_run0 0 0 4 8 (-98930639809776) false = box29512_10_gram87_left := by decide +kernel

private def box29512_10_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram87_run0 0 0 4 8 (-98930639809776) true).map Grid.toRows)
private def box29512_10_gram87_right : Option (Grid 12) := box29512_10_gram87_rightRows.map Grid.ofRows
private theorem box29512_10_gram87_right_eq : splitChild? row29512Orientation.signs box29512_10_gram87_run0 0 0 4 8 (-98930639809776) true = box29512_10_gram87_right := by decide +kernel

private def box29512_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram87_left.bind (run row29512Orientation.signs 2 0x76846481))).map Grid.toRows)
private def box29512_10_gram88_run0 : Option (Grid 12) := box29512_10_gram88_run0Rows.map Grid.ofRows
private theorem box29512_10_gram88_run0_eq : (box29512_10_gram87_left.bind (run row29512Orientation.signs 2 0x76846481)) = box29512_10_gram88_run0 := by decide +kernel

private theorem box29512_10_gram88_run : box29512_10_gram87_left.bind (run row29512Orientation.signs 2 0x76846481) = box29512_10_gram88_run0 :=
  box29512_10_gram88_run0_eq

private def box29512_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram88_run0 0 0 0 8 (191046662704046) false).map Grid.toRows)
private def box29512_10_gram88_left : Option (Grid 12) := box29512_10_gram88_leftRows.map Grid.ofRows
private theorem box29512_10_gram88_left_eq : splitChild? row29512Orientation.signs box29512_10_gram88_run0 0 0 0 8 (191046662704046) false = box29512_10_gram88_left := by decide +kernel

private def box29512_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram88_run0 0 0 0 8 (191046662704046) true).map Grid.toRows)
private def box29512_10_gram88_right : Option (Grid 12) := box29512_10_gram88_rightRows.map Grid.ofRows
private theorem box29512_10_gram88_right_eq : splitChild? row29512Orientation.signs box29512_10_gram88_run0 0 0 0 8 (191046662704046) true = box29512_10_gram88_right := by decide +kernel

private def box29512_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram88_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_10_gram89_run0 : Option (Grid 12) := box29512_10_gram89_run0Rows.map Grid.ofRows
private theorem box29512_10_gram89_run0_eq : (box29512_10_gram88_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_10_gram89_run0 := by decide +kernel

private theorem box29512_10_gram89_run : box29512_10_gram88_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_10_gram89_run0 :=
  box29512_10_gram89_run0_eq

def box29512_10_gram89 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_10_gram89_checked : box29512_10_gram89.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram88_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram89_run (by decide +kernel)

private def box29512_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram88_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_10_gram90_run0 : Option (Grid 12) := box29512_10_gram90_run0Rows.map Grid.ofRows
private theorem box29512_10_gram90_run0_eq : (box29512_10_gram88_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_10_gram90_run0 := by decide +kernel

private theorem box29512_10_gram90_run : box29512_10_gram88_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_10_gram90_run0 :=
  box29512_10_gram90_run0_eq

def box29512_10_gram90 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_10_gram90_checked : box29512_10_gram90.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram88_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram90_run (by decide +kernel)

def box29512_10_gram88 : Tree 12 := .split 2 0x76846481 0 8 (191046662704046) box29512_10_gram89 box29512_10_gram90
private theorem box29512_10_gram88_checked : box29512_10_gram88.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram87_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram88_run box29512_10_gram88_left_eq box29512_10_gram88_right_eq box29512_10_gram89_checked box29512_10_gram90_checked

private def box29512_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram87_right.bind (run row29512Orientation.signs 32 0x8674879197816481867176b996b797b67684718487919681648196b797b661a5768496816481a65196b797b661a5768496816481a65196b797b661a57684978196816481a65196b797b661a5a6847684a184718461849183647297819681768164814280874083408140))).map Grid.toRows)
private def box29512_10_gram91_run0 : Option (Grid 12) := box29512_10_gram91_run0Rows.map Grid.ofRows
private theorem box29512_10_gram91_run0_eq : (box29512_10_gram87_right.bind (run row29512Orientation.signs 32 0x8674879197816481867176b996b797b67684718487919681648196b797b661a5768496816481a65196b797b661a5768496816481a65196b797b661a57684978196816481a65196b797b661a5a6847684a184718461849183647297819681768164814280874083408140)) = box29512_10_gram91_run0 := by decide +kernel

private def box29512_10_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram91_run0.bind (run row29512Orientation.signs 21 0x8674879197816481867176b996b797b67684718487919681648196b797b661a5768496816481a65196b7))).map Grid.toRows)
private def box29512_10_gram91_run32 : Option (Grid 12) := box29512_10_gram91_run32Rows.map Grid.ofRows
private theorem box29512_10_gram91_run32_eq : (box29512_10_gram91_run0.bind (run row29512Orientation.signs 21 0x8674879197816481867176b996b797b67684718487919681648196b797b661a5768496816481a65196b7)) = box29512_10_gram91_run32 := by decide +kernel

private theorem box29512_10_gram91_run : box29512_10_gram87_right.bind (run row29512Orientation.signs 53 0x8674879197816481867176b996b797b67684718487919681648196b797b661a5768496816481a65196b797b661a5768496816481a65196b797b661a57684978196816481a65196b797b661a5a6847684a184718461849183647297819681768164814280874083408140) = box29512_10_gram91_run32 :=
  run_from_eq row29512Orientation.signs 32 21 0x8674879197816481867176b996b797b67684718487919681648196b797b661a5768496816481a65196b797b661a5768496816481a65196b797b661a57684978196816481a65196b797b661a5a6847684a184718461849183647297819681768164814280874083408140 box29512_10_gram91_run0_eq (box29512_10_gram91_run32_eq)

def box29512_10_gram91 : Tree 12 := .close 53 0x8674879197816481867176b996b797b67684718487919681648196b797b661a5768496816481a65196b797b661a5768496816481a65196b797b661a57684978196816481a65196b797b661a5a6847684a184718461849183647297819681768164814280874083408140
private theorem box29512_10_gram91_checked : box29512_10_gram91.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram87_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram91_run (by decide +kernel)

def box29512_10_gram87 : Tree 12 := .split 19 0x61a5a65161a5a651a140618761a5a685a184a084a174a07487406420a7848742428081408130 4 8 (-98930639809776) box29512_10_gram88 box29512_10_gram91
private theorem box29512_10_gram87_checked : box29512_10_gram87.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram86_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram87_run box29512_10_gram87_left_eq box29512_10_gram87_right_eq box29512_10_gram88_checked box29512_10_gram91_checked

private def box29512_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram86_right.bind (run row29512Orientation.signs 11 0x61a5a184a1322130a284874242803280834081408130))).map Grid.toRows)
private def box29512_10_gram92_run0 : Option (Grid 12) := box29512_10_gram92_run0Rows.map Grid.ofRows
private theorem box29512_10_gram92_run0_eq : (box29512_10_gram86_right.bind (run row29512Orientation.signs 11 0x61a5a184a1322130a284874242803280834081408130)) = box29512_10_gram92_run0 := by decide +kernel

private theorem box29512_10_gram92_run : box29512_10_gram86_right.bind (run row29512Orientation.signs 11 0x61a5a184a1322130a284874242803280834081408130) = box29512_10_gram92_run0 :=
  box29512_10_gram92_run0_eq

private def box29512_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram92_run0 0 0 4 8 (-98930639809776) false).map Grid.toRows)
private def box29512_10_gram92_left : Option (Grid 12) := box29512_10_gram92_leftRows.map Grid.ofRows
private theorem box29512_10_gram92_left_eq : splitChild? row29512Orientation.signs box29512_10_gram92_run0 0 0 4 8 (-98930639809776) false = box29512_10_gram92_left := by decide +kernel

private def box29512_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram92_run0 0 0 4 8 (-98930639809776) true).map Grid.toRows)
private def box29512_10_gram92_right : Option (Grid 12) := box29512_10_gram92_rightRows.map Grid.ofRows
private theorem box29512_10_gram92_right_eq : splitChild? row29512Orientation.signs box29512_10_gram92_run0 0 0 4 8 (-98930639809776) true = box29512_10_gram92_right := by decide +kernel

private def box29512_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram92_left.bind (run row29512Orientation.signs 15 0x61a5a651648761a5768461846481a6516487a18461846472768187408140))).map Grid.toRows)
private def box29512_10_gram93_run0 : Option (Grid 12) := box29512_10_gram93_run0Rows.map Grid.ofRows
private theorem box29512_10_gram93_run0_eq : (box29512_10_gram92_left.bind (run row29512Orientation.signs 15 0x61a5a651648761a5768461846481a6516487a18461846472768187408140)) = box29512_10_gram93_run0 := by decide +kernel

private theorem box29512_10_gram93_run : box29512_10_gram92_left.bind (run row29512Orientation.signs 15 0x61a5a651648761a5768461846481a6516487a18461846472768187408140) = box29512_10_gram93_run0 :=
  box29512_10_gram93_run0_eq

private def box29512_10_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram93_run0 0 0 0 8 (202250006311198) false).map Grid.toRows)
private def box29512_10_gram93_left : Option (Grid 12) := box29512_10_gram93_leftRows.map Grid.ofRows
private theorem box29512_10_gram93_left_eq : splitChild? row29512Orientation.signs box29512_10_gram93_run0 0 0 0 8 (202250006311198) false = box29512_10_gram93_left := by decide +kernel

private def box29512_10_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram93_run0 0 0 0 8 (202250006311198) true).map Grid.toRows)
private def box29512_10_gram93_right : Option (Grid 12) := box29512_10_gram93_rightRows.map Grid.ofRows
private theorem box29512_10_gram93_right_eq : splitChild? row29512Orientation.signs box29512_10_gram93_run0 0 0 0 8 (202250006311198) true = box29512_10_gram93_right := by decide +kernel

private def box29512_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram93_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140))).map Grid.toRows)
private def box29512_10_gram94_run0 : Option (Grid 12) := box29512_10_gram94_run0Rows.map Grid.ofRows
private theorem box29512_10_gram94_run0_eq : (box29512_10_gram93_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140)) = box29512_10_gram94_run0 := by decide +kernel

private theorem box29512_10_gram94_run : box29512_10_gram93_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140) = box29512_10_gram94_run0 :=
  box29512_10_gram94_run0_eq

def box29512_10_gram94 : Tree 12 := .close 8 0xa165a684a18461846472648142808140
private theorem box29512_10_gram94_checked : box29512_10_gram94.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram93_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram94_run (by decide +kernel)

private def box29512_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram93_right.bind (run row29512Orientation.signs 20 0xa761a651a6417140718661a5a165a784a6847684a184618470826472874286426481428087408140))).map Grid.toRows)
private def box29512_10_gram95_run0 : Option (Grid 12) := box29512_10_gram95_run0Rows.map Grid.ofRows
private theorem box29512_10_gram95_run0_eq : (box29512_10_gram93_right.bind (run row29512Orientation.signs 20 0xa761a651a6417140718661a5a165a784a6847684a184618470826472874286426481428087408140)) = box29512_10_gram95_run0 := by decide +kernel

private theorem box29512_10_gram95_run : box29512_10_gram93_right.bind (run row29512Orientation.signs 20 0xa761a651a6417140718661a5a165a784a6847684a184618470826472874286426481428087408140) = box29512_10_gram95_run0 :=
  box29512_10_gram95_run0_eq

def box29512_10_gram95 : Tree 12 := .close 20 0xa761a651a6417140718661a5a165a784a6847684a184618470826472874286426481428087408140
private theorem box29512_10_gram95_checked : box29512_10_gram95.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram93_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram95_run (by decide +kernel)

def box29512_10_gram93 : Tree 12 := .split 15 0x61a5a651648761a5768461846481a6516487a18461846472768187408140 0 8 (202250006311198) box29512_10_gram94 box29512_10_gram95
private theorem box29512_10_gram93_checked : box29512_10_gram93.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram92_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram93_run box29512_10_gram93_left_eq box29512_10_gram93_right_eq box29512_10_gram94_checked box29512_10_gram95_checked

private def box29512_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram92_right.bind (run row29512Orientation.signs 15 0xa65161a561846481a651648761a5a684a184618464727681428087408140))).map Grid.toRows)
private def box29512_10_gram96_run0 : Option (Grid 12) := box29512_10_gram96_run0Rows.map Grid.ofRows
private theorem box29512_10_gram96_run0_eq : (box29512_10_gram92_right.bind (run row29512Orientation.signs 15 0xa65161a561846481a651648761a5a684a184618464727681428087408140)) = box29512_10_gram96_run0 := by decide +kernel

private theorem box29512_10_gram96_run : box29512_10_gram92_right.bind (run row29512Orientation.signs 15 0xa65161a561846481a651648761a5a684a184618464727681428087408140) = box29512_10_gram96_run0 :=
  box29512_10_gram96_run0_eq

private def box29512_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram96_run0 0 0 0 8 (202250006311198) false).map Grid.toRows)
private def box29512_10_gram96_left : Option (Grid 12) := box29512_10_gram96_leftRows.map Grid.ofRows
private theorem box29512_10_gram96_left_eq : splitChild? row29512Orientation.signs box29512_10_gram96_run0 0 0 0 8 (202250006311198) false = box29512_10_gram96_left := by decide +kernel

private def box29512_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram96_run0 0 0 0 8 (202250006311198) true).map Grid.toRows)
private def box29512_10_gram96_right : Option (Grid 12) := box29512_10_gram96_rightRows.map Grid.ofRows
private theorem box29512_10_gram96_right_eq : splitChild? row29512Orientation.signs box29512_10_gram96_run0 0 0 0 8 (202250006311198) true = box29512_10_gram96_right := by decide +kernel

private def box29512_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram96_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140))).map Grid.toRows)
private def box29512_10_gram97_run0 : Option (Grid 12) := box29512_10_gram97_run0Rows.map Grid.ofRows
private theorem box29512_10_gram97_run0_eq : (box29512_10_gram96_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140)) = box29512_10_gram97_run0 := by decide +kernel

private theorem box29512_10_gram97_run : box29512_10_gram96_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140) = box29512_10_gram97_run0 :=
  box29512_10_gram97_run0_eq

def box29512_10_gram97 : Tree 12 := .close 8 0xa165a684a18461846472648142808140
private theorem box29512_10_gram97_checked : box29512_10_gram97.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram96_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram97_run (by decide +kernel)

private def box29512_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram96_right.bind (run row29512Orientation.signs 15 0x7041718661a5a165a6847684a18461846472874286426481428087408140))).map Grid.toRows)
private def box29512_10_gram98_run0 : Option (Grid 12) := box29512_10_gram98_run0Rows.map Grid.ofRows
private theorem box29512_10_gram98_run0_eq : (box29512_10_gram96_right.bind (run row29512Orientation.signs 15 0x7041718661a5a165a6847684a18461846472874286426481428087408140)) = box29512_10_gram98_run0 := by decide +kernel

private theorem box29512_10_gram98_run : box29512_10_gram96_right.bind (run row29512Orientation.signs 15 0x7041718661a5a165a6847684a18461846472874286426481428087408140) = box29512_10_gram98_run0 :=
  box29512_10_gram98_run0_eq

def box29512_10_gram98 : Tree 12 := .close 15 0x7041718661a5a165a6847684a18461846472874286426481428087408140
private theorem box29512_10_gram98_checked : box29512_10_gram98.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram96_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram98_run (by decide +kernel)

def box29512_10_gram96 : Tree 12 := .split 15 0xa65161a561846481a651648761a5a684a184618464727681428087408140 0 8 (202250006311198) box29512_10_gram97 box29512_10_gram98
private theorem box29512_10_gram96_checked : box29512_10_gram96.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram92_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram96_run box29512_10_gram96_left_eq box29512_10_gram96_right_eq box29512_10_gram97_checked box29512_10_gram98_checked

def box29512_10_gram92 : Tree 12 := .split 11 0x61a5a184a1322130a284874242803280834081408130 4 8 (-98930639809776) box29512_10_gram93 box29512_10_gram96
private theorem box29512_10_gram92_checked : box29512_10_gram92.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram86_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram92_run box29512_10_gram92_left_eq box29512_10_gram92_right_eq box29512_10_gram93_checked box29512_10_gram96_checked

def box29512_10_gram86 : Tree 12 := .split 0 0x0 0 8 (196648334507622) box29512_10_gram87 box29512_10_gram92
private theorem box29512_10_gram86_checked : box29512_10_gram86.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram86_run box29512_10_gram86_left_eq box29512_10_gram86_right_eq box29512_10_gram87_checked box29512_10_gram92_checked

def box29512_10_gram72 : Tree 12 := .split 1 0x8320 4 8 (-104663326036355) box29512_10_gram73 box29512_10_gram86
private theorem box29512_10_gram72_checked : box29512_10_gram72.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram60_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram72_run box29512_10_gram72_left_eq box29512_10_gram72_right_eq box29512_10_gram73_checked box29512_10_gram86_checked

def box29512_10_gram60 : Tree 12 := .split 1 0x8340 0 8 (185444990900470) box29512_10_gram61 box29512_10_gram72
theorem box29512_10_gram60_checked : box29512_10_gram60.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram60_run box29512_10_gram60_left_eq box29512_10_gram60_right_eq box29512_10_gram61_checked box29512_10_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
