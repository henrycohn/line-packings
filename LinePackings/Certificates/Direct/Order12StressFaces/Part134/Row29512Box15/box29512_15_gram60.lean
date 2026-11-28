module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

/-! # Gram checks for row 29512 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_15_gram60_run : box29512_15_gram59_left.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram59_left :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram59_left

private def box29512_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram59_left 0 0 4 8 (-97309804089542) false).map Grid.toRows)
private def box29512_15_gram60_left : Option (Grid 12) := box29512_15_gram60_leftRows.map Grid.ofRows
private theorem box29512_15_gram60_left_eq : splitChild? row29512Orientation.signs box29512_15_gram59_left 0 0 4 8 (-97309804089542) false = box29512_15_gram60_left := by decide +kernel

private def box29512_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram59_left 0 0 4 8 (-97309804089542) true).map Grid.toRows)
private def box29512_15_gram60_right : Option (Grid 12) := box29512_15_gram60_rightRows.map Grid.ofRows
private theorem box29512_15_gram60_right_eq : splitChild? row29512Orientation.signs box29512_15_gram59_left 0 0 4 8 (-97309804089542) true = box29512_15_gram60_right := by decide +kernel

private def box29512_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram60_left.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
private def box29512_15_gram61_run0 : Option (Grid 12) := box29512_15_gram61_run0Rows.map Grid.ofRows
private theorem box29512_15_gram61_run0_eq : (box29512_15_gram60_left.bind (run row29512Orientation.signs 1 0x8340)) = box29512_15_gram61_run0 := by decide +kernel

private theorem box29512_15_gram61_run : box29512_15_gram60_left.bind (run row29512Orientation.signs 1 0x8340) = box29512_15_gram61_run0 :=
  box29512_15_gram61_run0_eq

private def box29512_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram61_run0 0 0 0 8 (143719492372233) false).map Grid.toRows)
private def box29512_15_gram61_left : Option (Grid 12) := box29512_15_gram61_leftRows.map Grid.ofRows
private theorem box29512_15_gram61_left_eq : splitChild? row29512Orientation.signs box29512_15_gram61_run0 0 0 0 8 (143719492372233) false = box29512_15_gram61_left := by decide +kernel

private def box29512_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram61_run0 0 0 0 8 (143719492372233) true).map Grid.toRows)
private def box29512_15_gram61_right : Option (Grid 12) := box29512_15_gram61_rightRows.map Grid.ofRows
private theorem box29512_15_gram61_right_eq : splitChild? row29512Orientation.signs box29512_15_gram61_run0 0 0 0 8 (143719492372233) true = box29512_15_gram61_right := by decide +kernel

private def box29512_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram61_left.bind (run row29512Orientation.signs 6 0x40a8a087a784874087424280))).map Grid.toRows)
private def box29512_15_gram62_run0 : Option (Grid 12) := box29512_15_gram62_run0Rows.map Grid.ofRows
private theorem box29512_15_gram62_run0_eq : (box29512_15_gram61_left.bind (run row29512Orientation.signs 6 0x40a8a087a784874087424280)) = box29512_15_gram62_run0 := by decide +kernel

private theorem box29512_15_gram62_run : box29512_15_gram61_left.bind (run row29512Orientation.signs 6 0x40a8a087a784874087424280) = box29512_15_gram62_run0 :=
  box29512_15_gram62_run0_eq

def box29512_15_gram62 : Tree 12 := .close 6 0x40a8a087a784874087424280
private theorem box29512_15_gram62_checked : box29512_15_gram62.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram62_run (by decide +kernel)

private def box29512_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram61_right.bind (run row29512Orientation.signs 3 0x879181408130))).map Grid.toRows)
private def box29512_15_gram63_run0 : Option (Grid 12) := box29512_15_gram63_run0Rows.map Grid.ofRows
private theorem box29512_15_gram63_run0_eq : (box29512_15_gram61_right.bind (run row29512Orientation.signs 3 0x879181408130)) = box29512_15_gram63_run0 := by decide +kernel

private theorem box29512_15_gram63_run : box29512_15_gram61_right.bind (run row29512Orientation.signs 3 0x879181408130) = box29512_15_gram63_run0 :=
  box29512_15_gram63_run0_eq

private def box29512_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram63_run0 0 0 4 8 (-108548709445532) false).map Grid.toRows)
private def box29512_15_gram63_left : Option (Grid 12) := box29512_15_gram63_leftRows.map Grid.ofRows
private theorem box29512_15_gram63_left_eq : splitChild? row29512Orientation.signs box29512_15_gram63_run0 0 0 4 8 (-108548709445532) false = box29512_15_gram63_left := by decide +kernel

private def box29512_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram63_run0 0 0 4 8 (-108548709445532) true).map Grid.toRows)
private def box29512_15_gram63_right : Option (Grid 12) := box29512_15_gram63_rightRows.map Grid.ofRows
private theorem box29512_15_gram63_right_eq : splitChild? row29512Orientation.signs box29512_15_gram63_run0 0 0 4 8 (-108548709445532) true = box29512_15_gram63_right := by decide +kernel

private def box29512_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram63_left.bind (run row29512Orientation.signs 23 0x61a5a6516487618761a5718476816481a6518721a1408140618761a5a68581a480a4a184a084a041a187a7848740))).map Grid.toRows)
private def box29512_15_gram64_run0 : Option (Grid 12) := box29512_15_gram64_run0Rows.map Grid.ofRows
private theorem box29512_15_gram64_run0_eq : (box29512_15_gram63_left.bind (run row29512Orientation.signs 23 0x61a5a6516487618761a5718476816481a6518721a1408140618761a5a68581a480a4a184a084a041a187a7848740)) = box29512_15_gram64_run0 := by decide +kernel

private theorem box29512_15_gram64_run : box29512_15_gram63_left.bind (run row29512Orientation.signs 23 0x61a5a6516487618761a5718476816481a6518721a1408140618761a5a68581a480a4a184a084a041a187a7848740) = box29512_15_gram64_run0 :=
  box29512_15_gram64_run0_eq

private def box29512_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram64_run0 0 0 0 8 (156679711420868) false).map Grid.toRows)
private def box29512_15_gram64_left : Option (Grid 12) := box29512_15_gram64_leftRows.map Grid.ofRows
private theorem box29512_15_gram64_left_eq : splitChild? row29512Orientation.signs box29512_15_gram64_run0 0 0 0 8 (156679711420868) false = box29512_15_gram64_left := by decide +kernel

private def box29512_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram64_run0 0 0 0 8 (156679711420868) true).map Grid.toRows)
private def box29512_15_gram64_right : Option (Grid 12) := box29512_15_gram64_rightRows.map Grid.ofRows
private theorem box29512_15_gram64_right_eq : splitChild? row29512Orientation.signs box29512_15_gram64_run0 0 0 0 8 (156679711420868) true = box29512_15_gram64_right := by decide +kernel

private def box29512_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram64_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648184a04280))).map Grid.toRows)
private def box29512_15_gram65_run0 : Option (Grid 12) := box29512_15_gram65_run0Rows.map Grid.ofRows
private theorem box29512_15_gram65_run0_eq : (box29512_15_gram64_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648184a04280)) = box29512_15_gram65_run0 := by decide +kernel

private theorem box29512_15_gram65_run : box29512_15_gram64_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648184a04280) = box29512_15_gram65_run0 :=
  box29512_15_gram65_run0_eq

def box29512_15_gram65 : Tree 12 := .close 8 0xa165a684618464728642648184a04280
private theorem box29512_15_gram65_checked : box29512_15_gram65.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram65_run (by decide +kernel)

private def box29512_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram64_right.bind (run row29512Orientation.signs 22 0x876464818671876161a5a68486426481a65161a5618486426481a65161a56184647286426481a65142808140))).map Grid.toRows)
private def box29512_15_gram66_run0 : Option (Grid 12) := box29512_15_gram66_run0Rows.map Grid.ofRows
private theorem box29512_15_gram66_run0_eq : (box29512_15_gram64_right.bind (run row29512Orientation.signs 22 0x876464818671876161a5a68486426481a65161a5618486426481a65161a56184647286426481a65142808140)) = box29512_15_gram66_run0 := by decide +kernel

private theorem box29512_15_gram66_run : box29512_15_gram64_right.bind (run row29512Orientation.signs 22 0x876464818671876161a5a68486426481a65161a5618486426481a65161a56184647286426481a65142808140) = box29512_15_gram66_run0 :=
  box29512_15_gram66_run0_eq

def box29512_15_gram66 : Tree 12 := .close 22 0x876464818671876161a5a68486426481a65161a5618486426481a65161a56184647286426481a65142808140
private theorem box29512_15_gram66_checked : box29512_15_gram66.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram66_run (by decide +kernel)

def box29512_15_gram64 : Tree 12 := .split 23 0x61a5a6516487618761a5718476816481a6518721a1408140618761a5a68581a480a4a184a084a041a187a7848740 0 8 (156679711420868) box29512_15_gram65 box29512_15_gram66
private theorem box29512_15_gram64_checked : box29512_15_gram64.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram64_run box29512_15_gram64_left_eq box29512_15_gram64_right_eq box29512_15_gram65_checked box29512_15_gram66_checked

private def box29512_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram63_right.bind (run row29512Orientation.signs 31 0x61a5a651618761a5768460846481a6516487618761a57681a651a140618761a581a4a041a1307184a084874076b8a0989083647287428721428083408140))).map Grid.toRows)
private def box29512_15_gram67_run0 : Option (Grid 12) := box29512_15_gram67_run0Rows.map Grid.ofRows
private theorem box29512_15_gram67_run0_eq : (box29512_15_gram63_right.bind (run row29512Orientation.signs 31 0x61a5a651618761a5768460846481a6516487618761a57681a651a140618761a581a4a041a1307184a084874076b8a0989083647287428721428083408140)) = box29512_15_gram67_run0 := by decide +kernel

private theorem box29512_15_gram67_run : box29512_15_gram63_right.bind (run row29512Orientation.signs 31 0x61a5a651618761a5768460846481a6516487618761a57681a651a140618761a581a4a041a1307184a084874076b8a0989083647287428721428083408140) = box29512_15_gram67_run0 :=
  box29512_15_gram67_run0_eq

private def box29512_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram67_run0 0 0 0 8 (155022785306442) false).map Grid.toRows)
private def box29512_15_gram67_left : Option (Grid 12) := box29512_15_gram67_leftRows.map Grid.ofRows
private theorem box29512_15_gram67_left_eq : splitChild? row29512Orientation.signs box29512_15_gram67_run0 0 0 0 8 (155022785306442) false = box29512_15_gram67_left := by decide +kernel

private def box29512_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram67_run0 0 0 0 8 (155022785306442) true).map Grid.toRows)
private def box29512_15_gram67_right : Option (Grid 12) := box29512_15_gram67_rightRows.map Grid.ofRows
private theorem box29512_15_gram67_right_eq : splitChild? row29512Orientation.signs box29512_15_gram67_run0 0 0 0 8 (155022785306442) true = box29512_15_gram67_right := by decide +kernel

private def box29512_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram67_left.bind (run row29512Orientation.signs 4 0x8062867187408140))).map Grid.toRows)
private def box29512_15_gram68_run0 : Option (Grid 12) := box29512_15_gram68_run0Rows.map Grid.ofRows
private theorem box29512_15_gram68_run0_eq : (box29512_15_gram67_left.bind (run row29512Orientation.signs 4 0x8062867187408140)) = box29512_15_gram68_run0 := by decide +kernel

private theorem box29512_15_gram68_run : box29512_15_gram67_left.bind (run row29512Orientation.signs 4 0x8062867187408140) = box29512_15_gram68_run0 :=
  box29512_15_gram68_run0_eq

def box29512_15_gram68 : Tree 12 := .close 4 0x8062867187408140
private theorem box29512_15_gram68_checked : box29512_15_gram68.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram68_run (by decide +kernel)

private def box29512_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram67_right.bind (run row29512Orientation.signs 24 0x87646481867187618721217661a581a47684618486426481a65161a5a16571846184647286426481a651872142808140))).map Grid.toRows)
private def box29512_15_gram69_run0 : Option (Grid 12) := box29512_15_gram69_run0Rows.map Grid.ofRows
private theorem box29512_15_gram69_run0_eq : (box29512_15_gram67_right.bind (run row29512Orientation.signs 24 0x87646481867187618721217661a581a47684618486426481a65161a5a16571846184647286426481a651872142808140)) = box29512_15_gram69_run0 := by decide +kernel

private theorem box29512_15_gram69_run : box29512_15_gram67_right.bind (run row29512Orientation.signs 24 0x87646481867187618721217661a581a47684618486426481a65161a5a16571846184647286426481a651872142808140) = box29512_15_gram69_run0 :=
  box29512_15_gram69_run0_eq

def box29512_15_gram69 : Tree 12 := .close 24 0x87646481867187618721217661a581a47684618486426481a65161a5a16571846184647286426481a651872142808140
private theorem box29512_15_gram69_checked : box29512_15_gram69.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram69_run (by decide +kernel)

def box29512_15_gram67 : Tree 12 := .split 31 0x61a5a651618761a5768460846481a6516487618761a57681a651a140618761a581a4a041a1307184a084874076b8a0989083647287428721428083408140 0 8 (155022785306442) box29512_15_gram68 box29512_15_gram69
private theorem box29512_15_gram67_checked : box29512_15_gram67.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram67_run box29512_15_gram67_left_eq box29512_15_gram67_right_eq box29512_15_gram68_checked box29512_15_gram69_checked

def box29512_15_gram63 : Tree 12 := .split 3 0x879181408130 4 8 (-108548709445532) box29512_15_gram64 box29512_15_gram67
private theorem box29512_15_gram63_checked : box29512_15_gram63.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram63_run box29512_15_gram63_left_eq box29512_15_gram63_right_eq box29512_15_gram64_checked box29512_15_gram67_checked

def box29512_15_gram61 : Tree 12 := .split 1 0x8340 0 8 (143719492372233) box29512_15_gram62 box29512_15_gram63
private theorem box29512_15_gram61_checked : box29512_15_gram61.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram61_run box29512_15_gram61_left_eq box29512_15_gram61_right_eq box29512_15_gram62_checked box29512_15_gram63_checked

private def box29512_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram60_right.bind (run row29512Orientation.signs 1 0x64a8))).map Grid.toRows)
private def box29512_15_gram70_run0 : Option (Grid 12) := box29512_15_gram70_run0Rows.map Grid.ofRows
private theorem box29512_15_gram70_run0_eq : (box29512_15_gram60_right.bind (run row29512Orientation.signs 1 0x64a8)) = box29512_15_gram70_run0 := by decide +kernel

private theorem box29512_15_gram70_run : box29512_15_gram60_right.bind (run row29512Orientation.signs 1 0x64a8) = box29512_15_gram70_run0 :=
  box29512_15_gram70_run0_eq

private def box29512_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram70_run0 0 0 0 8 (143719492372233) false).map Grid.toRows)
private def box29512_15_gram70_left : Option (Grid 12) := box29512_15_gram70_leftRows.map Grid.ofRows
private theorem box29512_15_gram70_left_eq : splitChild? row29512Orientation.signs box29512_15_gram70_run0 0 0 0 8 (143719492372233) false = box29512_15_gram70_left := by decide +kernel

private def box29512_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram70_run0 0 0 0 8 (143719492372233) true).map Grid.toRows)
private def box29512_15_gram70_right : Option (Grid 12) := box29512_15_gram70_rightRows.map Grid.ofRows
private theorem box29512_15_gram70_right_eq : splitChild? row29512Orientation.signs box29512_15_gram70_run0 0 0 0 8 (143719492372233) true = box29512_15_gram70_right := by decide +kernel

private def box29512_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram70_left.bind (run row29512Orientation.signs 12 0x807287a0a740a084a0828740a28487314280834081408130))).map Grid.toRows)
private def box29512_15_gram71_run0 : Option (Grid 12) := box29512_15_gram71_run0Rows.map Grid.ofRows
private theorem box29512_15_gram71_run0_eq : (box29512_15_gram70_left.bind (run row29512Orientation.signs 12 0x807287a0a740a084a0828740a28487314280834081408130)) = box29512_15_gram71_run0 := by decide +kernel

private theorem box29512_15_gram71_run : box29512_15_gram70_left.bind (run row29512Orientation.signs 12 0x807287a0a740a084a0828740a28487314280834081408130) = box29512_15_gram71_run0 :=
  box29512_15_gram71_run0_eq

def box29512_15_gram71 : Tree 12 := .close 12 0x807287a0a740a084a0828740a28487314280834081408130
private theorem box29512_15_gram71_checked : box29512_15_gram71.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram71_run (by decide +kernel)

private def box29512_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram70_right.bind (run row29512Orientation.signs 11 0xa08263806320a2846084648287424280328083408130))).map Grid.toRows)
private def box29512_15_gram72_run0 : Option (Grid 12) := box29512_15_gram72_run0Rows.map Grid.ofRows
private theorem box29512_15_gram72_run0_eq : (box29512_15_gram70_right.bind (run row29512Orientation.signs 11 0xa08263806320a2846084648287424280328083408130)) = box29512_15_gram72_run0 := by decide +kernel

private theorem box29512_15_gram72_run : box29512_15_gram70_right.bind (run row29512Orientation.signs 11 0xa08263806320a2846084648287424280328083408130) = box29512_15_gram72_run0 :=
  box29512_15_gram72_run0_eq

private def box29512_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram72_run0 0 0 4 8 (-86070898733552) false).map Grid.toRows)
private def box29512_15_gram72_left : Option (Grid 12) := box29512_15_gram72_leftRows.map Grid.ofRows
private theorem box29512_15_gram72_left_eq : splitChild? row29512Orientation.signs box29512_15_gram72_run0 0 0 4 8 (-86070898733552) false = box29512_15_gram72_left := by decide +kernel

private def box29512_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram72_run0 0 0 4 8 (-86070898733552) true).map Grid.toRows)
private def box29512_15_gram72_right : Option (Grid 12) := box29512_15_gram72_rightRows.map Grid.ofRows
private theorem box29512_15_gram72_right_eq : splitChild? row29512Orientation.signs box29512_15_gram72_run0 0 0 4 8 (-86070898733552) true = box29512_15_gram72_right := by decide +kernel

private def box29512_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram72_left.bind (run row29512Orientation.signs 32 0x867187618721817661a581a47681a651a140618761a5a16581a47684a6536381a651a0416480a340a140a1306487618760877184a084768264828721428087408140))).map Grid.toRows)
private def box29512_15_gram73_run0 : Option (Grid 12) := box29512_15_gram73_run0Rows.map Grid.ofRows
private theorem box29512_15_gram73_run0_eq : (box29512_15_gram72_left.bind (run row29512Orientation.signs 32 0x867187618721817661a581a47681a651a140618761a5a16581a47684a6536381a651a0416480a340a140a1306487618760877184a084768264828721428087408140)) = box29512_15_gram73_run0 := by decide +kernel

private def box29512_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram73_run0.bind (run row29512Orientation.signs 1 0x8671))).map Grid.toRows)
private def box29512_15_gram73_run32 : Option (Grid 12) := box29512_15_gram73_run32Rows.map Grid.ofRows
private theorem box29512_15_gram73_run32_eq : (box29512_15_gram73_run0.bind (run row29512Orientation.signs 1 0x8671)) = box29512_15_gram73_run32 := by decide +kernel

private theorem box29512_15_gram73_run : box29512_15_gram72_left.bind (run row29512Orientation.signs 33 0x867187618721817661a581a47681a651a140618761a5a16581a47684a6536381a651a0416480a340a140a1306487618760877184a084768264828721428087408140) = box29512_15_gram73_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0x867187618721817661a581a47681a651a140618761a5a16581a47684a6536381a651a0416480a340a140a1306487618760877184a084768264828721428087408140 box29512_15_gram73_run0_eq (box29512_15_gram73_run32_eq)

def box29512_15_gram73 : Tree 12 := .close 33 0x867187618721817661a581a47681a651a140618761a5a16581a47684a6536381a651a0416480a340a140a1306487618760877184a084768264828721428087408140
private theorem box29512_15_gram73_checked : box29512_15_gram73.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram73_run (by decide +kernel)

private def box29512_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram72_right.bind (run row29512Orientation.signs 22 0x817661a581a47681a65181a7618761a5a16581a4a740a140a1306187a685a7847184a0847682872187408140))).map Grid.toRows)
private def box29512_15_gram74_run0 : Option (Grid 12) := box29512_15_gram74_run0Rows.map Grid.ofRows
private theorem box29512_15_gram74_run0_eq : (box29512_15_gram72_right.bind (run row29512Orientation.signs 22 0x817661a581a47681a65181a7618761a5a16581a4a740a140a1306187a685a7847184a0847682872187408140)) = box29512_15_gram74_run0 := by decide +kernel

private theorem box29512_15_gram74_run : box29512_15_gram72_right.bind (run row29512Orientation.signs 22 0x817661a581a47681a65181a7618761a5a16581a4a740a140a1306187a685a7847184a0847682872187408140) = box29512_15_gram74_run0 :=
  box29512_15_gram74_run0_eq

def box29512_15_gram74 : Tree 12 := .close 22 0x817661a581a47681a65181a7618761a5a16581a4a740a140a1306187a685a7847184a0847682872187408140
private theorem box29512_15_gram74_checked : box29512_15_gram74.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram74_run (by decide +kernel)

def box29512_15_gram72 : Tree 12 := .split 11 0xa08263806320a2846084648287424280328083408130 4 8 (-86070898733552) box29512_15_gram73 box29512_15_gram74
private theorem box29512_15_gram72_checked : box29512_15_gram72.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram72_run box29512_15_gram72_left_eq box29512_15_gram72_right_eq box29512_15_gram73_checked box29512_15_gram74_checked

def box29512_15_gram70 : Tree 12 := .split 1 0x64a8 0 8 (143719492372233) box29512_15_gram71 box29512_15_gram72
private theorem box29512_15_gram70_checked : box29512_15_gram70.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram70_run box29512_15_gram70_left_eq box29512_15_gram70_right_eq box29512_15_gram71_checked box29512_15_gram72_checked

def box29512_15_gram60 : Tree 12 := .split 0 0x0 4 8 (-97309804089542) box29512_15_gram61 box29512_15_gram70
theorem box29512_15_gram60_checked : box29512_15_gram60.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram59_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram60_run box29512_15_gram60_left_eq box29512_15_gram60_right_eq box29512_15_gram61_checked box29512_15_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
