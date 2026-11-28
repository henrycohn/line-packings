module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.Bounds

/-! # Gram checks for row 19921 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram0_right.bind (run row19921Orientation.signs 7 0x2130321021533210215321303210))).map Grid.toRows)
private def box19921_14_gram62_run0 : Option (Grid 12) := box19921_14_gram62_run0Rows.map Grid.ofRows
private theorem box19921_14_gram62_run0_eq : (box19921_14_gram0_right.bind (run row19921Orientation.signs 7 0x2130321021533210215321303210)) = box19921_14_gram62_run0 := by decide +kernel

private theorem box19921_14_gram62_run : box19921_14_gram0_right.bind (run row19921Orientation.signs 7 0x2130321021533210215321303210) = box19921_14_gram62_run0 :=
  box19921_14_gram62_run0_eq

private def box19921_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram62_run0 0 0 1 11 (158531125408841) false).map Grid.toRows)
private def box19921_14_gram62_left : Option (Grid 12) := box19921_14_gram62_leftRows.map Grid.ofRows
private theorem box19921_14_gram62_left_eq : splitChild? row19921Orientation.signs box19921_14_gram62_run0 0 0 1 11 (158531125408841) false = box19921_14_gram62_left := by decide +kernel

private def box19921_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram62_run0 0 0 1 11 (158531125408841) true).map Grid.toRows)
private def box19921_14_gram62_right : Option (Grid 12) := box19921_14_gram62_rightRows.map Grid.ofRows
private theorem box19921_14_gram62_right_eq : splitChild? row19921Orientation.signs box19921_14_gram62_run0 0 0 1 11 (158531125408841) true = box19921_14_gram62_right := by decide +kernel

private theorem box19921_14_gram63_run : box19921_14_gram62_left.bind (run row19921Orientation.signs 0 0x0) = box19921_14_gram62_left :=
  run_from_zero row19921Orientation.signs 0 box19921_14_gram62_left

private def box19921_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram62_left 0 0 3 11 (-88572228130114) false).map Grid.toRows)
private def box19921_14_gram63_left : Option (Grid 12) := box19921_14_gram63_leftRows.map Grid.ofRows
private theorem box19921_14_gram63_left_eq : splitChild? row19921Orientation.signs box19921_14_gram62_left 0 0 3 11 (-88572228130114) false = box19921_14_gram63_left := by decide +kernel

private def box19921_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram62_left 0 0 3 11 (-88572228130114) true).map Grid.toRows)
private def box19921_14_gram63_right : Option (Grid 12) := box19921_14_gram63_rightRows.map Grid.ofRows
private theorem box19921_14_gram63_right_eq : splitChild? row19921Orientation.signs box19921_14_gram62_left 0 0 3 11 (-88572228130114) true = box19921_14_gram63_right := by decide +kernel

private def box19921_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram63_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_14_gram64_run0 : Option (Grid 12) := box19921_14_gram64_run0Rows.map Grid.ofRows
private theorem box19921_14_gram64_run0_eq : (box19921_14_gram63_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_14_gram64_run0 := by decide +kernel

private theorem box19921_14_gram64_run : box19921_14_gram63_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_14_gram64_run0 :=
  box19921_14_gram64_run0_eq

def box19921_14_gram64 : Tree 12 := .close 1 0xb031
private theorem box19921_14_gram64_checked : box19921_14_gram64.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram64_run (by decide +kernel)

private def box19921_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram63_right.bind (run row19921Orientation.signs 7 0x72a3b25363b8b3a8a8b7a3b787b3))).map Grid.toRows)
private def box19921_14_gram65_run0 : Option (Grid 12) := box19921_14_gram65_run0Rows.map Grid.ofRows
private theorem box19921_14_gram65_run0_eq : (box19921_14_gram63_right.bind (run row19921Orientation.signs 7 0x72a3b25363b8b3a8a8b7a3b787b3)) = box19921_14_gram65_run0 := by decide +kernel

private theorem box19921_14_gram65_run : box19921_14_gram63_right.bind (run row19921Orientation.signs 7 0x72a3b25363b8b3a8a8b7a3b787b3) = box19921_14_gram65_run0 :=
  box19921_14_gram65_run0_eq

private def box19921_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram65_run0 0 0 1 11 (136905664883819) false).map Grid.toRows)
private def box19921_14_gram65_left : Option (Grid 12) := box19921_14_gram65_leftRows.map Grid.ofRows
private theorem box19921_14_gram65_left_eq : splitChild? row19921Orientation.signs box19921_14_gram65_run0 0 0 1 11 (136905664883819) false = box19921_14_gram65_left := by decide +kernel

private def box19921_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram65_run0 0 0 1 11 (136905664883819) true).map Grid.toRows)
private def box19921_14_gram65_right : Option (Grid 12) := box19921_14_gram65_rightRows.map Grid.ofRows
private theorem box19921_14_gram65_right_eq : splitChild? row19921Orientation.signs box19921_14_gram65_run0 0 0 1 11 (136905664883819) true = box19921_14_gram65_right := by decide +kernel

private def box19921_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram65_left.bind (run row19921Orientation.signs 2 0x42b1b051))).map Grid.toRows)
private def box19921_14_gram66_run0 : Option (Grid 12) := box19921_14_gram66_run0Rows.map Grid.ofRows
private theorem box19921_14_gram66_run0_eq : (box19921_14_gram65_left.bind (run row19921Orientation.signs 2 0x42b1b051)) = box19921_14_gram66_run0 := by decide +kernel

private theorem box19921_14_gram66_run : box19921_14_gram65_left.bind (run row19921Orientation.signs 2 0x42b1b051) = box19921_14_gram66_run0 :=
  box19921_14_gram66_run0_eq

private def box19921_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram66_run0 0 0 3 11 (-74583828856029) false).map Grid.toRows)
private def box19921_14_gram66_left : Option (Grid 12) := box19921_14_gram66_leftRows.map Grid.ofRows
private theorem box19921_14_gram66_left_eq : splitChild? row19921Orientation.signs box19921_14_gram66_run0 0 0 3 11 (-74583828856029) false = box19921_14_gram66_left := by decide +kernel

private def box19921_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram66_run0 0 0 3 11 (-74583828856029) true).map Grid.toRows)
private def box19921_14_gram66_right : Option (Grid 12) := box19921_14_gram66_rightRows.map Grid.ofRows
private theorem box19921_14_gram66_right_eq : splitChild? row19921Orientation.signs box19921_14_gram66_run0 0 0 3 11 (-74583828856029) true = box19921_14_gram66_right := by decide +kernel

private def box19921_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram66_left.bind (run row19921Orientation.signs 6 0x615286b964a8a8b365b2a3b7))).map Grid.toRows)
private def box19921_14_gram67_run0 : Option (Grid 12) := box19921_14_gram67_run0Rows.map Grid.ofRows
private theorem box19921_14_gram67_run0_eq : (box19921_14_gram66_left.bind (run row19921Orientation.signs 6 0x615286b964a8a8b365b2a3b7)) = box19921_14_gram67_run0 := by decide +kernel

private theorem box19921_14_gram67_run : box19921_14_gram66_left.bind (run row19921Orientation.signs 6 0x615286b964a8a8b365b2a3b7) = box19921_14_gram67_run0 :=
  box19921_14_gram67_run0_eq

private def box19921_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram67_run0 0 0 1 11 (126092934621308) false).map Grid.toRows)
private def box19921_14_gram67_left : Option (Grid 12) := box19921_14_gram67_leftRows.map Grid.ofRows
private theorem box19921_14_gram67_left_eq : splitChild? row19921Orientation.signs box19921_14_gram67_run0 0 0 1 11 (126092934621308) false = box19921_14_gram67_left := by decide +kernel

private def box19921_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram67_run0 0 0 1 11 (126092934621308) true).map Grid.toRows)
private def box19921_14_gram67_right : Option (Grid 12) := box19921_14_gram67_rightRows.map Grid.ofRows
private theorem box19921_14_gram67_right_eq : splitChild? row19921Orientation.signs box19921_14_gram67_run0 0 0 1 11 (126092934621308) true = box19921_14_gram67_right := by decide +kernel

private theorem box19921_14_gram68_run : box19921_14_gram67_left.bind (run row19921Orientation.signs 0 0x0) = box19921_14_gram67_left :=
  run_from_zero row19921Orientation.signs 0 box19921_14_gram67_left

private def box19921_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram67_left 0 0 3 11 (-81578028493072) false).map Grid.toRows)
private def box19921_14_gram68_left : Option (Grid 12) := box19921_14_gram68_leftRows.map Grid.ofRows
private theorem box19921_14_gram68_left_eq : splitChild? row19921Orientation.signs box19921_14_gram67_left 0 0 3 11 (-81578028493072) false = box19921_14_gram68_left := by decide +kernel

private def box19921_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram67_left 0 0 3 11 (-81578028493072) true).map Grid.toRows)
private def box19921_14_gram68_right : Option (Grid 12) := box19921_14_gram68_rightRows.map Grid.ofRows
private theorem box19921_14_gram68_right_eq : splitChild? row19921Orientation.signs box19921_14_gram67_left 0 0 3 11 (-81578028493072) true = box19921_14_gram68_right := by decide +kernel

private def box19921_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram68_left.bind (run row19921Orientation.signs 10 0x615221303210a3b721b561a4a1b3b25350b1b031))).map Grid.toRows)
private def box19921_14_gram69_run0 : Option (Grid 12) := box19921_14_gram69_run0Rows.map Grid.ofRows
private theorem box19921_14_gram69_run0_eq : (box19921_14_gram68_left.bind (run row19921Orientation.signs 10 0x615221303210a3b721b561a4a1b3b25350b1b031)) = box19921_14_gram69_run0 := by decide +kernel

private theorem box19921_14_gram69_run : box19921_14_gram68_left.bind (run row19921Orientation.signs 10 0x615221303210a3b721b561a4a1b3b25350b1b031) = box19921_14_gram69_run0 :=
  box19921_14_gram69_run0_eq

private def box19921_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram69_run0 0 0 1 11 (120686569490052) false).map Grid.toRows)
private def box19921_14_gram69_left : Option (Grid 12) := box19921_14_gram69_leftRows.map Grid.ofRows
private theorem box19921_14_gram69_left_eq : splitChild? row19921Orientation.signs box19921_14_gram69_run0 0 0 1 11 (120686569490052) false = box19921_14_gram69_left := by decide +kernel

private def box19921_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram69_run0 0 0 1 11 (120686569490052) true).map Grid.toRows)
private def box19921_14_gram69_right : Option (Grid 12) := box19921_14_gram69_rightRows.map Grid.ofRows
private theorem box19921_14_gram69_right_eq : splitChild? row19921Orientation.signs box19921_14_gram69_run0 0 0 1 11 (120686569490052) true = box19921_14_gram69_right := by decide +kernel

private def box19921_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram69_left.bind (run row19921Orientation.signs 25 0x2130321021b561a4b25363b264b12130321061b2b4a161b021306120321021b5a5b3a1b3b253605253b160b150b1b051b031))).map Grid.toRows)
private def box19921_14_gram70_run0 : Option (Grid 12) := box19921_14_gram70_run0Rows.map Grid.ofRows
private theorem box19921_14_gram70_run0_eq : (box19921_14_gram69_left.bind (run row19921Orientation.signs 25 0x2130321021b561a4b25363b264b12130321061b2b4a161b021306120321021b5a5b3a1b3b253605253b160b150b1b051b031)) = box19921_14_gram70_run0 := by decide +kernel

private theorem box19921_14_gram70_run : box19921_14_gram69_left.bind (run row19921Orientation.signs 25 0x2130321021b561a4b25363b264b12130321061b2b4a161b021306120321021b5a5b3a1b3b253605253b160b150b1b051b031) = box19921_14_gram70_run0 :=
  box19921_14_gram70_run0_eq

private def box19921_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram70_run0 0 0 3 11 (-85075128311593) false).map Grid.toRows)
private def box19921_14_gram70_left : Option (Grid 12) := box19921_14_gram70_leftRows.map Grid.ofRows
private theorem box19921_14_gram70_left_eq : splitChild? row19921Orientation.signs box19921_14_gram70_run0 0 0 3 11 (-85075128311593) false = box19921_14_gram70_left := by decide +kernel

private def box19921_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram70_run0 0 0 3 11 (-85075128311593) true).map Grid.toRows)
private def box19921_14_gram70_right : Option (Grid 12) := box19921_14_gram70_rightRows.map Grid.ofRows
private theorem box19921_14_gram70_right_eq : splitChild? row19921Orientation.signs box19921_14_gram70_run0 0 0 3 11 (-85075128311593) true = box19921_14_gram70_right := by decide +kernel

private def box19921_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram70_left.bind (run row19921Orientation.signs 16 0x724172312130321042a621a661b561a472b3a1b371b3a263a253653263b153b1))).map Grid.toRows)
private def box19921_14_gram71_run0 : Option (Grid 12) := box19921_14_gram71_run0Rows.map Grid.ofRows
private theorem box19921_14_gram71_run0_eq : (box19921_14_gram70_left.bind (run row19921Orientation.signs 16 0x724172312130321042a621a661b561a472b3a1b371b3a263a253653263b153b1)) = box19921_14_gram71_run0 := by decide +kernel

private theorem box19921_14_gram71_run : box19921_14_gram70_left.bind (run row19921Orientation.signs 16 0x724172312130321042a621a661b561a472b3a1b371b3a263a253653263b153b1) = box19921_14_gram71_run0 :=
  box19921_14_gram71_run0_eq

def box19921_14_gram71 : Tree 12 := .close 16 0x724172312130321042a621a661b561a472b3a1b371b3a263a253653263b153b1
private theorem box19921_14_gram71_checked : box19921_14_gram71.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram70_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram71_run (by decide +kernel)

private def box19921_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram70_right.bind (run row19921Orientation.signs 23 0xa543543254b143212130321042a621b5a263b253a25363b1437121303210a3b721b561a4a5b3a1b371b3b25353b1))).map Grid.toRows)
private def box19921_14_gram72_run0 : Option (Grid 12) := box19921_14_gram72_run0Rows.map Grid.ofRows
private theorem box19921_14_gram72_run0_eq : (box19921_14_gram70_right.bind (run row19921Orientation.signs 23 0xa543543254b143212130321042a621b5a263b253a25363b1437121303210a3b721b561a4a5b3a1b371b3b25353b1)) = box19921_14_gram72_run0 := by decide +kernel

private theorem box19921_14_gram72_run : box19921_14_gram70_right.bind (run row19921Orientation.signs 23 0xa543543254b143212130321042a621b5a263b253a25363b1437121303210a3b721b561a4a5b3a1b371b3b25353b1) = box19921_14_gram72_run0 :=
  box19921_14_gram72_run0_eq

def box19921_14_gram72 : Tree 12 := .close 23 0xa543543254b143212130321042a621b5a263b253a25363b1437121303210a3b721b561a4a5b3a1b371b3b25353b1
private theorem box19921_14_gram72_checked : box19921_14_gram72.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram72_run (by decide +kernel)

def box19921_14_gram70 : Tree 12 := .split 25 0x2130321021b561a4b25363b264b12130321061b2b4a161b021306120321021b5a5b3a1b3b253605253b160b150b1b051b031 3 11 (-85075128311593) box19921_14_gram71 box19921_14_gram72
private theorem box19921_14_gram70_checked : box19921_14_gram70.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram70_run box19921_14_gram70_left_eq box19921_14_gram70_right_eq box19921_14_gram71_checked box19921_14_gram72_checked

private def box19921_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram69_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_14_gram73_run0 : Option (Grid 12) := box19921_14_gram73_run0Rows.map Grid.ofRows
private theorem box19921_14_gram73_run0_eq : (box19921_14_gram69_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_14_gram73_run0 := by decide +kernel

private theorem box19921_14_gram73_run : box19921_14_gram69_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_14_gram73_run0 :=
  box19921_14_gram73_run0_eq

def box19921_14_gram73 : Tree 12 := .close 1 0xb031
private theorem box19921_14_gram73_checked : box19921_14_gram73.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram73_run (by decide +kernel)

def box19921_14_gram69 : Tree 12 := .split 10 0x615221303210a3b721b561a4a1b3b25350b1b031 1 11 (120686569490052) box19921_14_gram70 box19921_14_gram73
private theorem box19921_14_gram69_checked : box19921_14_gram69.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram68_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram69_run box19921_14_gram69_left_eq box19921_14_gram69_right_eq box19921_14_gram70_checked box19921_14_gram73_checked

private def box19921_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram68_right.bind (run row19921Orientation.signs 25 0x2130321021b5a2b3b25365b22130321021b5b253213032102130321086b9b9a8a3b721b5a8b3a5b382b3a1b381b3b2533210))).map Grid.toRows)
private def box19921_14_gram74_run0 : Option (Grid 12) := box19921_14_gram74_run0Rows.map Grid.ofRows
private theorem box19921_14_gram74_run0_eq : (box19921_14_gram68_right.bind (run row19921Orientation.signs 25 0x2130321021b5a2b3b25365b22130321021b5b253213032102130321086b9b9a8a3b721b5a8b3a5b382b3a1b381b3b2533210)) = box19921_14_gram74_run0 := by decide +kernel

private theorem box19921_14_gram74_run : box19921_14_gram68_right.bind (run row19921Orientation.signs 25 0x2130321021b5a2b3b25365b22130321021b5b253213032102130321086b9b9a8a3b721b5a8b3a5b382b3a1b381b3b2533210) = box19921_14_gram74_run0 :=
  box19921_14_gram74_run0_eq

private def box19921_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram74_run0 0 0 1 11 (120686569490052) false).map Grid.toRows)
private def box19921_14_gram74_left : Option (Grid 12) := box19921_14_gram74_leftRows.map Grid.ofRows
private theorem box19921_14_gram74_left_eq : splitChild? row19921Orientation.signs box19921_14_gram74_run0 0 0 1 11 (120686569490052) false = box19921_14_gram74_left := by decide +kernel

private def box19921_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram74_run0 0 0 1 11 (120686569490052) true).map Grid.toRows)
private def box19921_14_gram74_right : Option (Grid 12) := box19921_14_gram74_rightRows.map Grid.ofRows
private theorem box19921_14_gram74_right_eq : splitChild? row19921Orientation.signs box19921_14_gram74_run0 0 0 1 11 (120686569490052) true = box19921_14_gram74_right := by decide +kernel

private def box19921_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram74_left.bind (run row19921Orientation.signs 19 0x61b22130321021b561a4b2536182615254b1b48021303210a1b521b582a3b253a253b0513210))).map Grid.toRows)
private def box19921_14_gram75_run0 : Option (Grid 12) := box19921_14_gram75_run0Rows.map Grid.ofRows
private theorem box19921_14_gram75_run0_eq : (box19921_14_gram74_left.bind (run row19921Orientation.signs 19 0x61b22130321021b561a4b2536182615254b1b48021303210a1b521b582a3b253a253b0513210)) = box19921_14_gram75_run0 := by decide +kernel

private theorem box19921_14_gram75_run : box19921_14_gram74_left.bind (run row19921Orientation.signs 19 0x61b22130321021b561a4b2536182615254b1b48021303210a1b521b582a3b253a253b0513210) = box19921_14_gram75_run0 :=
  box19921_14_gram75_run0_eq

private def box19921_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram75_run0 0 0 3 11 (-78080928674551) false).map Grid.toRows)
private def box19921_14_gram75_left : Option (Grid 12) := box19921_14_gram75_leftRows.map Grid.ofRows
private theorem box19921_14_gram75_left_eq : splitChild? row19921Orientation.signs box19921_14_gram75_run0 0 0 3 11 (-78080928674551) false = box19921_14_gram75_left := by decide +kernel

private def box19921_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram75_run0 0 0 3 11 (-78080928674551) true).map Grid.toRows)
private def box19921_14_gram75_right : Option (Grid 12) := box19921_14_gram75_rightRows.map Grid.ofRows
private theorem box19921_14_gram75_right_eq : splitChild? row19921Orientation.signs box19921_14_gram75_run0 0 0 3 11 (-78080928674551) true = box19921_14_gram75_right := by decide +kernel

private def box19921_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram75_left.bind (run row19921Orientation.signs 7 0x43a761a4a5b3a1b363b264b1a3b7))).map Grid.toRows)
private def box19921_14_gram76_run0 : Option (Grid 12) := box19921_14_gram76_run0Rows.map Grid.ofRows
private theorem box19921_14_gram76_run0_eq : (box19921_14_gram75_left.bind (run row19921Orientation.signs 7 0x43a761a4a5b3a1b363b264b1a3b7)) = box19921_14_gram76_run0 := by decide +kernel

private theorem box19921_14_gram76_run : box19921_14_gram75_left.bind (run row19921Orientation.signs 7 0x43a761a4a5b3a1b363b264b1a3b7) = box19921_14_gram76_run0 :=
  box19921_14_gram76_run0_eq

private def box19921_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram76_run0 0 0 1 11 (117983386924424) false).map Grid.toRows)
private def box19921_14_gram76_left : Option (Grid 12) := box19921_14_gram76_leftRows.map Grid.ofRows
private theorem box19921_14_gram76_left_eq : splitChild? row19921Orientation.signs box19921_14_gram76_run0 0 0 1 11 (117983386924424) false = box19921_14_gram76_left := by decide +kernel

private def box19921_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram76_run0 0 0 1 11 (117983386924424) true).map Grid.toRows)
private def box19921_14_gram76_right : Option (Grid 12) := box19921_14_gram76_rightRows.map Grid.ofRows
private theorem box19921_14_gram76_right_eq : splitChild? row19921Orientation.signs box19921_14_gram76_run0 0 0 1 11 (117983386924424) true = box19921_14_gram76_right := by decide +kernel

private def box19921_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram76_left.bind (run row19921Orientation.signs 22 0xa432a2b142b1b4a1b261a261a241423143212130321042a6a1b521b543a561a4a5b3a2b3b253a253a15353b1))).map Grid.toRows)
private def box19921_14_gram77_run0 : Option (Grid 12) := box19921_14_gram77_run0Rows.map Grid.ofRows
private theorem box19921_14_gram77_run0_eq : (box19921_14_gram76_left.bind (run row19921Orientation.signs 22 0xa432a2b142b1b4a1b261a261a241423143212130321042a6a1b521b543a561a4a5b3a2b3b253a253a15353b1)) = box19921_14_gram77_run0 := by decide +kernel

private theorem box19921_14_gram77_run : box19921_14_gram76_left.bind (run row19921Orientation.signs 22 0xa432a2b142b1b4a1b261a261a241423143212130321042a6a1b521b543a561a4a5b3a2b3b253a253a15353b1) = box19921_14_gram77_run0 :=
  box19921_14_gram77_run0_eq

def box19921_14_gram77 : Tree 12 := .close 22 0xa432a2b142b1b4a1b261a261a241423143212130321042a6a1b521b543a561a4a5b3a2b3b253a253a15353b1
private theorem box19921_14_gram77_checked : box19921_14_gram77.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram77_run (by decide +kernel)

private def box19921_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram76_right.bind (run row19921Orientation.signs 17 0xa543543254b1b4a143212130321042a6a1b521b543a5a5b3a263b253a25363b153b1))).map Grid.toRows)
private def box19921_14_gram78_run0 : Option (Grid 12) := box19921_14_gram78_run0Rows.map Grid.ofRows
private theorem box19921_14_gram78_run0_eq : (box19921_14_gram76_right.bind (run row19921Orientation.signs 17 0xa543543254b1b4a143212130321042a6a1b521b543a5a5b3a263b253a25363b153b1)) = box19921_14_gram78_run0 := by decide +kernel

private theorem box19921_14_gram78_run : box19921_14_gram76_right.bind (run row19921Orientation.signs 17 0xa543543254b1b4a143212130321042a6a1b521b543a5a5b3a263b253a25363b153b1) = box19921_14_gram78_run0 :=
  box19921_14_gram78_run0_eq

def box19921_14_gram78 : Tree 12 := .close 17 0xa543543254b1b4a143212130321042a6a1b521b543a5a5b3a263b253a25363b153b1
private theorem box19921_14_gram78_checked : box19921_14_gram78.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram78_run (by decide +kernel)

def box19921_14_gram76 : Tree 12 := .split 7 0x43a761a4a5b3a1b363b264b1a3b7 1 11 (117983386924424) box19921_14_gram77 box19921_14_gram78
private theorem box19921_14_gram76_checked : box19921_14_gram76.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram76_run box19921_14_gram76_left_eq box19921_14_gram76_right_eq box19921_14_gram77_checked box19921_14_gram78_checked

private def box19921_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram75_right.bind (run row19921Orientation.signs 28 0xa5434372543254b17241423143212130321071bab4a8a8b7a3b742a6a1b521b584a543a5a8b387b3a5b385b3a2b372b385a3b25364b153b1))).map Grid.toRows)
private def box19921_14_gram79_run0 : Option (Grid 12) := box19921_14_gram79_run0Rows.map Grid.ofRows
private theorem box19921_14_gram79_run0_eq : (box19921_14_gram75_right.bind (run row19921Orientation.signs 28 0xa5434372543254b17241423143212130321071bab4a8a8b7a3b742a6a1b521b584a543a5a8b387b3a5b385b3a2b372b385a3b25364b153b1)) = box19921_14_gram79_run0 := by decide +kernel

private theorem box19921_14_gram79_run : box19921_14_gram75_right.bind (run row19921Orientation.signs 28 0xa5434372543254b17241423143212130321071bab4a8a8b7a3b742a6a1b521b584a543a5a8b387b3a5b385b3a2b372b385a3b25364b153b1) = box19921_14_gram79_run0 :=
  box19921_14_gram79_run0_eq

def box19921_14_gram79 : Tree 12 := .close 28 0xa5434372543254b17241423143212130321071bab4a8a8b7a3b742a6a1b521b584a543a5a8b387b3a5b385b3a2b372b385a3b25364b153b1
private theorem box19921_14_gram79_checked : box19921_14_gram79.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram79_run (by decide +kernel)

def box19921_14_gram75 : Tree 12 := .split 19 0x61b22130321021b561a4b2536182615254b1b48021303210a1b521b582a3b253a253b0513210 3 11 (-78080928674551) box19921_14_gram76 box19921_14_gram79
private theorem box19921_14_gram75_checked : box19921_14_gram75.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram75_run box19921_14_gram75_left_eq box19921_14_gram75_right_eq box19921_14_gram76_checked box19921_14_gram79_checked

private def box19921_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram74_right.bind (run row19921Orientation.signs 10 0x61a464b161b2a1b561a4a5b3a1b361b363b253b1))).map Grid.toRows)
private def box19921_14_gram80_run0 : Option (Grid 12) := box19921_14_gram80_run0Rows.map Grid.ofRows
private theorem box19921_14_gram80_run0_eq : (box19921_14_gram74_right.bind (run row19921Orientation.signs 10 0x61a464b161b2a1b561a4a5b3a1b361b363b253b1)) = box19921_14_gram80_run0 := by decide +kernel

private theorem box19921_14_gram80_run : box19921_14_gram74_right.bind (run row19921Orientation.signs 10 0x61a464b161b2a1b561a4a5b3a1b361b363b253b1) = box19921_14_gram80_run0 :=
  box19921_14_gram80_run0_eq

private def box19921_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram80_run0 0 0 3 11 (-78080928674551) false).map Grid.toRows)
private def box19921_14_gram80_left : Option (Grid 12) := box19921_14_gram80_leftRows.map Grid.ofRows
private theorem box19921_14_gram80_left_eq : splitChild? row19921Orientation.signs box19921_14_gram80_run0 0 0 3 11 (-78080928674551) false = box19921_14_gram80_left := by decide +kernel

private def box19921_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram80_run0 0 0 3 11 (-78080928674551) true).map Grid.toRows)
private def box19921_14_gram80_right : Option (Grid 12) := box19921_14_gram80_rightRows.map Grid.ofRows
private theorem box19921_14_gram80_right_eq : splitChild? row19921Orientation.signs box19921_14_gram80_run0 0 0 3 11 (-78080928674551) true = box19921_14_gram80_right := by decide +kernel

private def box19921_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram80_left.bind (run row19921Orientation.signs 22 0x504254b142b1b4a140314321321042a621a661b543a561a4a5b3a1b3a263a253653264b163b153b150b1b031))).map Grid.toRows)
private def box19921_14_gram81_run0 : Option (Grid 12) := box19921_14_gram81_run0Rows.map Grid.ofRows
private theorem box19921_14_gram81_run0_eq : (box19921_14_gram80_left.bind (run row19921Orientation.signs 22 0x504254b142b1b4a140314321321042a621a661b543a561a4a5b3a1b3a263a253653264b163b153b150b1b031)) = box19921_14_gram81_run0 := by decide +kernel

private theorem box19921_14_gram81_run : box19921_14_gram80_left.bind (run row19921Orientation.signs 22 0x504254b142b1b4a140314321321042a621a661b543a561a4a5b3a1b3a263a253653264b163b153b150b1b031) = box19921_14_gram81_run0 :=
  box19921_14_gram81_run0_eq

def box19921_14_gram81 : Tree 12 := .close 22 0x504254b142b1b4a140314321321042a621a661b543a561a4a5b3a1b3a263a253653264b163b153b150b1b031
private theorem box19921_14_gram81_checked : box19921_14_gram81.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram81_run (by decide +kernel)

private def box19921_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram80_right.bind (run row19921Orientation.signs 32 0x42312130321043ba21b642a6b6a3a263635265b163b1b4a1b261b4212130321042a6a1b521b561a4a5b3a1b3a263b253a25361b264b163b1b4a1b47121303210a3b7a1b521b561a4a5b3a1b3b25364b153b1))).map Grid.toRows)
private def box19921_14_gram82_run0 : Option (Grid 12) := box19921_14_gram82_run0Rows.map Grid.ofRows
private theorem box19921_14_gram82_run0_eq : (box19921_14_gram80_right.bind (run row19921Orientation.signs 32 0x42312130321043ba21b642a6b6a3a263635265b163b1b4a1b261b4212130321042a6a1b521b561a4a5b3a1b3a263b253a25361b264b163b1b4a1b47121303210a3b7a1b521b561a4a5b3a1b3b25364b153b1)) = box19921_14_gram82_run0 := by decide +kernel

private def box19921_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram82_run0.bind (run row19921Orientation.signs 9 0x42312130321043ba21b642a6b6a3a2636352))).map Grid.toRows)
private def box19921_14_gram82_run32 : Option (Grid 12) := box19921_14_gram82_run32Rows.map Grid.ofRows
private theorem box19921_14_gram82_run32_eq : (box19921_14_gram82_run0.bind (run row19921Orientation.signs 9 0x42312130321043ba21b642a6b6a3a2636352)) = box19921_14_gram82_run32 := by decide +kernel

private theorem box19921_14_gram82_run : box19921_14_gram80_right.bind (run row19921Orientation.signs 41 0x42312130321043ba21b642a6b6a3a263635265b163b1b4a1b261b4212130321042a6a1b521b561a4a5b3a1b3a263b253a25361b264b163b1b4a1b47121303210a3b7a1b521b561a4a5b3a1b3b25364b153b1) = box19921_14_gram82_run32 :=
  run_from_eq row19921Orientation.signs 32 9 0x42312130321043ba21b642a6b6a3a263635265b163b1b4a1b261b4212130321042a6a1b521b561a4a5b3a1b3a263b253a25361b264b163b1b4a1b47121303210a3b7a1b521b561a4a5b3a1b3b25364b153b1 box19921_14_gram82_run0_eq (box19921_14_gram82_run32_eq)

def box19921_14_gram82 : Tree 12 := .close 41 0x42312130321043ba21b642a6b6a3a263635265b163b1b4a1b261b4212130321042a6a1b521b561a4a5b3a1b3a263b253a25361b264b163b1b4a1b47121303210a3b7a1b521b561a4a5b3a1b3b25364b153b1
private theorem box19921_14_gram82_checked : box19921_14_gram82.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram82_run (by decide +kernel)

def box19921_14_gram80 : Tree 12 := .split 10 0x61a464b161b2a1b561a4a5b3a1b361b363b253b1 3 11 (-78080928674551) box19921_14_gram81 box19921_14_gram82
private theorem box19921_14_gram80_checked : box19921_14_gram80.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram80_run box19921_14_gram80_left_eq box19921_14_gram80_right_eq box19921_14_gram81_checked box19921_14_gram82_checked

def box19921_14_gram74 : Tree 12 := .split 25 0x2130321021b5a2b3b25365b22130321021b5b253213032102130321086b9b9a8a3b721b5a8b3a5b382b3a1b381b3b2533210 1 11 (120686569490052) box19921_14_gram75 box19921_14_gram80
private theorem box19921_14_gram74_checked : box19921_14_gram74.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram68_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram74_run box19921_14_gram74_left_eq box19921_14_gram74_right_eq box19921_14_gram75_checked box19921_14_gram80_checked

def box19921_14_gram68 : Tree 12 := .split 0 0x0 3 11 (-81578028493072) box19921_14_gram69 box19921_14_gram74
private theorem box19921_14_gram68_checked : box19921_14_gram68.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram67_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram68_run box19921_14_gram68_left_eq box19921_14_gram68_right_eq box19921_14_gram69_checked box19921_14_gram74_checked

private def box19921_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram67_right.bind (run row19921Orientation.signs 32 0x60525042653265b163b142b160b12130542042a661b561a4a263b253a2532153653264b154b163b1b4a163b061b06180321061a4a5b3a1b381b32153605253b150b1b471b031))).map Grid.toRows)
private def box19921_14_gram83_run0 : Option (Grid 12) := box19921_14_gram83_run0Rows.map Grid.ofRows
private theorem box19921_14_gram83_run0_eq : (box19921_14_gram67_right.bind (run row19921Orientation.signs 32 0x60525042653265b163b142b160b12130542042a661b561a4a263b253a2532153653264b154b163b1b4a163b061b06180321061a4a5b3a1b381b32153605253b150b1b471b031)) = box19921_14_gram83_run0 := by decide +kernel

private def box19921_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram83_run0.bind (run row19921Orientation.signs 3 0x605250426532))).map Grid.toRows)
private def box19921_14_gram83_run32 : Option (Grid 12) := box19921_14_gram83_run32Rows.map Grid.ofRows
private theorem box19921_14_gram83_run32_eq : (box19921_14_gram83_run0.bind (run row19921Orientation.signs 3 0x605250426532)) = box19921_14_gram83_run32 := by decide +kernel

private theorem box19921_14_gram83_run : box19921_14_gram67_right.bind (run row19921Orientation.signs 35 0x60525042653265b163b142b160b12130542042a661b561a4a263b253a2532153653264b154b163b1b4a163b061b06180321061a4a5b3a1b381b32153605253b150b1b471b031) = box19921_14_gram83_run32 :=
  run_from_eq row19921Orientation.signs 32 3 0x60525042653265b163b142b160b12130542042a661b561a4a263b253a2532153653264b154b163b1b4a163b061b06180321061a4a5b3a1b381b32153605253b150b1b471b031 box19921_14_gram83_run0_eq (box19921_14_gram83_run32_eq)

def box19921_14_gram83 : Tree 12 := .close 35 0x60525042653265b163b142b160b12130542042a661b561a4a263b253a2532153653264b154b163b1b4a163b061b06180321061a4a5b3a1b381b32153605253b150b1b471b031
private theorem box19921_14_gram83_checked : box19921_14_gram83.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram83_run (by decide +kernel)

def box19921_14_gram67 : Tree 12 := .split 6 0x615286b964a8a8b365b2a3b7 1 11 (126092934621308) box19921_14_gram68 box19921_14_gram83
private theorem box19921_14_gram67_checked : box19921_14_gram67.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram67_run box19921_14_gram67_left_eq box19921_14_gram67_right_eq box19921_14_gram68_checked box19921_14_gram83_checked

private def box19921_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram66_right.bind (run row19921Orientation.signs 32 0xb4a8a3b7b38721b561a487b3a5b3b25361b264b1847121303210b4a8a8b7a3b7b38721b561a487b3b25361b2b387a1b587b3b38787b3b38787b364b061802130321086b9b38781b521b587b385a372a361a380a3b25363b260b2603221303210a3b7b38721b587b3a5b3a0b3a173a073b25363b221303210a3b870b8b9a8b3a8a8b784b7a3b7b38721b587b3b083b253))).map Grid.toRows)
private def box19921_14_gram84_run0 : Option (Grid 12) := box19921_14_gram84_run0Rows.map Grid.ofRows
private theorem box19921_14_gram84_run0_eq : (box19921_14_gram66_right.bind (run row19921Orientation.signs 32 0xb4a8a3b7b38721b561a487b3a5b3b25361b264b1847121303210b4a8a8b7a3b7b38721b561a487b3b25361b2b387a1b587b3b38787b3b38787b364b061802130321086b9b38781b521b587b385a372a361a380a3b25363b260b2603221303210a3b7b38721b587b3a5b3a0b3a173a073b25363b221303210a3b870b8b9a8b3a8a8b784b7a3b7b38721b587b3b083b253)) = box19921_14_gram84_run0 := by decide +kernel

private def box19921_14_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram84_run0.bind (run row19921Orientation.signs 32 0xb4a8a3b7b38721b561a487b3a5b3b25361b264b1847121303210b4a8a8b7a3b7b38721b561a487b3b25361b2b387a1b587b3b38787b3b38787b364b061802130321086b9b38781b521b587b385a372a3))).map Grid.toRows)
private def box19921_14_gram84_run32 : Option (Grid 12) := box19921_14_gram84_run32Rows.map Grid.ofRows
private theorem box19921_14_gram84_run32_eq : (box19921_14_gram84_run0.bind (run row19921Orientation.signs 32 0xb4a8a3b7b38721b561a487b3a5b3b25361b264b1847121303210b4a8a8b7a3b7b38721b561a487b3b25361b2b387a1b587b3b38787b3b38787b364b061802130321086b9b38781b521b587b385a372a3)) = box19921_14_gram84_run32 := by decide +kernel

private def box19921_14_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram84_run32.bind (run row19921Orientation.signs 8 0xb4a8a3b7b38721b561a487b3a5b3b253))).map Grid.toRows)
private def box19921_14_gram84_run64 : Option (Grid 12) := box19921_14_gram84_run64Rows.map Grid.ofRows
private theorem box19921_14_gram84_run64_eq : (box19921_14_gram84_run32.bind (run row19921Orientation.signs 8 0xb4a8a3b7b38721b561a487b3a5b3b253)) = box19921_14_gram84_run64 := by decide +kernel

private theorem box19921_14_gram84_run : box19921_14_gram66_right.bind (run row19921Orientation.signs 72 0xb4a8a3b7b38721b561a487b3a5b3b25361b264b1847121303210b4a8a8b7a3b7b38721b561a487b3b25361b2b387a1b587b3b38787b3b38787b364b061802130321086b9b38781b521b587b385a372a361a380a3b25363b260b2603221303210a3b7b38721b587b3a5b3a0b3a173a073b25363b221303210a3b870b8b9a8b3a8a8b784b7a3b7b38721b587b3b083b253) = box19921_14_gram84_run64 :=
  run_from_eq row19921Orientation.signs 32 40 0xb4a8a3b7b38721b561a487b3a5b3b25361b264b1847121303210b4a8a8b7a3b7b38721b561a487b3b25361b2b387a1b587b3b38787b3b38787b364b061802130321086b9b38781b521b587b385a372a361a380a3b25363b260b2603221303210a3b7b38721b587b3a5b3a0b3a173a073b25363b221303210a3b870b8b9a8b3a8a8b784b7a3b7b38721b587b3b083b253 box19921_14_gram84_run0_eq (run_from_eq row19921Orientation.signs 32 8 0xb4a8a3b7b38721b561a487b3a5b3b25361b264b1847121303210b4a8a8b7a3b7b38721b561a487b3b25361b2b387a1b587b3b38787b3b38787b364b061802130321086b9b38781b521b587b385a372a3 box19921_14_gram84_run32_eq (box19921_14_gram84_run64_eq))

private def box19921_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram84_run64 0 0 1 11 (126092934621308) false).map Grid.toRows)
private def box19921_14_gram84_left : Option (Grid 12) := box19921_14_gram84_leftRows.map Grid.ofRows
private theorem box19921_14_gram84_left_eq : splitChild? row19921Orientation.signs box19921_14_gram84_run64 0 0 1 11 (126092934621308) false = box19921_14_gram84_left := by decide +kernel

private def box19921_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram84_run64 0 0 1 11 (126092934621308) true).map Grid.toRows)
private def box19921_14_gram84_right : Option (Grid 12) := box19921_14_gram84_rightRows.map Grid.ofRows
private theorem box19921_14_gram84_right_eq : splitChild? row19921Orientation.signs box19921_14_gram84_run64 0 0 1 11 (126092934621308) true = box19921_14_gram84_right := by decide +kernel

private def box19921_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram84_left.bind (run row19921Orientation.signs 32 0xa063a04363727642a0426042603272414231403143212130321074ba43bab4a884b7a3b7b38742a621b5a2b372b3b253a25363b264b1b42121303210b4a8a8b784b7a3b742a621b587b3a5b3a2b3b253a25361b2b43264b121303210b4a8b38742a621b561a487b3a2b3b253a25361b2b432847121303210a3b743a7b38742a6a1b581b521b587b3a2b3b253a25364b1))).map Grid.toRows)
private def box19921_14_gram85_run0 : Option (Grid 12) := box19921_14_gram85_run0Rows.map Grid.ofRows
private theorem box19921_14_gram85_run0_eq : (box19921_14_gram84_left.bind (run row19921Orientation.signs 32 0xa063a04363727642a0426042603272414231403143212130321074ba43bab4a884b7a3b7b38742a621b5a2b372b3b253a25363b264b1b42121303210b4a8a8b784b7a3b742a621b587b3a5b3a2b3b253a25361b2b43264b121303210b4a8b38742a621b561a487b3a2b3b253a25361b2b432847121303210a3b743a7b38742a6a1b581b521b587b3a2b3b253a25364b1)) = box19921_14_gram85_run0 := by decide +kernel

private def box19921_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram85_run0.bind (run row19921Orientation.signs 32 0xa063a04363727642a0426042603272414231403143212130321074ba43bab4a884b7a3b7b38742a621b5a2b372b3b253a25363b264b1b42121303210b4a8a8b784b7a3b742a621b587b3a5b3a2b3b253))).map Grid.toRows)
private def box19921_14_gram85_run32 : Option (Grid 12) := box19921_14_gram85_run32Rows.map Grid.ofRows
private theorem box19921_14_gram85_run32_eq : (box19921_14_gram85_run0.bind (run row19921Orientation.signs 32 0xa063a04363727642a0426042603272414231403143212130321074ba43bab4a884b7a3b7b38742a621b5a2b372b3b253a25363b264b1b42121303210b4a8a8b784b7a3b742a621b587b3a5b3a2b3b253)) = box19921_14_gram85_run32 := by decide +kernel

private def box19921_14_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram85_run32.bind (run row19921Orientation.signs 8 0xa063a04363727642a042604260327241))).map Grid.toRows)
private def box19921_14_gram85_run64 : Option (Grid 12) := box19921_14_gram85_run64Rows.map Grid.ofRows
private theorem box19921_14_gram85_run64_eq : (box19921_14_gram85_run32.bind (run row19921Orientation.signs 8 0xa063a04363727642a042604260327241)) = box19921_14_gram85_run64 := by decide +kernel

private theorem box19921_14_gram85_run : box19921_14_gram84_left.bind (run row19921Orientation.signs 72 0xa063a04363727642a0426042603272414231403143212130321074ba43bab4a884b7a3b7b38742a621b5a2b372b3b253a25363b264b1b42121303210b4a8a8b784b7a3b742a621b587b3a5b3a2b3b253a25361b2b43264b121303210b4a8b38742a621b561a487b3a2b3b253a25361b2b432847121303210a3b743a7b38742a6a1b581b521b587b3a2b3b253a25364b1) = box19921_14_gram85_run64 :=
  run_from_eq row19921Orientation.signs 32 40 0xa063a04363727642a0426042603272414231403143212130321074ba43bab4a884b7a3b7b38742a621b5a2b372b3b253a25363b264b1b42121303210b4a8a8b784b7a3b742a621b587b3a5b3a2b3b253a25361b2b43264b121303210b4a8b38742a621b561a487b3a2b3b253a25361b2b432847121303210a3b743a7b38742a6a1b581b521b587b3a2b3b253a25364b1 box19921_14_gram85_run0_eq (run_from_eq row19921Orientation.signs 32 8 0xa063a04363727642a0426042603272414231403143212130321074ba43bab4a884b7a3b7b38742a621b5a2b372b3b253a25363b264b1b42121303210b4a8a8b784b7a3b742a621b587b3a5b3a2b3b253 box19921_14_gram85_run32_eq (box19921_14_gram85_run64_eq))

def box19921_14_gram85 : Tree 12 := .close 72 0xa063a04363727642a0426042603272414231403143212130321074ba43bab4a884b7a3b7b38742a621b5a2b372b3b253a25363b264b1b42121303210b4a8a8b784b7a3b742a621b587b3a5b3a2b3b253a25361b2b43264b121303210b4a8b38742a621b561a487b3a2b3b253a25361b2b432847121303210a3b743a7b38742a6a1b581b521b587b3a2b3b253a25364b1
private theorem box19921_14_gram85_checked : box19921_14_gram85.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram84_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram85_run (by decide +kernel)

private def box19921_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram84_right.bind (run row19921Orientation.signs 29 0xb1a4a1b3b1626152653265b163b153b1b261b4212130b4203210b38721b642a661a487b3a2b3a1b3b253a25361b264b153b1b471b03121303210))).map Grid.toRows)
private def box19921_14_gram86_run0 : Option (Grid 12) := box19921_14_gram86_run0Rows.map Grid.ofRows
private theorem box19921_14_gram86_run0_eq : (box19921_14_gram84_right.bind (run row19921Orientation.signs 29 0xb1a4a1b3b1626152653265b163b153b1b261b4212130b4203210b38721b642a661a487b3a2b3a1b3b253a25361b264b153b1b471b03121303210)) = box19921_14_gram86_run0 := by decide +kernel

private theorem box19921_14_gram86_run : box19921_14_gram84_right.bind (run row19921Orientation.signs 29 0xb1a4a1b3b1626152653265b163b153b1b261b4212130b4203210b38721b642a661a487b3a2b3a1b3b253a25361b264b153b1b471b03121303210) = box19921_14_gram86_run0 :=
  box19921_14_gram86_run0_eq

def box19921_14_gram86 : Tree 12 := .close 29 0xb1a4a1b3b1626152653265b163b153b1b261b4212130b4203210b38721b642a661a487b3a2b3a1b3b253a25361b264b153b1b471b03121303210
private theorem box19921_14_gram86_checked : box19921_14_gram86.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram84_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram86_run (by decide +kernel)

def box19921_14_gram84 : Tree 12 := .split 72 0xb4a8a3b7b38721b561a487b3a5b3b25361b264b1847121303210b4a8a8b7a3b7b38721b561a487b3b25361b2b387a1b587b3b38787b3b38787b364b061802130321086b9b38781b521b587b385a372a361a380a3b25363b260b2603221303210a3b7b38721b587b3a5b3a0b3a173a073b25363b221303210a3b870b8b9a8b3a8a8b784b7a3b7b38721b587b3b083b253 1 11 (126092934621308) box19921_14_gram85 box19921_14_gram86
private theorem box19921_14_gram84_checked : box19921_14_gram84.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram66_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram84_run box19921_14_gram84_left_eq box19921_14_gram84_right_eq box19921_14_gram85_checked box19921_14_gram86_checked

def box19921_14_gram66 : Tree 12 := .split 2 0x42b1b051 3 11 (-74583828856029) box19921_14_gram67 box19921_14_gram84
private theorem box19921_14_gram66_checked : box19921_14_gram66.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram66_run box19921_14_gram66_left_eq box19921_14_gram66_right_eq box19921_14_gram67_checked box19921_14_gram84_checked

private def box19921_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram65_right.bind (run row19921Orientation.signs 4 0xb031b3a8a8b787b1))).map Grid.toRows)
private def box19921_14_gram87_run0 : Option (Grid 12) := box19921_14_gram87_run0Rows.map Grid.ofRows
private theorem box19921_14_gram87_run0_eq : (box19921_14_gram65_right.bind (run row19921Orientation.signs 4 0xb031b3a8a8b787b1)) = box19921_14_gram87_run0 := by decide +kernel

private theorem box19921_14_gram87_run : box19921_14_gram65_right.bind (run row19921Orientation.signs 4 0xb031b3a8a8b787b1) = box19921_14_gram87_run0 :=
  box19921_14_gram87_run0_eq

def box19921_14_gram87 : Tree 12 := .close 4 0xb031b3a8a8b787b1
private theorem box19921_14_gram87_checked : box19921_14_gram87.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram87_run (by decide +kernel)

def box19921_14_gram65 : Tree 12 := .split 7 0x72a3b25363b8b3a8a8b7a3b787b3 1 11 (136905664883819) box19921_14_gram66 box19921_14_gram87
private theorem box19921_14_gram65_checked : box19921_14_gram65.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram65_run box19921_14_gram65_left_eq box19921_14_gram65_right_eq box19921_14_gram66_checked box19921_14_gram87_checked

def box19921_14_gram63 : Tree 12 := .split 0 0x0 3 11 (-88572228130114) box19921_14_gram64 box19921_14_gram65
private theorem box19921_14_gram63_checked : box19921_14_gram63.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram63_run box19921_14_gram63_left_eq box19921_14_gram63_right_eq box19921_14_gram64_checked box19921_14_gram65_checked

private def box19921_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram62_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_14_gram88_run0 : Option (Grid 12) := box19921_14_gram88_run0Rows.map Grid.ofRows
private theorem box19921_14_gram88_run0_eq : (box19921_14_gram62_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_14_gram88_run0 := by decide +kernel

private theorem box19921_14_gram88_run : box19921_14_gram62_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_14_gram88_run0 :=
  box19921_14_gram88_run0_eq

def box19921_14_gram88 : Tree 12 := .close 1 0xb031
private theorem box19921_14_gram88_checked : box19921_14_gram88.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram88_run (by decide +kernel)

def box19921_14_gram62 : Tree 12 := .split 7 0x2130321021533210215321303210 1 11 (158531125408841) box19921_14_gram63 box19921_14_gram88
theorem box19921_14_gram62_checked : box19921_14_gram62.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram62_run box19921_14_gram62_left_eq box19921_14_gram62_right_eq box19921_14_gram63_checked box19921_14_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
