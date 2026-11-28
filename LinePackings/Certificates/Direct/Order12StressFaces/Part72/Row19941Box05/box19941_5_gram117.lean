module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

/-! # Gram checks for row 19941 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_5_gram117_run : box19941_5_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram1_right

private def box19941_5_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram1_right 0 0 4 11 (110593422978630) false).map Grid.toRows)
private def box19941_5_gram117_left : Option (Grid 12) := box19941_5_gram117_leftRows.map Grid.ofRows
private theorem box19941_5_gram117_left_eq : splitChild? row19941Orientation.signs box19941_5_gram1_right 0 0 4 11 (110593422978630) false = box19941_5_gram117_left := by decide +kernel

private def box19941_5_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram1_right 0 0 4 11 (110593422978630) true).map Grid.toRows)
private def box19941_5_gram117_right : Option (Grid 12) := box19941_5_gram117_rightRows.map Grid.ofRows
private theorem box19941_5_gram117_right_eq : splitChild? row19941Orientation.signs box19941_5_gram1_right 0 0 4 11 (110593422978630) true = box19941_5_gram117_right := by decide +kernel

private theorem box19941_5_gram118_run : box19941_5_gram117_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram117_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram117_left

private def box19941_5_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram117_left 0 0 1 11 (63442039038289) false).map Grid.toRows)
private def box19941_5_gram118_left : Option (Grid 12) := box19941_5_gram118_leftRows.map Grid.ofRows
private theorem box19941_5_gram118_left_eq : splitChild? row19941Orientation.signs box19941_5_gram117_left 0 0 1 11 (63442039038289) false = box19941_5_gram118_left := by decide +kernel

private def box19941_5_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram117_left 0 0 1 11 (63442039038289) true).map Grid.toRows)
private def box19941_5_gram118_right : Option (Grid 12) := box19941_5_gram118_rightRows.map Grid.ofRows
private theorem box19941_5_gram118_right_eq : splitChild? row19941Orientation.signs box19941_5_gram117_left 0 0 1 11 (63442039038289) true = box19941_5_gram118_right := by decide +kernel

private def box19941_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram118_left.bind (run row19941Orientation.signs 2 0xb052b231))).map Grid.toRows)
private def box19941_5_gram119_run0 : Option (Grid 12) := box19941_5_gram119_run0Rows.map Grid.ofRows
private theorem box19941_5_gram119_run0_eq : (box19941_5_gram118_left.bind (run row19941Orientation.signs 2 0xb052b231)) = box19941_5_gram119_run0 := by decide +kernel

private theorem box19941_5_gram119_run : box19941_5_gram118_left.bind (run row19941Orientation.signs 2 0xb052b231) = box19941_5_gram119_run0 :=
  box19941_5_gram119_run0_eq

private def box19941_5_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram119_run0 0 0 4 11 (63442039038289) false).map Grid.toRows)
private def box19941_5_gram119_left : Option (Grid 12) := box19941_5_gram119_leftRows.map Grid.ofRows
private theorem box19941_5_gram119_left_eq : splitChild? row19941Orientation.signs box19941_5_gram119_run0 0 0 4 11 (63442039038289) false = box19941_5_gram119_left := by decide +kernel

private def box19941_5_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram119_run0 0 0 4 11 (63442039038289) true).map Grid.toRows)
private def box19941_5_gram119_right : Option (Grid 12) := box19941_5_gram119_rightRows.map Grid.ofRows
private theorem box19941_5_gram119_right_eq : splitChild? row19941Orientation.signs box19941_5_gram119_run0 0 0 4 11 (63442039038289) true = box19941_5_gram119_right := by decide +kernel

private theorem box19941_5_gram120_run : box19941_5_gram119_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram119_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram119_left

private def box19941_5_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram119_left 0 0 1 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram120_left : Option (Grid 12) := box19941_5_gram120_leftRows.map Grid.ofRows
private theorem box19941_5_gram120_left_eq : splitChild? row19941Orientation.signs box19941_5_gram119_left 0 0 1 11 (39866347068118) false = box19941_5_gram120_left := by decide +kernel

private def box19941_5_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram119_left 0 0 1 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram120_right : Option (Grid 12) := box19941_5_gram120_rightRows.map Grid.ofRows
private theorem box19941_5_gram120_right_eq : splitChild? row19941Orientation.signs box19941_5_gram119_left 0 0 1 11 (39866347068118) true = box19941_5_gram120_right := by decide +kernel

private def box19941_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram120_left.bind (run row19941Orientation.signs 5 0x10b3b352b052b231b031))).map Grid.toRows)
private def box19941_5_gram121_run0 : Option (Grid 12) := box19941_5_gram121_run0Rows.map Grid.ofRows
private theorem box19941_5_gram121_run0_eq : (box19941_5_gram120_left.bind (run row19941Orientation.signs 5 0x10b3b352b052b231b031)) = box19941_5_gram121_run0 := by decide +kernel

private theorem box19941_5_gram121_run : box19941_5_gram120_left.bind (run row19941Orientation.signs 5 0x10b3b352b052b231b031) = box19941_5_gram121_run0 :=
  box19941_5_gram121_run0_eq

def box19941_5_gram121 : Tree 12 := .close 5 0x10b3b352b052b231b031
private theorem box19941_5_gram121_checked : box19941_5_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram120_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram121_run (by decide +kernel)

private def box19941_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram120_right.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_5_gram122_run0 : Option (Grid 12) := box19941_5_gram122_run0Rows.map Grid.ofRows
private theorem box19941_5_gram122_run0_eq : (box19941_5_gram120_right.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_5_gram122_run0 := by decide +kernel

private theorem box19941_5_gram122_run : box19941_5_gram120_right.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_5_gram122_run0 :=
  box19941_5_gram122_run0_eq

def box19941_5_gram122 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_5_gram122_checked : box19941_5_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram120_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram122_run (by decide +kernel)

def box19941_5_gram120 : Tree 12 := .split 0 0x0 1 11 (39866347068118) box19941_5_gram121 box19941_5_gram122
private theorem box19941_5_gram120_checked : box19941_5_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram119_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram120_run box19941_5_gram120_left_eq box19941_5_gram120_right_eq box19941_5_gram121_checked box19941_5_gram122_checked

private theorem box19941_5_gram123_run : box19941_5_gram119_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram119_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram119_right

private def box19941_5_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram119_right 0 0 1 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram123_left : Option (Grid 12) := box19941_5_gram123_leftRows.map Grid.ofRows
private theorem box19941_5_gram123_left_eq : splitChild? row19941Orientation.signs box19941_5_gram119_right 0 0 1 11 (39866347068118) false = box19941_5_gram123_left := by decide +kernel

private def box19941_5_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram119_right 0 0 1 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram123_right : Option (Grid 12) := box19941_5_gram123_rightRows.map Grid.ofRows
private theorem box19941_5_gram123_right_eq : splitChild? row19941Orientation.signs box19941_5_gram119_right 0 0 1 11 (39866347068118) true = box19941_5_gram123_right := by decide +kernel

private def box19941_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram123_left.bind (run row19941Orientation.signs 5 0x10b3b352b052b231b031))).map Grid.toRows)
private def box19941_5_gram124_run0 : Option (Grid 12) := box19941_5_gram124_run0Rows.map Grid.ofRows
private theorem box19941_5_gram124_run0_eq : (box19941_5_gram123_left.bind (run row19941Orientation.signs 5 0x10b3b352b052b231b031)) = box19941_5_gram124_run0 := by decide +kernel

private theorem box19941_5_gram124_run : box19941_5_gram123_left.bind (run row19941Orientation.signs 5 0x10b3b352b052b231b031) = box19941_5_gram124_run0 :=
  box19941_5_gram124_run0_eq

def box19941_5_gram124 : Tree 12 := .close 5 0x10b3b352b052b231b031
private theorem box19941_5_gram124_checked : box19941_5_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram123_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram124_run (by decide +kernel)

private def box19941_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram123_right.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_5_gram125_run0 : Option (Grid 12) := box19941_5_gram125_run0Rows.map Grid.ofRows
private theorem box19941_5_gram125_run0_eq : (box19941_5_gram123_right.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_5_gram125_run0 := by decide +kernel

private theorem box19941_5_gram125_run : box19941_5_gram123_right.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_5_gram125_run0 :=
  box19941_5_gram125_run0_eq

def box19941_5_gram125 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_5_gram125_checked : box19941_5_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram123_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram125_run (by decide +kernel)

def box19941_5_gram123 : Tree 12 := .split 0 0x0 1 11 (39866347068118) box19941_5_gram124 box19941_5_gram125
private theorem box19941_5_gram123_checked : box19941_5_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram119_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram123_run box19941_5_gram123_left_eq box19941_5_gram123_right_eq box19941_5_gram124_checked box19941_5_gram125_checked

def box19941_5_gram119 : Tree 12 := .split 2 0xb052b231 4 11 (63442039038289) box19941_5_gram120 box19941_5_gram123
private theorem box19941_5_gram119_checked : box19941_5_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram118_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram119_run box19941_5_gram119_left_eq box19941_5_gram119_right_eq box19941_5_gram120_checked box19941_5_gram123_checked

private theorem box19941_5_gram126_run : box19941_5_gram118_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram118_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram118_right

private def box19941_5_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram118_right 0 0 3 11 (-63442039038289) false).map Grid.toRows)
private def box19941_5_gram126_left : Option (Grid 12) := box19941_5_gram126_leftRows.map Grid.ofRows
private theorem box19941_5_gram126_left_eq : splitChild? row19941Orientation.signs box19941_5_gram118_right 0 0 3 11 (-63442039038289) false = box19941_5_gram126_left := by decide +kernel

private def box19941_5_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram118_right 0 0 3 11 (-63442039038289) true).map Grid.toRows)
private def box19941_5_gram126_right : Option (Grid 12) := box19941_5_gram126_rightRows.map Grid.ofRows
private theorem box19941_5_gram126_right_eq : splitChild? row19941Orientation.signs box19941_5_gram118_right 0 0 3 11 (-63442039038289) true = box19941_5_gram126_right := by decide +kernel

private theorem box19941_5_gram127_run : box19941_5_gram126_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram126_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram126_left

private def box19941_5_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram126_left 0 0 4 11 (63442039038289) false).map Grid.toRows)
private def box19941_5_gram127_left : Option (Grid 12) := box19941_5_gram127_leftRows.map Grid.ofRows
private theorem box19941_5_gram127_left_eq : splitChild? row19941Orientation.signs box19941_5_gram126_left 0 0 4 11 (63442039038289) false = box19941_5_gram127_left := by decide +kernel

private def box19941_5_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram126_left 0 0 4 11 (63442039038289) true).map Grid.toRows)
private def box19941_5_gram127_right : Option (Grid 12) := box19941_5_gram127_rightRows.map Grid.ofRows
private theorem box19941_5_gram127_right_eq : splitChild? row19941Orientation.signs box19941_5_gram126_left 0 0 4 11 (63442039038289) true = box19941_5_gram127_right := by decide +kernel

private theorem box19941_5_gram128_run : box19941_5_gram127_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram127_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram127_left

private def box19941_5_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram127_left 0 0 1 11 (87017731008459) false).map Grid.toRows)
private def box19941_5_gram128_left : Option (Grid 12) := box19941_5_gram128_leftRows.map Grid.ofRows
private theorem box19941_5_gram128_left_eq : splitChild? row19941Orientation.signs box19941_5_gram127_left 0 0 1 11 (87017731008459) false = box19941_5_gram128_left := by decide +kernel

private def box19941_5_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram127_left 0 0 1 11 (87017731008459) true).map Grid.toRows)
private def box19941_5_gram128_right : Option (Grid 12) := box19941_5_gram128_rightRows.map Grid.ofRows
private theorem box19941_5_gram128_right_eq : splitChild? row19941Orientation.signs box19941_5_gram127_left 0 0 1 11 (87017731008459) true = box19941_5_gram128_right := by decide +kernel

private def box19941_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram128_left.bind (run row19941Orientation.signs 18 0xb031b321b021b073b25321535362703272b1b251b051b721b3212130321021b5b253b251))).map Grid.toRows)
private def box19941_5_gram129_run0 : Option (Grid 12) := box19941_5_gram129_run0Rows.map Grid.ofRows
private theorem box19941_5_gram129_run0_eq : (box19941_5_gram128_left.bind (run row19941Orientation.signs 18 0xb031b321b021b073b25321535362703272b1b251b051b721b3212130321021b5b253b251)) = box19941_5_gram129_run0 := by decide +kernel

private theorem box19941_5_gram129_run : box19941_5_gram128_left.bind (run row19941Orientation.signs 18 0xb031b321b021b073b25321535362703272b1b251b051b721b3212130321021b5b253b251) = box19941_5_gram129_run0 :=
  box19941_5_gram129_run0_eq

def box19941_5_gram129 : Tree 12 := .close 18 0xb031b321b021b073b25321535362703272b1b251b051b721b3212130321021b5b253b251
private theorem box19941_5_gram129_checked : box19941_5_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram128_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram129_run (by decide +kernel)

private def box19941_5_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram128_right.bind (run row19941Orientation.signs 9 0xa3414351a2b5a5b4a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_5_gram130_run0 : Option (Grid 12) := box19941_5_gram130_run0Rows.map Grid.ofRows
private theorem box19941_5_gram130_run0_eq : (box19941_5_gram128_right.bind (run row19941Orientation.signs 9 0xa3414351a2b5a5b4a1b4b25354b1b251b051)) = box19941_5_gram130_run0 := by decide +kernel

private theorem box19941_5_gram130_run : box19941_5_gram128_right.bind (run row19941Orientation.signs 9 0xa3414351a2b5a5b4a1b4b25354b1b251b051) = box19941_5_gram130_run0 :=
  box19941_5_gram130_run0_eq

private def box19941_5_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram130_run0 0 0 3 11 (-87017731008460) false).map Grid.toRows)
private def box19941_5_gram130_left : Option (Grid 12) := box19941_5_gram130_leftRows.map Grid.ofRows
private theorem box19941_5_gram130_left_eq : splitChild? row19941Orientation.signs box19941_5_gram130_run0 0 0 3 11 (-87017731008460) false = box19941_5_gram130_left := by decide +kernel

private def box19941_5_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram130_run0 0 0 3 11 (-87017731008460) true).map Grid.toRows)
private def box19941_5_gram130_right : Option (Grid 12) := box19941_5_gram130_rightRows.map Grid.ofRows
private theorem box19941_5_gram130_right_eq : splitChild? row19941Orientation.signs box19941_5_gram130_run0 0 0 3 11 (-87017731008460) true = box19941_5_gram130_right := by decide +kernel

private def box19941_5_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram130_left.bind (run row19941Orientation.signs 32 0xb0a3a073a36263b060b4b632b62060b4b6206320b6a760b4b073b2536052a63250b1b730b6a7a276a0b370b3b073a632b73063203210a27621b570b4a054a2b372b3b073a653b25372536052653250b16320321074a570b4b073605250b1705175ba74a5b754b073a051705175ba74a5a5b3a53274302130321021b5a2b3b253b731))).map Grid.toRows)
private def box19941_5_gram131_run0 : Option (Grid 12) := box19941_5_gram131_run0Rows.map Grid.ofRows
private theorem box19941_5_gram131_run0_eq : (box19941_5_gram130_left.bind (run row19941Orientation.signs 32 0xb0a3a073a36263b060b4b632b62060b4b6206320b6a760b4b073b2536052a63250b1b730b6a7a276a0b370b3b073a632b73063203210a27621b570b4a054a2b372b3b073a653b25372536052653250b16320321074a570b4b073605250b1705175ba74a5b754b073a051705175ba74a5a5b3a53274302130321021b5a2b3b253b731)) = box19941_5_gram131_run0 := by decide +kernel

private def box19941_5_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram131_run0.bind (run row19941Orientation.signs 32 0xb0a3a073a36263b060b4b632b62060b4b6206320b6a760b4b073b2536052a63250b1b730b6a7a276a0b370b3b073a632b73063203210a27621b570b4a054a2b372b3))).map Grid.toRows)
private def box19941_5_gram131_run32 : Option (Grid 12) := box19941_5_gram131_run32Rows.map Grid.ofRows
private theorem box19941_5_gram131_run32_eq : (box19941_5_gram131_run0.bind (run row19941Orientation.signs 32 0xb0a3a073a36263b060b4b632b62060b4b6206320b6a760b4b073b2536052a63250b1b730b6a7a276a0b370b3b073a632b73063203210a27621b570b4a054a2b372b3)) = box19941_5_gram131_run32 := by decide +kernel

private def box19941_5_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram131_run32.bind (run row19941Orientation.signs 1 0xb0a3))).map Grid.toRows)
private def box19941_5_gram131_run64 : Option (Grid 12) := box19941_5_gram131_run64Rows.map Grid.ofRows
private theorem box19941_5_gram131_run64_eq : (box19941_5_gram131_run32.bind (run row19941Orientation.signs 1 0xb0a3)) = box19941_5_gram131_run64 := by decide +kernel

private theorem box19941_5_gram131_run : box19941_5_gram130_left.bind (run row19941Orientation.signs 65 0xb0a3a073a36263b060b4b632b62060b4b6206320b6a760b4b073b2536052a63250b1b730b6a7a276a0b370b3b073a632b73063203210a27621b570b4a054a2b372b3b073a653b25372536052653250b16320321074a570b4b073605250b1705175ba74a5b754b073a051705175ba74a5a5b3a53274302130321021b5a2b3b253b731) = box19941_5_gram131_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0xb0a3a073a36263b060b4b632b62060b4b6206320b6a760b4b073b2536052a63250b1b730b6a7a276a0b370b3b073a632b73063203210a27621b570b4a054a2b372b3b073a653b25372536052653250b16320321074a570b4b073605250b1705175ba74a5b754b073a051705175ba74a5a5b3a53274302130321021b5a2b3b253b731 box19941_5_gram131_run0_eq (run_from_eq row19941Orientation.signs 32 1 0xb0a3a073a36263b060b4b632b62060b4b6206320b6a760b4b073b2536052a63250b1b730b6a7a276a0b370b3b073a632b73063203210a27621b570b4a054a2b372b3 box19941_5_gram131_run32_eq (box19941_5_gram131_run64_eq))

def box19941_5_gram131 : Tree 12 := .close 65 0xb0a3a073a36263b060b4b632b62060b4b6206320b6a760b4b073b2536052a63250b1b730b6a7a276a0b370b3b073a632b73063203210a27621b570b4a054a2b372b3b073a653b25372536052653250b16320321074a570b4b073605250b1705175ba74a5b754b073a051705175ba74a5a5b3a53274302130321021b5a2b3b253b731
private theorem box19941_5_gram131_checked : box19941_5_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram130_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram131_run (by decide +kernel)

private def box19941_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram130_right.bind (run row19941Orientation.signs 6 0x704343b143b0b08340b1b031))).map Grid.toRows)
private def box19941_5_gram132_run0 : Option (Grid 12) := box19941_5_gram132_run0Rows.map Grid.ofRows
private theorem box19941_5_gram132_run0_eq : (box19941_5_gram130_right.bind (run row19941Orientation.signs 6 0x704343b143b0b08340b1b031)) = box19941_5_gram132_run0 := by decide +kernel

private theorem box19941_5_gram132_run : box19941_5_gram130_right.bind (run row19941Orientation.signs 6 0x704343b143b0b08340b1b031) = box19941_5_gram132_run0 :=
  box19941_5_gram132_run0_eq

def box19941_5_gram132 : Tree 12 := .close 6 0x704343b143b0b08340b1b031
private theorem box19941_5_gram132_checked : box19941_5_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram130_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram132_run (by decide +kernel)

def box19941_5_gram130 : Tree 12 := .split 9 0xa3414351a2b5a5b4a1b4b25354b1b251b051 3 11 (-87017731008460) box19941_5_gram131 box19941_5_gram132
private theorem box19941_5_gram130_checked : box19941_5_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram128_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram130_run box19941_5_gram130_left_eq box19941_5_gram130_right_eq box19941_5_gram131_checked box19941_5_gram132_checked

def box19941_5_gram128 : Tree 12 := .split 0 0x0 1 11 (87017731008459) box19941_5_gram129 box19941_5_gram130
private theorem box19941_5_gram128_checked : box19941_5_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram127_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram128_run box19941_5_gram128_left_eq box19941_5_gram128_right_eq box19941_5_gram129_checked box19941_5_gram130_checked

private theorem box19941_5_gram133_run : box19941_5_gram127_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram127_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram127_right

private def box19941_5_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram127_right 0 0 1 11 (87017731008459) false).map Grid.toRows)
private def box19941_5_gram133_left : Option (Grid 12) := box19941_5_gram133_leftRows.map Grid.ofRows
private theorem box19941_5_gram133_left_eq : splitChild? row19941Orientation.signs box19941_5_gram127_right 0 0 1 11 (87017731008459) false = box19941_5_gram133_left := by decide +kernel

private def box19941_5_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram127_right 0 0 1 11 (87017731008459) true).map Grid.toRows)
private def box19941_5_gram133_right : Option (Grid 12) := box19941_5_gram133_rightRows.map Grid.ofRows
private theorem box19941_5_gram133_right_eq : splitChild? row19941Orientation.signs box19941_5_gram127_right 0 0 1 11 (87017731008459) true = box19941_5_gram133_right := by decide +kernel

private def box19941_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram133_left.bind (run row19941Orientation.signs 18 0xb031b321b021b073b25321535362703272b1b251b051b721b3212130321021b5b253b251))).map Grid.toRows)
private def box19941_5_gram134_run0 : Option (Grid 12) := box19941_5_gram134_run0Rows.map Grid.ofRows
private theorem box19941_5_gram134_run0_eq : (box19941_5_gram133_left.bind (run row19941Orientation.signs 18 0xb031b321b021b073b25321535362703272b1b251b051b721b3212130321021b5b253b251)) = box19941_5_gram134_run0 := by decide +kernel

private theorem box19941_5_gram134_run : box19941_5_gram133_left.bind (run row19941Orientation.signs 18 0xb031b321b021b073b25321535362703272b1b251b051b721b3212130321021b5b253b251) = box19941_5_gram134_run0 :=
  box19941_5_gram134_run0_eq

def box19941_5_gram134 : Tree 12 := .close 18 0xb031b321b021b073b25321535362703272b1b251b051b721b3212130321021b5b253b251
private theorem box19941_5_gram134_checked : box19941_5_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram133_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram134_run (by decide +kernel)

private def box19941_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram133_right.bind (run row19941Orientation.signs 9 0x70b474baa5b1b721a2b5a1b4b253b251b051))).map Grid.toRows)
private def box19941_5_gram135_run0 : Option (Grid 12) := box19941_5_gram135_run0Rows.map Grid.ofRows
private theorem box19941_5_gram135_run0_eq : (box19941_5_gram133_right.bind (run row19941Orientation.signs 9 0x70b474baa5b1b721a2b5a1b4b253b251b051)) = box19941_5_gram135_run0 := by decide +kernel

private theorem box19941_5_gram135_run : box19941_5_gram133_right.bind (run row19941Orientation.signs 9 0x70b474baa5b1b721a2b5a1b4b253b251b051) = box19941_5_gram135_run0 :=
  box19941_5_gram135_run0_eq

private def box19941_5_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram135_run0 0 0 3 11 (-87017731008460) false).map Grid.toRows)
private def box19941_5_gram135_left : Option (Grid 12) := box19941_5_gram135_leftRows.map Grid.ofRows
private theorem box19941_5_gram135_left_eq : splitChild? row19941Orientation.signs box19941_5_gram135_run0 0 0 3 11 (-87017731008460) false = box19941_5_gram135_left := by decide +kernel

private def box19941_5_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram135_run0 0 0 3 11 (-87017731008460) true).map Grid.toRows)
private def box19941_5_gram135_right : Option (Grid 12) := box19941_5_gram135_rightRows.map Grid.ofRows
private theorem box19941_5_gram135_right_eq : splitChild? row19941Orientation.signs box19941_5_gram135_run0 0 0 3 11 (-87017731008460) true = box19941_5_gram135_right := by decide +kernel

private def box19941_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram135_left.bind (run row19941Orientation.signs 32 0xa263a25363b2a362a63263b03210a3b7b6a760b4b632a632b671b74164b021306320612074baa3b7b6a7a276a5b3a2b372b3a65360526532603250b1b7416320321074baa3b7a5b3b073b74174baa3b721b570b4b073b253b73070b4b07374ba70b4b073b731))).map Grid.toRows)
private def box19941_5_gram136_run0 : Option (Grid 12) := box19941_5_gram136_run0Rows.map Grid.ofRows
private theorem box19941_5_gram136_run0_eq : (box19941_5_gram135_left.bind (run row19941Orientation.signs 32 0xa263a25363b2a362a63263b03210a3b7b6a760b4b632a632b671b74164b021306320612074baa3b7b6a7a276a5b3a2b372b3a65360526532603250b1b7416320321074baa3b7a5b3b073b74174baa3b721b570b4b073b253b73070b4b07374ba70b4b073b731)) = box19941_5_gram136_run0 := by decide +kernel

private def box19941_5_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram136_run0.bind (run row19941Orientation.signs 19 0xa263a25363b2a362a63263b03210a3b7b6a760b4b632a632b671b74164b021306320612074ba))).map Grid.toRows)
private def box19941_5_gram136_run32 : Option (Grid 12) := box19941_5_gram136_run32Rows.map Grid.ofRows
private theorem box19941_5_gram136_run32_eq : (box19941_5_gram136_run0.bind (run row19941Orientation.signs 19 0xa263a25363b2a362a63263b03210a3b7b6a760b4b632a632b671b74164b021306320612074ba)) = box19941_5_gram136_run32 := by decide +kernel

private theorem box19941_5_gram136_run : box19941_5_gram135_left.bind (run row19941Orientation.signs 51 0xa263a25363b2a362a63263b03210a3b7b6a760b4b632a632b671b74164b021306320612074baa3b7b6a7a276a5b3a2b372b3a65360526532603250b1b7416320321074baa3b7a5b3b073b74174baa3b721b570b4b073b253b73070b4b07374ba70b4b073b731) = box19941_5_gram136_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0xa263a25363b2a362a63263b03210a3b7b6a760b4b632a632b671b74164b021306320612074baa3b7b6a7a276a5b3a2b372b3a65360526532603250b1b7416320321074baa3b7a5b3b073b74174baa3b721b570b4b073b253b73070b4b07374ba70b4b073b731 box19941_5_gram136_run0_eq (box19941_5_gram136_run32_eq)

def box19941_5_gram136 : Tree 12 := .close 51 0xa263a25363b2a362a63263b03210a3b7b6a760b4b632a632b671b74164b021306320612074baa3b7b6a7a276a5b3a2b372b3a65360526532603250b1b7416320321074baa3b7a5b3b073b74174baa3b721b570b4b073b253b73070b4b07374ba70b4b073b731
private theorem box19941_5_gram136_checked : box19941_5_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram135_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram136_run (by decide +kernel)

private def box19941_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram135_right.bind (run row19941Orientation.signs 21 0xa365a354a5b35362653254b153b143b132b1b251a34143b0b13021306320321021b5b073b25353b1b031))).map Grid.toRows)
private def box19941_5_gram137_run0 : Option (Grid 12) := box19941_5_gram137_run0Rows.map Grid.ofRows
private theorem box19941_5_gram137_run0_eq : (box19941_5_gram135_right.bind (run row19941Orientation.signs 21 0xa365a354a5b35362653254b153b143b132b1b251a34143b0b13021306320321021b5b073b25353b1b031)) = box19941_5_gram137_run0 := by decide +kernel

private theorem box19941_5_gram137_run : box19941_5_gram135_right.bind (run row19941Orientation.signs 21 0xa365a354a5b35362653254b153b143b132b1b251a34143b0b13021306320321021b5b073b25353b1b031) = box19941_5_gram137_run0 :=
  box19941_5_gram137_run0_eq

def box19941_5_gram137 : Tree 12 := .close 21 0xa365a354a5b35362653254b153b143b132b1b251a34143b0b13021306320321021b5b073b25353b1b031
private theorem box19941_5_gram137_checked : box19941_5_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram135_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram137_run (by decide +kernel)

def box19941_5_gram135 : Tree 12 := .split 9 0x70b474baa5b1b721a2b5a1b4b253b251b051 3 11 (-87017731008460) box19941_5_gram136 box19941_5_gram137
private theorem box19941_5_gram135_checked : box19941_5_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram133_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram135_run box19941_5_gram135_left_eq box19941_5_gram135_right_eq box19941_5_gram136_checked box19941_5_gram137_checked

def box19941_5_gram133 : Tree 12 := .split 0 0x0 1 11 (87017731008459) box19941_5_gram134 box19941_5_gram135
private theorem box19941_5_gram133_checked : box19941_5_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram127_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram133_run box19941_5_gram133_left_eq box19941_5_gram133_right_eq box19941_5_gram134_checked box19941_5_gram135_checked

def box19941_5_gram127 : Tree 12 := .split 0 0x0 4 11 (63442039038289) box19941_5_gram128 box19941_5_gram133
private theorem box19941_5_gram127_checked : box19941_5_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram126_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram127_run box19941_5_gram127_left_eq box19941_5_gram127_right_eq box19941_5_gram128_checked box19941_5_gram133_checked

private def box19941_5_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram126_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_5_gram138_run0 : Option (Grid 12) := box19941_5_gram138_run0Rows.map Grid.ofRows
private theorem box19941_5_gram138_run0_eq : (box19941_5_gram126_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_5_gram138_run0 := by decide +kernel

private theorem box19941_5_gram138_run : box19941_5_gram126_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_5_gram138_run0 :=
  box19941_5_gram138_run0_eq

def box19941_5_gram138 : Tree 12 := .close 2 0xb352b231
private theorem box19941_5_gram138_checked : box19941_5_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram126_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram138_run (by decide +kernel)

def box19941_5_gram126 : Tree 12 := .split 0 0x0 3 11 (-63442039038289) box19941_5_gram127 box19941_5_gram138
private theorem box19941_5_gram126_checked : box19941_5_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram118_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram126_run box19941_5_gram126_left_eq box19941_5_gram126_right_eq box19941_5_gram127_checked box19941_5_gram138_checked

def box19941_5_gram118 : Tree 12 := .split 0 0x0 1 11 (63442039038289) box19941_5_gram119 box19941_5_gram126
private theorem box19941_5_gram118_checked : box19941_5_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram117_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram118_run box19941_5_gram118_left_eq box19941_5_gram118_right_eq box19941_5_gram119_checked box19941_5_gram126_checked

private theorem box19941_5_gram139_run : box19941_5_gram117_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram117_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram117_right

private def box19941_5_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram117_right 0 0 1 11 (63442039038289) false).map Grid.toRows)
private def box19941_5_gram139_left : Option (Grid 12) := box19941_5_gram139_leftRows.map Grid.ofRows
private theorem box19941_5_gram139_left_eq : splitChild? row19941Orientation.signs box19941_5_gram117_right 0 0 1 11 (63442039038289) false = box19941_5_gram139_left := by decide +kernel

private def box19941_5_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram117_right 0 0 1 11 (63442039038289) true).map Grid.toRows)
private def box19941_5_gram139_right : Option (Grid 12) := box19941_5_gram139_rightRows.map Grid.ofRows
private theorem box19941_5_gram139_right_eq : splitChild? row19941Orientation.signs box19941_5_gram117_right 0 0 1 11 (63442039038289) true = box19941_5_gram139_right := by decide +kernel

private def box19941_5_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram139_left.bind (run row19941Orientation.signs 2 0xb052b231))).map Grid.toRows)
private def box19941_5_gram140_run0 : Option (Grid 12) := box19941_5_gram140_run0Rows.map Grid.ofRows
private theorem box19941_5_gram140_run0_eq : (box19941_5_gram139_left.bind (run row19941Orientation.signs 2 0xb052b231)) = box19941_5_gram140_run0 := by decide +kernel

private theorem box19941_5_gram140_run : box19941_5_gram139_left.bind (run row19941Orientation.signs 2 0xb052b231) = box19941_5_gram140_run0 :=
  box19941_5_gram140_run0_eq

private def box19941_5_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram140_run0 0 0 4 11 (157744806918971) false).map Grid.toRows)
private def box19941_5_gram140_left : Option (Grid 12) := box19941_5_gram140_leftRows.map Grid.ofRows
private theorem box19941_5_gram140_left_eq : splitChild? row19941Orientation.signs box19941_5_gram140_run0 0 0 4 11 (157744806918971) false = box19941_5_gram140_left := by decide +kernel

private def box19941_5_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram140_run0 0 0 4 11 (157744806918971) true).map Grid.toRows)
private def box19941_5_gram140_right : Option (Grid 12) := box19941_5_gram140_rightRows.map Grid.ofRows
private theorem box19941_5_gram140_right_eq : splitChild? row19941Orientation.signs box19941_5_gram140_run0 0 0 4 11 (157744806918971) true = box19941_5_gram140_right := by decide +kernel

private theorem box19941_5_gram141_run : box19941_5_gram140_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram140_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram140_left

private def box19941_5_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram140_left 0 0 1 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram141_left : Option (Grid 12) := box19941_5_gram141_leftRows.map Grid.ofRows
private theorem box19941_5_gram141_left_eq : splitChild? row19941Orientation.signs box19941_5_gram140_left 0 0 1 11 (39866347068118) false = box19941_5_gram141_left := by decide +kernel

private def box19941_5_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram140_left 0 0 1 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram141_right : Option (Grid 12) := box19941_5_gram141_rightRows.map Grid.ofRows
private theorem box19941_5_gram141_right_eq : splitChild? row19941Orientation.signs box19941_5_gram140_left 0 0 1 11 (39866347068118) true = box19941_5_gram141_right := by decide +kernel

private def box19941_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram141_left.bind (run row19941Orientation.signs 5 0x10b3b352b052b231b031))).map Grid.toRows)
private def box19941_5_gram142_run0 : Option (Grid 12) := box19941_5_gram142_run0Rows.map Grid.ofRows
private theorem box19941_5_gram142_run0_eq : (box19941_5_gram141_left.bind (run row19941Orientation.signs 5 0x10b3b352b052b231b031)) = box19941_5_gram142_run0 := by decide +kernel

private theorem box19941_5_gram142_run : box19941_5_gram141_left.bind (run row19941Orientation.signs 5 0x10b3b352b052b231b031) = box19941_5_gram142_run0 :=
  box19941_5_gram142_run0_eq

def box19941_5_gram142 : Tree 12 := .close 5 0x10b3b352b052b231b031
private theorem box19941_5_gram142_checked : box19941_5_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram142_run (by decide +kernel)

private def box19941_5_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram141_right.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_5_gram143_run0 : Option (Grid 12) := box19941_5_gram143_run0Rows.map Grid.ofRows
private theorem box19941_5_gram143_run0_eq : (box19941_5_gram141_right.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_5_gram143_run0 := by decide +kernel

private theorem box19941_5_gram143_run : box19941_5_gram141_right.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_5_gram143_run0 :=
  box19941_5_gram143_run0_eq

def box19941_5_gram143 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_5_gram143_checked : box19941_5_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram141_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram143_run (by decide +kernel)

def box19941_5_gram141 : Tree 12 := .split 0 0x0 1 11 (39866347068118) box19941_5_gram142 box19941_5_gram143
private theorem box19941_5_gram141_checked : box19941_5_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram140_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram141_run box19941_5_gram141_left_eq box19941_5_gram141_right_eq box19941_5_gram142_checked box19941_5_gram143_checked

private def box19941_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram140_right.bind (run row19941Orientation.signs 4 0x312032b5b231b1a4))).map Grid.toRows)
private def box19941_5_gram144_run0 : Option (Grid 12) := box19941_5_gram144_run0Rows.map Grid.ofRows
private theorem box19941_5_gram144_run0_eq : (box19941_5_gram140_right.bind (run row19941Orientation.signs 4 0x312032b5b231b1a4)) = box19941_5_gram144_run0 := by decide +kernel

private theorem box19941_5_gram144_run : box19941_5_gram140_right.bind (run row19941Orientation.signs 4 0x312032b5b231b1a4) = box19941_5_gram144_run0 :=
  box19941_5_gram144_run0_eq

def box19941_5_gram144 : Tree 12 := .close 4 0x312032b5b231b1a4
private theorem box19941_5_gram144_checked : box19941_5_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram140_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram144_run (by decide +kernel)

def box19941_5_gram140 : Tree 12 := .split 2 0xb052b231 4 11 (157744806918971) box19941_5_gram141 box19941_5_gram144
private theorem box19941_5_gram140_checked : box19941_5_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram139_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram140_run box19941_5_gram140_left_eq box19941_5_gram140_right_eq box19941_5_gram141_checked box19941_5_gram144_checked

private theorem box19941_5_gram145_run : box19941_5_gram139_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram139_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram139_right

private def box19941_5_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram139_right 0 0 3 11 (-63442039038289) false).map Grid.toRows)
private def box19941_5_gram145_left : Option (Grid 12) := box19941_5_gram145_leftRows.map Grid.ofRows
private theorem box19941_5_gram145_left_eq : splitChild? row19941Orientation.signs box19941_5_gram139_right 0 0 3 11 (-63442039038289) false = box19941_5_gram145_left := by decide +kernel

private def box19941_5_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram139_right 0 0 3 11 (-63442039038289) true).map Grid.toRows)
private def box19941_5_gram145_right : Option (Grid 12) := box19941_5_gram145_rightRows.map Grid.ofRows
private theorem box19941_5_gram145_right_eq : splitChild? row19941Orientation.signs box19941_5_gram139_right 0 0 3 11 (-63442039038289) true = box19941_5_gram145_right := by decide +kernel

private theorem box19941_5_gram146_run : box19941_5_gram145_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram145_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram145_left

private def box19941_5_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram145_left 0 0 4 11 (157744806918971) false).map Grid.toRows)
private def box19941_5_gram146_left : Option (Grid 12) := box19941_5_gram146_leftRows.map Grid.ofRows
private theorem box19941_5_gram146_left_eq : splitChild? row19941Orientation.signs box19941_5_gram145_left 0 0 4 11 (157744806918971) false = box19941_5_gram146_left := by decide +kernel

private def box19941_5_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram145_left 0 0 4 11 (157744806918971) true).map Grid.toRows)
private def box19941_5_gram146_right : Option (Grid 12) := box19941_5_gram146_rightRows.map Grid.ofRows
private theorem box19941_5_gram146_right_eq : splitChild? row19941Orientation.signs box19941_5_gram145_left 0 0 4 11 (157744806918971) true = box19941_5_gram146_right := by decide +kernel

private theorem box19941_5_gram147_run : box19941_5_gram146_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram146_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram146_left

private def box19941_5_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram146_left 0 0 1 11 (87017731008459) false).map Grid.toRows)
private def box19941_5_gram147_left : Option (Grid 12) := box19941_5_gram147_leftRows.map Grid.ofRows
private theorem box19941_5_gram147_left_eq : splitChild? row19941Orientation.signs box19941_5_gram146_left 0 0 1 11 (87017731008459) false = box19941_5_gram147_left := by decide +kernel

private def box19941_5_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram146_left 0 0 1 11 (87017731008459) true).map Grid.toRows)
private def box19941_5_gram147_right : Option (Grid 12) := box19941_5_gram147_rightRows.map Grid.ofRows
private theorem box19941_5_gram147_right_eq : splitChild? row19941Orientation.signs box19941_5_gram146_left 0 0 1 11 (87017731008459) true = box19941_5_gram147_right := by decide +kernel

private def box19941_5_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram147_left.bind (run row19941Orientation.signs 18 0xb031b321b021b073b25321535362703272b17231b721b3212130321021b5b253b251b051))).map Grid.toRows)
private def box19941_5_gram148_run0 : Option (Grid 12) := box19941_5_gram148_run0Rows.map Grid.ofRows
private theorem box19941_5_gram148_run0_eq : (box19941_5_gram147_left.bind (run row19941Orientation.signs 18 0xb031b321b021b073b25321535362703272b17231b721b3212130321021b5b253b251b051)) = box19941_5_gram148_run0 := by decide +kernel

private theorem box19941_5_gram148_run : box19941_5_gram147_left.bind (run row19941Orientation.signs 18 0xb031b321b021b073b25321535362703272b17231b721b3212130321021b5b253b251b051) = box19941_5_gram148_run0 :=
  box19941_5_gram148_run0_eq

def box19941_5_gram148 : Tree 12 := .close 18 0xb031b321b021b073b25321535362703272b17231b721b3212130321021b5b253b251b051
private theorem box19941_5_gram148_checked : box19941_5_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram147_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram148_run (by decide +kernel)

private def box19941_5_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram147_right.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174bab721a1b4b253b251))).map Grid.toRows)
private def box19941_5_gram149_run0 : Option (Grid 12) := box19941_5_gram149_run0Rows.map Grid.ofRows
private theorem box19941_5_gram149_run0_eq : (box19941_5_gram147_right.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174bab721a1b4b253b251)) = box19941_5_gram149_run0 := by decide +kernel

private theorem box19941_5_gram149_run : box19941_5_gram147_right.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174bab721a1b4b253b251) = box19941_5_gram149_run0 :=
  box19941_5_gram149_run0_eq

def box19941_5_gram149 : Tree 12 := .close 9 0xb7a474b1b7a1b74174bab721a1b4b253b251
private theorem box19941_5_gram149_checked : box19941_5_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram147_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram149_run (by decide +kernel)

def box19941_5_gram147 : Tree 12 := .split 0 0x0 1 11 (87017731008459) box19941_5_gram148 box19941_5_gram149
private theorem box19941_5_gram147_checked : box19941_5_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram146_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram147_run box19941_5_gram147_left_eq box19941_5_gram147_right_eq box19941_5_gram148_checked box19941_5_gram149_checked

private theorem box19941_5_gram150_run : box19941_5_gram146_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram146_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram146_right

private def box19941_5_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram146_right 0 0 1 11 (87017731008459) false).map Grid.toRows)
private def box19941_5_gram150_left : Option (Grid 12) := box19941_5_gram150_leftRows.map Grid.ofRows
private theorem box19941_5_gram150_left_eq : splitChild? row19941Orientation.signs box19941_5_gram146_right 0 0 1 11 (87017731008459) false = box19941_5_gram150_left := by decide +kernel

private def box19941_5_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram146_right 0 0 1 11 (87017731008459) true).map Grid.toRows)
private def box19941_5_gram150_right : Option (Grid 12) := box19941_5_gram150_rightRows.map Grid.ofRows
private theorem box19941_5_gram150_right_eq : splitChild? row19941Orientation.signs box19941_5_gram146_right 0 0 1 11 (87017731008459) true = box19941_5_gram150_right := by decide +kernel

private def box19941_5_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram150_left.bind (run row19941Orientation.signs 21 0xb031b321b02121303210b1a721b3b073b2535362703272b1b0517231b721b321321021b5a1b4b253b251))).map Grid.toRows)
private def box19941_5_gram151_run0 : Option (Grid 12) := box19941_5_gram151_run0Rows.map Grid.ofRows
private theorem box19941_5_gram151_run0_eq : (box19941_5_gram150_left.bind (run row19941Orientation.signs 21 0xb031b321b02121303210b1a721b3b073b2535362703272b1b0517231b721b321321021b5a1b4b253b251)) = box19941_5_gram151_run0 := by decide +kernel

private theorem box19941_5_gram151_run : box19941_5_gram150_left.bind (run row19941Orientation.signs 21 0xb031b321b02121303210b1a721b3b073b2535362703272b1b0517231b721b321321021b5a1b4b253b251) = box19941_5_gram151_run0 :=
  box19941_5_gram151_run0_eq

def box19941_5_gram151 : Tree 12 := .close 21 0xb031b321b02121303210b1a721b3b073b2535362703272b1b0517231b721b321321021b5a1b4b253b251
private theorem box19941_5_gram151_checked : box19941_5_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram150_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram151_run (by decide +kernel)

private def box19941_5_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram150_right.bind (run row19941Orientation.signs 10 0x41baa1b7b7a4b7a1b74174bab721a1b4b253b251))).map Grid.toRows)
private def box19941_5_gram152_run0 : Option (Grid 12) := box19941_5_gram152_run0Rows.map Grid.ofRows
private theorem box19941_5_gram152_run0_eq : (box19941_5_gram150_right.bind (run row19941Orientation.signs 10 0x41baa1b7b7a4b7a1b74174bab721a1b4b253b251)) = box19941_5_gram152_run0 := by decide +kernel

private theorem box19941_5_gram152_run : box19941_5_gram150_right.bind (run row19941Orientation.signs 10 0x41baa1b7b7a4b7a1b74174bab721a1b4b253b251) = box19941_5_gram152_run0 :=
  box19941_5_gram152_run0_eq

def box19941_5_gram152 : Tree 12 := .close 10 0x41baa1b7b7a4b7a1b74174bab721a1b4b253b251
private theorem box19941_5_gram152_checked : box19941_5_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram150_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram152_run (by decide +kernel)

def box19941_5_gram150 : Tree 12 := .split 0 0x0 1 11 (87017731008459) box19941_5_gram151 box19941_5_gram152
private theorem box19941_5_gram150_checked : box19941_5_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram146_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram150_run box19941_5_gram150_left_eq box19941_5_gram150_right_eq box19941_5_gram151_checked box19941_5_gram152_checked

def box19941_5_gram146 : Tree 12 := .split 0 0x0 4 11 (157744806918971) box19941_5_gram147 box19941_5_gram150
private theorem box19941_5_gram146_checked : box19941_5_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram145_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram146_run box19941_5_gram146_left_eq box19941_5_gram146_right_eq box19941_5_gram147_checked box19941_5_gram150_checked

private def box19941_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram145_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_5_gram153_run0 : Option (Grid 12) := box19941_5_gram153_run0Rows.map Grid.ofRows
private theorem box19941_5_gram153_run0_eq : (box19941_5_gram145_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_5_gram153_run0 := by decide +kernel

private theorem box19941_5_gram153_run : box19941_5_gram145_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_5_gram153_run0 :=
  box19941_5_gram153_run0_eq

def box19941_5_gram153 : Tree 12 := .close 2 0xb352b231
private theorem box19941_5_gram153_checked : box19941_5_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram153_run (by decide +kernel)

def box19941_5_gram145 : Tree 12 := .split 0 0x0 3 11 (-63442039038289) box19941_5_gram146 box19941_5_gram153
private theorem box19941_5_gram145_checked : box19941_5_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram139_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram145_run box19941_5_gram145_left_eq box19941_5_gram145_right_eq box19941_5_gram146_checked box19941_5_gram153_checked

def box19941_5_gram139 : Tree 12 := .split 0 0x0 1 11 (63442039038289) box19941_5_gram140 box19941_5_gram145
private theorem box19941_5_gram139_checked : box19941_5_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram117_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram139_run box19941_5_gram139_left_eq box19941_5_gram139_right_eq box19941_5_gram140_checked box19941_5_gram145_checked

def box19941_5_gram117 : Tree 12 := .split 0 0x0 4 11 (110593422978630) box19941_5_gram118 box19941_5_gram139
theorem box19941_5_gram117_checked : box19941_5_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram117_run box19941_5_gram117_left_eq box19941_5_gram117_right_eq box19941_5_gram118_checked box19941_5_gram139_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
