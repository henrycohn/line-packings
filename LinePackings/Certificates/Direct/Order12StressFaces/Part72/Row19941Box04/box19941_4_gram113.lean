module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.Bounds

/-! # Gram checks for row 19941 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_4_gram113_run0 : Option (Grid 12) := box19941_4_gram113_run0Rows.map Grid.ofRows
private theorem box19941_4_gram113_run0_eq : (box19941_4_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_4_gram113_run0 := by decide +kernel

private theorem box19941_4_gram113_run : box19941_4_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_4_gram113_run0 :=
  box19941_4_gram113_run0_eq

private def box19941_4_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram113_run0 0 0 4 11 (110232501414865) false).map Grid.toRows)
private def box19941_4_gram113_left : Option (Grid 12) := box19941_4_gram113_leftRows.map Grid.ofRows
private theorem box19941_4_gram113_left_eq : splitChild? row19941Orientation.signs box19941_4_gram113_run0 0 0 4 11 (110232501414865) false = box19941_4_gram113_left := by decide +kernel

private def box19941_4_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram113_run0 0 0 4 11 (110232501414865) true).map Grid.toRows)
private def box19941_4_gram113_right : Option (Grid 12) := box19941_4_gram113_rightRows.map Grid.ofRows
private theorem box19941_4_gram113_right_eq : splitChild? row19941Orientation.signs box19941_4_gram113_run0 0 0 4 11 (110232501414865) true = box19941_4_gram113_right := by decide +kernel

private theorem box19941_4_gram114_run : box19941_4_gram113_left.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram113_left :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram113_left

private def box19941_4_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram113_left 0 0 3 11 (-62993015669376) false).map Grid.toRows)
private def box19941_4_gram114_left : Option (Grid 12) := box19941_4_gram114_leftRows.map Grid.ofRows
private theorem box19941_4_gram114_left_eq : splitChild? row19941Orientation.signs box19941_4_gram113_left 0 0 3 11 (-62993015669376) false = box19941_4_gram114_left := by decide +kernel

private def box19941_4_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram113_left 0 0 3 11 (-62993015669376) true).map Grid.toRows)
private def box19941_4_gram114_right : Option (Grid 12) := box19941_4_gram114_rightRows.map Grid.ofRows
private theorem box19941_4_gram114_right_eq : splitChild? row19941Orientation.signs box19941_4_gram113_left 0 0 3 11 (-62993015669376) true = box19941_4_gram114_right := by decide +kernel

private theorem box19941_4_gram115_run : box19941_4_gram114_left.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram114_left :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram114_left

private def box19941_4_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram114_left 0 0 1 11 (62993015669375) false).map Grid.toRows)
private def box19941_4_gram115_left : Option (Grid 12) := box19941_4_gram115_leftRows.map Grid.ofRows
private theorem box19941_4_gram115_left_eq : splitChild? row19941Orientation.signs box19941_4_gram114_left 0 0 1 11 (62993015669375) false = box19941_4_gram115_left := by decide +kernel

private def box19941_4_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram114_left 0 0 1 11 (62993015669375) true).map Grid.toRows)
private def box19941_4_gram115_right : Option (Grid 12) := box19941_4_gram115_rightRows.map Grid.ofRows
private theorem box19941_4_gram115_right_eq : splitChild? row19941Orientation.signs box19941_4_gram114_left 0 0 1 11 (62993015669375) true = box19941_4_gram115_right := by decide +kernel

private def box19941_4_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram115_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_4_gram116_run0 : Option (Grid 12) := box19941_4_gram116_run0Rows.map Grid.ofRows
private theorem box19941_4_gram116_run0_eq : (box19941_4_gram115_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_4_gram116_run0 := by decide +kernel

private theorem box19941_4_gram116_run : box19941_4_gram115_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_4_gram116_run0 :=
  box19941_4_gram116_run0_eq

def box19941_4_gram116 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_4_gram116_checked : box19941_4_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram115_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram116_run (by decide +kernel)

private theorem box19941_4_gram117_run : box19941_4_gram115_right.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram115_right :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram115_right

private def box19941_4_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram115_right 0 0 4 11 (62993015669375) false).map Grid.toRows)
private def box19941_4_gram117_left : Option (Grid 12) := box19941_4_gram117_leftRows.map Grid.ofRows
private theorem box19941_4_gram117_left_eq : splitChild? row19941Orientation.signs box19941_4_gram115_right 0 0 4 11 (62993015669375) false = box19941_4_gram117_left := by decide +kernel

private def box19941_4_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram115_right 0 0 4 11 (62993015669375) true).map Grid.toRows)
private def box19941_4_gram117_right : Option (Grid 12) := box19941_4_gram117_rightRows.map Grid.ofRows
private theorem box19941_4_gram117_right_eq : splitChild? row19941Orientation.signs box19941_4_gram115_right 0 0 4 11 (62993015669375) true = box19941_4_gram117_right := by decide +kernel

private theorem box19941_4_gram118_run : box19941_4_gram117_left.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram117_left :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram117_left

private def box19941_4_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram117_left 0 0 1 11 (86612758542120) false).map Grid.toRows)
private def box19941_4_gram118_left : Option (Grid 12) := box19941_4_gram118_leftRows.map Grid.ofRows
private theorem box19941_4_gram118_left_eq : splitChild? row19941Orientation.signs box19941_4_gram117_left 0 0 1 11 (86612758542120) false = box19941_4_gram118_left := by decide +kernel

private def box19941_4_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram117_left 0 0 1 11 (86612758542120) true).map Grid.toRows)
private def box19941_4_gram118_right : Option (Grid 12) := box19941_4_gram118_rightRows.map Grid.ofRows
private theorem box19941_4_gram118_right_eq : splitChild? row19941Orientation.signs box19941_4_gram117_left 0 0 1 11 (86612758542120) true = box19941_4_gram118_right := by decide +kernel

private def box19941_4_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram118_left.bind (run row19941Orientation.signs 16 0xb031b321b02121b3b073b732703272b1b251b0517231b321321021b5b253b251))).map Grid.toRows)
private def box19941_4_gram119_run0 : Option (Grid 12) := box19941_4_gram119_run0Rows.map Grid.ofRows
private theorem box19941_4_gram119_run0_eq : (box19941_4_gram118_left.bind (run row19941Orientation.signs 16 0xb031b321b02121b3b073b732703272b1b251b0517231b321321021b5b253b251)) = box19941_4_gram119_run0 := by decide +kernel

private theorem box19941_4_gram119_run : box19941_4_gram118_left.bind (run row19941Orientation.signs 16 0xb031b321b02121b3b073b732703272b1b251b0517231b321321021b5b253b251) = box19941_4_gram119_run0 :=
  box19941_4_gram119_run0_eq

def box19941_4_gram119 : Tree 12 := .close 16 0xb031b321b02121b3b073b732703272b1b251b0517231b321321021b5b253b251
private theorem box19941_4_gram119_checked : box19941_4_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram118_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram119_run (by decide +kernel)

private def box19941_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram118_right.bind (run row19941Orientation.signs 9 0xa2b5a3414351a5b4a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_4_gram120_run0 : Option (Grid 12) := box19941_4_gram120_run0Rows.map Grid.ofRows
private theorem box19941_4_gram120_run0_eq : (box19941_4_gram118_right.bind (run row19941Orientation.signs 9 0xa2b5a3414351a5b4a1b4b25354b1b251b051)) = box19941_4_gram120_run0 := by decide +kernel

private theorem box19941_4_gram120_run : box19941_4_gram118_right.bind (run row19941Orientation.signs 9 0xa2b5a3414351a5b4a1b4b25354b1b251b051) = box19941_4_gram120_run0 :=
  box19941_4_gram120_run0_eq

private def box19941_4_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram120_run0 0 0 3 11 (-86612758542121) false).map Grid.toRows)
private def box19941_4_gram120_left : Option (Grid 12) := box19941_4_gram120_leftRows.map Grid.ofRows
private theorem box19941_4_gram120_left_eq : splitChild? row19941Orientation.signs box19941_4_gram120_run0 0 0 3 11 (-86612758542121) false = box19941_4_gram120_left := by decide +kernel

private def box19941_4_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram120_run0 0 0 3 11 (-86612758542121) true).map Grid.toRows)
private def box19941_4_gram120_right : Option (Grid 12) := box19941_4_gram120_rightRows.map Grid.ofRows
private theorem box19941_4_gram120_right_eq : splitChild? row19941Orientation.signs box19941_4_gram120_run0 0 0 3 11 (-86612758542121) true = box19941_4_gram120_right := by decide +kernel

private def box19941_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram120_left.bind (run row19941Orientation.signs 32 0xb0a3a073a043a36263b060b4b632b620632060b4b073605250b1b6a770b3b073a632b73063203210a27670b4a2b3b0736052a63250b16320a27621b574a570b4b75472b3b073a653b2537253605265327051502121306320321075ba21b574a5b754a5b3b2536052a5327532502174302130321021b5a2b372b3b253))).map Grid.toRows)
private def box19941_4_gram121_run0 : Option (Grid 12) := box19941_4_gram121_run0Rows.map Grid.ofRows
private theorem box19941_4_gram121_run0_eq : (box19941_4_gram120_left.bind (run row19941Orientation.signs 32 0xb0a3a073a043a36263b060b4b632b620632060b4b073605250b1b6a770b3b073a632b73063203210a27670b4a2b3b0736052a63250b16320a27621b574a570b4b75472b3b073a653b2537253605265327051502121306320321075ba21b574a5b754a5b3b2536052a5327532502174302130321021b5a2b372b3b253)) = box19941_4_gram121_run0 := by decide +kernel

private def box19941_4_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram121_run0.bind (run row19941Orientation.signs 30 0xb0a3a073a043a36263b060b4b632b620632060b4b073605250b1b6a770b3b073a632b73063203210a27670b4a2b3b0736052a63250b16320a27621b5))).map Grid.toRows)
private def box19941_4_gram121_run32 : Option (Grid 12) := box19941_4_gram121_run32Rows.map Grid.ofRows
private theorem box19941_4_gram121_run32_eq : (box19941_4_gram121_run0.bind (run row19941Orientation.signs 30 0xb0a3a073a043a36263b060b4b632b620632060b4b073605250b1b6a770b3b073a632b73063203210a27670b4a2b3b0736052a63250b16320a27621b5)) = box19941_4_gram121_run32 := by decide +kernel

private theorem box19941_4_gram121_run : box19941_4_gram120_left.bind (run row19941Orientation.signs 62 0xb0a3a073a043a36263b060b4b632b620632060b4b073605250b1b6a770b3b073a632b73063203210a27670b4a2b3b0736052a63250b16320a27621b574a570b4b75472b3b073a653b2537253605265327051502121306320321075ba21b574a5b754a5b3b2536052a5327532502174302130321021b5a2b372b3b253) = box19941_4_gram121_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0xb0a3a073a043a36263b060b4b632b620632060b4b073605250b1b6a770b3b073a632b73063203210a27670b4a2b3b0736052a63250b16320a27621b574a570b4b75472b3b073a653b2537253605265327051502121306320321075ba21b574a5b754a5b3b2536052a5327532502174302130321021b5a2b372b3b253 box19941_4_gram121_run0_eq (box19941_4_gram121_run32_eq)

def box19941_4_gram121 : Tree 12 := .close 62 0xb0a3a073a043a36263b060b4b632b620632060b4b073605250b1b6a770b3b073a632b73063203210a27670b4a2b3b0736052a63250b16320a27621b574a570b4b75472b3b073a653b2537253605265327051502121306320321075ba21b574a5b754a5b3b2536052a5327532502174302130321021b5a2b372b3b253
private theorem box19941_4_gram121_checked : box19941_4_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram120_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram121_run (by decide +kernel)

private def box19941_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram120_right.bind (run row19941Orientation.signs 5 0x704343b143b0b083b031))).map Grid.toRows)
private def box19941_4_gram122_run0 : Option (Grid 12) := box19941_4_gram122_run0Rows.map Grid.ofRows
private theorem box19941_4_gram122_run0_eq : (box19941_4_gram120_right.bind (run row19941Orientation.signs 5 0x704343b143b0b083b031)) = box19941_4_gram122_run0 := by decide +kernel

private theorem box19941_4_gram122_run : box19941_4_gram120_right.bind (run row19941Orientation.signs 5 0x704343b143b0b083b031) = box19941_4_gram122_run0 :=
  box19941_4_gram122_run0_eq

def box19941_4_gram122 : Tree 12 := .close 5 0x704343b143b0b083b031
private theorem box19941_4_gram122_checked : box19941_4_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram120_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram122_run (by decide +kernel)

def box19941_4_gram120 : Tree 12 := .split 9 0xa2b5a3414351a5b4a1b4b25354b1b251b051 3 11 (-86612758542121) box19941_4_gram121 box19941_4_gram122
private theorem box19941_4_gram120_checked : box19941_4_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram118_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram120_run box19941_4_gram120_left_eq box19941_4_gram120_right_eq box19941_4_gram121_checked box19941_4_gram122_checked

def box19941_4_gram118 : Tree 12 := .split 0 0x0 1 11 (86612758542120) box19941_4_gram119 box19941_4_gram120
private theorem box19941_4_gram118_checked : box19941_4_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram117_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram118_run box19941_4_gram118_left_eq box19941_4_gram118_right_eq box19941_4_gram119_checked box19941_4_gram120_checked

private theorem box19941_4_gram123_run : box19941_4_gram117_right.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram117_right :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram117_right

private def box19941_4_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram117_right 0 0 1 11 (86612758542120) false).map Grid.toRows)
private def box19941_4_gram123_left : Option (Grid 12) := box19941_4_gram123_leftRows.map Grid.ofRows
private theorem box19941_4_gram123_left_eq : splitChild? row19941Orientation.signs box19941_4_gram117_right 0 0 1 11 (86612758542120) false = box19941_4_gram123_left := by decide +kernel

private def box19941_4_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram117_right 0 0 1 11 (86612758542120) true).map Grid.toRows)
private def box19941_4_gram123_right : Option (Grid 12) := box19941_4_gram123_rightRows.map Grid.ofRows
private theorem box19941_4_gram123_right_eq : splitChild? row19941Orientation.signs box19941_4_gram117_right 0 0 1 11 (86612758542120) true = box19941_4_gram123_right := by decide +kernel

private def box19941_4_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram123_left.bind (run row19941Orientation.signs 16 0xb031b321b02121b3b073b732703272b1b251b0517231b321321021b5b253b251))).map Grid.toRows)
private def box19941_4_gram124_run0 : Option (Grid 12) := box19941_4_gram124_run0Rows.map Grid.ofRows
private theorem box19941_4_gram124_run0_eq : (box19941_4_gram123_left.bind (run row19941Orientation.signs 16 0xb031b321b02121b3b073b732703272b1b251b0517231b321321021b5b253b251)) = box19941_4_gram124_run0 := by decide +kernel

private theorem box19941_4_gram124_run : box19941_4_gram123_left.bind (run row19941Orientation.signs 16 0xb031b321b02121b3b073b732703272b1b251b0517231b321321021b5b253b251) = box19941_4_gram124_run0 :=
  box19941_4_gram124_run0_eq

def box19941_4_gram124 : Tree 12 := .close 16 0xb031b321b02121b3b073b732703272b1b251b0517231b321321021b5b253b251
private theorem box19941_4_gram124_checked : box19941_4_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram123_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram124_run (by decide +kernel)

private def box19941_4_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram123_right.bind (run row19941Orientation.signs 8 0x70b474baa5b1b051b721a1b4b253b251))).map Grid.toRows)
private def box19941_4_gram125_run0 : Option (Grid 12) := box19941_4_gram125_run0Rows.map Grid.ofRows
private theorem box19941_4_gram125_run0_eq : (box19941_4_gram123_right.bind (run row19941Orientation.signs 8 0x70b474baa5b1b051b721a1b4b253b251)) = box19941_4_gram125_run0 := by decide +kernel

private theorem box19941_4_gram125_run : box19941_4_gram123_right.bind (run row19941Orientation.signs 8 0x70b474baa5b1b051b721a1b4b253b251) = box19941_4_gram125_run0 :=
  box19941_4_gram125_run0_eq

private def box19941_4_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram125_run0 0 0 3 11 (-86612758542121) false).map Grid.toRows)
private def box19941_4_gram125_left : Option (Grid 12) := box19941_4_gram125_leftRows.map Grid.ofRows
private theorem box19941_4_gram125_left_eq : splitChild? row19941Orientation.signs box19941_4_gram125_run0 0 0 3 11 (-86612758542121) false = box19941_4_gram125_left := by decide +kernel

private def box19941_4_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram125_run0 0 0 3 11 (-86612758542121) true).map Grid.toRows)
private def box19941_4_gram125_right : Option (Grid 12) := box19941_4_gram125_rightRows.map Grid.ofRows
private theorem box19941_4_gram125_right_eq : splitChild? row19941Orientation.signs box19941_4_gram125_run0 0 0 3 11 (-86612758542121) true = box19941_4_gram125_right := by decide +kernel

private def box19941_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram125_left.bind (run row19941Orientation.signs 32 0x312032b621b6637575b461b4b632653254b1b671b471b74164b0632074bab6a7a6536052653250b1b74163206120321074baa3b7a5b3b073605250b1b74174baa3b770b4b073b7302130321074ba21b570b4b74174bab073b253b731))).map Grid.toRows)
private def box19941_4_gram126_run0 : Option (Grid 12) := box19941_4_gram126_run0Rows.map Grid.ofRows
private theorem box19941_4_gram126_run0_eq : (box19941_4_gram125_left.bind (run row19941Orientation.signs 32 0x312032b621b6637575b461b4b632653254b1b671b471b74164b0632074bab6a7a6536052653250b1b74163206120321074baa3b7a5b3b073605250b1b74174baa3b770b4b073b7302130321074ba21b570b4b74174bab073b253b731)) = box19941_4_gram126_run0 := by decide +kernel

private def box19941_4_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram126_run0.bind (run row19941Orientation.signs 14 0x312032b621b6637575b461b4b632653254b1b671b471b74164b06320))).map Grid.toRows)
private def box19941_4_gram126_run32 : Option (Grid 12) := box19941_4_gram126_run32Rows.map Grid.ofRows
private theorem box19941_4_gram126_run32_eq : (box19941_4_gram126_run0.bind (run row19941Orientation.signs 14 0x312032b621b6637575b461b4b632653254b1b671b471b74164b06320)) = box19941_4_gram126_run32 := by decide +kernel

private theorem box19941_4_gram126_run : box19941_4_gram125_left.bind (run row19941Orientation.signs 46 0x312032b621b6637575b461b4b632653254b1b671b471b74164b0632074bab6a7a6536052653250b1b74163206120321074baa3b7a5b3b073605250b1b74174baa3b770b4b073b7302130321074ba21b570b4b74174bab073b253b731) = box19941_4_gram126_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x312032b621b6637575b461b4b632653254b1b671b471b74164b0632074bab6a7a6536052653250b1b74163206120321074baa3b7a5b3b073605250b1b74174baa3b770b4b073b7302130321074ba21b570b4b74174bab073b253b731 box19941_4_gram126_run0_eq (box19941_4_gram126_run32_eq)

def box19941_4_gram126 : Tree 12 := .close 46 0x312032b621b6637575b461b4b632653254b1b671b471b74164b0632074bab6a7a6536052653250b1b74163206120321074baa3b7a5b3b073605250b1b74174baa3b770b4b073b7302130321074ba21b570b4b74174bab073b253b731
private theorem box19941_4_gram126_checked : box19941_4_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram125_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram126_run (by decide +kernel)

private def box19941_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram125_right.bind (run row19941Orientation.signs 13 0x2153536232b1b251b231b1302130321021b5b073b25353b1b031))).map Grid.toRows)
private def box19941_4_gram127_run0 : Option (Grid 12) := box19941_4_gram127_run0Rows.map Grid.ofRows
private theorem box19941_4_gram127_run0_eq : (box19941_4_gram125_right.bind (run row19941Orientation.signs 13 0x2153536232b1b251b231b1302130321021b5b073b25353b1b031)) = box19941_4_gram127_run0 := by decide +kernel

private theorem box19941_4_gram127_run : box19941_4_gram125_right.bind (run row19941Orientation.signs 13 0x2153536232b1b251b231b1302130321021b5b073b25353b1b031) = box19941_4_gram127_run0 :=
  box19941_4_gram127_run0_eq

def box19941_4_gram127 : Tree 12 := .close 13 0x2153536232b1b251b231b1302130321021b5b073b25353b1b031
private theorem box19941_4_gram127_checked : box19941_4_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram125_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram127_run (by decide +kernel)

def box19941_4_gram125 : Tree 12 := .split 8 0x70b474baa5b1b051b721a1b4b253b251 3 11 (-86612758542121) box19941_4_gram126 box19941_4_gram127
private theorem box19941_4_gram125_checked : box19941_4_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram123_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram125_run box19941_4_gram125_left_eq box19941_4_gram125_right_eq box19941_4_gram126_checked box19941_4_gram127_checked

def box19941_4_gram123 : Tree 12 := .split 0 0x0 1 11 (86612758542120) box19941_4_gram124 box19941_4_gram125
private theorem box19941_4_gram123_checked : box19941_4_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram117_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram123_run box19941_4_gram123_left_eq box19941_4_gram123_right_eq box19941_4_gram124_checked box19941_4_gram125_checked

def box19941_4_gram117 : Tree 12 := .split 0 0x0 4 11 (62993015669375) box19941_4_gram118 box19941_4_gram123
private theorem box19941_4_gram117_checked : box19941_4_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram115_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram117_run box19941_4_gram117_left_eq box19941_4_gram117_right_eq box19941_4_gram118_checked box19941_4_gram123_checked

def box19941_4_gram115 : Tree 12 := .split 0 0x0 1 11 (62993015669375) box19941_4_gram116 box19941_4_gram117
private theorem box19941_4_gram115_checked : box19941_4_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram114_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram115_run box19941_4_gram115_left_eq box19941_4_gram115_right_eq box19941_4_gram116_checked box19941_4_gram117_checked

private def box19941_4_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram114_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_4_gram128_run0 : Option (Grid 12) := box19941_4_gram128_run0Rows.map Grid.ofRows
private theorem box19941_4_gram128_run0_eq : (box19941_4_gram114_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_4_gram128_run0 := by decide +kernel

private theorem box19941_4_gram128_run : box19941_4_gram114_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_4_gram128_run0 :=
  box19941_4_gram128_run0_eq

def box19941_4_gram128 : Tree 12 := .close 2 0xb352b231
private theorem box19941_4_gram128_checked : box19941_4_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram114_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram128_run (by decide +kernel)

def box19941_4_gram114 : Tree 12 := .split 0 0x0 3 11 (-62993015669376) box19941_4_gram115 box19941_4_gram128
private theorem box19941_4_gram114_checked : box19941_4_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram113_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram114_run box19941_4_gram114_left_eq box19941_4_gram114_right_eq box19941_4_gram115_checked box19941_4_gram128_checked

private def box19941_4_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram113_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_4_gram129_run0 : Option (Grid 12) := box19941_4_gram129_run0Rows.map Grid.ofRows
private theorem box19941_4_gram129_run0_eq : (box19941_4_gram113_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_4_gram129_run0 := by decide +kernel

private theorem box19941_4_gram129_run : box19941_4_gram113_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_4_gram129_run0 :=
  box19941_4_gram129_run0_eq

private def box19941_4_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram129_run0 0 0 3 11 (-62993015669376) false).map Grid.toRows)
private def box19941_4_gram129_left : Option (Grid 12) := box19941_4_gram129_leftRows.map Grid.ofRows
private theorem box19941_4_gram129_left_eq : splitChild? row19941Orientation.signs box19941_4_gram129_run0 0 0 3 11 (-62993015669376) false = box19941_4_gram129_left := by decide +kernel

private def box19941_4_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram129_run0 0 0 3 11 (-62993015669376) true).map Grid.toRows)
private def box19941_4_gram129_right : Option (Grid 12) := box19941_4_gram129_rightRows.map Grid.ofRows
private theorem box19941_4_gram129_right_eq : splitChild? row19941Orientation.signs box19941_4_gram129_run0 0 0 3 11 (-62993015669376) true = box19941_4_gram129_right := by decide +kernel

private theorem box19941_4_gram130_run : box19941_4_gram129_left.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram129_left :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram129_left

private def box19941_4_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram129_left 0 0 4 11 (157471987160355) false).map Grid.toRows)
private def box19941_4_gram130_left : Option (Grid 12) := box19941_4_gram130_leftRows.map Grid.ofRows
private theorem box19941_4_gram130_left_eq : splitChild? row19941Orientation.signs box19941_4_gram129_left 0 0 4 11 (157471987160355) false = box19941_4_gram130_left := by decide +kernel

private def box19941_4_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram129_left 0 0 4 11 (157471987160355) true).map Grid.toRows)
private def box19941_4_gram130_right : Option (Grid 12) := box19941_4_gram130_rightRows.map Grid.ofRows
private theorem box19941_4_gram130_right_eq : splitChild? row19941Orientation.signs box19941_4_gram129_left 0 0 4 11 (157471987160355) true = box19941_4_gram130_right := by decide +kernel

private theorem box19941_4_gram131_run : box19941_4_gram130_left.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram130_left :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram130_left

private def box19941_4_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram130_left 0 0 1 11 (62993015669375) false).map Grid.toRows)
private def box19941_4_gram131_left : Option (Grid 12) := box19941_4_gram131_leftRows.map Grid.ofRows
private theorem box19941_4_gram131_left_eq : splitChild? row19941Orientation.signs box19941_4_gram130_left 0 0 1 11 (62993015669375) false = box19941_4_gram131_left := by decide +kernel

private def box19941_4_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram130_left 0 0 1 11 (62993015669375) true).map Grid.toRows)
private def box19941_4_gram131_right : Option (Grid 12) := box19941_4_gram131_rightRows.map Grid.ofRows
private theorem box19941_4_gram131_right_eq : splitChild? row19941Orientation.signs box19941_4_gram130_left 0 0 1 11 (62993015669375) true = box19941_4_gram131_right := by decide +kernel

private def box19941_4_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram131_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_4_gram132_run0 : Option (Grid 12) := box19941_4_gram132_run0Rows.map Grid.ofRows
private theorem box19941_4_gram132_run0_eq : (box19941_4_gram131_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_4_gram132_run0 := by decide +kernel

private theorem box19941_4_gram132_run : box19941_4_gram131_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_4_gram132_run0 :=
  box19941_4_gram132_run0_eq

def box19941_4_gram132 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_4_gram132_checked : box19941_4_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram131_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram132_run (by decide +kernel)

private theorem box19941_4_gram133_run : box19941_4_gram131_right.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram131_right :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram131_right

private def box19941_4_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram131_right 0 0 1 11 (86612758542120) false).map Grid.toRows)
private def box19941_4_gram133_left : Option (Grid 12) := box19941_4_gram133_leftRows.map Grid.ofRows
private theorem box19941_4_gram133_left_eq : splitChild? row19941Orientation.signs box19941_4_gram131_right 0 0 1 11 (86612758542120) false = box19941_4_gram133_left := by decide +kernel

private def box19941_4_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram131_right 0 0 1 11 (86612758542120) true).map Grid.toRows)
private def box19941_4_gram133_right : Option (Grid 12) := box19941_4_gram133_rightRows.map Grid.ofRows
private theorem box19941_4_gram133_right_eq : splitChild? row19941Orientation.signs box19941_4_gram131_right 0 0 1 11 (86612758542120) true = box19941_4_gram133_right := by decide +kernel

private def box19941_4_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram133_left.bind (run row19941Orientation.signs 11 0x71bab7a474b1b72172302130321021b5a1b4b253b251))).map Grid.toRows)
private def box19941_4_gram134_run0 : Option (Grid 12) := box19941_4_gram134_run0Rows.map Grid.ofRows
private theorem box19941_4_gram134_run0_eq : (box19941_4_gram133_left.bind (run row19941Orientation.signs 11 0x71bab7a474b1b72172302130321021b5a1b4b253b251)) = box19941_4_gram134_run0 := by decide +kernel

private theorem box19941_4_gram134_run : box19941_4_gram133_left.bind (run row19941Orientation.signs 11 0x71bab7a474b1b72172302130321021b5a1b4b253b251) = box19941_4_gram134_run0 :=
  box19941_4_gram134_run0_eq

def box19941_4_gram134 : Tree 12 := .close 11 0x71bab7a474b1b72172302130321021b5a1b4b253b251
private theorem box19941_4_gram134_checked : box19941_4_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram133_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram134_run (by decide +kernel)

private def box19941_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram133_right.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174bab721a1b4b253b251))).map Grid.toRows)
private def box19941_4_gram135_run0 : Option (Grid 12) := box19941_4_gram135_run0Rows.map Grid.ofRows
private theorem box19941_4_gram135_run0_eq : (box19941_4_gram133_right.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174bab721a1b4b253b251)) = box19941_4_gram135_run0 := by decide +kernel

private theorem box19941_4_gram135_run : box19941_4_gram133_right.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174bab721a1b4b253b251) = box19941_4_gram135_run0 :=
  box19941_4_gram135_run0_eq

def box19941_4_gram135 : Tree 12 := .close 9 0xb7a474b1b7a1b74174bab721a1b4b253b251
private theorem box19941_4_gram135_checked : box19941_4_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram133_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram135_run (by decide +kernel)

def box19941_4_gram133 : Tree 12 := .split 0 0x0 1 11 (86612758542120) box19941_4_gram134 box19941_4_gram135
private theorem box19941_4_gram133_checked : box19941_4_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram131_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram133_run box19941_4_gram133_left_eq box19941_4_gram133_right_eq box19941_4_gram134_checked box19941_4_gram135_checked

def box19941_4_gram131 : Tree 12 := .split 0 0x0 1 11 (62993015669375) box19941_4_gram132 box19941_4_gram133
private theorem box19941_4_gram131_checked : box19941_4_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram130_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram131_run box19941_4_gram131_left_eq box19941_4_gram131_right_eq box19941_4_gram132_checked box19941_4_gram133_checked

private def box19941_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram130_right.bind (run row19941Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box19941_4_gram136_run0 : Option (Grid 12) := box19941_4_gram136_run0Rows.map Grid.ofRows
private theorem box19941_4_gram136_run0_eq : (box19941_4_gram130_right.bind (run row19941Orientation.signs 1 0xb1a4)) = box19941_4_gram136_run0 := by decide +kernel

private theorem box19941_4_gram136_run : box19941_4_gram130_right.bind (run row19941Orientation.signs 1 0xb1a4) = box19941_4_gram136_run0 :=
  box19941_4_gram136_run0_eq

private def box19941_4_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram136_run0 0 0 1 11 (67000719720750) false).map Grid.toRows)
private def box19941_4_gram136_left : Option (Grid 12) := box19941_4_gram136_leftRows.map Grid.ofRows
private theorem box19941_4_gram136_left_eq : splitChild? row19941Orientation.signs box19941_4_gram136_run0 0 0 1 11 (67000719720750) false = box19941_4_gram136_left := by decide +kernel

private def box19941_4_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram136_run0 0 0 1 11 (67000719720750) true).map Grid.toRows)
private def box19941_4_gram136_right : Option (Grid 12) := box19941_4_gram136_rightRows.map Grid.ofRows
private theorem box19941_4_gram136_right_eq : splitChild? row19941Orientation.signs box19941_4_gram136_run0 0 0 1 11 (67000719720750) true = box19941_4_gram136_right := by decide +kernel

private def box19941_4_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram136_left.bind (run row19941Orientation.signs 2 0x54b1b051))).map Grid.toRows)
private def box19941_4_gram137_run0 : Option (Grid 12) := box19941_4_gram137_run0Rows.map Grid.ofRows
private theorem box19941_4_gram137_run0_eq : (box19941_4_gram136_left.bind (run row19941Orientation.signs 2 0x54b1b051)) = box19941_4_gram137_run0 := by decide +kernel

private theorem box19941_4_gram137_run : box19941_4_gram136_left.bind (run row19941Orientation.signs 2 0x54b1b051) = box19941_4_gram137_run0 :=
  box19941_4_gram137_run0_eq

private def box19941_4_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram137_run0 0 0 4 11 (181091730033100) false).map Grid.toRows)
private def box19941_4_gram137_left : Option (Grid 12) := box19941_4_gram137_leftRows.map Grid.ofRows
private theorem box19941_4_gram137_left_eq : splitChild? row19941Orientation.signs box19941_4_gram137_run0 0 0 4 11 (181091730033100) false = box19941_4_gram137_left := by decide +kernel

private def box19941_4_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram137_run0 0 0 4 11 (181091730033100) true).map Grid.toRows)
private def box19941_4_gram137_right : Option (Grid 12) := box19941_4_gram137_rightRows.map Grid.ofRows
private theorem box19941_4_gram137_right_eq : splitChild? row19941Orientation.signs box19941_4_gram137_run0 0 0 4 11 (181091730033100) true = box19941_4_gram137_right := by decide +kernel

private def box19941_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram137_left.bind (run row19941Orientation.signs 18 0xa175a5b475b4b7a4715375a1a571745175ba74ba54b77532a5b172b1b7a174baa5b4a1b4))).map Grid.toRows)
private def box19941_4_gram138_run0 : Option (Grid 12) := box19941_4_gram138_run0Rows.map Grid.ofRows
private theorem box19941_4_gram138_run0_eq : (box19941_4_gram137_left.bind (run row19941Orientation.signs 18 0xa175a5b475b4b7a4715375a1a571745175ba74ba54b77532a5b172b1b7a174baa5b4a1b4)) = box19941_4_gram138_run0 := by decide +kernel

private theorem box19941_4_gram138_run : box19941_4_gram137_left.bind (run row19941Orientation.signs 18 0xa175a5b475b4b7a4715375a1a571745175ba74ba54b77532a5b172b1b7a174baa5b4a1b4) = box19941_4_gram138_run0 :=
  box19941_4_gram138_run0_eq

def box19941_4_gram138 : Tree 12 := .close 18 0xa175a5b475b4b7a4715375a1a571745175ba74ba54b77532a5b172b1b7a174baa5b4a1b4
private theorem box19941_4_gram138_checked : box19941_4_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram137_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram138_run (by decide +kernel)

private def box19941_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram137_right.bind (run row19941Orientation.signs 4 0xb031b1a4b08484b0))).map Grid.toRows)
private def box19941_4_gram139_run0 : Option (Grid 12) := box19941_4_gram139_run0Rows.map Grid.ofRows
private theorem box19941_4_gram139_run0_eq : (box19941_4_gram137_right.bind (run row19941Orientation.signs 4 0xb031b1a4b08484b0)) = box19941_4_gram139_run0 := by decide +kernel

private theorem box19941_4_gram139_run : box19941_4_gram137_right.bind (run row19941Orientation.signs 4 0xb031b1a4b08484b0) = box19941_4_gram139_run0 :=
  box19941_4_gram139_run0_eq

def box19941_4_gram139 : Tree 12 := .close 4 0xb031b1a4b08484b0
private theorem box19941_4_gram139_checked : box19941_4_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram137_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram139_run (by decide +kernel)

def box19941_4_gram137 : Tree 12 := .split 2 0x54b1b051 4 11 (181091730033100) box19941_4_gram138 box19941_4_gram139
private theorem box19941_4_gram137_checked : box19941_4_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram136_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram137_run box19941_4_gram137_left_eq box19941_4_gram137_right_eq box19941_4_gram138_checked box19941_4_gram139_checked

private def box19941_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram136_right.bind (run row19941Orientation.signs 32 0x72949784927492b397837253425393b275b174b154b172b1b7a1b47142717251b74175417231874074ba71bab1a7b7a4b974b74174bab72184b02130321021b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_4_gram140_run0 : Option (Grid 12) := box19941_4_gram140_run0Rows.map Grid.ofRows
private theorem box19941_4_gram140_run0_eq : (box19941_4_gram136_right.bind (run row19941Orientation.signs 32 0x72949784927492b397837253425393b275b174b154b172b1b7a1b47142717251b74175417231874074ba71bab1a7b7a4b974b74174bab72184b02130321021b5a1b4b25354b1b251b051)) = box19941_4_gram140_run0 := by decide +kernel

private def box19941_4_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram140_run0.bind (run row19941Orientation.signs 5 0x72949784927492b39783))).map Grid.toRows)
private def box19941_4_gram140_run32 : Option (Grid 12) := box19941_4_gram140_run32Rows.map Grid.ofRows
private theorem box19941_4_gram140_run32_eq : (box19941_4_gram140_run0.bind (run row19941Orientation.signs 5 0x72949784927492b39783)) = box19941_4_gram140_run32 := by decide +kernel

private theorem box19941_4_gram140_run : box19941_4_gram136_right.bind (run row19941Orientation.signs 37 0x72949784927492b397837253425393b275b174b154b172b1b7a1b47142717251b74175417231874074ba71bab1a7b7a4b974b74174bab72184b02130321021b5a1b4b25354b1b251b051) = box19941_4_gram140_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x72949784927492b397837253425393b275b174b154b172b1b7a1b47142717251b74175417231874074ba71bab1a7b7a4b974b74174bab72184b02130321021b5a1b4b25354b1b251b051 box19941_4_gram140_run0_eq (box19941_4_gram140_run32_eq)

def box19941_4_gram140 : Tree 12 := .close 37 0x72949784927492b397837253425393b275b174b154b172b1b7a1b47142717251b74175417231874074ba71bab1a7b7a4b974b74174bab72184b02130321021b5a1b4b25354b1b251b051
private theorem box19941_4_gram140_checked : box19941_4_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram136_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram140_run (by decide +kernel)

def box19941_4_gram136 : Tree 12 := .split 1 0xb1a4 1 11 (67000719720750) box19941_4_gram137 box19941_4_gram140
private theorem box19941_4_gram136_checked : box19941_4_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram130_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram136_run box19941_4_gram136_left_eq box19941_4_gram136_right_eq box19941_4_gram137_checked box19941_4_gram140_checked

def box19941_4_gram130 : Tree 12 := .split 0 0x0 4 11 (157471987160355) box19941_4_gram131 box19941_4_gram136
private theorem box19941_4_gram130_checked : box19941_4_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram129_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram130_run box19941_4_gram130_left_eq box19941_4_gram130_right_eq box19941_4_gram131_checked box19941_4_gram136_checked

private def box19941_4_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram129_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_4_gram141_run0 : Option (Grid 12) := box19941_4_gram141_run0Rows.map Grid.ofRows
private theorem box19941_4_gram141_run0_eq : (box19941_4_gram129_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_4_gram141_run0 := by decide +kernel

private theorem box19941_4_gram141_run : box19941_4_gram129_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_4_gram141_run0 :=
  box19941_4_gram141_run0_eq

def box19941_4_gram141 : Tree 12 := .close 2 0xb352b231
private theorem box19941_4_gram141_checked : box19941_4_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram129_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram141_run (by decide +kernel)

def box19941_4_gram129 : Tree 12 := .split 1 0x74ba 3 11 (-62993015669376) box19941_4_gram130 box19941_4_gram141
private theorem box19941_4_gram129_checked : box19941_4_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram113_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram129_run box19941_4_gram129_left_eq box19941_4_gram129_right_eq box19941_4_gram130_checked box19941_4_gram141_checked

def box19941_4_gram113 : Tree 12 := .split 1 0xb083 4 11 (110232501414865) box19941_4_gram114 box19941_4_gram129
theorem box19941_4_gram113_checked : box19941_4_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram113_run box19941_4_gram113_left_eq box19941_4_gram113_right_eq box19941_4_gram114_checked box19941_4_gram129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
