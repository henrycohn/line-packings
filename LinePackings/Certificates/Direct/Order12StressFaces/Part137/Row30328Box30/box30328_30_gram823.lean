module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_30_gram823_run : box30328_30_gram771_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram771_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram771_right

private def box30328_30_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram771_right 0 0 5 7 (-169850753560305) false).map Grid.toRows)
private def box30328_30_gram823_left : Option (Grid 12) := box30328_30_gram823_leftRows.map Grid.ofRows
private theorem box30328_30_gram823_left_eq : splitChild? row30328Orientation.signs box30328_30_gram771_right 0 0 5 7 (-169850753560305) false = box30328_30_gram823_left := by decide +kernel

private def box30328_30_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram771_right 0 0 5 7 (-169850753560305) true).map Grid.toRows)
private def box30328_30_gram823_right : Option (Grid 12) := box30328_30_gram823_rightRows.map Grid.ofRows
private theorem box30328_30_gram823_right_eq : splitChild? row30328Orientation.signs box30328_30_gram771_right 0 0 5 7 (-169850753560305) true = box30328_30_gram823_right := by decide +kernel

private def box30328_30_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram823_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram824_run0 : Option (Grid 12) := box30328_30_gram824_run0Rows.map Grid.ofRows
private theorem box30328_30_gram824_run0_eq : (box30328_30_gram823_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram824_run0 := by decide +kernel

private theorem box30328_30_gram824_run : box30328_30_gram823_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram824_run0 :=
  box30328_30_gram824_run0_eq

def box30328_30_gram824 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram824_checked : box30328_30_gram824.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram823_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram824_run (by decide +kernel)

private theorem box30328_30_gram825_run : box30328_30_gram823_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram823_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram823_right

private def box30328_30_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram823_right 0 0 0 7 (153209987374524) false).map Grid.toRows)
private def box30328_30_gram825_left : Option (Grid 12) := box30328_30_gram825_leftRows.map Grid.ofRows
private theorem box30328_30_gram825_left_eq : splitChild? row30328Orientation.signs box30328_30_gram823_right 0 0 0 7 (153209987374524) false = box30328_30_gram825_left := by decide +kernel

private def box30328_30_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram823_right 0 0 0 7 (153209987374524) true).map Grid.toRows)
private def box30328_30_gram825_right : Option (Grid 12) := box30328_30_gram825_rightRows.map Grid.ofRows
private theorem box30328_30_gram825_right_eq : splitChild? row30328Orientation.signs box30328_30_gram823_right 0 0 0 7 (153209987374524) true = box30328_30_gram825_right := by decide +kernel

private theorem box30328_30_gram826_run : box30328_30_gram825_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram825_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram825_left

private def box30328_30_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram825_left 0 0 0 5 (187059418728175) false).map Grid.toRows)
private def box30328_30_gram826_left : Option (Grid 12) := box30328_30_gram826_leftRows.map Grid.ofRows
private theorem box30328_30_gram826_left_eq : splitChild? row30328Orientation.signs box30328_30_gram825_left 0 0 0 5 (187059418728175) false = box30328_30_gram826_left := by decide +kernel

private def box30328_30_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram825_left 0 0 0 5 (187059418728175) true).map Grid.toRows)
private def box30328_30_gram826_right : Option (Grid 12) := box30328_30_gram826_rightRows.map Grid.ofRows
private theorem box30328_30_gram826_right_eq : splitChild? row30328Orientation.signs box30328_30_gram825_left 0 0 0 5 (187059418728175) true = box30328_30_gram826_right := by decide +kernel

private def box30328_30_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram826_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_30_gram827_run0 : Option (Grid 12) := box30328_30_gram827_run0Rows.map Grid.ofRows
private theorem box30328_30_gram827_run0_eq : (box30328_30_gram826_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_30_gram827_run0 := by decide +kernel

private theorem box30328_30_gram827_run : box30328_30_gram826_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_30_gram827_run0 :=
  box30328_30_gram827_run0_eq

private def box30328_30_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram827_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram827_left : Option (Grid 12) := box30328_30_gram827_leftRows.map Grid.ofRows
private theorem box30328_30_gram827_left_eq : splitChild? row30328Orientation.signs box30328_30_gram827_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram827_left := by decide +kernel

private def box30328_30_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram827_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram827_right : Option (Grid 12) := box30328_30_gram827_rightRows.map Grid.ofRows
private theorem box30328_30_gram827_right_eq : splitChild? row30328Orientation.signs box30328_30_gram827_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram827_right := by decide +kernel

private def box30328_30_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram827_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram828_run0 : Option (Grid 12) := box30328_30_gram828_run0Rows.map Grid.ofRows
private theorem box30328_30_gram828_run0_eq : (box30328_30_gram827_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram828_run0 := by decide +kernel

private theorem box30328_30_gram828_run : box30328_30_gram827_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram828_run0 :=
  box30328_30_gram828_run0_eq

def box30328_30_gram828 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram828_checked : box30328_30_gram828.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram827_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram828_run (by decide +kernel)

private def box30328_30_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram827_right.bind (run row30328Orientation.signs 32 0x8073805287b082a0a850852082b680b6a2b58073605287b086b086a065a0b2a082a08230a8b7b0a7a2b5a0b5b0a580736052a8b087b0b2a032a065a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_30_gram829_run0 : Option (Grid 12) := box30328_30_gram829_run0Rows.map Grid.ofRows
private theorem box30328_30_gram829_run0_eq : (box30328_30_gram827_right.bind (run row30328Orientation.signs 32 0x8073805287b082a0a850852082b680b6a2b58073605287b086b086a065a0b2a082a08230a8b7b0a7a2b5a0b5b0a580736052a8b087b0b2a032a065a7b0a7a0b5b0a5ba75b075)) = box30328_30_gram829_run0 := by decide +kernel

private def box30328_30_gram829_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram829_run0.bind (run row30328Orientation.signs 3 0x8073805287b0))).map Grid.toRows)
private def box30328_30_gram829_run32 : Option (Grid 12) := box30328_30_gram829_run32Rows.map Grid.ofRows
private theorem box30328_30_gram829_run32_eq : (box30328_30_gram829_run0.bind (run row30328Orientation.signs 3 0x8073805287b0)) = box30328_30_gram829_run32 := by decide +kernel

private theorem box30328_30_gram829_run : box30328_30_gram827_right.bind (run row30328Orientation.signs 35 0x8073805287b082a0a850852082b680b6a2b58073605287b086b086a065a0b2a082a08230a8b7b0a7a2b5a0b5b0a580736052a8b087b0b2a032a065a7b0a7a0b5b0a5ba75b075) = box30328_30_gram829_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x8073805287b082a0a850852082b680b6a2b58073605287b086b086a065a0b2a082a08230a8b7b0a7a2b5a0b5b0a580736052a8b087b0b2a032a065a7b0a7a0b5b0a5ba75b075 box30328_30_gram829_run0_eq (box30328_30_gram829_run32_eq)

def box30328_30_gram829 : Tree 12 := .close 35 0x8073805287b082a0a850852082b680b6a2b58073605287b086b086a065a0b2a082a08230a8b7b0a7a2b5a0b5b0a580736052a8b087b0b2a032a065a7b0a7a0b5b0a5ba75b075
private theorem box30328_30_gram829_checked : box30328_30_gram829.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram827_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram829_run (by decide +kernel)

def box30328_30_gram827 : Tree 12 := .split 1 0x8073 5 7 (-150019060492472) box30328_30_gram828 box30328_30_gram829
private theorem box30328_30_gram827_checked : box30328_30_gram827.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram826_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram827_run box30328_30_gram827_left_eq box30328_30_gram827_right_eq box30328_30_gram828_checked box30328_30_gram829_checked

private def box30328_30_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram826_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram830_run0 : Option (Grid 12) := box30328_30_gram830_run0Rows.map Grid.ofRows
private theorem box30328_30_gram830_run0_eq : (box30328_30_gram826_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram830_run0 := by decide +kernel

private theorem box30328_30_gram830_run : box30328_30_gram826_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram830_run0 :=
  box30328_30_gram830_run0_eq

def box30328_30_gram830 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram830_checked : box30328_30_gram830.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram826_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram830_run (by decide +kernel)

def box30328_30_gram826 : Tree 12 := .split 0 0x0 0 5 (187059418728175) box30328_30_gram827 box30328_30_gram830
private theorem box30328_30_gram826_checked : box30328_30_gram826.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram825_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram826_run box30328_30_gram826_left_eq box30328_30_gram826_right_eq box30328_30_gram827_checked box30328_30_gram830_checked

private def box30328_30_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram825_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram831_run0 : Option (Grid 12) := box30328_30_gram831_run0Rows.map Grid.ofRows
private theorem box30328_30_gram831_run0_eq : (box30328_30_gram825_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram831_run0 := by decide +kernel

private theorem box30328_30_gram831_run : box30328_30_gram825_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram831_run0 :=
  box30328_30_gram831_run0_eq

def box30328_30_gram831 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram831_checked : box30328_30_gram831.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram825_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram831_run (by decide +kernel)

def box30328_30_gram825 : Tree 12 := .split 0 0x0 0 7 (153209987374524) box30328_30_gram826 box30328_30_gram831
private theorem box30328_30_gram825_checked : box30328_30_gram825.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram823_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram825_run box30328_30_gram825_left_eq box30328_30_gram825_right_eq box30328_30_gram826_checked box30328_30_gram831_checked

def box30328_30_gram823 : Tree 12 := .split 0 0x0 5 7 (-169850753560305) box30328_30_gram824 box30328_30_gram825
theorem box30328_30_gram823_checked : box30328_30_gram823.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram771_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram823_run box30328_30_gram823_left_eq box30328_30_gram823_right_eq box30328_30_gram824_checked box30328_30_gram825_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
