module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (206558652440509, 206743370393976)))).map Grid.toRows)
def box12112_15_start : Option (Grid 12) := box12112_15_startRows.map Grid.ofRows
theorem box12112_15_start_eq : (some (angleStart row12112Pattern row12112Cuts (206558652440509, 206743370393976))) = box12112_15_start := by decide +kernel

def box12112_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_start.bind (run row12112Orientation.signs 3 0xb38740316320))).map Grid.toRows)
def box12112_15_gram0_run0 : Option (Grid 12) := box12112_15_gram0_run0Rows.map Grid.ofRows
theorem box12112_15_gram0_run0_eq : (box12112_15_start.bind (run row12112Orientation.signs 3 0xb38740316320)) = box12112_15_gram0_run0 := by decide +kernel

theorem box12112_15_gram0_run : box12112_15_start.bind (run row12112Orientation.signs 3 0xb38740316320) = box12112_15_gram0_run0 :=
  box12112_15_gram0_run0_eq

def box12112_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram0_run0 0 0 3 6 (15516726010434) false).map Grid.toRows)
def box12112_15_gram0_left : Option (Grid 12) := box12112_15_gram0_leftRows.map Grid.ofRows
theorem box12112_15_gram0_left_eq : splitChild? row12112Orientation.signs box12112_15_gram0_run0 0 0 3 6 (15516726010434) false = box12112_15_gram0_left := by decide +kernel

def box12112_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram0_run0 0 0 3 6 (15516726010434) true).map Grid.toRows)
def box12112_15_gram0_right : Option (Grid 12) := box12112_15_gram0_rightRows.map Grid.ofRows
theorem box12112_15_gram0_right_eq : splitChild? row12112Orientation.signs box12112_15_gram0_run0 0 0 3 6 (15516726010434) true = box12112_15_gram0_right := by decide +kernel

theorem box12112_15_gram1_run : box12112_15_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram0_left

def box12112_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram0_left 0 0 3 6 (-80096596181337) false).map Grid.toRows)
def box12112_15_gram1_left : Option (Grid 12) := box12112_15_gram1_leftRows.map Grid.ofRows
theorem box12112_15_gram1_left_eq : splitChild? row12112Orientation.signs box12112_15_gram0_left 0 0 3 6 (-80096596181337) false = box12112_15_gram1_left := by decide +kernel

def box12112_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram0_left 0 0 3 6 (-80096596181337) true).map Grid.toRows)
def box12112_15_gram1_right : Option (Grid 12) := box12112_15_gram1_rightRows.map Grid.ofRows
theorem box12112_15_gram1_right_eq : splitChild? row12112Orientation.signs box12112_15_gram0_left 0 0 3 6 (-80096596181337) true = box12112_15_gram1_right := by decide +kernel

theorem box12112_15_gram67_run : box12112_15_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram1_right

def box12112_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram1_right 0 0 2 8 (-114215972943548) false).map Grid.toRows)
def box12112_15_gram67_left : Option (Grid 12) := box12112_15_gram67_leftRows.map Grid.ofRows
theorem box12112_15_gram67_left_eq : splitChild? row12112Orientation.signs box12112_15_gram1_right 0 0 2 8 (-114215972943548) false = box12112_15_gram67_left := by decide +kernel

def box12112_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram1_right 0 0 2 8 (-114215972943548) true).map Grid.toRows)
def box12112_15_gram67_right : Option (Grid 12) := box12112_15_gram67_rightRows.map Grid.ofRows
theorem box12112_15_gram67_right_eq : splitChild? row12112Orientation.signs box12112_15_gram1_right 0 0 2 8 (-114215972943548) true = box12112_15_gram67_right := by decide +kernel

def box12112_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram67_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_15_gram68_run0 : Option (Grid 12) := box12112_15_gram68_run0Rows.map Grid.ofRows
theorem box12112_15_gram68_run0_eq : (box12112_15_gram67_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_15_gram68_run0 := by decide +kernel

theorem box12112_15_gram68_run : box12112_15_gram67_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_15_gram68_run0 :=
  box12112_15_gram68_run0_eq

def box12112_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram68_run0 0 0 2 3 (77726958092976) false).map Grid.toRows)
def box12112_15_gram68_left : Option (Grid 12) := box12112_15_gram68_leftRows.map Grid.ofRows
theorem box12112_15_gram68_left_eq : splitChild? row12112Orientation.signs box12112_15_gram68_run0 0 0 2 3 (77726958092976) false = box12112_15_gram68_left := by decide +kernel

def box12112_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram68_run0 0 0 2 3 (77726958092976) true).map Grid.toRows)
def box12112_15_gram68_right : Option (Grid 12) := box12112_15_gram68_rightRows.map Grid.ofRows
theorem box12112_15_gram68_right_eq : splitChild? row12112Orientation.signs box12112_15_gram68_run0 0 0 2 3 (77726958092976) true = box12112_15_gram68_right := by decide +kernel

def box12112_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram68_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_15_gram69_run0 : Option (Grid 12) := box12112_15_gram69_run0Rows.map Grid.ofRows
theorem box12112_15_gram69_run0_eq : (box12112_15_gram68_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_15_gram69_run0 := by decide +kernel

theorem box12112_15_gram69_run : box12112_15_gram68_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_15_gram69_run0 :=
  box12112_15_gram69_run0_eq

def box12112_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram69_run0 0 0 3 6 (-32289935085452) false).map Grid.toRows)
def box12112_15_gram69_left : Option (Grid 12) := box12112_15_gram69_leftRows.map Grid.ofRows
theorem box12112_15_gram69_left_eq : splitChild? row12112Orientation.signs box12112_15_gram69_run0 0 0 3 6 (-32289935085452) false = box12112_15_gram69_left := by decide +kernel

def box12112_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram69_run0 0 0 3 6 (-32289935085452) true).map Grid.toRows)
def box12112_15_gram69_right : Option (Grid 12) := box12112_15_gram69_rightRows.map Grid.ofRows
theorem box12112_15_gram69_right_eq : splitChild? row12112Orientation.signs box12112_15_gram69_run0 0 0 3 6 (-32289935085452) true = box12112_15_gram69_right := by decide +kernel

theorem box12112_15_gram70_run : box12112_15_gram69_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram69_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram69_left

def box12112_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram69_left 0 0 2 8 (-160479671668762) false).map Grid.toRows)
def box12112_15_gram70_left : Option (Grid 12) := box12112_15_gram70_leftRows.map Grid.ofRows
theorem box12112_15_gram70_left_eq : splitChild? row12112Orientation.signs box12112_15_gram69_left 0 0 2 8 (-160479671668762) false = box12112_15_gram70_left := by decide +kernel

def box12112_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram69_left 0 0 2 8 (-160479671668762) true).map Grid.toRows)
def box12112_15_gram70_right : Option (Grid 12) := box12112_15_gram70_rightRows.map Grid.ofRows
theorem box12112_15_gram70_right_eq : splitChild? row12112Orientation.signs box12112_15_gram69_left 0 0 2 8 (-160479671668762) true = box12112_15_gram70_right := by decide +kernel

def box12112_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram69_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_15_gram141_run0 : Option (Grid 12) := box12112_15_gram141_run0Rows.map Grid.ofRows
theorem box12112_15_gram141_run0_eq : (box12112_15_gram69_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_15_gram141_run0 := by decide +kernel

theorem box12112_15_gram141_run : box12112_15_gram69_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_15_gram141_run0 :=
  box12112_15_gram141_run0_eq

def box12112_15_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram141_run0 0 0 2 8 (-160479671668762) false).map Grid.toRows)
def box12112_15_gram141_left : Option (Grid 12) := box12112_15_gram141_leftRows.map Grid.ofRows
theorem box12112_15_gram141_left_eq : splitChild? row12112Orientation.signs box12112_15_gram141_run0 0 0 2 8 (-160479671668762) false = box12112_15_gram141_left := by decide +kernel

def box12112_15_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram141_run0 0 0 2 8 (-160479671668762) true).map Grid.toRows)
def box12112_15_gram141_right : Option (Grid 12) := box12112_15_gram141_rightRows.map Grid.ofRows
theorem box12112_15_gram141_right_eq : splitChild? row12112Orientation.signs box12112_15_gram141_run0 0 0 2 8 (-160479671668762) true = box12112_15_gram141_right := by decide +kernel

theorem box12112_15_gram175_run : box12112_15_gram141_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram141_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram141_right

def box12112_15_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram141_right 0 0 2 3 (49707766793048) false).map Grid.toRows)
def box12112_15_gram175_left : Option (Grid 12) := box12112_15_gram175_leftRows.map Grid.ofRows
theorem box12112_15_gram175_left_eq : splitChild? row12112Orientation.signs box12112_15_gram141_right 0 0 2 3 (49707766793048) false = box12112_15_gram175_left := by decide +kernel

def box12112_15_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram141_right 0 0 2 3 (49707766793048) true).map Grid.toRows)
def box12112_15_gram175_right : Option (Grid 12) := box12112_15_gram175_rightRows.map Grid.ofRows
theorem box12112_15_gram175_right_eq : splitChild? row12112Orientation.signs box12112_15_gram141_right 0 0 2 3 (49707766793048) true = box12112_15_gram175_right := by decide +kernel

def box12112_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram175_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_15_gram176_run0 : Option (Grid 12) := box12112_15_gram176_run0Rows.map Grid.ofRows
theorem box12112_15_gram176_run0_eq : (box12112_15_gram175_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_15_gram176_run0 := by decide +kernel

theorem box12112_15_gram176_run : box12112_15_gram175_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_15_gram176_run0 :=
  box12112_15_gram176_run0_eq

def box12112_15_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram176_run0 0 0 3 6 (-8386604537509) false).map Grid.toRows)
def box12112_15_gram176_left : Option (Grid 12) := box12112_15_gram176_leftRows.map Grid.ofRows
theorem box12112_15_gram176_left_eq : splitChild? row12112Orientation.signs box12112_15_gram176_run0 0 0 3 6 (-8386604537509) false = box12112_15_gram176_left := by decide +kernel

def box12112_15_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram176_run0 0 0 3 6 (-8386604537509) true).map Grid.toRows)
def box12112_15_gram176_right : Option (Grid 12) := box12112_15_gram176_rightRows.map Grid.ofRows
theorem box12112_15_gram176_right_eq : splitChild? row12112Orientation.signs box12112_15_gram176_run0 0 0 3 6 (-8386604537509) true = box12112_15_gram176_right := by decide +kernel

theorem box12112_15_gram263_run : box12112_15_gram67_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram67_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram67_right

def box12112_15_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram67_right 0 0 2 3 (86702917455084) false).map Grid.toRows)
def box12112_15_gram263_left : Option (Grid 12) := box12112_15_gram263_leftRows.map Grid.ofRows
theorem box12112_15_gram263_left_eq : splitChild? row12112Orientation.signs box12112_15_gram67_right 0 0 2 3 (86702917455084) false = box12112_15_gram263_left := by decide +kernel

def box12112_15_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram67_right 0 0 2 3 (86702917455084) true).map Grid.toRows)
def box12112_15_gram263_right : Option (Grid 12) := box12112_15_gram263_rightRows.map Grid.ofRows
theorem box12112_15_gram263_right_eq : splitChild? row12112Orientation.signs box12112_15_gram67_right 0 0 2 3 (86702917455084) true = box12112_15_gram263_right := by decide +kernel

def box12112_15_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram263_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_15_gram264_run0 : Option (Grid 12) := box12112_15_gram264_run0Rows.map Grid.ofRows
theorem box12112_15_gram264_run0_eq : (box12112_15_gram263_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_15_gram264_run0 := by decide +kernel

theorem box12112_15_gram264_run : box12112_15_gram263_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_15_gram264_run0 :=
  box12112_15_gram264_run0_eq

def box12112_15_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram264_run0 0 0 3 6 (-32289935085452) false).map Grid.toRows)
def box12112_15_gram264_left : Option (Grid 12) := box12112_15_gram264_leftRows.map Grid.ofRows
theorem box12112_15_gram264_left_eq : splitChild? row12112Orientation.signs box12112_15_gram264_run0 0 0 3 6 (-32289935085452) false = box12112_15_gram264_left := by decide +kernel

def box12112_15_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram264_run0 0 0 3 6 (-32289935085452) true).map Grid.toRows)
def box12112_15_gram264_right : Option (Grid 12) := box12112_15_gram264_rightRows.map Grid.ofRows
theorem box12112_15_gram264_right_eq : splitChild? row12112Orientation.signs box12112_15_gram264_run0 0 0 3 6 (-32289935085452) true = box12112_15_gram264_right := by decide +kernel

def box12112_15_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram264_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_15_gram326_run0 : Option (Grid 12) := box12112_15_gram326_run0Rows.map Grid.ofRows
theorem box12112_15_gram326_run0_eq : (box12112_15_gram264_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_15_gram326_run0 := by decide +kernel

theorem box12112_15_gram326_run : box12112_15_gram264_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_15_gram326_run0 :=
  box12112_15_gram326_run0_eq

def box12112_15_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram326_run0 0 0 2 8 (-67952274218334) false).map Grid.toRows)
def box12112_15_gram326_left : Option (Grid 12) := box12112_15_gram326_leftRows.map Grid.ofRows
theorem box12112_15_gram326_left_eq : splitChild? row12112Orientation.signs box12112_15_gram326_run0 0 0 2 8 (-67952274218334) false = box12112_15_gram326_left := by decide +kernel

def box12112_15_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram326_run0 0 0 2 8 (-67952274218334) true).map Grid.toRows)
def box12112_15_gram326_right : Option (Grid 12) := box12112_15_gram326_rightRows.map Grid.ofRows
theorem box12112_15_gram326_right_eq : splitChild? row12112Orientation.signs box12112_15_gram326_run0 0 0 2 8 (-67952274218334) true = box12112_15_gram326_right := by decide +kernel

theorem box12112_15_gram327_run : box12112_15_gram326_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram326_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram326_left

def box12112_15_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram326_left 0 0 2 3 (54195746474102) false).map Grid.toRows)
def box12112_15_gram327_left : Option (Grid 12) := box12112_15_gram327_leftRows.map Grid.ofRows
theorem box12112_15_gram327_left_eq : splitChild? row12112Orientation.signs box12112_15_gram326_left 0 0 2 3 (54195746474102) false = box12112_15_gram327_left := by decide +kernel

def box12112_15_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram326_left 0 0 2 3 (54195746474102) true).map Grid.toRows)
def box12112_15_gram327_right : Option (Grid 12) := box12112_15_gram327_rightRows.map Grid.ofRows
theorem box12112_15_gram327_right_eq : splitChild? row12112Orientation.signs box12112_15_gram326_left 0 0 2 3 (54195746474102) true = box12112_15_gram327_right := by decide +kernel

theorem box12112_15_gram333_run : box12112_15_gram327_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram327_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram327_right

def box12112_15_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram327_right 0 0 3 6 (-8386604537509) false).map Grid.toRows)
def box12112_15_gram333_left : Option (Grid 12) := box12112_15_gram333_leftRows.map Grid.ofRows
theorem box12112_15_gram333_left_eq : splitChild? row12112Orientation.signs box12112_15_gram327_right 0 0 3 6 (-8386604537509) false = box12112_15_gram333_left := by decide +kernel

def box12112_15_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram327_right 0 0 3 6 (-8386604537509) true).map Grid.toRows)
def box12112_15_gram333_right : Option (Grid 12) := box12112_15_gram333_rightRows.map Grid.ofRows
theorem box12112_15_gram333_right_eq : splitChild? row12112Orientation.signs box12112_15_gram327_right 0 0 3 6 (-8386604537509) true = box12112_15_gram333_right := by decide +kernel

theorem box12112_15_gram416_run : box12112_15_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram0_right

def box12112_15_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram0_right 0 0 3 6 (111130048202205) false).map Grid.toRows)
def box12112_15_gram416_left : Option (Grid 12) := box12112_15_gram416_leftRows.map Grid.ofRows
theorem box12112_15_gram416_left_eq : splitChild? row12112Orientation.signs box12112_15_gram0_right 0 0 3 6 (111130048202205) false = box12112_15_gram416_left := by decide +kernel

def box12112_15_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram0_right 0 0 3 6 (111130048202205) true).map Grid.toRows)
def box12112_15_gram416_right : Option (Grid 12) := box12112_15_gram416_rightRows.map Grid.ofRows
theorem box12112_15_gram416_right_eq : splitChild? row12112Orientation.signs box12112_15_gram0_right 0 0 3 6 (111130048202205) true = box12112_15_gram416_right := by decide +kernel

theorem box12112_15_gram417_run : box12112_15_gram416_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram416_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram416_left

def box12112_15_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram416_left 0 0 2 8 (-114215972943548) false).map Grid.toRows)
def box12112_15_gram417_left : Option (Grid 12) := box12112_15_gram417_leftRows.map Grid.ofRows
theorem box12112_15_gram417_left_eq : splitChild? row12112Orientation.signs box12112_15_gram416_left 0 0 2 8 (-114215972943548) false = box12112_15_gram417_left := by decide +kernel

def box12112_15_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram416_left 0 0 2 8 (-114215972943548) true).map Grid.toRows)
def box12112_15_gram417_right : Option (Grid 12) := box12112_15_gram417_rightRows.map Grid.ofRows
theorem box12112_15_gram417_right_eq : splitChild? row12112Orientation.signs box12112_15_gram416_left 0 0 2 8 (-114215972943548) true = box12112_15_gram417_right := by decide +kernel

def box12112_15_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram417_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_15_gram418_run0 : Option (Grid 12) := box12112_15_gram418_run0Rows.map Grid.ofRows
theorem box12112_15_gram418_run0_eq : (box12112_15_gram417_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_15_gram418_run0 := by decide +kernel

theorem box12112_15_gram418_run : box12112_15_gram417_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_15_gram418_run0 :=
  box12112_15_gram418_run0_eq

def box12112_15_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram418_run0 0 0 2 3 (77726958092976) false).map Grid.toRows)
def box12112_15_gram418_left : Option (Grid 12) := box12112_15_gram418_leftRows.map Grid.ofRows
theorem box12112_15_gram418_left_eq : splitChild? row12112Orientation.signs box12112_15_gram418_run0 0 0 2 3 (77726958092976) false = box12112_15_gram418_left := by decide +kernel

def box12112_15_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram418_run0 0 0 2 3 (77726958092976) true).map Grid.toRows)
def box12112_15_gram418_right : Option (Grid 12) := box12112_15_gram418_rightRows.map Grid.ofRows
theorem box12112_15_gram418_right_eq : splitChild? row12112Orientation.signs box12112_15_gram418_run0 0 0 2 3 (77726958092976) true = box12112_15_gram418_right := by decide +kernel

theorem box12112_15_gram419_run : box12112_15_gram418_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram418_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram418_left

def box12112_15_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram418_left 0 0 3 6 (63323387106319) false).map Grid.toRows)
def box12112_15_gram419_left : Option (Grid 12) := box12112_15_gram419_leftRows.map Grid.ofRows
theorem box12112_15_gram419_left_eq : splitChild? row12112Orientation.signs box12112_15_gram418_left 0 0 3 6 (63323387106319) false = box12112_15_gram419_left := by decide +kernel

def box12112_15_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram418_left 0 0 3 6 (63323387106319) true).map Grid.toRows)
def box12112_15_gram419_right : Option (Grid 12) := box12112_15_gram419_rightRows.map Grid.ofRows
theorem box12112_15_gram419_right_eq : splitChild? row12112Orientation.signs box12112_15_gram418_left 0 0 3 6 (63323387106319) true = box12112_15_gram419_right := by decide +kernel

def box12112_15_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram419_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_15_gram420_run0 : Option (Grid 12) := box12112_15_gram420_run0Rows.map Grid.ofRows
theorem box12112_15_gram420_run0_eq : (box12112_15_gram419_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_15_gram420_run0 := by decide +kernel

theorem box12112_15_gram420_run : box12112_15_gram419_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_15_gram420_run0 :=
  box12112_15_gram420_run0_eq

def box12112_15_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram420_run0 0 0 2 8 (-160479671668762) false).map Grid.toRows)
def box12112_15_gram420_left : Option (Grid 12) := box12112_15_gram420_leftRows.map Grid.ofRows
theorem box12112_15_gram420_left_eq : splitChild? row12112Orientation.signs box12112_15_gram420_run0 0 0 2 8 (-160479671668762) false = box12112_15_gram420_left := by decide +kernel

def box12112_15_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram420_run0 0 0 2 8 (-160479671668762) true).map Grid.toRows)
def box12112_15_gram420_right : Option (Grid 12) := box12112_15_gram420_rightRows.map Grid.ofRows
theorem box12112_15_gram420_right_eq : splitChild? row12112Orientation.signs box12112_15_gram420_run0 0 0 2 8 (-160479671668762) true = box12112_15_gram420_right := by decide +kernel

theorem box12112_15_gram444_run : box12112_15_gram420_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram420_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram420_right

def box12112_15_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram420_right 0 0 2 3 (49707766793048) false).map Grid.toRows)
def box12112_15_gram444_left : Option (Grid 12) := box12112_15_gram444_leftRows.map Grid.ofRows
theorem box12112_15_gram444_left_eq : splitChild? row12112Orientation.signs box12112_15_gram420_right 0 0 2 3 (49707766793048) false = box12112_15_gram444_left := by decide +kernel

def box12112_15_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram420_right 0 0 2 3 (49707766793048) true).map Grid.toRows)
def box12112_15_gram444_right : Option (Grid 12) := box12112_15_gram444_rightRows.map Grid.ofRows
theorem box12112_15_gram444_right_eq : splitChild? row12112Orientation.signs box12112_15_gram420_right 0 0 2 3 (49707766793048) true = box12112_15_gram444_right := by decide +kernel

def box12112_15_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram444_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
def box12112_15_gram472_run0 : Option (Grid 12) := box12112_15_gram472_run0Rows.map Grid.ofRows
theorem box12112_15_gram472_run0_eq : (box12112_15_gram444_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_15_gram472_run0 := by decide +kernel

theorem box12112_15_gram472_run : box12112_15_gram444_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_15_gram472_run0 :=
  box12112_15_gram472_run0_eq

def box12112_15_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram472_run0 0 0 3 6 (39420056558376) false).map Grid.toRows)
def box12112_15_gram472_left : Option (Grid 12) := box12112_15_gram472_leftRows.map Grid.ofRows
theorem box12112_15_gram472_left_eq : splitChild? row12112Orientation.signs box12112_15_gram472_run0 0 0 3 6 (39420056558376) false = box12112_15_gram472_left := by decide +kernel

def box12112_15_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram472_run0 0 0 3 6 (39420056558376) true).map Grid.toRows)
def box12112_15_gram472_right : Option (Grid 12) := box12112_15_gram472_rightRows.map Grid.ofRows
theorem box12112_15_gram472_right_eq : splitChild? row12112Orientation.signs box12112_15_gram472_run0 0 0 3 6 (39420056558376) true = box12112_15_gram472_right := by decide +kernel

def box12112_15_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram419_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_15_gram513_run0 : Option (Grid 12) := box12112_15_gram513_run0Rows.map Grid.ofRows
theorem box12112_15_gram513_run0_eq : (box12112_15_gram419_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_15_gram513_run0 := by decide +kernel

theorem box12112_15_gram513_run : box12112_15_gram419_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_15_gram513_run0 :=
  box12112_15_gram513_run0_eq

def box12112_15_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram513_run0 0 0 2 8 (-160479671668762) false).map Grid.toRows)
def box12112_15_gram513_left : Option (Grid 12) := box12112_15_gram513_leftRows.map Grid.ofRows
theorem box12112_15_gram513_left_eq : splitChild? row12112Orientation.signs box12112_15_gram513_run0 0 0 2 8 (-160479671668762) false = box12112_15_gram513_left := by decide +kernel

def box12112_15_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram513_run0 0 0 2 8 (-160479671668762) true).map Grid.toRows)
def box12112_15_gram513_right : Option (Grid 12) := box12112_15_gram513_rightRows.map Grid.ofRows
theorem box12112_15_gram513_right_eq : splitChild? row12112Orientation.signs box12112_15_gram513_run0 0 0 2 8 (-160479671668762) true = box12112_15_gram513_right := by decide +kernel

def box12112_15_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram417_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_15_gram575_run0 : Option (Grid 12) := box12112_15_gram575_run0Rows.map Grid.ofRows
theorem box12112_15_gram575_run0_eq : (box12112_15_gram417_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_15_gram575_run0 := by decide +kernel

theorem box12112_15_gram575_run : box12112_15_gram417_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_15_gram575_run0 :=
  box12112_15_gram575_run0_eq

def box12112_15_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram575_run0 0 0 2 3 (86871256808010) false).map Grid.toRows)
def box12112_15_gram575_left : Option (Grid 12) := box12112_15_gram575_leftRows.map Grid.ofRows
theorem box12112_15_gram575_left_eq : splitChild? row12112Orientation.signs box12112_15_gram575_run0 0 0 2 3 (86871256808010) false = box12112_15_gram575_left := by decide +kernel

def box12112_15_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram575_run0 0 0 2 3 (86871256808010) true).map Grid.toRows)
def box12112_15_gram575_right : Option (Grid 12) := box12112_15_gram575_rightRows.map Grid.ofRows
theorem box12112_15_gram575_right_eq : splitChild? row12112Orientation.signs box12112_15_gram575_run0 0 0 2 3 (86871256808010) true = box12112_15_gram575_right := by decide +kernel

theorem box12112_15_gram576_run : box12112_15_gram575_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram575_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram575_left

def box12112_15_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram575_left 0 0 3 6 (63323387106319) false).map Grid.toRows)
def box12112_15_gram576_left : Option (Grid 12) := box12112_15_gram576_leftRows.map Grid.ofRows
theorem box12112_15_gram576_left_eq : splitChild? row12112Orientation.signs box12112_15_gram575_left 0 0 3 6 (63323387106319) false = box12112_15_gram576_left := by decide +kernel

def box12112_15_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram575_left 0 0 3 6 (63323387106319) true).map Grid.toRows)
def box12112_15_gram576_right : Option (Grid 12) := box12112_15_gram576_rightRows.map Grid.ofRows
theorem box12112_15_gram576_right_eq : splitChild? row12112Orientation.signs box12112_15_gram575_left 0 0 3 6 (63323387106319) true = box12112_15_gram576_right := by decide +kernel

theorem box12112_15_gram678_run : box12112_15_gram416_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram416_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram416_right

def box12112_15_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram416_right 0 0 2 8 (-114215972943548) false).map Grid.toRows)
def box12112_15_gram678_left : Option (Grid 12) := box12112_15_gram678_leftRows.map Grid.ofRows
theorem box12112_15_gram678_left_eq : splitChild? row12112Orientation.signs box12112_15_gram416_right 0 0 2 8 (-114215972943548) false = box12112_15_gram678_left := by decide +kernel

def box12112_15_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram416_right 0 0 2 8 (-114215972943548) true).map Grid.toRows)
def box12112_15_gram678_right : Option (Grid 12) := box12112_15_gram678_rightRows.map Grid.ofRows
theorem box12112_15_gram678_right_eq : splitChild? row12112Orientation.signs box12112_15_gram416_right 0 0 2 8 (-114215972943548) true = box12112_15_gram678_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
