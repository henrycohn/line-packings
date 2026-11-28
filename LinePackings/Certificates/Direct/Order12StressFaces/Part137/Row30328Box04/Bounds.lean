module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (204526754952379, 204711472905845)))).map Grid.toRows)
def box30328_4_start : Option (Grid 12) := box30328_4_startRows.map Grid.ofRows
theorem box30328_4_start_eq : (some (angleStart row30328Pattern row30328Cuts (204526754952379, 204711472905845))) = box30328_4_start := by decide +kernel

def box30328_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_start.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
def box30328_4_gram0_run0 : Option (Grid 12) := box30328_4_gram0_run0Rows.map Grid.ofRows
theorem box30328_4_gram0_run0_eq : (box30328_4_start.bind (run row30328Orientation.signs 1 0x6320)) = box30328_4_gram0_run0 := by decide +kernel

theorem box30328_4_gram0_run : box30328_4_start.bind (run row30328Orientation.signs 1 0x6320) = box30328_4_gram0_run0 :=
  box30328_4_gram0_run0_eq

def box30328_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram0_run0 0 0 0 5 (110232501414865) false).map Grid.toRows)
def box30328_4_gram0_left : Option (Grid 12) := box30328_4_gram0_leftRows.map Grid.ofRows
theorem box30328_4_gram0_left_eq : splitChild? row30328Orientation.signs box30328_4_gram0_run0 0 0 0 5 (110232501414865) false = box30328_4_gram0_left := by decide +kernel

def box30328_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram0_run0 0 0 0 5 (110232501414865) true).map Grid.toRows)
def box30328_4_gram0_right : Option (Grid 12) := box30328_4_gram0_rightRows.map Grid.ofRows
theorem box30328_4_gram0_right_eq : splitChild? row30328Orientation.signs box30328_4_gram0_run0 0 0 0 5 (110232501414865) true = box30328_4_gram0_right := by decide +kernel

def box30328_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
def box30328_4_gram1_run0 : Option (Grid 12) := box30328_4_gram1_run0Rows.map Grid.ofRows
theorem box30328_4_gram1_run0_eq : (box30328_4_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_4_gram1_run0 := by decide +kernel

theorem box30328_4_gram1_run : box30328_4_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_4_gram1_run0 :=
  box30328_4_gram1_run0_eq

def box30328_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram1_run0 0 0 0 7 (110232501414865) false).map Grid.toRows)
def box30328_4_gram1_left : Option (Grid 12) := box30328_4_gram1_leftRows.map Grid.ofRows
theorem box30328_4_gram1_left_eq : splitChild? row30328Orientation.signs box30328_4_gram1_run0 0 0 0 7 (110232501414865) false = box30328_4_gram1_left := by decide +kernel

def box30328_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram1_run0 0 0 0 7 (110232501414865) true).map Grid.toRows)
def box30328_4_gram1_right : Option (Grid 12) := box30328_4_gram1_rightRows.map Grid.ofRows
theorem box30328_4_gram1_right_eq : splitChild? row30328Orientation.signs box30328_4_gram1_run0 0 0 0 7 (110232501414865) true = box30328_4_gram1_right := by decide +kernel

def box30328_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram0_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
def box30328_4_gram70_run0 : Option (Grid 12) := box30328_4_gram70_run0Rows.map Grid.ofRows
theorem box30328_4_gram70_run0_eq : (box30328_4_gram0_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_4_gram70_run0 := by decide +kernel

theorem box30328_4_gram70_run : box30328_4_gram0_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_4_gram70_run0 :=
  box30328_4_gram70_run0_eq

def box30328_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram70_run0 0 0 0 7 (110232501414865) false).map Grid.toRows)
def box30328_4_gram70_left : Option (Grid 12) := box30328_4_gram70_leftRows.map Grid.ofRows
theorem box30328_4_gram70_left_eq : splitChild? row30328Orientation.signs box30328_4_gram70_run0 0 0 0 7 (110232501414865) false = box30328_4_gram70_left := by decide +kernel

def box30328_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram70_run0 0 0 0 7 (110232501414865) true).map Grid.toRows)
def box30328_4_gram70_right : Option (Grid 12) := box30328_4_gram70_rightRows.map Grid.ofRows
theorem box30328_4_gram70_right_eq : splitChild? row30328Orientation.signs box30328_4_gram70_run0 0 0 0 7 (110232501414865) true = box30328_4_gram70_right := by decide +kernel

theorem box30328_4_gram71_run : box30328_4_gram70_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram70_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram70_left

def box30328_4_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram70_left 0 0 5 7 (-113348450107744) false).map Grid.toRows)
def box30328_4_gram71_left : Option (Grid 12) := box30328_4_gram71_leftRows.map Grid.ofRows
theorem box30328_4_gram71_left_eq : splitChild? row30328Orientation.signs box30328_4_gram70_left 0 0 5 7 (-113348450107744) false = box30328_4_gram71_left := by decide +kernel

def box30328_4_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram70_left 0 0 5 7 (-113348450107744) true).map Grid.toRows)
def box30328_4_gram71_right : Option (Grid 12) := box30328_4_gram71_rightRows.map Grid.ofRows
theorem box30328_4_gram71_right_eq : splitChild? row30328Orientation.signs box30328_4_gram70_left 0 0 5 7 (-113348450107744) true = box30328_4_gram71_right := by decide +kernel

theorem box30328_4_gram72_run : box30328_4_gram71_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram71_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram71_left

def box30328_4_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram71_left 0 0 0 5 (157471987160355) false).map Grid.toRows)
def box30328_4_gram72_left : Option (Grid 12) := box30328_4_gram72_leftRows.map Grid.ofRows
theorem box30328_4_gram72_left_eq : splitChild? row30328Orientation.signs box30328_4_gram71_left 0 0 0 5 (157471987160355) false = box30328_4_gram72_left := by decide +kernel

def box30328_4_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram71_left 0 0 0 5 (157471987160355) true).map Grid.toRows)
def box30328_4_gram72_right : Option (Grid 12) := box30328_4_gram72_rightRows.map Grid.ofRows
theorem box30328_4_gram72_right_eq : splitChild? row30328Orientation.signs box30328_4_gram71_left 0 0 0 5 (157471987160355) true = box30328_4_gram72_right := by decide +kernel

def box30328_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram72_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_4_gram73_run0 : Option (Grid 12) := box30328_4_gram73_run0Rows.map Grid.ofRows
theorem box30328_4_gram73_run0_eq : (box30328_4_gram72_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_4_gram73_run0 := by decide +kernel

theorem box30328_4_gram73_run : box30328_4_gram72_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_4_gram73_run0 :=
  box30328_4_gram73_run0_eq

def box30328_4_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram73_run0 0 0 0 7 (62993015669375) false).map Grid.toRows)
def box30328_4_gram73_left : Option (Grid 12) := box30328_4_gram73_leftRows.map Grid.ofRows
theorem box30328_4_gram73_left_eq : splitChild? row30328Orientation.signs box30328_4_gram73_run0 0 0 0 7 (62993015669375) false = box30328_4_gram73_left := by decide +kernel

def box30328_4_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram73_run0 0 0 0 7 (62993015669375) true).map Grid.toRows)
def box30328_4_gram73_right : Option (Grid 12) := box30328_4_gram73_rightRows.map Grid.ofRows
theorem box30328_4_gram73_right_eq : splitChild? row30328Orientation.signs box30328_4_gram73_run0 0 0 0 7 (62993015669375) true = box30328_4_gram73_right := by decide +kernel

theorem box30328_4_gram79_run : box30328_4_gram73_right.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram73_right :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram73_right

def box30328_4_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram73_right 0 0 5 7 (-159029961506795) false).map Grid.toRows)
def box30328_4_gram79_left : Option (Grid 12) := box30328_4_gram79_leftRows.map Grid.ofRows
theorem box30328_4_gram79_left_eq : splitChild? row30328Orientation.signs box30328_4_gram73_right 0 0 5 7 (-159029961506795) false = box30328_4_gram79_left := by decide +kernel

def box30328_4_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram73_right 0 0 5 7 (-159029961506795) true).map Grid.toRows)
def box30328_4_gram79_right : Option (Grid 12) := box30328_4_gram79_rightRows.map Grid.ofRows
theorem box30328_4_gram79_right_eq : splitChild? row30328Orientation.signs box30328_4_gram73_right 0 0 5 7 (-159029961506795) true = box30328_4_gram79_right := by decide +kernel

def box30328_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram79_left.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_4_gram80_run0 : Option (Grid 12) := box30328_4_gram80_run0Rows.map Grid.ofRows
theorem box30328_4_gram80_run0_eq : (box30328_4_gram79_left.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_4_gram80_run0 := by decide +kernel

theorem box30328_4_gram80_run : box30328_4_gram79_left.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_4_gram80_run0 :=
  box30328_4_gram80_run0_eq

def box30328_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram80_run0 0 0 0 5 (133852244287610) false).map Grid.toRows)
def box30328_4_gram80_left : Option (Grid 12) := box30328_4_gram80_leftRows.map Grid.ofRows
theorem box30328_4_gram80_left_eq : splitChild? row30328Orientation.signs box30328_4_gram80_run0 0 0 0 5 (133852244287610) false = box30328_4_gram80_left := by decide +kernel

def box30328_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram80_run0 0 0 0 5 (133852244287610) true).map Grid.toRows)
def box30328_4_gram80_right : Option (Grid 12) := box30328_4_gram80_rightRows.map Grid.ofRows
theorem box30328_4_gram80_right_eq : splitChild? row30328Orientation.signs box30328_4_gram80_run0 0 0 0 5 (133852244287610) true = box30328_4_gram80_right := by decide +kernel

def box30328_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram72_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
def box30328_4_gram114_run0 : Option (Grid 12) := box30328_4_gram114_run0Rows.map Grid.ofRows
theorem box30328_4_gram114_run0_eq : (box30328_4_gram72_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_4_gram114_run0 := by decide +kernel

theorem box30328_4_gram114_run : box30328_4_gram72_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_4_gram114_run0 :=
  box30328_4_gram114_run0_eq

def box30328_4_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram114_run0 0 0 0 7 (62993015669375) false).map Grid.toRows)
def box30328_4_gram114_left : Option (Grid 12) := box30328_4_gram114_leftRows.map Grid.ofRows
theorem box30328_4_gram114_left_eq : splitChild? row30328Orientation.signs box30328_4_gram114_run0 0 0 0 7 (62993015669375) false = box30328_4_gram114_left := by decide +kernel

def box30328_4_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram114_run0 0 0 0 7 (62993015669375) true).map Grid.toRows)
def box30328_4_gram114_right : Option (Grid 12) := box30328_4_gram114_rightRows.map Grid.ofRows
theorem box30328_4_gram114_right_eq : splitChild? row30328Orientation.signs box30328_4_gram114_run0 0 0 0 7 (62993015669375) true = box30328_4_gram114_right := by decide +kernel

def box30328_4_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram114_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_4_gram134_run0 : Option (Grid 12) := box30328_4_gram134_run0Rows.map Grid.ofRows
theorem box30328_4_gram134_run0_eq : (box30328_4_gram114_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_4_gram134_run0 := by decide +kernel

theorem box30328_4_gram134_run : box30328_4_gram114_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_4_gram134_run0 :=
  box30328_4_gram134_run0_eq

def box30328_4_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram134_run0 0 0 5 7 (-159029961506795) false).map Grid.toRows)
def box30328_4_gram134_left : Option (Grid 12) := box30328_4_gram134_leftRows.map Grid.ofRows
theorem box30328_4_gram134_left_eq : splitChild? row30328Orientation.signs box30328_4_gram134_run0 0 0 5 7 (-159029961506795) false = box30328_4_gram134_left := by decide +kernel

def box30328_4_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram134_run0 0 0 5 7 (-159029961506795) true).map Grid.toRows)
def box30328_4_gram134_right : Option (Grid 12) := box30328_4_gram134_rightRows.map Grid.ofRows
theorem box30328_4_gram134_right_eq : splitChild? row30328Orientation.signs box30328_4_gram134_run0 0 0 5 7 (-159029961506795) true = box30328_4_gram134_right := by decide +kernel

theorem box30328_4_gram152_run : box30328_4_gram134_right.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram134_right :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram134_right

def box30328_4_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram134_right 0 0 0 5 (181091730033100) false).map Grid.toRows)
def box30328_4_gram152_left : Option (Grid 12) := box30328_4_gram152_leftRows.map Grid.ofRows
theorem box30328_4_gram152_left_eq : splitChild? row30328Orientation.signs box30328_4_gram134_right 0 0 0 5 (181091730033100) false = box30328_4_gram152_left := by decide +kernel

def box30328_4_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram134_right 0 0 0 5 (181091730033100) true).map Grid.toRows)
def box30328_4_gram152_right : Option (Grid 12) := box30328_4_gram152_rightRows.map Grid.ofRows
theorem box30328_4_gram152_right_eq : splitChild? row30328Orientation.signs box30328_4_gram134_right 0 0 0 5 (181091730033100) true = box30328_4_gram152_right := by decide +kernel

def box30328_4_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram70_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_4_gram192_run0 : Option (Grid 12) := box30328_4_gram192_run0Rows.map Grid.ofRows
theorem box30328_4_gram192_run0_eq : (box30328_4_gram70_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_4_gram192_run0 := by decide +kernel

theorem box30328_4_gram192_run : box30328_4_gram70_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_4_gram192_run0 :=
  box30328_4_gram192_run0_eq

def box30328_4_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram192_run0 0 0 5 7 (-113348450107744) false).map Grid.toRows)
def box30328_4_gram192_left : Option (Grid 12) := box30328_4_gram192_leftRows.map Grid.ofRows
theorem box30328_4_gram192_left_eq : splitChild? row30328Orientation.signs box30328_4_gram192_run0 0 0 5 7 (-113348450107744) false = box30328_4_gram192_left := by decide +kernel

def box30328_4_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram192_run0 0 0 5 7 (-113348450107744) true).map Grid.toRows)
def box30328_4_gram192_right : Option (Grid 12) := box30328_4_gram192_rightRows.map Grid.ofRows
theorem box30328_4_gram192_right_eq : splitChild? row30328Orientation.signs box30328_4_gram192_run0 0 0 5 7 (-113348450107744) true = box30328_4_gram192_right := by decide +kernel

def box30328_4_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram192_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_4_gram193_run0 : Option (Grid 12) := box30328_4_gram193_run0Rows.map Grid.ofRows
theorem box30328_4_gram193_run0_eq : (box30328_4_gram192_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_4_gram193_run0 := by decide +kernel

theorem box30328_4_gram193_run : box30328_4_gram192_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_4_gram193_run0 :=
  box30328_4_gram193_run0_eq

def box30328_4_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram193_run0 0 0 0 5 (157471987160355) false).map Grid.toRows)
def box30328_4_gram193_left : Option (Grid 12) := box30328_4_gram193_leftRows.map Grid.ofRows
theorem box30328_4_gram193_left_eq : splitChild? row30328Orientation.signs box30328_4_gram193_run0 0 0 0 5 (157471987160355) false = box30328_4_gram193_left := by decide +kernel

def box30328_4_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram193_run0 0 0 0 5 (157471987160355) true).map Grid.toRows)
def box30328_4_gram193_right : Option (Grid 12) := box30328_4_gram193_rightRows.map Grid.ofRows
theorem box30328_4_gram193_right_eq : splitChild? row30328Orientation.signs box30328_4_gram193_run0 0 0 0 5 (157471987160355) true = box30328_4_gram193_right := by decide +kernel

theorem box30328_4_gram194_run : box30328_4_gram193_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram193_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram193_left

def box30328_4_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram193_left 0 0 0 7 (157471987160355) false).map Grid.toRows)
def box30328_4_gram194_left : Option (Grid 12) := box30328_4_gram194_leftRows.map Grid.ofRows
theorem box30328_4_gram194_left_eq : splitChild? row30328Orientation.signs box30328_4_gram193_left 0 0 0 7 (157471987160355) false = box30328_4_gram194_left := by decide +kernel

def box30328_4_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram193_left 0 0 0 7 (157471987160355) true).map Grid.toRows)
def box30328_4_gram194_right : Option (Grid 12) := box30328_4_gram194_rightRows.map Grid.ofRows
theorem box30328_4_gram194_right_eq : splitChild? row30328Orientation.signs box30328_4_gram193_left 0 0 0 7 (157471987160355) true = box30328_4_gram194_right := by decide +kernel

def box30328_4_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram194_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_4_gram195_run0 : Option (Grid 12) := box30328_4_gram195_run0Rows.map Grid.ofRows
theorem box30328_4_gram195_run0_eq : (box30328_4_gram194_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_4_gram195_run0 := by decide +kernel

theorem box30328_4_gram195_run : box30328_4_gram194_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_4_gram195_run0 :=
  box30328_4_gram195_run0_eq

def box30328_4_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram195_run0 0 0 5 7 (-159029961506795) false).map Grid.toRows)
def box30328_4_gram195_left : Option (Grid 12) := box30328_4_gram195_leftRows.map Grid.ofRows
theorem box30328_4_gram195_left_eq : splitChild? row30328Orientation.signs box30328_4_gram195_run0 0 0 5 7 (-159029961506795) false = box30328_4_gram195_left := by decide +kernel

def box30328_4_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram195_run0 0 0 5 7 (-159029961506795) true).map Grid.toRows)
def box30328_4_gram195_right : Option (Grid 12) := box30328_4_gram195_rightRows.map Grid.ofRows
theorem box30328_4_gram195_right_eq : splitChild? row30328Orientation.signs box30328_4_gram195_run0 0 0 5 7 (-159029961506795) true = box30328_4_gram195_right := by decide +kernel

theorem box30328_4_gram211_run : box30328_4_gram195_right.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram195_right :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram195_right

def box30328_4_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram195_right 0 0 0 5 (133852244287610) false).map Grid.toRows)
def box30328_4_gram211_left : Option (Grid 12) := box30328_4_gram211_leftRows.map Grid.ofRows
theorem box30328_4_gram211_left_eq : splitChild? row30328Orientation.signs box30328_4_gram195_right 0 0 0 5 (133852244287610) false = box30328_4_gram211_left := by decide +kernel

def box30328_4_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram195_right 0 0 0 5 (133852244287610) true).map Grid.toRows)
def box30328_4_gram211_right : Option (Grid 12) := box30328_4_gram211_rightRows.map Grid.ofRows
theorem box30328_4_gram211_right_eq : splitChild? row30328Orientation.signs box30328_4_gram195_right 0 0 0 5 (133852244287610) true = box30328_4_gram211_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
