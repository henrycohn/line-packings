module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27141_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27141_14_start : Option (Grid 12) := box27141_14_startRows.map Grid.ofRows
theorem box27141_14_start_eq : (some (angleStart row27141Pattern row27141Cuts (208959985835573, 209329421742506))) = box27141_14_start := by decide +kernel

def box27141_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_start.bind (run row27141Orientation.signs 13 0x321076a22130321074a642a663a4a04398b1b041904121303210))).map Grid.toRows)
def box27141_14_gram0_run0 : Option (Grid 12) := box27141_14_gram0_run0Rows.map Grid.ofRows
theorem box27141_14_gram0_run0_eq : (box27141_14_start.bind (run row27141Orientation.signs 13 0x321076a22130321074a642a663a4a04398b1b041904121303210)) = box27141_14_gram0_run0 := by decide +kernel

theorem box27141_14_gram0_run : box27141_14_start.bind (run row27141Orientation.signs 13 0x321076a22130321074a642a663a4a04398b1b041904121303210) = box27141_14_gram0_run0 :=
  box27141_14_gram0_run0_eq

def box27141_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram0_run0 0 0 1 6 (121023470286590) false).map Grid.toRows)
def box27141_14_gram0_left : Option (Grid 12) := box27141_14_gram0_leftRows.map Grid.ofRows
theorem box27141_14_gram0_left_eq : splitChild? row27141Orientation.signs box27141_14_gram0_run0 0 0 1 6 (121023470286590) false = box27141_14_gram0_left := by decide +kernel

def box27141_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram0_run0 0 0 1 6 (121023470286590) true).map Grid.toRows)
def box27141_14_gram0_right : Option (Grid 12) := box27141_14_gram0_rightRows.map Grid.ofRows
theorem box27141_14_gram0_right_eq : splitChild? row27141Orientation.signs box27141_14_gram0_run0 0 0 1 6 (121023470286590) true = box27141_14_gram0_right := by decide +kernel

theorem box27141_14_gram1_run : box27141_14_gram0_left.bind (run row27141Orientation.signs 0 0x0) = box27141_14_gram0_left :=
  run_from_zero row27141Orientation.signs 0 box27141_14_gram0_left

def box27141_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram0_left 0 0 4 6 (-81934432674120) false).map Grid.toRows)
def box27141_14_gram1_left : Option (Grid 12) := box27141_14_gram1_leftRows.map Grid.ofRows
theorem box27141_14_gram1_left_eq : splitChild? row27141Orientation.signs box27141_14_gram0_left 0 0 4 6 (-81934432674120) false = box27141_14_gram1_left := by decide +kernel

def box27141_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram0_left 0 0 4 6 (-81934432674120) true).map Grid.toRows)
def box27141_14_gram1_right : Option (Grid 12) := box27141_14_gram1_rightRows.map Grid.ofRows
theorem box27141_14_gram1_right_eq : splitChild? row27141Orientation.signs box27141_14_gram0_left 0 0 4 6 (-81934432674120) true = box27141_14_gram1_right := by decide +kernel

def box27141_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram0_right.bind (run row27141Orientation.signs 1 0xb691))).map Grid.toRows)
def box27141_14_gram30_run0 : Option (Grid 12) := box27141_14_gram30_run0Rows.map Grid.ofRows
theorem box27141_14_gram30_run0_eq : (box27141_14_gram0_right.bind (run row27141Orientation.signs 1 0xb691)) = box27141_14_gram30_run0 := by decide +kernel

theorem box27141_14_gram30_run : box27141_14_gram0_right.bind (run row27141Orientation.signs 1 0xb691) = box27141_14_gram30_run0 :=
  box27141_14_gram30_run0_eq

def box27141_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram30_run0 0 0 4 6 (-81934432674120) false).map Grid.toRows)
def box27141_14_gram30_left : Option (Grid 12) := box27141_14_gram30_leftRows.map Grid.ofRows
theorem box27141_14_gram30_left_eq : splitChild? row27141Orientation.signs box27141_14_gram30_run0 0 0 4 6 (-81934432674120) false = box27141_14_gram30_left := by decide +kernel

def box27141_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram30_run0 0 0 4 6 (-81934432674120) true).map Grid.toRows)
def box27141_14_gram30_right : Option (Grid 12) := box27141_14_gram30_rightRows.map Grid.ofRows
theorem box27141_14_gram30_right_eq : splitChild? row27141Orientation.signs box27141_14_gram30_run0 0 0 4 6 (-81934432674120) true = box27141_14_gram30_right := by decide +kernel

theorem box27141_14_gram32_run : box27141_14_gram30_right.bind (run row27141Orientation.signs 0 0x0) = box27141_14_gram30_right :=
  run_from_zero row27141Orientation.signs 0 box27141_14_gram30_right

def box27141_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram30_right 0 0 1 6 (165176446014548) false).map Grid.toRows)
def box27141_14_gram32_left : Option (Grid 12) := box27141_14_gram32_leftRows.map Grid.ofRows
theorem box27141_14_gram32_left_eq : splitChild? row27141Orientation.signs box27141_14_gram30_right 0 0 1 6 (165176446014548) false = box27141_14_gram32_left := by decide +kernel

def box27141_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram30_right 0 0 1 6 (165176446014548) true).map Grid.toRows)
def box27141_14_gram32_right : Option (Grid 12) := box27141_14_gram32_rightRows.map Grid.ofRows
theorem box27141_14_gram32_right_eq : splitChild? row27141Orientation.signs box27141_14_gram30_right 0 0 1 6 (165176446014548) true = box27141_14_gram32_right := by decide +kernel

def box27141_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram32_left.bind (run row27141Orientation.signs 3 0x86b998b1b165))).map Grid.toRows)
def box27141_14_gram33_run0 : Option (Grid 12) := box27141_14_gram33_run0Rows.map Grid.ofRows
theorem box27141_14_gram33_run0_eq : (box27141_14_gram32_left.bind (run row27141Orientation.signs 3 0x86b998b1b165)) = box27141_14_gram33_run0 := by decide +kernel

theorem box27141_14_gram33_run : box27141_14_gram32_left.bind (run row27141Orientation.signs 3 0x86b998b1b165) = box27141_14_gram33_run0 :=
  box27141_14_gram33_run0_eq

def box27141_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram33_run0 0 0 4 6 (-55356397466415) false).map Grid.toRows)
def box27141_14_gram33_left : Option (Grid 12) := box27141_14_gram33_leftRows.map Grid.ofRows
theorem box27141_14_gram33_left_eq : splitChild? row27141Orientation.signs box27141_14_gram33_run0 0 0 4 6 (-55356397466415) false = box27141_14_gram33_left := by decide +kernel

def box27141_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram33_run0 0 0 4 6 (-55356397466415) true).map Grid.toRows)
def box27141_14_gram33_right : Option (Grid 12) := box27141_14_gram33_rightRows.map Grid.ofRows
theorem box27141_14_gram33_right_eq : splitChild? row27141Orientation.signs box27141_14_gram33_run0 0 0 4 6 (-55356397466415) true = box27141_14_gram33_right := by decide +kernel

def box27141_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram33_left.bind (run row27141Orientation.signs 9 0x76a2a2636394a04174a693a463a4a964a164))).map Grid.toRows)
def box27141_14_gram34_run0 : Option (Grid 12) := box27141_14_gram34_run0Rows.map Grid.ofRows
theorem box27141_14_gram34_run0_eq : (box27141_14_gram33_left.bind (run row27141Orientation.signs 9 0x76a2a2636394a04174a693a463a4a964a164)) = box27141_14_gram34_run0 := by decide +kernel

theorem box27141_14_gram34_run : box27141_14_gram33_left.bind (run row27141Orientation.signs 9 0x76a2a2636394a04174a693a463a4a964a164) = box27141_14_gram34_run0 :=
  box27141_14_gram34_run0_eq

def box27141_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram34_run0 0 0 1 6 (143099958150569) false).map Grid.toRows)
def box27141_14_gram34_left : Option (Grid 12) := box27141_14_gram34_leftRows.map Grid.ofRows
theorem box27141_14_gram34_left_eq : splitChild? row27141Orientation.signs box27141_14_gram34_run0 0 0 1 6 (143099958150569) false = box27141_14_gram34_left := by decide +kernel

def box27141_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram34_run0 0 0 1 6 (143099958150569) true).map Grid.toRows)
def box27141_14_gram34_right : Option (Grid 12) := box27141_14_gram34_rightRows.map Grid.ofRows
theorem box27141_14_gram34_right_eq : splitChild? row27141Orientation.signs box27141_14_gram34_run0 0 0 1 6 (143099958150569) true = box27141_14_gram34_right := by decide +kernel

theorem box27141_14_gram35_run : box27141_14_gram34_left.bind (run row27141Orientation.signs 0 0x0) = box27141_14_gram34_left :=
  run_from_zero row27141Orientation.signs 0 box27141_14_gram34_left

def box27141_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram34_left 0 0 4 6 (-68645415070268) false).map Grid.toRows)
def box27141_14_gram35_left : Option (Grid 12) := box27141_14_gram35_leftRows.map Grid.ofRows
theorem box27141_14_gram35_left_eq : splitChild? row27141Orientation.signs box27141_14_gram34_left 0 0 4 6 (-68645415070268) false = box27141_14_gram35_left := by decide +kernel

def box27141_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram34_left 0 0 4 6 (-68645415070268) true).map Grid.toRows)
def box27141_14_gram35_right : Option (Grid 12) := box27141_14_gram35_rightRows.map Grid.ofRows
theorem box27141_14_gram35_right_eq : splitChild? row27141Orientation.signs box27141_14_gram34_left 0 0 4 6 (-68645415070268) true = box27141_14_gram35_right := by decide +kernel

theorem box27141_14_gram63_run : box27141_14_gram33_right.bind (run row27141Orientation.signs 0 0x0) = box27141_14_gram33_right :=
  run_from_zero row27141Orientation.signs 0 box27141_14_gram33_right

def box27141_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram33_right 0 0 1 6 (143099958150569) false).map Grid.toRows)
def box27141_14_gram63_left : Option (Grid 12) := box27141_14_gram63_leftRows.map Grid.ofRows
theorem box27141_14_gram63_left_eq : splitChild? row27141Orientation.signs box27141_14_gram33_right 0 0 1 6 (143099958150569) false = box27141_14_gram63_left := by decide +kernel

def box27141_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram33_right 0 0 1 6 (143099958150569) true).map Grid.toRows)
def box27141_14_gram63_right : Option (Grid 12) := box27141_14_gram63_rightRows.map Grid.ofRows
theorem box27141_14_gram63_right_eq : splitChild? row27141Orientation.signs box27141_14_gram33_right 0 0 1 6 (143099958150569) true = box27141_14_gram63_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
