module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box18909_2_start : Option (Grid 12) := box18909_2_startRows.map Grid.ofRows
theorem box18909_2_start_eq : (some (angleStart row18909Pattern row18909Cuts (204526754952379, 204896190859312))) = box18909_2_start := by decide +kernel

def box18909_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_start.bind (run row18909Orientation.signs 25 0x2153213032102153213032102153213032102153213032102153213032102153213032102153a1759571a471438021303210))).map Grid.toRows)
def box18909_2_gram0_run0 : Option (Grid 12) := box18909_2_gram0_run0Rows.map Grid.ofRows
theorem box18909_2_gram0_run0_eq : (box18909_2_start.bind (run row18909Orientation.signs 25 0x2153213032102153213032102153213032102153213032102153213032102153213032102153a1759571a471438021303210)) = box18909_2_gram0_run0 := by decide +kernel

theorem box18909_2_gram0_run : box18909_2_start.bind (run row18909Orientation.signs 25 0x2153213032102153213032102153213032102153213032102153213032102153213032102153a1759571a471438021303210) = box18909_2_gram0_run0 :=
  box18909_2_gram0_run0_eq

def box18909_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram0_run0 0 0 5 9 (50210988201028) false).map Grid.toRows)
def box18909_2_gram0_left : Option (Grid 12) := box18909_2_gram0_leftRows.map Grid.ofRows
theorem box18909_2_gram0_left_eq : splitChild? row18909Orientation.signs box18909_2_gram0_run0 0 0 5 9 (50210988201028) false = box18909_2_gram0_left := by decide +kernel

def box18909_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram0_run0 0 0 5 9 (50210988201028) true).map Grid.toRows)
def box18909_2_gram0_right : Option (Grid 12) := box18909_2_gram0_rightRows.map Grid.ofRows
theorem box18909_2_gram0_right_eq : splitChild? row18909Orientation.signs box18909_2_gram0_run0 0 0 5 9 (50210988201028) true = box18909_2_gram0_right := by decide +kernel

def box18909_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram0_left.bind (run row18909Orientation.signs 15 0x213063204210321072532153605282302130321021539351502121303210))).map Grid.toRows)
def box18909_2_gram1_run0 : Option (Grid 12) := box18909_2_gram1_run0Rows.map Grid.ofRows
theorem box18909_2_gram1_run0_eq : (box18909_2_gram0_left.bind (run row18909Orientation.signs 15 0x213063204210321072532153605282302130321021539351502121303210)) = box18909_2_gram1_run0 := by decide +kernel

theorem box18909_2_gram1_run : box18909_2_gram0_left.bind (run row18909Orientation.signs 15 0x213063204210321072532153605282302130321021539351502121303210) = box18909_2_gram1_run0 :=
  box18909_2_gram1_run0_eq

def box18909_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram1_run0 0 0 3 9 (-96301729916463) false).map Grid.toRows)
def box18909_2_gram1_left : Option (Grid 12) := box18909_2_gram1_leftRows.map Grid.ofRows
theorem box18909_2_gram1_left_eq : splitChild? row18909Orientation.signs box18909_2_gram1_run0 0 0 3 9 (-96301729916463) false = box18909_2_gram1_left := by decide +kernel

def box18909_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram1_run0 0 0 3 9 (-96301729916463) true).map Grid.toRows)
def box18909_2_gram1_right : Option (Grid 12) := box18909_2_gram1_rightRows.map Grid.ofRows
theorem box18909_2_gram1_right_eq : splitChild? row18909Orientation.signs box18909_2_gram1_run0 0 0 3 9 (-96301729916463) true = box18909_2_gram1_right := by decide +kernel

theorem box18909_2_gram19_run : box18909_2_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram1_right

def box18909_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram1_right 0 0 1 9 (79484093077003) false).map Grid.toRows)
def box18909_2_gram19_left : Option (Grid 12) := box18909_2_gram19_leftRows.map Grid.ofRows
theorem box18909_2_gram19_left_eq : splitChild? row18909Orientation.signs box18909_2_gram1_right 0 0 1 9 (79484093077003) false = box18909_2_gram19_left := by decide +kernel

def box18909_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram1_right 0 0 1 9 (79484093077003) true).map Grid.toRows)
def box18909_2_gram19_right : Option (Grid 12) := box18909_2_gram19_rightRows.map Grid.ofRows
theorem box18909_2_gram19_right_eq : splitChild? row18909Orientation.signs box18909_2_gram1_right 0 0 1 9 (79484093077003) true = box18909_2_gram19_right := by decide +kernel

def box18909_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram0_right.bind (run row18909Orientation.signs 18 0x823021304210321021536052213032102153213032102153502121303210215321303210))).map Grid.toRows)
def box18909_2_gram72_run0 : Option (Grid 12) := box18909_2_gram72_run0Rows.map Grid.ofRows
theorem box18909_2_gram72_run0_eq : (box18909_2_gram0_right.bind (run row18909Orientation.signs 18 0x823021304210321021536052213032102153213032102153502121303210215321303210)) = box18909_2_gram72_run0 := by decide +kernel

theorem box18909_2_gram72_run : box18909_2_gram0_right.bind (run row18909Orientation.signs 18 0x823021304210321021536052213032102153213032102153502121303210215321303210) = box18909_2_gram72_run0 :=
  box18909_2_gram72_run0_eq

def box18909_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram72_run0 0 0 3 9 (-110324860391599) false).map Grid.toRows)
def box18909_2_gram72_left : Option (Grid 12) := box18909_2_gram72_leftRows.map Grid.ofRows
theorem box18909_2_gram72_left_eq : splitChild? row18909Orientation.signs box18909_2_gram72_run0 0 0 3 9 (-110324860391599) false = box18909_2_gram72_left := by decide +kernel

def box18909_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram72_run0 0 0 3 9 (-110324860391599) true).map Grid.toRows)
def box18909_2_gram72_right : Option (Grid 12) := box18909_2_gram72_rightRows.map Grid.ofRows
theorem box18909_2_gram72_right_eq : splitChild? row18909Orientation.signs box18909_2_gram72_run0 0 0 3 9 (-110324860391599) true = box18909_2_gram72_right := by decide +kernel

theorem box18909_2_gram98_run : box18909_2_gram72_right.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram72_right :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram72_right

def box18909_2_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram72_right 0 0 5 9 (127393884451395) false).map Grid.toRows)
def box18909_2_gram98_left : Option (Grid 12) := box18909_2_gram98_leftRows.map Grid.ofRows
theorem box18909_2_gram98_left_eq : splitChild? row18909Orientation.signs box18909_2_gram72_right 0 0 5 9 (127393884451395) false = box18909_2_gram98_left := by decide +kernel

def box18909_2_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram72_right 0 0 5 9 (127393884451395) true).map Grid.toRows)
def box18909_2_gram98_right : Option (Grid 12) := box18909_2_gram98_rightRows.map Grid.ofRows
theorem box18909_2_gram98_right_eq : splitChild? row18909Orientation.signs box18909_2_gram72_right 0 0 5 9 (127393884451395) true = box18909_2_gram98_right := by decide +kernel

theorem box18909_2_gram99_run : box18909_2_gram98_left.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram98_left :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram98_left

def box18909_2_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram98_left 0 0 1 9 (79484093077003) false).map Grid.toRows)
def box18909_2_gram99_left : Option (Grid 12) := box18909_2_gram99_leftRows.map Grid.ofRows
theorem box18909_2_gram99_left_eq : splitChild? row18909Orientation.signs box18909_2_gram98_left 0 0 1 9 (79484093077003) false = box18909_2_gram99_left := by decide +kernel

def box18909_2_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram98_left 0 0 1 9 (79484093077003) true).map Grid.toRows)
def box18909_2_gram99_right : Option (Grid 12) := box18909_2_gram99_rightRows.map Grid.ofRows
theorem box18909_2_gram99_right_eq : splitChild? row18909Orientation.signs box18909_2_gram98_left 0 0 1 9 (79484093077003) true = box18909_2_gram99_right := by decide +kernel

def box18909_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram99_right.bind (run row18909Orientation.signs 5 0x91747491917474919174))).map Grid.toRows)
def box18909_2_gram129_run0 : Option (Grid 12) := box18909_2_gram129_run0Rows.map Grid.ofRows
theorem box18909_2_gram129_run0_eq : (box18909_2_gram99_right.bind (run row18909Orientation.signs 5 0x91747491917474919174)) = box18909_2_gram129_run0 := by decide +kernel

theorem box18909_2_gram129_run : box18909_2_gram99_right.bind (run row18909Orientation.signs 5 0x91747491917474919174) = box18909_2_gram129_run0 :=
  box18909_2_gram129_run0_eq

def box18909_2_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram129_run0 0 0 3 9 (-63039195157743) false).map Grid.toRows)
def box18909_2_gram129_left : Option (Grid 12) := box18909_2_gram129_leftRows.map Grid.ofRows
theorem box18909_2_gram129_left_eq : splitChild? row18909Orientation.signs box18909_2_gram129_run0 0 0 3 9 (-63039195157743) false = box18909_2_gram129_left := by decide +kernel

def box18909_2_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram129_run0 0 0 3 9 (-63039195157743) true).map Grid.toRows)
def box18909_2_gram129_right : Option (Grid 12) := box18909_2_gram129_rightRows.map Grid.ofRows
theorem box18909_2_gram129_right_eq : splitChild? row18909Orientation.signs box18909_2_gram129_run0 0 0 3 9 (-63039195157743) true = box18909_2_gram129_right := by decide +kernel

theorem box18909_2_gram176_run : box18909_2_gram98_right.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram98_right :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram98_right

def box18909_2_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram98_right 0 0 1 9 (79484093077003) false).map Grid.toRows)
def box18909_2_gram176_left : Option (Grid 12) := box18909_2_gram176_leftRows.map Grid.ofRows
theorem box18909_2_gram176_left_eq : splitChild? row18909Orientation.signs box18909_2_gram98_right 0 0 1 9 (79484093077003) false = box18909_2_gram176_left := by decide +kernel

def box18909_2_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram98_right 0 0 1 9 (79484093077003) true).map Grid.toRows)
def box18909_2_gram176_right : Option (Grid 12) := box18909_2_gram176_rightRows.map Grid.ofRows
theorem box18909_2_gram176_right_eq : splitChild? row18909Orientation.signs box18909_2_gram98_right 0 0 1 9 (79484093077003) true = box18909_2_gram176_right := by decide +kernel

def box18909_2_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram176_right.bind (run row18909Orientation.signs 7 0x9174749191747491917474919174))).map Grid.toRows)
def box18909_2_gram182_run0 : Option (Grid 12) := box18909_2_gram182_run0Rows.map Grid.ofRows
theorem box18909_2_gram182_run0_eq : (box18909_2_gram176_right.bind (run row18909Orientation.signs 7 0x9174749191747491917474919174)) = box18909_2_gram182_run0 := by decide +kernel

theorem box18909_2_gram182_run : box18909_2_gram176_right.bind (run row18909Orientation.signs 7 0x9174749191747491917474919174) = box18909_2_gram182_run0 :=
  box18909_2_gram182_run0_eq

def box18909_2_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram182_run0 0 0 3 9 (-63039195157743) false).map Grid.toRows)
def box18909_2_gram182_left : Option (Grid 12) := box18909_2_gram182_leftRows.map Grid.ofRows
theorem box18909_2_gram182_left_eq : splitChild? row18909Orientation.signs box18909_2_gram182_run0 0 0 3 9 (-63039195157743) false = box18909_2_gram182_left := by decide +kernel

def box18909_2_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram182_run0 0 0 3 9 (-63039195157743) true).map Grid.toRows)
def box18909_2_gram182_right : Option (Grid 12) := box18909_2_gram182_rightRows.map Grid.ofRows
theorem box18909_2_gram182_right_eq : splitChild? row18909Orientation.signs box18909_2_gram182_run0 0 0 3 9 (-63039195157743) true = box18909_2_gram182_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
