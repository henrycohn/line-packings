module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (206558652440509, 206743370393976)))).map Grid.toRows)
def box19941_15_start : Option (Grid 12) := box19941_15_startRows.map Grid.ofRows
theorem box19941_15_start_eq : (some (angleStart row19941Pattern row19941Cuts (206558652440509, 206743370393976))) = box19941_15_start := by decide +kernel

def box19941_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_start.bind (run row19941Orientation.signs 14 0x21303210215332102153213032102153213032102153753121303210))).map Grid.toRows)
def box19941_15_gram0_run0 : Option (Grid 12) := box19941_15_gram0_run0Rows.map Grid.ofRows
theorem box19941_15_gram0_run0_eq : (box19941_15_start.bind (run row19941Orientation.signs 14 0x21303210215332102153213032102153213032102153753121303210)) = box19941_15_gram0_run0 := by decide +kernel

theorem box19941_15_gram0_run : box19941_15_start.bind (run row19941Orientation.signs 14 0x21303210215332102153213032102153213032102153753121303210) = box19941_15_gram0_run0 :=
  box19941_15_gram0_run0_eq

def box19941_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram0_run0 0 0 1 11 (114215972943548) false).map Grid.toRows)
def box19941_15_gram0_left : Option (Grid 12) := box19941_15_gram0_leftRows.map Grid.ofRows
theorem box19941_15_gram0_left_eq : splitChild? row19941Orientation.signs box19941_15_gram0_run0 0 0 1 11 (114215972943548) false = box19941_15_gram0_left := by decide +kernel

def box19941_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram0_run0 0 0 1 11 (114215972943548) true).map Grid.toRows)
def box19941_15_gram0_right : Option (Grid 12) := box19941_15_gram0_rightRows.map Grid.ofRows
theorem box19941_15_gram0_right_eq : splitChild? row19941Orientation.signs box19941_15_gram0_run0 0 0 1 11 (114215972943548) true = box19941_15_gram0_right := by decide +kernel

def box19941_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram0_left.bind (run row19941Orientation.signs 25 0x6571632082302130612042103210615321536052753270326032502121303210215321303210215321303210215321303210))).map Grid.toRows)
def box19941_15_gram1_run0 : Option (Grid 12) := box19941_15_gram1_run0Rows.map Grid.ofRows
theorem box19941_15_gram1_run0_eq : (box19941_15_gram0_left.bind (run row19941Orientation.signs 25 0x6571632082302130612042103210615321536052753270326032502121303210215321303210215321303210215321303210)) = box19941_15_gram1_run0 := by decide +kernel

theorem box19941_15_gram1_run : box19941_15_gram0_left.bind (run row19941Orientation.signs 25 0x6571632082302130612042103210615321536052753270326032502121303210215321303210215321303210215321303210) = box19941_15_gram1_run0 :=
  box19941_15_gram1_run0_eq

def box19941_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram1_run0 0 0 3 11 (-114215972943548) false).map Grid.toRows)
def box19941_15_gram1_left : Option (Grid 12) := box19941_15_gram1_leftRows.map Grid.ofRows
theorem box19941_15_gram1_left_eq : splitChild? row19941Orientation.signs box19941_15_gram1_run0 0 0 3 11 (-114215972943548) false = box19941_15_gram1_left := by decide +kernel

def box19941_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram1_run0 0 0 3 11 (-114215972943548) true).map Grid.toRows)
def box19941_15_gram1_right : Option (Grid 12) := box19941_15_gram1_rightRows.map Grid.ofRows
theorem box19941_15_gram1_right_eq : splitChild? row19941Orientation.signs box19941_15_gram1_run0 0 0 3 11 (-114215972943548) true = box19941_15_gram1_right := by decide +kernel

def box19941_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_15_gram2_run0 : Option (Grid 12) := box19941_15_gram2_run0Rows.map Grid.ofRows
theorem box19941_15_gram2_run0_eq : (box19941_15_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_15_gram2_run0 := by decide +kernel

theorem box19941_15_gram2_run : box19941_15_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_15_gram2_run0 :=
  box19941_15_gram2_run0_eq

def box19941_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram2_run0 0 0 4 11 (114215972943548) false).map Grid.toRows)
def box19941_15_gram2_left : Option (Grid 12) := box19941_15_gram2_leftRows.map Grid.ofRows
theorem box19941_15_gram2_left_eq : splitChild? row19941Orientation.signs box19941_15_gram2_run0 0 0 4 11 (114215972943548) false = box19941_15_gram2_left := by decide +kernel

def box19941_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram2_run0 0 0 4 11 (114215972943548) true).map Grid.toRows)
def box19941_15_gram2_right : Option (Grid 12) := box19941_15_gram2_rightRows.map Grid.ofRows
theorem box19941_15_gram2_right_eq : splitChild? row19941Orientation.signs box19941_15_gram2_run0 0 0 4 11 (114215972943548) true = box19941_15_gram2_right := by decide +kernel

theorem box19941_15_gram3_run : box19941_15_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram2_left

def box19941_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram2_left 0 0 1 11 (67952274218334) false).map Grid.toRows)
def box19941_15_gram3_left : Option (Grid 12) := box19941_15_gram3_leftRows.map Grid.ofRows
theorem box19941_15_gram3_left_eq : splitChild? row19941Orientation.signs box19941_15_gram2_left 0 0 1 11 (67952274218334) false = box19941_15_gram3_left := by decide +kernel

def box19941_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram2_left 0 0 1 11 (67952274218334) true).map Grid.toRows)
def box19941_15_gram3_right : Option (Grid 12) := box19941_15_gram3_rightRows.map Grid.ofRows
theorem box19941_15_gram3_right_eq : splitChild? row19941Orientation.signs box19941_15_gram2_left 0 0 1 11 (67952274218334) true = box19941_15_gram3_right := by decide +kernel

theorem box19941_15_gram4_run : box19941_15_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram3_left

def box19941_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram3_left 0 0 3 11 (-160479671668762) false).map Grid.toRows)
def box19941_15_gram4_left : Option (Grid 12) := box19941_15_gram4_leftRows.map Grid.ofRows
theorem box19941_15_gram4_left_eq : splitChild? row19941Orientation.signs box19941_15_gram3_left 0 0 3 11 (-160479671668762) false = box19941_15_gram4_left := by decide +kernel

def box19941_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram3_left 0 0 3 11 (-160479671668762) true).map Grid.toRows)
def box19941_15_gram4_right : Option (Grid 12) := box19941_15_gram4_rightRows.map Grid.ofRows
theorem box19941_15_gram4_right_eq : splitChild? row19941Orientation.signs box19941_15_gram3_left 0 0 3 11 (-160479671668762) true = box19941_15_gram4_right := by decide +kernel

theorem box19941_15_gram10_run : box19941_15_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram4_right

def box19941_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram4_right 0 0 4 11 (67952274218334) false).map Grid.toRows)
def box19941_15_gram10_left : Option (Grid 12) := box19941_15_gram10_leftRows.map Grid.ofRows
theorem box19941_15_gram10_left_eq : splitChild? row19941Orientation.signs box19941_15_gram4_right 0 0 4 11 (67952274218334) false = box19941_15_gram10_left := by decide +kernel

def box19941_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram4_right 0 0 4 11 (67952274218334) true).map Grid.toRows)
def box19941_15_gram10_right : Option (Grid 12) := box19941_15_gram10_rightRows.map Grid.ofRows
theorem box19941_15_gram10_right_eq : splitChild? row19941Orientation.signs box19941_15_gram4_right 0 0 4 11 (67952274218334) true = box19941_15_gram10_right := by decide +kernel

theorem box19941_15_gram11_run : box19941_15_gram10_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram10_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram10_left

def box19941_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram10_left 0 0 1 11 (44820424855727) false).map Grid.toRows)
def box19941_15_gram11_left : Option (Grid 12) := box19941_15_gram11_leftRows.map Grid.ofRows
theorem box19941_15_gram11_left_eq : splitChild? row19941Orientation.signs box19941_15_gram10_left 0 0 1 11 (44820424855727) false = box19941_15_gram11_left := by decide +kernel

def box19941_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram10_left 0 0 1 11 (44820424855727) true).map Grid.toRows)
def box19941_15_gram11_right : Option (Grid 12) := box19941_15_gram11_rightRows.map Grid.ofRows
theorem box19941_15_gram11_right_eq : splitChild? row19941Orientation.signs box19941_15_gram10_left 0 0 1 11 (44820424855727) true = box19941_15_gram11_right := by decide +kernel

theorem box19941_15_gram37_run : box19941_15_gram11_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram11_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram11_right

def box19941_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram11_right 0 0 3 11 (-137347822306155) false).map Grid.toRows)
def box19941_15_gram37_left : Option (Grid 12) := box19941_15_gram37_leftRows.map Grid.ofRows
theorem box19941_15_gram37_left_eq : splitChild? row19941Orientation.signs box19941_15_gram11_right 0 0 3 11 (-137347822306155) false = box19941_15_gram37_left := by decide +kernel

def box19941_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram11_right 0 0 3 11 (-137347822306155) true).map Grid.toRows)
def box19941_15_gram37_right : Option (Grid 12) := box19941_15_gram37_rightRows.map Grid.ofRows
theorem box19941_15_gram37_right_eq : splitChild? row19941Orientation.signs box19941_15_gram11_right 0 0 3 11 (-137347822306155) true = box19941_15_gram37_right := by decide +kernel

def box19941_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
def box19941_15_gram137_run0 : Option (Grid 12) := box19941_15_gram137_run0Rows.map Grid.ofRows
theorem box19941_15_gram137_run0_eq : (box19941_15_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_15_gram137_run0 := by decide +kernel

theorem box19941_15_gram137_run : box19941_15_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_15_gram137_run0 :=
  box19941_15_gram137_run0_eq

def box19941_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram137_run0 0 0 4 11 (114215972943548) false).map Grid.toRows)
def box19941_15_gram137_left : Option (Grid 12) := box19941_15_gram137_leftRows.map Grid.ofRows
theorem box19941_15_gram137_left_eq : splitChild? row19941Orientation.signs box19941_15_gram137_run0 0 0 4 11 (114215972943548) false = box19941_15_gram137_left := by decide +kernel

def box19941_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram137_run0 0 0 4 11 (114215972943548) true).map Grid.toRows)
def box19941_15_gram137_right : Option (Grid 12) := box19941_15_gram137_rightRows.map Grid.ofRows
theorem box19941_15_gram137_right_eq : splitChild? row19941Orientation.signs box19941_15_gram137_run0 0 0 4 11 (114215972943548) true = box19941_15_gram137_right := by decide +kernel

def box19941_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram0_right.bind (run row19941Orientation.signs 28 0x65716320612060527532603250212130321072536153215321306320321021532130321021532130321021536052b351b251502121303210))).map Grid.toRows)
def box19941_15_gram224_run0 : Option (Grid 12) := box19941_15_gram224_run0Rows.map Grid.ofRows
theorem box19941_15_gram224_run0_eq : (box19941_15_gram0_right.bind (run row19941Orientation.signs 28 0x65716320612060527532603250212130321072536153215321306320321021532130321021532130321021536052b351b251502121303210)) = box19941_15_gram224_run0 := by decide +kernel

theorem box19941_15_gram224_run : box19941_15_gram0_right.bind (run row19941Orientation.signs 28 0x65716320612060527532603250212130321072536153215321306320321021532130321021532130321021536052b351b251502121303210) = box19941_15_gram224_run0 :=
  box19941_15_gram224_run0_eq

def box19941_15_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram224_run0 0 0 4 11 (114215972943548) false).map Grid.toRows)
def box19941_15_gram224_left : Option (Grid 12) := box19941_15_gram224_leftRows.map Grid.ofRows
theorem box19941_15_gram224_left_eq : splitChild? row19941Orientation.signs box19941_15_gram224_run0 0 0 4 11 (114215972943548) false = box19941_15_gram224_left := by decide +kernel

def box19941_15_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram224_run0 0 0 4 11 (114215972943548) true).map Grid.toRows)
def box19941_15_gram224_right : Option (Grid 12) := box19941_15_gram224_rightRows.map Grid.ofRows
theorem box19941_15_gram224_right_eq : splitChild? row19941Orientation.signs box19941_15_gram224_run0 0 0 4 11 (114215972943548) true = box19941_15_gram224_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
