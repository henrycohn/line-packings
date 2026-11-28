module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5674 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5674_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5674Pattern row5674Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box5674_10_start : Option (Grid 12) := box5674_10_startRows.map Grid.ofRows
theorem box5674_10_start_eq : (some (angleStart row5674Pattern row5674Cuts (207482242207841, 207851678114774))) = box5674_10_start := by decide +kernel

def box5674_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_start.bind (run row5674Orientation.signs 8 0x21303210326121303210326121303210b1636592326121303210))).map Grid.toRows)
def box5674_10_gram0_run0 : Option (Grid 12) := box5674_10_gram0_run0Rows.map Grid.ofRows
theorem box5674_10_gram0_run0_eq : (box5674_10_start.bind (run row5674Orientation.signs 8 0x21303210326121303210326121303210b1636592326121303210)) = box5674_10_gram0_run0 := by decide +kernel

def box5674_10_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram0_run0.bind (run row5674Orientation.signs 5 0x21303210326121303210))).map Grid.toRows)
def box5674_10_gram0_run8 : Option (Grid 12) := box5674_10_gram0_run8Rows.map Grid.ofRows
theorem box5674_10_gram0_run8_eq : (box5674_10_gram0_run0.bind (run row5674Orientation.signs 5 0x21303210326121303210)) = box5674_10_gram0_run8 := by decide +kernel

theorem box5674_10_gram0_run : box5674_10_start.bind (run row5674Orientation.signs 13 0x21303210326121303210326121303210b1636592326121303210) = box5674_10_gram0_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x21303210326121303210326121303210b1636592326121303210 box5674_10_gram0_run0_eq (box5674_10_gram0_run8_eq)

def box5674_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram0_run8 0 0 7 9 (-116128698489512) false).map Grid.toRows)
def box5674_10_gram0_left : Option (Grid 12) := box5674_10_gram0_leftRows.map Grid.ofRows
theorem box5674_10_gram0_left_eq : splitChild? row5674Orientation.signs box5674_10_gram0_run8 0 0 7 9 (-116128698489512) false = box5674_10_gram0_left := by decide +kernel

def box5674_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram0_run8 0 0 7 9 (-116128698489512) true).map Grid.toRows)
def box5674_10_gram0_right : Option (Grid 12) := box5674_10_gram0_rightRows.map Grid.ofRows
theorem box5674_10_gram0_right_eq : splitChild? row5674Orientation.signs box5674_10_gram0_run8 0 0 7 9 (-116128698489512) true = box5674_10_gram0_right := by decide +kernel

def box5674_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram0_left.bind (run row5674Orientation.signs 8 0x603272305320321021303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5674_10_gram1_run0 : Option (Grid 12) := box5674_10_gram1_run0Rows.map Grid.ofRows
theorem box5674_10_gram1_run0_eq : (box5674_10_gram0_left.bind (run row5674Orientation.signs 8 0x603272305320321021303210326121303210326121303210326121303210326121303210)) = box5674_10_gram1_run0 := by decide +kernel

def box5674_10_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram1_run0.bind (run row5674Orientation.signs 8 0x6032723053203210213032103261213032103261))).map Grid.toRows)
def box5674_10_gram1_run8 : Option (Grid 12) := box5674_10_gram1_run8Rows.map Grid.ofRows
theorem box5674_10_gram1_run8_eq : (box5674_10_gram1_run0.bind (run row5674Orientation.signs 8 0x6032723053203210213032103261213032103261)) = box5674_10_gram1_run8 := by decide +kernel

def box5674_10_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram1_run8.bind (run row5674Orientation.signs 2 0x60327230))).map Grid.toRows)
def box5674_10_gram1_run16 : Option (Grid 12) := box5674_10_gram1_run16Rows.map Grid.ofRows
theorem box5674_10_gram1_run16_eq : (box5674_10_gram1_run8.bind (run row5674Orientation.signs 2 0x60327230)) = box5674_10_gram1_run16 := by decide +kernel

theorem box5674_10_gram1_run : box5674_10_gram0_left.bind (run row5674Orientation.signs 18 0x603272305320321021303210326121303210326121303210326121303210326121303210) = box5674_10_gram1_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x603272305320321021303210326121303210326121303210326121303210326121303210 box5674_10_gram1_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x6032723053203210213032103261213032103261 box5674_10_gram1_run8_eq (box5674_10_gram1_run16_eq))

def box5674_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram1_run16 0 0 1 9 (107824673196651) false).map Grid.toRows)
def box5674_10_gram1_left : Option (Grid 12) := box5674_10_gram1_leftRows.map Grid.ofRows
theorem box5674_10_gram1_left_eq : splitChild? row5674Orientation.signs box5674_10_gram1_run16 0 0 1 9 (107824673196651) false = box5674_10_gram1_left := by decide +kernel

def box5674_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram1_run16 0 0 1 9 (107824673196651) true).map Grid.toRows)
def box5674_10_gram1_right : Option (Grid 12) := box5674_10_gram1_rightRows.map Grid.ofRows
theorem box5674_10_gram1_right_eq : splitChild? row5674Orientation.signs box5674_10_gram1_run16 0 0 1 9 (107824673196651) true = box5674_10_gram1_right := by decide +kernel

theorem box5674_10_gram2_run : box5674_10_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram1_left

def box5674_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram1_left 0 0 3 9 (-128934551130644) false).map Grid.toRows)
def box5674_10_gram2_left : Option (Grid 12) := box5674_10_gram2_leftRows.map Grid.ofRows
theorem box5674_10_gram2_left_eq : splitChild? row5674Orientation.signs box5674_10_gram1_left 0 0 3 9 (-128934551130644) false = box5674_10_gram2_left := by decide +kernel

def box5674_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram1_left 0 0 3 9 (-128934551130644) true).map Grid.toRows)
def box5674_10_gram2_right : Option (Grid 12) := box5674_10_gram2_rightRows.map Grid.ofRows
theorem box5674_10_gram2_right_eq : splitChild? row5674Orientation.signs box5674_10_gram1_left 0 0 3 9 (-128934551130644) true = box5674_10_gram2_right := by decide +kernel

theorem box5674_10_gram3_run : box5674_10_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram2_left

def box5674_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram2_left 0 0 7 9 (-161990188302143) false).map Grid.toRows)
def box5674_10_gram3_left : Option (Grid 12) := box5674_10_gram3_leftRows.map Grid.ofRows
theorem box5674_10_gram3_left_eq : splitChild? row5674Orientation.signs box5674_10_gram2_left 0 0 7 9 (-161990188302143) false = box5674_10_gram3_left := by decide +kernel

def box5674_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram2_left 0 0 7 9 (-161990188302143) true).map Grid.toRows)
def box5674_10_gram3_right : Option (Grid 12) := box5674_10_gram3_rightRows.map Grid.ofRows
theorem box5674_10_gram3_right_eq : splitChild? row5674Orientation.signs box5674_10_gram2_left 0 0 7 9 (-161990188302143) true = box5674_10_gram3_right := by decide +kernel

theorem box5674_10_gram19_run : box5674_10_gram3_right.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram3_right :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram3_right

def box5674_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram3_right 0 0 1 9 (66115196030450) false).map Grid.toRows)
def box5674_10_gram19_left : Option (Grid 12) := box5674_10_gram19_leftRows.map Grid.ofRows
theorem box5674_10_gram19_left_eq : splitChild? row5674Orientation.signs box5674_10_gram3_right 0 0 1 9 (66115196030450) false = box5674_10_gram19_left := by decide +kernel

def box5674_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram3_right 0 0 1 9 (66115196030450) true).map Grid.toRows)
def box5674_10_gram19_right : Option (Grid 12) := box5674_10_gram19_rightRows.map Grid.ofRows
theorem box5674_10_gram19_right_eq : splitChild? row5674Orientation.signs box5674_10_gram3_right 0 0 1 9 (66115196030450) true = box5674_10_gram19_right := by decide +kernel

def box5674_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram0_right.bind (run row5674Orientation.signs 8 0x3210b2637230213032106032326121303210326121303210))).map Grid.toRows)
def box5674_10_gram70_run0 : Option (Grid 12) := box5674_10_gram70_run0Rows.map Grid.ofRows
theorem box5674_10_gram70_run0_eq : (box5674_10_gram0_right.bind (run row5674Orientation.signs 8 0x3210b2637230213032106032326121303210326121303210)) = box5674_10_gram70_run0 := by decide +kernel

def box5674_10_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram70_run0.bind (run row5674Orientation.signs 4 0x3210b26372302130))).map Grid.toRows)
def box5674_10_gram70_run8 : Option (Grid 12) := box5674_10_gram70_run8Rows.map Grid.ofRows
theorem box5674_10_gram70_run8_eq : (box5674_10_gram70_run0.bind (run row5674Orientation.signs 4 0x3210b26372302130)) = box5674_10_gram70_run8 := by decide +kernel

theorem box5674_10_gram70_run : box5674_10_gram0_right.bind (run row5674Orientation.signs 12 0x3210b2637230213032106032326121303210326121303210) = box5674_10_gram70_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x3210b2637230213032106032326121303210326121303210 box5674_10_gram70_run0_eq (box5674_10_gram70_run8_eq)

def box5674_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram70_run8 0 0 1 9 (107824673196651) false).map Grid.toRows)
def box5674_10_gram70_left : Option (Grid 12) := box5674_10_gram70_leftRows.map Grid.ofRows
theorem box5674_10_gram70_left_eq : splitChild? row5674Orientation.signs box5674_10_gram70_run8 0 0 1 9 (107824673196651) false = box5674_10_gram70_left := by decide +kernel

def box5674_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram70_run8 0 0 1 9 (107824673196651) true).map Grid.toRows)
def box5674_10_gram70_right : Option (Grid 12) := box5674_10_gram70_rightRows.map Grid.ofRows
theorem box5674_10_gram70_right_eq : splitChild? row5674Orientation.signs box5674_10_gram70_run8 0 0 1 9 (107824673196651) true = box5674_10_gram70_right := by decide +kernel

theorem box5674_10_gram71_run : box5674_10_gram70_left.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram70_left :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram70_left

def box5674_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram70_left 0 0 3 9 (-128934551130644) false).map Grid.toRows)
def box5674_10_gram71_left : Option (Grid 12) := box5674_10_gram71_leftRows.map Grid.ofRows
theorem box5674_10_gram71_left_eq : splitChild? row5674Orientation.signs box5674_10_gram70_left 0 0 3 9 (-128934551130644) false = box5674_10_gram71_left := by decide +kernel

def box5674_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram70_left 0 0 3 9 (-128934551130644) true).map Grid.toRows)
def box5674_10_gram71_right : Option (Grid 12) := box5674_10_gram71_rightRows.map Grid.ofRows
theorem box5674_10_gram71_right_eq : splitChild? row5674Orientation.signs box5674_10_gram70_left 0 0 3 9 (-128934551130644) true = box5674_10_gram71_right := by decide +kernel

def box5674_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram71_left.bind (run row5674Orientation.signs 1 0x9073))).map Grid.toRows)
def box5674_10_gram72_run0 : Option (Grid 12) := box5674_10_gram72_run0Rows.map Grid.ofRows
theorem box5674_10_gram72_run0_eq : (box5674_10_gram71_left.bind (run row5674Orientation.signs 1 0x9073)) = box5674_10_gram72_run0 := by decide +kernel

theorem box5674_10_gram72_run : box5674_10_gram71_left.bind (run row5674Orientation.signs 1 0x9073) = box5674_10_gram72_run0 :=
  box5674_10_gram72_run0_eq

def box5674_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram72_run0 0 0 7 9 (-70267208676881) false).map Grid.toRows)
def box5674_10_gram72_left : Option (Grid 12) := box5674_10_gram72_leftRows.map Grid.ofRows
theorem box5674_10_gram72_left_eq : splitChild? row5674Orientation.signs box5674_10_gram72_run0 0 0 7 9 (-70267208676881) false = box5674_10_gram72_left := by decide +kernel

def box5674_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram72_run0 0 0 7 9 (-70267208676881) true).map Grid.toRows)
def box5674_10_gram72_right : Option (Grid 12) := box5674_10_gram72_rightRows.map Grid.ofRows
theorem box5674_10_gram72_right_eq : splitChild? row5674Orientation.signs box5674_10_gram72_run0 0 0 7 9 (-70267208676881) true = box5674_10_gram72_right := by decide +kernel

theorem box5674_10_gram73_run : box5674_10_gram72_left.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram72_left :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram72_left

def box5674_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram72_left 0 0 1 9 (66115196030450) false).map Grid.toRows)
def box5674_10_gram73_left : Option (Grid 12) := box5674_10_gram73_leftRows.map Grid.ofRows
theorem box5674_10_gram73_left_eq : splitChild? row5674Orientation.signs box5674_10_gram72_left 0 0 1 9 (66115196030450) false = box5674_10_gram73_left := by decide +kernel

def box5674_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram72_left 0 0 1 9 (66115196030450) true).map Grid.toRows)
def box5674_10_gram73_right : Option (Grid 12) := box5674_10_gram73_rightRows.map Grid.ofRows
theorem box5674_10_gram73_right_eq : splitChild? row5674Orientation.signs box5674_10_gram72_left 0 0 1 9 (66115196030450) true = box5674_10_gram73_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
