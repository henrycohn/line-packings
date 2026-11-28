module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5620 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5620_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5620Pattern row5620Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box5620_10_start : Option (Grid 12) := box5620_10_startRows.map Grid.ofRows
theorem box5620_10_start_eq : (some (angleStart row5620Pattern row5620Cuts (207482242207841, 207851678114774))) = box5620_10_start := by decide +kernel

def box5620_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_start.bind (run row5620Orientation.signs 8 0x32612130321072a5a295326121303210326121303210659221303210))).map Grid.toRows)
def box5620_10_gram0_run0 : Option (Grid 12) := box5620_10_gram0_run0Rows.map Grid.ofRows
theorem box5620_10_gram0_run0_eq : (box5620_10_start.bind (run row5620Orientation.signs 8 0x32612130321072a5a295326121303210326121303210659221303210)) = box5620_10_gram0_run0 := by decide +kernel

def box5620_10_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram0_run0.bind (run row5620Orientation.signs 6 0x32612130321072a5a2953261))).map Grid.toRows)
def box5620_10_gram0_run8 : Option (Grid 12) := box5620_10_gram0_run8Rows.map Grid.ofRows
theorem box5620_10_gram0_run8_eq : (box5620_10_gram0_run0.bind (run row5620Orientation.signs 6 0x32612130321072a5a2953261)) = box5620_10_gram0_run8 := by decide +kernel

theorem box5620_10_gram0_run : box5620_10_start.bind (run row5620Orientation.signs 14 0x32612130321072a5a295326121303210326121303210659221303210) = box5620_10_gram0_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x32612130321072a5a295326121303210326121303210659221303210 box5620_10_gram0_run0_eq (box5620_10_gram0_run8_eq)

def box5620_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram0_run8 0 0 7 9 (-116128698489512) false).map Grid.toRows)
def box5620_10_gram0_left : Option (Grid 12) := box5620_10_gram0_leftRows.map Grid.ofRows
theorem box5620_10_gram0_left_eq : splitChild? row5620Orientation.signs box5620_10_gram0_run8 0 0 7 9 (-116128698489512) false = box5620_10_gram0_left := by decide +kernel

def box5620_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram0_run8 0 0 7 9 (-116128698489512) true).map Grid.toRows)
def box5620_10_gram0_right : Option (Grid 12) := box5620_10_gram0_rightRows.map Grid.ofRows
theorem box5620_10_gram0_right_eq : splitChild? row5620Orientation.signs box5620_10_gram0_run8 0 0 7 9 (-116128698489512) true = box5620_10_gram0_right := by decide +kernel

def box5620_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram0_left.bind (run row5620Orientation.signs 8 0x60323210213032108263326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5620_10_gram1_run0 : Option (Grid 12) := box5620_10_gram1_run0Rows.map Grid.ofRows
theorem box5620_10_gram1_run0_eq : (box5620_10_gram0_left.bind (run row5620Orientation.signs 8 0x60323210213032108263326121303210326121303210326121303210326121303210)) = box5620_10_gram1_run0 := by decide +kernel

def box5620_10_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram1_run0.bind (run row5620Orientation.signs 8 0x603232102130321082633261213032103261))).map Grid.toRows)
def box5620_10_gram1_run8 : Option (Grid 12) := box5620_10_gram1_run8Rows.map Grid.ofRows
theorem box5620_10_gram1_run8_eq : (box5620_10_gram1_run0.bind (run row5620Orientation.signs 8 0x603232102130321082633261213032103261)) = box5620_10_gram1_run8 := by decide +kernel

def box5620_10_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram1_run8.bind (run row5620Orientation.signs 1 0x6032))).map Grid.toRows)
def box5620_10_gram1_run16 : Option (Grid 12) := box5620_10_gram1_run16Rows.map Grid.ofRows
theorem box5620_10_gram1_run16_eq : (box5620_10_gram1_run8.bind (run row5620Orientation.signs 1 0x6032)) = box5620_10_gram1_run16 := by decide +kernel

theorem box5620_10_gram1_run : box5620_10_gram0_left.bind (run row5620Orientation.signs 17 0x60323210213032108263326121303210326121303210326121303210326121303210) = box5620_10_gram1_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0x60323210213032108263326121303210326121303210326121303210326121303210 box5620_10_gram1_run0_eq (run_from_eq row5620Orientation.signs 8 1 0x603232102130321082633261213032103261 box5620_10_gram1_run8_eq (box5620_10_gram1_run16_eq))

def box5620_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram1_run16 0 0 1 9 (107824673196651) false).map Grid.toRows)
def box5620_10_gram1_left : Option (Grid 12) := box5620_10_gram1_leftRows.map Grid.ofRows
theorem box5620_10_gram1_left_eq : splitChild? row5620Orientation.signs box5620_10_gram1_run16 0 0 1 9 (107824673196651) false = box5620_10_gram1_left := by decide +kernel

def box5620_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram1_run16 0 0 1 9 (107824673196651) true).map Grid.toRows)
def box5620_10_gram1_right : Option (Grid 12) := box5620_10_gram1_rightRows.map Grid.ofRows
theorem box5620_10_gram1_right_eq : splitChild? row5620Orientation.signs box5620_10_gram1_run16 0 0 1 9 (107824673196651) true = box5620_10_gram1_right := by decide +kernel

theorem box5620_10_gram2_run : box5620_10_gram1_left.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram1_left :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram1_left

def box5620_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram1_left 0 0 3 9 (-128934551130644) false).map Grid.toRows)
def box5620_10_gram2_left : Option (Grid 12) := box5620_10_gram2_leftRows.map Grid.ofRows
theorem box5620_10_gram2_left_eq : splitChild? row5620Orientation.signs box5620_10_gram1_left 0 0 3 9 (-128934551130644) false = box5620_10_gram2_left := by decide +kernel

def box5620_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram1_left 0 0 3 9 (-128934551130644) true).map Grid.toRows)
def box5620_10_gram2_right : Option (Grid 12) := box5620_10_gram2_rightRows.map Grid.ofRows
theorem box5620_10_gram2_right_eq : splitChild? row5620Orientation.signs box5620_10_gram1_left 0 0 3 9 (-128934551130644) true = box5620_10_gram2_right := by decide +kernel

def box5620_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
def box5620_10_gram3_run0 : Option (Grid 12) := box5620_10_gram3_run0Rows.map Grid.ofRows
theorem box5620_10_gram3_run0_eq : (box5620_10_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_10_gram3_run0 := by decide +kernel

theorem box5620_10_gram3_run : box5620_10_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_10_gram3_run0 :=
  box5620_10_gram3_run0_eq

def box5620_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram3_run0 0 0 7 9 (-161990188302143) false).map Grid.toRows)
def box5620_10_gram3_left : Option (Grid 12) := box5620_10_gram3_leftRows.map Grid.ofRows
theorem box5620_10_gram3_left_eq : splitChild? row5620Orientation.signs box5620_10_gram3_run0 0 0 7 9 (-161990188302143) false = box5620_10_gram3_left := by decide +kernel

def box5620_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram3_run0 0 0 7 9 (-161990188302143) true).map Grid.toRows)
def box5620_10_gram3_right : Option (Grid 12) := box5620_10_gram3_rightRows.map Grid.ofRows
theorem box5620_10_gram3_right_eq : splitChild? row5620Orientation.signs box5620_10_gram3_run0 0 0 7 9 (-161990188302143) true = box5620_10_gram3_right := by decide +kernel

def box5620_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram3_right.bind (run row5620Orientation.signs 1 0x7263))).map Grid.toRows)
def box5620_10_gram41_run0 : Option (Grid 12) := box5620_10_gram41_run0Rows.map Grid.ofRows
theorem box5620_10_gram41_run0_eq : (box5620_10_gram3_right.bind (run row5620Orientation.signs 1 0x7263)) = box5620_10_gram41_run0 := by decide +kernel

theorem box5620_10_gram41_run : box5620_10_gram3_right.bind (run row5620Orientation.signs 1 0x7263) = box5620_10_gram41_run0 :=
  box5620_10_gram41_run0_eq

def box5620_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram41_run0 0 0 1 9 (66115196030450) false).map Grid.toRows)
def box5620_10_gram41_left : Option (Grid 12) := box5620_10_gram41_leftRows.map Grid.ofRows
theorem box5620_10_gram41_left_eq : splitChild? row5620Orientation.signs box5620_10_gram41_run0 0 0 1 9 (66115196030450) false = box5620_10_gram41_left := by decide +kernel

def box5620_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram41_run0 0 0 1 9 (66115196030450) true).map Grid.toRows)
def box5620_10_gram41_right : Option (Grid 12) := box5620_10_gram41_rightRows.map Grid.ofRows
theorem box5620_10_gram41_right_eq : splitChild? row5620Orientation.signs box5620_10_gram41_run0 0 0 1 9 (66115196030450) true = box5620_10_gram41_right := by decide +kernel

theorem box5620_10_gram42_run : box5620_10_gram41_left.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram41_left :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram41_left

def box5620_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram41_left 0 0 3 9 (-168393114622709) false).map Grid.toRows)
def box5620_10_gram42_left : Option (Grid 12) := box5620_10_gram42_leftRows.map Grid.ofRows
theorem box5620_10_gram42_left_eq : splitChild? row5620Orientation.signs box5620_10_gram41_left 0 0 3 9 (-168393114622709) false = box5620_10_gram42_left := by decide +kernel

def box5620_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram41_left 0 0 3 9 (-168393114622709) true).map Grid.toRows)
def box5620_10_gram42_right : Option (Grid 12) := box5620_10_gram42_rightRows.map Grid.ofRows
theorem box5620_10_gram42_right_eq : splitChild? row5620Orientation.signs box5620_10_gram41_left 0 0 3 9 (-168393114622709) true = box5620_10_gram42_right := by decide +kernel

def box5620_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram42_right.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
def box5620_10_gram50_run0 : Option (Grid 12) := box5620_10_gram50_run0Rows.map Grid.ofRows
theorem box5620_10_gram50_run0_eq : (box5620_10_gram42_right.bind (run row5620Orientation.signs 1 0x9063)) = box5620_10_gram50_run0 := by decide +kernel

theorem box5620_10_gram50_run : box5620_10_gram42_right.bind (run row5620Orientation.signs 1 0x9063) = box5620_10_gram50_run0 :=
  box5620_10_gram50_run0_eq

def box5620_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram50_run0 0 0 7 9 (-139059443395828) false).map Grid.toRows)
def box5620_10_gram50_left : Option (Grid 12) := box5620_10_gram50_leftRows.map Grid.ofRows
theorem box5620_10_gram50_left_eq : splitChild? row5620Orientation.signs box5620_10_gram50_run0 0 0 7 9 (-139059443395828) false = box5620_10_gram50_left := by decide +kernel

def box5620_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram50_run0 0 0 7 9 (-139059443395828) true).map Grid.toRows)
def box5620_10_gram50_right : Option (Grid 12) := box5620_10_gram50_rightRows.map Grid.ofRows
theorem box5620_10_gram50_right_eq : splitChild? row5620Orientation.signs box5620_10_gram50_run0 0 0 7 9 (-139059443395828) true = box5620_10_gram50_right := by decide +kernel

def box5620_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram0_right.bind (run row5620Orientation.signs 8 0x60327230213032103261213032103261213032108263326121303210326121303210))).map Grid.toRows)
def box5620_10_gram90_run0 : Option (Grid 12) := box5620_10_gram90_run0Rows.map Grid.ofRows
theorem box5620_10_gram90_run0_eq : (box5620_10_gram0_right.bind (run row5620Orientation.signs 8 0x60327230213032103261213032103261213032108263326121303210326121303210)) = box5620_10_gram90_run0 := by decide +kernel

def box5620_10_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram90_run0.bind (run row5620Orientation.signs 8 0x603272302130321032612130321032612130))).map Grid.toRows)
def box5620_10_gram90_run8 : Option (Grid 12) := box5620_10_gram90_run8Rows.map Grid.ofRows
theorem box5620_10_gram90_run8_eq : (box5620_10_gram90_run0.bind (run row5620Orientation.signs 8 0x603272302130321032612130321032612130)) = box5620_10_gram90_run8 := by decide +kernel

def box5620_10_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram90_run8.bind (run row5620Orientation.signs 1 0x6032))).map Grid.toRows)
def box5620_10_gram90_run16 : Option (Grid 12) := box5620_10_gram90_run16Rows.map Grid.ofRows
theorem box5620_10_gram90_run16_eq : (box5620_10_gram90_run8.bind (run row5620Orientation.signs 1 0x6032)) = box5620_10_gram90_run16 := by decide +kernel

theorem box5620_10_gram90_run : box5620_10_gram0_right.bind (run row5620Orientation.signs 17 0x60327230213032103261213032103261213032108263326121303210326121303210) = box5620_10_gram90_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0x60327230213032103261213032103261213032108263326121303210326121303210 box5620_10_gram90_run0_eq (run_from_eq row5620Orientation.signs 8 1 0x603272302130321032612130321032612130 box5620_10_gram90_run8_eq (box5620_10_gram90_run16_eq))

def box5620_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram90_run16 0 0 1 9 (107824673196651) false).map Grid.toRows)
def box5620_10_gram90_left : Option (Grid 12) := box5620_10_gram90_leftRows.map Grid.ofRows
theorem box5620_10_gram90_left_eq : splitChild? row5620Orientation.signs box5620_10_gram90_run16 0 0 1 9 (107824673196651) false = box5620_10_gram90_left := by decide +kernel

def box5620_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram90_run16 0 0 1 9 (107824673196651) true).map Grid.toRows)
def box5620_10_gram90_right : Option (Grid 12) := box5620_10_gram90_rightRows.map Grid.ofRows
theorem box5620_10_gram90_right_eq : splitChild? row5620Orientation.signs box5620_10_gram90_run16 0 0 1 9 (107824673196651) true = box5620_10_gram90_right := by decide +kernel

theorem box5620_10_gram91_run : box5620_10_gram90_left.bind (run row5620Orientation.signs 0 0x0) = box5620_10_gram90_left :=
  run_from_zero row5620Orientation.signs 0 box5620_10_gram90_left

def box5620_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram90_left 0 0 3 9 (-128934551130644) false).map Grid.toRows)
def box5620_10_gram91_left : Option (Grid 12) := box5620_10_gram91_leftRows.map Grid.ofRows
theorem box5620_10_gram91_left_eq : splitChild? row5620Orientation.signs box5620_10_gram90_left 0 0 3 9 (-128934551130644) false = box5620_10_gram91_left := by decide +kernel

def box5620_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram90_left 0 0 3 9 (-128934551130644) true).map Grid.toRows)
def box5620_10_gram91_right : Option (Grid 12) := box5620_10_gram91_rightRows.map Grid.ofRows
theorem box5620_10_gram91_right_eq : splitChild? row5620Orientation.signs box5620_10_gram90_left 0 0 3 9 (-128934551130644) true = box5620_10_gram91_right := by decide +kernel

def box5620_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram91_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
def box5620_10_gram92_run0 : Option (Grid 12) := box5620_10_gram92_run0Rows.map Grid.ofRows
theorem box5620_10_gram92_run0_eq : (box5620_10_gram91_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_10_gram92_run0 := by decide +kernel

theorem box5620_10_gram92_run : box5620_10_gram91_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_10_gram92_run0 :=
  box5620_10_gram92_run0_eq

def box5620_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram92_run0 0 0 7 9 (-70267208676881) false).map Grid.toRows)
def box5620_10_gram92_left : Option (Grid 12) := box5620_10_gram92_leftRows.map Grid.ofRows
theorem box5620_10_gram92_left_eq : splitChild? row5620Orientation.signs box5620_10_gram92_run0 0 0 7 9 (-70267208676881) false = box5620_10_gram92_left := by decide +kernel

def box5620_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram92_run0 0 0 7 9 (-70267208676881) true).map Grid.toRows)
def box5620_10_gram92_right : Option (Grid 12) := box5620_10_gram92_rightRows.map Grid.ofRows
theorem box5620_10_gram92_right_eq : splitChild? row5620Orientation.signs box5620_10_gram92_run0 0 0 7 9 (-70267208676881) true = box5620_10_gram92_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
