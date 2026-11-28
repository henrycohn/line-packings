module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5620 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5620_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5620Pattern row5620Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box5620_15_start : Option (Grid 12) := box5620_15_startRows.map Grid.ofRows
theorem box5620_15_start_eq : (some (angleStart row5620Pattern row5620Cuts (209329421742506, 209698857649439))) = box5620_15_start := by decide +kernel

def box5620_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_start.bind (run row5620Orientation.signs 5 0xa2956592326121303210))).map Grid.toRows)
def box5620_15_gram0_run0 : Option (Grid 12) := box5620_15_gram0_run0Rows.map Grid.ofRows
theorem box5620_15_gram0_run0_eq : (box5620_15_start.bind (run row5620Orientation.signs 5 0xa2956592326121303210)) = box5620_15_gram0_run0 := by decide +kernel

theorem box5620_15_gram0_run : box5620_15_start.bind (run row5620Orientation.signs 5 0xa2956592326121303210) = box5620_15_gram0_run0 :=
  box5620_15_gram0_run0_eq

def box5620_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram0_run0 0 0 7 9 (-119787614801521) false).map Grid.toRows)
def box5620_15_gram0_left : Option (Grid 12) := box5620_15_gram0_leftRows.map Grid.ofRows
theorem box5620_15_gram0_left_eq : splitChild? row5620Orientation.signs box5620_15_gram0_run0 0 0 7 9 (-119787614801521) false = box5620_15_gram0_left := by decide +kernel

def box5620_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram0_run0 0 0 7 9 (-119787614801521) true).map Grid.toRows)
def box5620_15_gram0_right : Option (Grid 12) := box5620_15_gram0_rightRows.map Grid.ofRows
theorem box5620_15_gram0_right_eq : splitChild? row5620Orientation.signs box5620_15_gram0_run0 0 0 7 9 (-119787614801521) true = box5620_15_gram0_right := by decide +kernel

def box5620_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram0_left.bind (run row5620Orientation.signs 8 0x3210916260322130321032612130321032612130321032612130326121303210))).map Grid.toRows)
def box5620_15_gram1_run0 : Option (Grid 12) := box5620_15_gram1_run0Rows.map Grid.ofRows
theorem box5620_15_gram1_run0_eq : (box5620_15_gram0_left.bind (run row5620Orientation.signs 8 0x3210916260322130321032612130321032612130321032612130326121303210)) = box5620_15_gram1_run0 := by decide +kernel

def box5620_15_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram1_run0.bind (run row5620Orientation.signs 8 0x32109162603221303210326121303210))).map Grid.toRows)
def box5620_15_gram1_run8 : Option (Grid 12) := box5620_15_gram1_run8Rows.map Grid.ofRows
theorem box5620_15_gram1_run8_eq : (box5620_15_gram1_run0.bind (run row5620Orientation.signs 8 0x32109162603221303210326121303210)) = box5620_15_gram1_run8 := by decide +kernel

theorem box5620_15_gram1_run : box5620_15_gram0_left.bind (run row5620Orientation.signs 16 0x3210916260322130321032612130321032612130321032612130326121303210) = box5620_15_gram1_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x3210916260322130321032612130321032612130321032612130326121303210 box5620_15_gram1_run0_eq (box5620_15_gram1_run8_eq)

def box5620_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram1_run8 0 0 1 9 (109629557595389) false).map Grid.toRows)
def box5620_15_gram1_left : Option (Grid 12) := box5620_15_gram1_leftRows.map Grid.ofRows
theorem box5620_15_gram1_left_eq : splitChild? row5620Orientation.signs box5620_15_gram1_run8 0 0 1 9 (109629557595389) false = box5620_15_gram1_left := by decide +kernel

def box5620_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram1_run8 0 0 1 9 (109629557595389) true).map Grid.toRows)
def box5620_15_gram1_right : Option (Grid 12) := box5620_15_gram1_rightRows.map Grid.ofRows
theorem box5620_15_gram1_right_eq : splitChild? row5620Orientation.signs box5620_15_gram1_run8 0 0 1 9 (109629557595389) true = box5620_15_gram1_right := by decide +kernel

theorem box5620_15_gram2_run : box5620_15_gram1_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram1_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram1_left

def box5620_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram1_left 0 0 3 9 (-130443187753286) false).map Grid.toRows)
def box5620_15_gram2_left : Option (Grid 12) := box5620_15_gram2_leftRows.map Grid.ofRows
theorem box5620_15_gram2_left_eq : splitChild? row5620Orientation.signs box5620_15_gram1_left 0 0 3 9 (-130443187753286) false = box5620_15_gram2_left := by decide +kernel

def box5620_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram1_left 0 0 3 9 (-130443187753286) true).map Grid.toRows)
def box5620_15_gram2_right : Option (Grid 12) := box5620_15_gram2_rightRows.map Grid.ofRows
theorem box5620_15_gram2_right_eq : splitChild? row5620Orientation.signs box5620_15_gram1_left 0 0 3 9 (-130443187753286) true = box5620_15_gram2_right := by decide +kernel

def box5620_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
def box5620_15_gram3_run0 : Option (Grid 12) := box5620_15_gram3_run0Rows.map Grid.ofRows
theorem box5620_15_gram3_run0_eq : (box5620_15_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_15_gram3_run0 := by decide +kernel

theorem box5620_15_gram3_run : box5620_15_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_15_gram3_run0 :=
  box5620_15_gram3_run0_eq

def box5620_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram3_run0 0 0 7 9 (-164743236225480) false).map Grid.toRows)
def box5620_15_gram3_left : Option (Grid 12) := box5620_15_gram3_leftRows.map Grid.ofRows
theorem box5620_15_gram3_left_eq : splitChild? row5620Orientation.signs box5620_15_gram3_run0 0 0 7 9 (-164743236225480) false = box5620_15_gram3_left := by decide +kernel

def box5620_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram3_run0 0 0 7 9 (-164743236225480) true).map Grid.toRows)
def box5620_15_gram3_right : Option (Grid 12) := box5620_15_gram3_rightRows.map Grid.ofRows
theorem box5620_15_gram3_right_eq : splitChild? row5620Orientation.signs box5620_15_gram3_run0 0 0 7 9 (-164743236225480) true = box5620_15_gram3_right := by decide +kernel

theorem box5620_15_gram4_run : box5620_15_gram3_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram3_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram3_left

def box5620_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram3_left 0 0 1 9 (69752964774495) false).map Grid.toRows)
def box5620_15_gram4_left : Option (Grid 12) := box5620_15_gram4_leftRows.map Grid.ofRows
theorem box5620_15_gram4_left_eq : splitChild? row5620Orientation.signs box5620_15_gram3_left 0 0 1 9 (69752964774495) false = box5620_15_gram4_left := by decide +kernel

def box5620_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram3_left 0 0 1 9 (69752964774495) true).map Grid.toRows)
def box5620_15_gram4_right : Option (Grid 12) := box5620_15_gram4_rightRows.map Grid.ofRows
theorem box5620_15_gram4_right_eq : splitChild? row5620Orientation.signs box5620_15_gram3_left 0 0 1 9 (69752964774495) true = box5620_15_gram4_right := by decide +kernel

theorem box5620_15_gram5_run : box5620_15_gram4_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram4_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram4_left

def box5620_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram4_left 0 0 3 9 (-170071022701363) false).map Grid.toRows)
def box5620_15_gram5_left : Option (Grid 12) := box5620_15_gram5_leftRows.map Grid.ofRows
theorem box5620_15_gram5_left_eq : splitChild? row5620Orientation.signs box5620_15_gram4_left 0 0 3 9 (-170071022701363) false = box5620_15_gram5_left := by decide +kernel

def box5620_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram4_left 0 0 3 9 (-170071022701363) true).map Grid.toRows)
def box5620_15_gram5_right : Option (Grid 12) := box5620_15_gram5_rightRows.map Grid.ofRows
theorem box5620_15_gram5_right_eq : splitChild? row5620Orientation.signs box5620_15_gram4_left 0 0 3 9 (-170071022701363) true = box5620_15_gram5_right := by decide +kernel

def box5620_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693))).map Grid.toRows)
def box5620_15_gram7_run0 : Option (Grid 12) := box5620_15_gram7_run0Rows.map Grid.ofRows
theorem box5620_15_gram7_run0_eq : (box5620_15_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693)) = box5620_15_gram7_run0 := by decide +kernel

theorem box5620_15_gram7_run : box5620_15_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693) = box5620_15_gram7_run0 :=
  box5620_15_gram7_run0_eq

def box5620_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram7_run0 0 0 7 9 (-187221046937460) false).map Grid.toRows)
def box5620_15_gram7_left : Option (Grid 12) := box5620_15_gram7_leftRows.map Grid.ofRows
theorem box5620_15_gram7_left_eq : splitChild? row5620Orientation.signs box5620_15_gram7_run0 0 0 7 9 (-187221046937460) false = box5620_15_gram7_left := by decide +kernel

def box5620_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram7_run0 0 0 7 9 (-187221046937460) true).map Grid.toRows)
def box5620_15_gram7_right : Option (Grid 12) := box5620_15_gram7_rightRows.map Grid.ofRows
theorem box5620_15_gram7_right_eq : splitChild? row5620Orientation.signs box5620_15_gram7_run0 0 0 7 9 (-187221046937460) true = box5620_15_gram7_right := by decide +kernel

def box5620_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram3_right.bind (run row5620Orientation.signs 1 0x7263))).map Grid.toRows)
def box5620_15_gram51_run0 : Option (Grid 12) := box5620_15_gram51_run0Rows.map Grid.ofRows
theorem box5620_15_gram51_run0_eq : (box5620_15_gram3_right.bind (run row5620Orientation.signs 1 0x7263)) = box5620_15_gram51_run0 := by decide +kernel

theorem box5620_15_gram51_run : box5620_15_gram3_right.bind (run row5620Orientation.signs 1 0x7263) = box5620_15_gram51_run0 :=
  box5620_15_gram51_run0_eq

def box5620_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram51_run0 0 0 1 9 (69752964774495) false).map Grid.toRows)
def box5620_15_gram51_left : Option (Grid 12) := box5620_15_gram51_leftRows.map Grid.ofRows
theorem box5620_15_gram51_left_eq : splitChild? row5620Orientation.signs box5620_15_gram51_run0 0 0 1 9 (69752964774495) false = box5620_15_gram51_left := by decide +kernel

def box5620_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram51_run0 0 0 1 9 (69752964774495) true).map Grid.toRows)
def box5620_15_gram51_right : Option (Grid 12) := box5620_15_gram51_rightRows.map Grid.ofRows
theorem box5620_15_gram51_right_eq : splitChild? row5620Orientation.signs box5620_15_gram51_run0 0 0 1 9 (69752964774495) true = box5620_15_gram51_right := by decide +kernel

theorem box5620_15_gram52_run : box5620_15_gram51_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram51_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram51_left

def box5620_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram51_left 0 0 3 9 (-170071022701363) false).map Grid.toRows)
def box5620_15_gram52_left : Option (Grid 12) := box5620_15_gram52_leftRows.map Grid.ofRows
theorem box5620_15_gram52_left_eq : splitChild? row5620Orientation.signs box5620_15_gram51_left 0 0 3 9 (-170071022701363) false = box5620_15_gram52_left := by decide +kernel

def box5620_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram51_left 0 0 3 9 (-170071022701363) true).map Grid.toRows)
def box5620_15_gram52_right : Option (Grid 12) := box5620_15_gram52_rightRows.map Grid.ofRows
theorem box5620_15_gram52_right_eq : splitChild? row5620Orientation.signs box5620_15_gram51_left 0 0 3 9 (-170071022701363) true = box5620_15_gram52_right := by decide +kernel

def box5620_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram52_right.bind (run row5620Orientation.signs 1 0x8396))).map Grid.toRows)
def box5620_15_gram54_run0 : Option (Grid 12) := box5620_15_gram54_run0Rows.map Grid.ofRows
theorem box5620_15_gram54_run0_eq : (box5620_15_gram52_right.bind (run row5620Orientation.signs 1 0x8396)) = box5620_15_gram54_run0 := by decide +kernel

theorem box5620_15_gram54_run : box5620_15_gram52_right.bind (run row5620Orientation.signs 1 0x8396) = box5620_15_gram54_run0 :=
  box5620_15_gram54_run0_eq

def box5620_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram54_run0 0 0 7 9 (-142265425513501) false).map Grid.toRows)
def box5620_15_gram54_left : Option (Grid 12) := box5620_15_gram54_leftRows.map Grid.ofRows
theorem box5620_15_gram54_left_eq : splitChild? row5620Orientation.signs box5620_15_gram54_run0 0 0 7 9 (-142265425513501) false = box5620_15_gram54_left := by decide +kernel

def box5620_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram54_run0 0 0 7 9 (-142265425513501) true).map Grid.toRows)
def box5620_15_gram54_right : Option (Grid 12) := box5620_15_gram54_rightRows.map Grid.ofRows
theorem box5620_15_gram54_right_eq : splitChild? row5620Orientation.signs box5620_15_gram54_run0 0 0 7 9 (-142265425513501) true = box5620_15_gram54_right := by decide +kernel

theorem box5620_15_gram92_run : box5620_15_gram54_right.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram54_right :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram54_right

def box5620_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram54_right 0 0 1 9 (49814668364048) false).map Grid.toRows)
def box5620_15_gram92_left : Option (Grid 12) := box5620_15_gram92_leftRows.map Grid.ofRows
theorem box5620_15_gram92_left_eq : splitChild? row5620Orientation.signs box5620_15_gram54_right 0 0 1 9 (49814668364048) false = box5620_15_gram92_left := by decide +kernel

def box5620_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram54_right 0 0 1 9 (49814668364048) true).map Grid.toRows)
def box5620_15_gram92_right : Option (Grid 12) := box5620_15_gram92_rightRows.map Grid.ofRows
theorem box5620_15_gram92_right_eq : splitChild? row5620Orientation.signs box5620_15_gram54_right 0 0 1 9 (49814668364048) true = box5620_15_gram92_right := by decide +kernel

def box5620_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram0_right.bind (run row5620Orientation.signs 8 0x2130321032612130321091626032326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5620_15_gram134_run0 : Option (Grid 12) := box5620_15_gram134_run0Rows.map Grid.ofRows
theorem box5620_15_gram134_run0_eq : (box5620_15_gram0_right.bind (run row5620Orientation.signs 8 0x2130321032612130321091626032326121303210326121303210326121303210326121303210)) = box5620_15_gram134_run0 := by decide +kernel

def box5620_15_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram134_run0.bind (run row5620Orientation.signs 8 0x21303210326121303210916260323261213032103261))).map Grid.toRows)
def box5620_15_gram134_run8 : Option (Grid 12) := box5620_15_gram134_run8Rows.map Grid.ofRows
theorem box5620_15_gram134_run8_eq : (box5620_15_gram134_run0.bind (run row5620Orientation.signs 8 0x21303210326121303210916260323261213032103261)) = box5620_15_gram134_run8 := by decide +kernel

def box5620_15_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram134_run8.bind (run row5620Orientation.signs 3 0x213032103261))).map Grid.toRows)
def box5620_15_gram134_run16 : Option (Grid 12) := box5620_15_gram134_run16Rows.map Grid.ofRows
theorem box5620_15_gram134_run16_eq : (box5620_15_gram134_run8.bind (run row5620Orientation.signs 3 0x213032103261)) = box5620_15_gram134_run16 := by decide +kernel

theorem box5620_15_gram134_run : box5620_15_gram0_right.bind (run row5620Orientation.signs 19 0x2130321032612130321091626032326121303210326121303210326121303210326121303210) = box5620_15_gram134_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x2130321032612130321091626032326121303210326121303210326121303210326121303210 box5620_15_gram134_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x21303210326121303210916260323261213032103261 box5620_15_gram134_run8_eq (box5620_15_gram134_run16_eq))

def box5620_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram134_run16 0 0 1 9 (109629557595389) false).map Grid.toRows)
def box5620_15_gram134_left : Option (Grid 12) := box5620_15_gram134_leftRows.map Grid.ofRows
theorem box5620_15_gram134_left_eq : splitChild? row5620Orientation.signs box5620_15_gram134_run16 0 0 1 9 (109629557595389) false = box5620_15_gram134_left := by decide +kernel

def box5620_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram134_run16 0 0 1 9 (109629557595389) true).map Grid.toRows)
def box5620_15_gram134_right : Option (Grid 12) := box5620_15_gram134_rightRows.map Grid.ofRows
theorem box5620_15_gram134_right_eq : splitChild? row5620Orientation.signs box5620_15_gram134_run16 0 0 1 9 (109629557595389) true = box5620_15_gram134_right := by decide +kernel

theorem box5620_15_gram135_run : box5620_15_gram134_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram134_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram134_left

def box5620_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram134_left 0 0 3 9 (-130443187753286) false).map Grid.toRows)
def box5620_15_gram135_left : Option (Grid 12) := box5620_15_gram135_leftRows.map Grid.ofRows
theorem box5620_15_gram135_left_eq : splitChild? row5620Orientation.signs box5620_15_gram134_left 0 0 3 9 (-130443187753286) false = box5620_15_gram135_left := by decide +kernel

def box5620_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram134_left 0 0 3 9 (-130443187753286) true).map Grid.toRows)
def box5620_15_gram135_right : Option (Grid 12) := box5620_15_gram135_rightRows.map Grid.ofRows
theorem box5620_15_gram135_right_eq : splitChild? row5620Orientation.signs box5620_15_gram134_left 0 0 3 9 (-130443187753286) true = box5620_15_gram135_right := by decide +kernel

def box5620_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram135_left.bind (run row5620Orientation.signs 2 0x72639843))).map Grid.toRows)
def box5620_15_gram136_run0 : Option (Grid 12) := box5620_15_gram136_run0Rows.map Grid.ofRows
theorem box5620_15_gram136_run0_eq : (box5620_15_gram135_left.bind (run row5620Orientation.signs 2 0x72639843)) = box5620_15_gram136_run0 := by decide +kernel

theorem box5620_15_gram136_run : box5620_15_gram135_left.bind (run row5620Orientation.signs 2 0x72639843) = box5620_15_gram136_run0 :=
  box5620_15_gram136_run0_eq

def box5620_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram136_run0 0 0 7 9 (-74831993377562) false).map Grid.toRows)
def box5620_15_gram136_left : Option (Grid 12) := box5620_15_gram136_leftRows.map Grid.ofRows
theorem box5620_15_gram136_left_eq : splitChild? row5620Orientation.signs box5620_15_gram136_run0 0 0 7 9 (-74831993377562) false = box5620_15_gram136_left := by decide +kernel

def box5620_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram136_run0 0 0 7 9 (-74831993377562) true).map Grid.toRows)
def box5620_15_gram136_right : Option (Grid 12) := box5620_15_gram136_rightRows.map Grid.ofRows
theorem box5620_15_gram136_right_eq : splitChild? row5620Orientation.signs box5620_15_gram136_run0 0 0 7 9 (-74831993377562) true = box5620_15_gram136_right := by decide +kernel

theorem box5620_15_gram137_run : box5620_15_gram136_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram136_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram136_left

def box5620_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram136_left 0 0 3 9 (-170071022701363) false).map Grid.toRows)
def box5620_15_gram137_left : Option (Grid 12) := box5620_15_gram137_leftRows.map Grid.ofRows
theorem box5620_15_gram137_left_eq : splitChild? row5620Orientation.signs box5620_15_gram136_left 0 0 3 9 (-170071022701363) false = box5620_15_gram137_left := by decide +kernel

def box5620_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram136_left 0 0 3 9 (-170071022701363) true).map Grid.toRows)
def box5620_15_gram137_right : Option (Grid 12) := box5620_15_gram137_rightRows.map Grid.ofRows
theorem box5620_15_gram137_right_eq : splitChild? row5620Orientation.signs box5620_15_gram136_left 0 0 3 9 (-170071022701363) true = box5620_15_gram137_right := by decide +kernel

def box5620_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram137_right.bind (run row5620Orientation.signs 5 0x71638396769391739063))).map Grid.toRows)
def box5620_15_gram139_run0 : Option (Grid 12) := box5620_15_gram139_run0Rows.map Grid.ofRows
theorem box5620_15_gram139_run0_eq : (box5620_15_gram137_right.bind (run row5620Orientation.signs 5 0x71638396769391739063)) = box5620_15_gram139_run0 := by decide +kernel

theorem box5620_15_gram139_run : box5620_15_gram137_right.bind (run row5620Orientation.signs 5 0x71638396769391739063) = box5620_15_gram139_run0 :=
  box5620_15_gram139_run0_eq

def box5620_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram139_run0 0 0 1 9 (61360076819693) false).map Grid.toRows)
def box5620_15_gram139_left : Option (Grid 12) := box5620_15_gram139_leftRows.map Grid.ofRows
theorem box5620_15_gram139_left_eq : splitChild? row5620Orientation.signs box5620_15_gram139_run0 0 0 1 9 (61360076819693) false = box5620_15_gram139_left := by decide +kernel

def box5620_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram139_run0 0 0 1 9 (61360076819693) true).map Grid.toRows)
def box5620_15_gram139_right : Option (Grid 12) := box5620_15_gram139_rightRows.map Grid.ofRows
theorem box5620_15_gram139_right_eq : splitChild? row5620Orientation.signs box5620_15_gram139_run0 0 0 1 9 (61360076819693) true = box5620_15_gram139_right := by decide +kernel

def box5620_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram139_left.bind (run row5620Orientation.signs 2 0x40314391))).map Grid.toRows)
def box5620_15_gram140_run0 : Option (Grid 12) := box5620_15_gram140_run0Rows.map Grid.ofRows
theorem box5620_15_gram140_run0_eq : (box5620_15_gram139_left.bind (run row5620Orientation.signs 2 0x40314391)) = box5620_15_gram140_run0 := by decide +kernel

theorem box5620_15_gram140_run : box5620_15_gram139_left.bind (run row5620Orientation.signs 2 0x40314391) = box5620_15_gram140_run0 :=
  box5620_15_gram140_run0_eq

def box5620_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram140_run0 0 0 7 9 (-97309804089542) false).map Grid.toRows)
def box5620_15_gram140_left : Option (Grid 12) := box5620_15_gram140_leftRows.map Grid.ofRows
theorem box5620_15_gram140_left_eq : splitChild? row5620Orientation.signs box5620_15_gram140_run0 0 0 7 9 (-97309804089542) false = box5620_15_gram140_left := by decide +kernel

def box5620_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram140_run0 0 0 7 9 (-97309804089542) true).map Grid.toRows)
def box5620_15_gram140_right : Option (Grid 12) := box5620_15_gram140_rightRows.map Grid.ofRows
theorem box5620_15_gram140_right_eq : splitChild? row5620Orientation.signs box5620_15_gram140_run0 0 0 7 9 (-97309804089542) true = box5620_15_gram140_right := by decide +kernel

theorem box5620_15_gram141_run : box5620_15_gram140_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram140_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram140_left

def box5620_15_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram140_left 0 0 3 9 (-150257105227325) false).map Grid.toRows)
def box5620_15_gram141_left : Option (Grid 12) := box5620_15_gram141_leftRows.map Grid.ofRows
theorem box5620_15_gram141_left_eq : splitChild? row5620Orientation.signs box5620_15_gram140_left 0 0 3 9 (-150257105227325) false = box5620_15_gram141_left := by decide +kernel

def box5620_15_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram140_left 0 0 3 9 (-150257105227325) true).map Grid.toRows)
def box5620_15_gram141_right : Option (Grid 12) := box5620_15_gram141_rightRows.map Grid.ofRows
theorem box5620_15_gram141_right_eq : splitChild? row5620Orientation.signs box5620_15_gram140_left 0 0 3 9 (-150257105227325) true = box5620_15_gram141_right := by decide +kernel

def box5620_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram136_right.bind (run row5620Orientation.signs 3 0x937676939073))).map Grid.toRows)
def box5620_15_gram200_run0 : Option (Grid 12) := box5620_15_gram200_run0Rows.map Grid.ofRows
theorem box5620_15_gram200_run0_eq : (box5620_15_gram136_right.bind (run row5620Orientation.signs 3 0x937676939073)) = box5620_15_gram200_run0 := by decide +kernel

theorem box5620_15_gram200_run : box5620_15_gram136_right.bind (run row5620Orientation.signs 3 0x937676939073) = box5620_15_gram200_run0 :=
  box5620_15_gram200_run0_eq

def box5620_15_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram200_run0 0 0 1 9 (69752964774495) false).map Grid.toRows)
def box5620_15_gram200_left : Option (Grid 12) := box5620_15_gram200_leftRows.map Grid.ofRows
theorem box5620_15_gram200_left_eq : splitChild? row5620Orientation.signs box5620_15_gram200_run0 0 0 1 9 (69752964774495) false = box5620_15_gram200_left := by decide +kernel

def box5620_15_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram200_run0 0 0 1 9 (69752964774495) true).map Grid.toRows)
def box5620_15_gram200_right : Option (Grid 12) := box5620_15_gram200_rightRows.map Grid.ofRows
theorem box5620_15_gram200_right_eq : splitChild? row5620Orientation.signs box5620_15_gram200_run0 0 0 1 9 (69752964774495) true = box5620_15_gram200_right := by decide +kernel

theorem box5620_15_gram201_run : box5620_15_gram200_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram200_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram200_left

def box5620_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram200_left 0 0 3 9 (-163975943998938) false).map Grid.toRows)
def box5620_15_gram201_left : Option (Grid 12) := box5620_15_gram201_leftRows.map Grid.ofRows
theorem box5620_15_gram201_left_eq : splitChild? row5620Orientation.signs box5620_15_gram200_left 0 0 3 9 (-163975943998938) false = box5620_15_gram201_left := by decide +kernel

def box5620_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram200_left 0 0 3 9 (-163975943998938) true).map Grid.toRows)
def box5620_15_gram201_right : Option (Grid 12) := box5620_15_gram201_rightRows.map Grid.ofRows
theorem box5620_15_gram201_right_eq : splitChild? row5620Orientation.signs box5620_15_gram200_left 0 0 3 9 (-163975943998938) true = box5620_15_gram201_right := by decide +kernel

def box5620_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram201_right.bind (run row5620Orientation.signs 3 0x839676939063))).map Grid.toRows)
def box5620_15_gram203_run0 : Option (Grid 12) := box5620_15_gram203_run0Rows.map Grid.ofRows
theorem box5620_15_gram203_run0_eq : (box5620_15_gram201_right.bind (run row5620Orientation.signs 3 0x839676939063)) = box5620_15_gram203_run0 := by decide +kernel

theorem box5620_15_gram203_run : box5620_15_gram201_right.bind (run row5620Orientation.signs 3 0x839676939063) = box5620_15_gram203_run0 :=
  box5620_15_gram203_run0_eq

def box5620_15_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram203_run0 0 0 7 9 (-52354182665582) false).map Grid.toRows)
def box5620_15_gram203_left : Option (Grid 12) := box5620_15_gram203_leftRows.map Grid.ofRows
theorem box5620_15_gram203_left_eq : splitChild? row5620Orientation.signs box5620_15_gram203_run0 0 0 7 9 (-52354182665582) false = box5620_15_gram203_left := by decide +kernel

def box5620_15_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram203_run0 0 0 7 9 (-52354182665582) true).map Grid.toRows)
def box5620_15_gram203_right : Option (Grid 12) := box5620_15_gram203_rightRows.map Grid.ofRows
theorem box5620_15_gram203_right_eq : splitChild? row5620Orientation.signs box5620_15_gram203_run0 0 0 7 9 (-52354182665582) true = box5620_15_gram203_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
