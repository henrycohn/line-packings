module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5620 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5620_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5620Pattern row5620Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box5620_11_start : Option (Grid 12) := box5620_11_startRows.map Grid.ofRows
theorem box5620_11_start_eq : (some (angleStart row5620Pattern row5620Cuts (207851678114774, 208221114021707))) = box5620_11_start := by decide +kernel

def box5620_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_start.bind (run row5620Orientation.signs 2 0xa2956592))).map Grid.toRows)
def box5620_11_gram0_run0 : Option (Grid 12) := box5620_11_gram0_run0Rows.map Grid.ofRows
theorem box5620_11_gram0_run0_eq : (box5620_11_start.bind (run row5620Orientation.signs 2 0xa2956592)) = box5620_11_gram0_run0 := by decide +kernel

theorem box5620_11_gram0_run : box5620_11_start.bind (run row5620Orientation.signs 2 0xa2956592) = box5620_11_gram0_run0 :=
  box5620_11_gram0_run0_eq

def box5620_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram0_run0 0 0 7 9 (-116858542213403) false).map Grid.toRows)
def box5620_11_gram0_left : Option (Grid 12) := box5620_11_gram0_leftRows.map Grid.ofRows
theorem box5620_11_gram0_left_eq : splitChild? row5620Orientation.signs box5620_11_gram0_run0 0 0 7 9 (-116858542213403) false = box5620_11_gram0_left := by decide +kernel

def box5620_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram0_run0 0 0 7 9 (-116858542213403) true).map Grid.toRows)
def box5620_11_gram0_right : Option (Grid 12) := box5620_11_gram0_rightRows.map Grid.ofRows
theorem box5620_11_gram0_right_eq : splitChild? row5620Orientation.signs box5620_11_gram0_run0 0 0 7 9 (-116858542213403) true = box5620_11_gram0_right := by decide +kernel

def box5620_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram0_left.bind (run row5620Orientation.signs 8 0x32109162213032613210826321303210603232612130321032612130321032612130321032612130))).map Grid.toRows)
def box5620_11_gram1_run0 : Option (Grid 12) := box5620_11_gram1_run0Rows.map Grid.ofRows
theorem box5620_11_gram1_run0_eq : (box5620_11_gram0_left.bind (run row5620Orientation.signs 8 0x32109162213032613210826321303210603232612130321032612130321032612130321032612130)) = box5620_11_gram1_run0 := by decide +kernel

def box5620_11_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram1_run0.bind (run row5620Orientation.signs 8 0x321091622130326132108263213032106032326121303210))).map Grid.toRows)
def box5620_11_gram1_run8 : Option (Grid 12) := box5620_11_gram1_run8Rows.map Grid.ofRows
theorem box5620_11_gram1_run8_eq : (box5620_11_gram1_run0.bind (run row5620Orientation.signs 8 0x321091622130326132108263213032106032326121303210)) = box5620_11_gram1_run8 := by decide +kernel

def box5620_11_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram1_run8.bind (run row5620Orientation.signs 4 0x3210916221303261))).map Grid.toRows)
def box5620_11_gram1_run16 : Option (Grid 12) := box5620_11_gram1_run16Rows.map Grid.ofRows
theorem box5620_11_gram1_run16_eq : (box5620_11_gram1_run8.bind (run row5620Orientation.signs 4 0x3210916221303261)) = box5620_11_gram1_run16 := by decide +kernel

theorem box5620_11_gram1_run : box5620_11_gram0_left.bind (run row5620Orientation.signs 20 0x32109162213032613210826321303210603232612130321032612130321032612130321032612130) = box5620_11_gram1_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x32109162213032613210826321303210603232612130321032612130321032612130321032612130 box5620_11_gram1_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x321091622130326132108263213032106032326121303210 box5620_11_gram1_run8_eq (box5620_11_gram1_run16_eq))

def box5620_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram1_run16 0 0 1 9 (108185756633466) false).map Grid.toRows)
def box5620_11_gram1_left : Option (Grid 12) := box5620_11_gram1_leftRows.map Grid.ofRows
theorem box5620_11_gram1_left_eq : splitChild? row5620Orientation.signs box5620_11_gram1_run16 0 0 1 9 (108185756633466) false = box5620_11_gram1_left := by decide +kernel

def box5620_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram1_run16 0 0 1 9 (108185756633466) true).map Grid.toRows)
def box5620_11_gram1_right : Option (Grid 12) := box5620_11_gram1_rightRows.map Grid.ofRows
theorem box5620_11_gram1_right_eq : splitChild? row5620Orientation.signs box5620_11_gram1_run16 0 0 1 9 (108185756633466) true = box5620_11_gram1_right := by decide +kernel

theorem box5620_11_gram2_run : box5620_11_gram1_left.bind (run row5620Orientation.signs 0 0x0) = box5620_11_gram1_left :=
  run_from_zero row5620Orientation.signs 0 box5620_11_gram1_left

def box5620_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram1_left 0 0 3 9 (-129237630461139) false).map Grid.toRows)
def box5620_11_gram2_left : Option (Grid 12) := box5620_11_gram2_leftRows.map Grid.ofRows
theorem box5620_11_gram2_left_eq : splitChild? row5620Orientation.signs box5620_11_gram1_left 0 0 3 9 (-129237630461139) false = box5620_11_gram2_left := by decide +kernel

def box5620_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram1_left 0 0 3 9 (-129237630461139) true).map Grid.toRows)
def box5620_11_gram2_right : Option (Grid 12) := box5620_11_gram2_rightRows.map Grid.ofRows
theorem box5620_11_gram2_right_eq : splitChild? row5620Orientation.signs box5620_11_gram1_left 0 0 3 9 (-129237630461139) true = box5620_11_gram2_right := by decide +kernel

def box5620_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
def box5620_11_gram3_run0 : Option (Grid 12) := box5620_11_gram3_run0Rows.map Grid.ofRows
theorem box5620_11_gram3_run0_eq : (box5620_11_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_11_gram3_run0 := by decide +kernel

theorem box5620_11_gram3_run : box5620_11_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_11_gram3_run0 :=
  box5620_11_gram3_run0_eq

def box5620_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram3_run0 0 0 7 9 (-162539828117555) false).map Grid.toRows)
def box5620_11_gram3_left : Option (Grid 12) := box5620_11_gram3_leftRows.map Grid.ofRows
theorem box5620_11_gram3_left_eq : splitChild? row5620Orientation.signs box5620_11_gram3_run0 0 0 7 9 (-162539828117555) false = box5620_11_gram3_left := by decide +kernel

def box5620_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram3_run0 0 0 7 9 (-162539828117555) true).map Grid.toRows)
def box5620_11_gram3_right : Option (Grid 12) := box5620_11_gram3_rightRows.map Grid.ofRows
theorem box5620_11_gram3_right_eq : splitChild? row5620Orientation.signs box5620_11_gram3_run0 0 0 7 9 (-162539828117555) true = box5620_11_gram3_right := by decide +kernel

def box5620_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram3_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
def box5620_11_gram4_run0 : Option (Grid 12) := box5620_11_gram4_run0Rows.map Grid.ofRows
theorem box5620_11_gram4_run0_eq : (box5620_11_gram3_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_11_gram4_run0 := by decide +kernel

theorem box5620_11_gram4_run : box5620_11_gram3_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_11_gram4_run0 :=
  box5620_11_gram4_run0_eq

def box5620_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram4_run0 0 0 1 9 (66840863519282) false).map Grid.toRows)
def box5620_11_gram4_left : Option (Grid 12) := box5620_11_gram4_leftRows.map Grid.ofRows
theorem box5620_11_gram4_left_eq : splitChild? row5620Orientation.signs box5620_11_gram4_run0 0 0 1 9 (66840863519282) false = box5620_11_gram4_left := by decide +kernel

def box5620_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram4_run0 0 0 1 9 (66840863519282) true).map Grid.toRows)
def box5620_11_gram4_right : Option (Grid 12) := box5620_11_gram4_rightRows.map Grid.ofRows
theorem box5620_11_gram4_right_eq : splitChild? row5620Orientation.signs box5620_11_gram4_run0 0 0 1 9 (66840863519282) true = box5620_11_gram4_right := by decide +kernel

theorem box5620_11_gram5_run : box5620_11_gram4_left.bind (run row5620Orientation.signs 0 0x0) = box5620_11_gram4_left :=
  run_from_zero row5620Orientation.signs 0 box5620_11_gram4_left

def box5620_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram4_left 0 0 3 9 (-168729372241423) false).map Grid.toRows)
def box5620_11_gram5_left : Option (Grid 12) := box5620_11_gram5_leftRows.map Grid.ofRows
theorem box5620_11_gram5_left_eq : splitChild? row5620Orientation.signs box5620_11_gram4_left 0 0 3 9 (-168729372241423) false = box5620_11_gram5_left := by decide +kernel

def box5620_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram4_left 0 0 3 9 (-168729372241423) true).map Grid.toRows)
def box5620_11_gram5_right : Option (Grid 12) := box5620_11_gram5_rightRows.map Grid.ofRows
theorem box5620_11_gram5_right_eq : splitChild? row5620Orientation.signs box5620_11_gram4_left 0 0 3 9 (-168729372241423) true = box5620_11_gram5_right := by decide +kernel

def box5620_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693))).map Grid.toRows)
def box5620_11_gram13_run0 : Option (Grid 12) := box5620_11_gram13_run0Rows.map Grid.ofRows
theorem box5620_11_gram13_run0_eq : (box5620_11_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693)) = box5620_11_gram13_run0 := by decide +kernel

theorem box5620_11_gram13_run : box5620_11_gram5_right.bind (run row5620Orientation.signs 3 0x726383967693) = box5620_11_gram13_run0 :=
  box5620_11_gram13_run0_eq

def box5620_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram13_run0 0 0 7 9 (-185380471069631) false).map Grid.toRows)
def box5620_11_gram13_left : Option (Grid 12) := box5620_11_gram13_leftRows.map Grid.ofRows
theorem box5620_11_gram13_left_eq : splitChild? row5620Orientation.signs box5620_11_gram13_run0 0 0 7 9 (-185380471069631) false = box5620_11_gram13_left := by decide +kernel

def box5620_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram13_run0 0 0 7 9 (-185380471069631) true).map Grid.toRows)
def box5620_11_gram13_right : Option (Grid 12) := box5620_11_gram13_rightRows.map Grid.ofRows
theorem box5620_11_gram13_right_eq : splitChild? row5620Orientation.signs box5620_11_gram13_run0 0 0 7 9 (-185380471069631) true = box5620_11_gram13_right := by decide +kernel

def box5620_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram3_right.bind (run row5620Orientation.signs 1 0x7263))).map Grid.toRows)
def box5620_11_gram41_run0 : Option (Grid 12) := box5620_11_gram41_run0Rows.map Grid.ofRows
theorem box5620_11_gram41_run0_eq : (box5620_11_gram3_right.bind (run row5620Orientation.signs 1 0x7263)) = box5620_11_gram41_run0 := by decide +kernel

theorem box5620_11_gram41_run : box5620_11_gram3_right.bind (run row5620Orientation.signs 1 0x7263) = box5620_11_gram41_run0 :=
  box5620_11_gram41_run0_eq

def box5620_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram41_run0 0 0 1 9 (66840863519282) false).map Grid.toRows)
def box5620_11_gram41_left : Option (Grid 12) := box5620_11_gram41_leftRows.map Grid.ofRows
theorem box5620_11_gram41_left_eq : splitChild? row5620Orientation.signs box5620_11_gram41_run0 0 0 1 9 (66840863519282) false = box5620_11_gram41_left := by decide +kernel

def box5620_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram41_run0 0 0 1 9 (66840863519282) true).map Grid.toRows)
def box5620_11_gram41_right : Option (Grid 12) := box5620_11_gram41_rightRows.map Grid.ofRows
theorem box5620_11_gram41_right_eq : splitChild? row5620Orientation.signs box5620_11_gram41_run0 0 0 1 9 (66840863519282) true = box5620_11_gram41_right := by decide +kernel

theorem box5620_11_gram42_run : box5620_11_gram41_left.bind (run row5620Orientation.signs 0 0x0) = box5620_11_gram41_left :=
  run_from_zero row5620Orientation.signs 0 box5620_11_gram41_left

def box5620_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram41_left 0 0 3 9 (-168729372241423) false).map Grid.toRows)
def box5620_11_gram42_left : Option (Grid 12) := box5620_11_gram42_leftRows.map Grid.ofRows
theorem box5620_11_gram42_left_eq : splitChild? row5620Orientation.signs box5620_11_gram41_left 0 0 3 9 (-168729372241423) false = box5620_11_gram42_left := by decide +kernel

def box5620_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram41_left 0 0 3 9 (-168729372241423) true).map Grid.toRows)
def box5620_11_gram42_right : Option (Grid 12) := box5620_11_gram42_rightRows.map Grid.ofRows
theorem box5620_11_gram42_right_eq : splitChild? row5620Orientation.signs box5620_11_gram41_left 0 0 3 9 (-168729372241423) true = box5620_11_gram42_right := by decide +kernel

def box5620_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram42_right.bind (run row5620Orientation.signs 2 0x83969063))).map Grid.toRows)
def box5620_11_gram50_run0 : Option (Grid 12) := box5620_11_gram50_run0Rows.map Grid.ofRows
theorem box5620_11_gram50_run0_eq : (box5620_11_gram42_right.bind (run row5620Orientation.signs 2 0x83969063)) = box5620_11_gram50_run0 := by decide +kernel

theorem box5620_11_gram50_run : box5620_11_gram42_right.bind (run row5620Orientation.signs 2 0x83969063) = box5620_11_gram50_run0 :=
  box5620_11_gram50_run0_eq

def box5620_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram50_run0 0 0 7 9 (-139699185165479) false).map Grid.toRows)
def box5620_11_gram50_left : Option (Grid 12) := box5620_11_gram50_leftRows.map Grid.ofRows
theorem box5620_11_gram50_left_eq : splitChild? row5620Orientation.signs box5620_11_gram50_run0 0 0 7 9 (-139699185165479) false = box5620_11_gram50_left := by decide +kernel

def box5620_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram50_run0 0 0 7 9 (-139699185165479) true).map Grid.toRows)
def box5620_11_gram50_right : Option (Grid 12) := box5620_11_gram50_rightRows.map Grid.ofRows
theorem box5620_11_gram50_right_eq : splitChild? row5620Orientation.signs box5620_11_gram50_run0 0 0 7 9 (-139699185165479) true = box5620_11_gram50_right := by decide +kernel

def box5620_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram0_right.bind (run row5620Orientation.signs 8 0x3210916221308263326121303210603221303210326121303210326121303210326121303210))).map Grid.toRows)
def box5620_11_gram94_run0 : Option (Grid 12) := box5620_11_gram94_run0Rows.map Grid.ofRows
theorem box5620_11_gram94_run0_eq : (box5620_11_gram0_right.bind (run row5620Orientation.signs 8 0x3210916221308263326121303210603221303210326121303210326121303210326121303210)) = box5620_11_gram94_run0 := by decide +kernel

def box5620_11_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram94_run0.bind (run row5620Orientation.signs 8 0x32109162213082633261213032106032213032103261))).map Grid.toRows)
def box5620_11_gram94_run8 : Option (Grid 12) := box5620_11_gram94_run8Rows.map Grid.ofRows
theorem box5620_11_gram94_run8_eq : (box5620_11_gram94_run0.bind (run row5620Orientation.signs 8 0x32109162213082633261213032106032213032103261)) = box5620_11_gram94_run8 := by decide +kernel

def box5620_11_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram94_run8.bind (run row5620Orientation.signs 3 0x321091622130))).map Grid.toRows)
def box5620_11_gram94_run16 : Option (Grid 12) := box5620_11_gram94_run16Rows.map Grid.ofRows
theorem box5620_11_gram94_run16_eq : (box5620_11_gram94_run8.bind (run row5620Orientation.signs 3 0x321091622130)) = box5620_11_gram94_run16 := by decide +kernel

theorem box5620_11_gram94_run : box5620_11_gram0_right.bind (run row5620Orientation.signs 19 0x3210916221308263326121303210603221303210326121303210326121303210326121303210) = box5620_11_gram94_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x3210916221308263326121303210603221303210326121303210326121303210326121303210 box5620_11_gram94_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x32109162213082633261213032106032213032103261 box5620_11_gram94_run8_eq (box5620_11_gram94_run16_eq))

def box5620_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram94_run16 0 0 1 9 (108185756633466) false).map Grid.toRows)
def box5620_11_gram94_left : Option (Grid 12) := box5620_11_gram94_leftRows.map Grid.ofRows
theorem box5620_11_gram94_left_eq : splitChild? row5620Orientation.signs box5620_11_gram94_run16 0 0 1 9 (108185756633466) false = box5620_11_gram94_left := by decide +kernel

def box5620_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram94_run16 0 0 1 9 (108185756633466) true).map Grid.toRows)
def box5620_11_gram94_right : Option (Grid 12) := box5620_11_gram94_rightRows.map Grid.ofRows
theorem box5620_11_gram94_right_eq : splitChild? row5620Orientation.signs box5620_11_gram94_run16 0 0 1 9 (108185756633466) true = box5620_11_gram94_right := by decide +kernel

theorem box5620_11_gram95_run : box5620_11_gram94_left.bind (run row5620Orientation.signs 0 0x0) = box5620_11_gram94_left :=
  run_from_zero row5620Orientation.signs 0 box5620_11_gram94_left

def box5620_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram94_left 0 0 3 9 (-129237630461139) false).map Grid.toRows)
def box5620_11_gram95_left : Option (Grid 12) := box5620_11_gram95_leftRows.map Grid.ofRows
theorem box5620_11_gram95_left_eq : splitChild? row5620Orientation.signs box5620_11_gram94_left 0 0 3 9 (-129237630461139) false = box5620_11_gram95_left := by decide +kernel

def box5620_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram94_left 0 0 3 9 (-129237630461139) true).map Grid.toRows)
def box5620_11_gram95_right : Option (Grid 12) := box5620_11_gram95_rightRows.map Grid.ofRows
theorem box5620_11_gram95_right_eq : splitChild? row5620Orientation.signs box5620_11_gram94_left 0 0 3 9 (-129237630461139) true = box5620_11_gram95_right := by decide +kernel

def box5620_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram95_left.bind (run row5620Orientation.signs 2 0x72639843))).map Grid.toRows)
def box5620_11_gram96_run0 : Option (Grid 12) := box5620_11_gram96_run0Rows.map Grid.ofRows
theorem box5620_11_gram96_run0_eq : (box5620_11_gram95_left.bind (run row5620Orientation.signs 2 0x72639843)) = box5620_11_gram96_run0 := by decide +kernel

theorem box5620_11_gram96_run : box5620_11_gram95_left.bind (run row5620Orientation.signs 2 0x72639843) = box5620_11_gram96_run0 :=
  box5620_11_gram96_run0_eq

def box5620_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram96_run0 0 0 7 9 (-71177256309251) false).map Grid.toRows)
def box5620_11_gram96_left : Option (Grid 12) := box5620_11_gram96_leftRows.map Grid.ofRows
theorem box5620_11_gram96_left_eq : splitChild? row5620Orientation.signs box5620_11_gram96_run0 0 0 7 9 (-71177256309251) false = box5620_11_gram96_left := by decide +kernel

def box5620_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram96_run0 0 0 7 9 (-71177256309251) true).map Grid.toRows)
def box5620_11_gram96_right : Option (Grid 12) := box5620_11_gram96_rightRows.map Grid.ofRows
theorem box5620_11_gram96_right_eq : splitChild? row5620Orientation.signs box5620_11_gram96_run0 0 0 7 9 (-71177256309251) true = box5620_11_gram96_right := by decide +kernel

theorem box5620_11_gram97_run : box5620_11_gram96_left.bind (run row5620Orientation.signs 0 0x0) = box5620_11_gram96_left :=
  run_from_zero row5620Orientation.signs 0 box5620_11_gram96_left

def box5620_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram96_left 0 0 1 9 (66840863519282) false).map Grid.toRows)
def box5620_11_gram97_left : Option (Grid 12) := box5620_11_gram97_leftRows.map Grid.ofRows
theorem box5620_11_gram97_left_eq : splitChild? row5620Orientation.signs box5620_11_gram96_left 0 0 1 9 (66840863519282) false = box5620_11_gram97_left := by decide +kernel

def box5620_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram96_left 0 0 1 9 (66840863519282) true).map Grid.toRows)
def box5620_11_gram97_right : Option (Grid 12) := box5620_11_gram97_rightRows.map Grid.ofRows
theorem box5620_11_gram97_right_eq : splitChild? row5620Orientation.signs box5620_11_gram96_left 0 0 1 9 (66840863519282) true = box5620_11_gram97_right := by decide +kernel

theorem box5620_11_gram98_run : box5620_11_gram97_left.bind (run row5620Orientation.signs 0 0x0) = box5620_11_gram97_left :=
  run_from_zero row5620Orientation.signs 0 box5620_11_gram97_left

def box5620_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram97_left 0 0 3 9 (-168729372241423) false).map Grid.toRows)
def box5620_11_gram98_left : Option (Grid 12) := box5620_11_gram98_leftRows.map Grid.ofRows
theorem box5620_11_gram98_left_eq : splitChild? row5620Orientation.signs box5620_11_gram97_left 0 0 3 9 (-168729372241423) false = box5620_11_gram98_left := by decide +kernel

def box5620_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram97_left 0 0 3 9 (-168729372241423) true).map Grid.toRows)
def box5620_11_gram98_right : Option (Grid 12) := box5620_11_gram98_rightRows.map Grid.ofRows
theorem box5620_11_gram98_right_eq : splitChild? row5620Orientation.signs box5620_11_gram97_left 0 0 3 9 (-168729372241423) true = box5620_11_gram98_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
