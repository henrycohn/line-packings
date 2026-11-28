module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_26_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (208590549928640, 208775267882106)))).map Grid.toRows)
def box19941_26_start : Option (Grid 12) := box19941_26_startRows.map Grid.ofRows
theorem box19941_26_start_eq : (some (angleStart row19941Pattern row19941Cuts (208590549928640, 208775267882106))) = box19941_26_start := by decide +kernel

def box19941_26_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_start.bind (run row19941Orientation.signs 17 0x21303210215321303210215321303210215321303210215343713251753121303210))).map Grid.toRows)
def box19941_26_gram0_run0 : Option (Grid 12) := box19941_26_gram0_run0Rows.map Grid.ofRows
theorem box19941_26_gram0_run0_eq : (box19941_26_start.bind (run row19941Orientation.signs 17 0x21303210215321303210215321303210215321303210215343713251753121303210)) = box19941_26_gram0_run0 := by decide +kernel

theorem box19941_26_gram0_run : box19941_26_start.bind (run row19941Orientation.signs 17 0x21303210215321303210215321303210215321303210215343713251753121303210) = box19941_26_gram0_run0 :=
  box19941_26_gram0_run0_eq

def box19941_26_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram0_run0 0 0 1 11 (118228779992217) false).map Grid.toRows)
def box19941_26_gram0_left : Option (Grid 12) := box19941_26_gram0_leftRows.map Grid.ofRows
theorem box19941_26_gram0_left_eq : splitChild? row19941Orientation.signs box19941_26_gram0_run0 0 0 1 11 (118228779992217) false = box19941_26_gram0_left := by decide +kernel

def box19941_26_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram0_run0 0 0 1 11 (118228779992217) true).map Grid.toRows)
def box19941_26_gram0_right : Option (Grid 12) := box19941_26_gram0_rightRows.map Grid.ofRows
theorem box19941_26_gram0_right_eq : splitChild? row19941Orientation.signs box19941_26_gram0_run0 0 0 1 11 (118228779992217) true = box19941_26_gram0_right := by decide +kernel

def box19941_26_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram0_left.bind (run row19941Orientation.signs 27 0x657161206153605260325021823021306320321021532130321021532130321021532130321021536052502121303210215321303210))).map Grid.toRows)
def box19941_26_gram1_run0 : Option (Grid 12) := box19941_26_gram1_run0Rows.map Grid.ofRows
theorem box19941_26_gram1_run0_eq : (box19941_26_gram0_left.bind (run row19941Orientation.signs 27 0x657161206153605260325021823021306320321021532130321021532130321021532130321021536052502121303210215321303210)) = box19941_26_gram1_run0 := by decide +kernel

theorem box19941_26_gram1_run : box19941_26_gram0_left.bind (run row19941Orientation.signs 27 0x657161206153605260325021823021306320321021532130321021532130321021532130321021536052502121303210215321303210) = box19941_26_gram1_run0 :=
  box19941_26_gram1_run0_eq

def box19941_26_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram1_run0 0 0 3 11 (-118228779992217) false).map Grid.toRows)
def box19941_26_gram1_left : Option (Grid 12) := box19941_26_gram1_leftRows.map Grid.ofRows
theorem box19941_26_gram1_left_eq : splitChild? row19941Orientation.signs box19941_26_gram1_run0 0 0 3 11 (-118228779992217) false = box19941_26_gram1_left := by decide +kernel

def box19941_26_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram1_run0 0 0 3 11 (-118228779992217) true).map Grid.toRows)
def box19941_26_gram1_right : Option (Grid 12) := box19941_26_gram1_rightRows.map Grid.ofRows
theorem box19941_26_gram1_right_eq : splitChild? row19941Orientation.signs box19941_26_gram1_run0 0 0 3 11 (-118228779992217) true = box19941_26_gram1_right := by decide +kernel

theorem box19941_26_gram2_run : box19941_26_gram1_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram1_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram1_left

def box19941_26_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram1_left 0 0 4 11 (118228779992217) false).map Grid.toRows)
def box19941_26_gram2_left : Option (Grid 12) := box19941_26_gram2_leftRows.map Grid.ofRows
theorem box19941_26_gram2_left_eq : splitChild? row19941Orientation.signs box19941_26_gram1_left 0 0 4 11 (118228779992217) false = box19941_26_gram2_left := by decide +kernel

def box19941_26_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram1_left 0 0 4 11 (118228779992217) true).map Grid.toRows)
def box19941_26_gram2_right : Option (Grid 12) := box19941_26_gram2_rightRows.map Grid.ofRows
theorem box19941_26_gram2_right_eq : splitChild? row19941Orientation.signs box19941_26_gram1_left 0 0 4 11 (118228779992217) true = box19941_26_gram2_right := by decide +kernel

theorem box19941_26_gram3_run : box19941_26_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram2_left

def box19941_26_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram2_left 0 0 1 11 (72955536047272) false).map Grid.toRows)
def box19941_26_gram3_left : Option (Grid 12) := box19941_26_gram3_leftRows.map Grid.ofRows
theorem box19941_26_gram3_left_eq : splitChild? row19941Orientation.signs box19941_26_gram2_left 0 0 1 11 (72955536047272) false = box19941_26_gram3_left := by decide +kernel

def box19941_26_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram2_left 0 0 1 11 (72955536047272) true).map Grid.toRows)
def box19941_26_gram3_right : Option (Grid 12) := box19941_26_gram3_rightRows.map Grid.ofRows
theorem box19941_26_gram3_right_eq : splitChild? row19941Orientation.signs box19941_26_gram2_left 0 0 1 11 (72955536047272) true = box19941_26_gram3_right := by decide +kernel

theorem box19941_26_gram4_run : box19941_26_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram3_left

def box19941_26_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram3_left 0 0 3 11 (-163502023937162) false).map Grid.toRows)
def box19941_26_gram4_left : Option (Grid 12) := box19941_26_gram4_leftRows.map Grid.ofRows
theorem box19941_26_gram4_left_eq : splitChild? row19941Orientation.signs box19941_26_gram3_left 0 0 3 11 (-163502023937162) false = box19941_26_gram4_left := by decide +kernel

def box19941_26_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram3_left 0 0 3 11 (-163502023937162) true).map Grid.toRows)
def box19941_26_gram4_right : Option (Grid 12) := box19941_26_gram4_rightRows.map Grid.ofRows
theorem box19941_26_gram4_right_eq : splitChild? row19941Orientation.signs box19941_26_gram3_left 0 0 3 11 (-163502023937162) true = box19941_26_gram4_right := by decide +kernel

theorem box19941_26_gram6_run : box19941_26_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram4_right

def box19941_26_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram4_right 0 0 4 11 (72955536047272) false).map Grid.toRows)
def box19941_26_gram6_left : Option (Grid 12) := box19941_26_gram6_leftRows.map Grid.ofRows
theorem box19941_26_gram6_left_eq : splitChild? row19941Orientation.signs box19941_26_gram4_right 0 0 4 11 (72955536047272) false = box19941_26_gram6_left := by decide +kernel

def box19941_26_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram4_right 0 0 4 11 (72955536047272) true).map Grid.toRows)
def box19941_26_gram6_right : Option (Grid 12) := box19941_26_gram6_rightRows.map Grid.ofRows
theorem box19941_26_gram6_right_eq : splitChild? row19941Orientation.signs box19941_26_gram4_right 0 0 4 11 (72955536047272) true = box19941_26_gram6_right := by decide +kernel

def box19941_26_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram6_left.bind (run row19941Orientation.signs 1 0x4251))).map Grid.toRows)
def box19941_26_gram7_run0 : Option (Grid 12) := box19941_26_gram7_run0Rows.map Grid.ofRows
theorem box19941_26_gram7_run0_eq : (box19941_26_gram6_left.bind (run row19941Orientation.signs 1 0x4251)) = box19941_26_gram7_run0 := by decide +kernel

theorem box19941_26_gram7_run : box19941_26_gram6_left.bind (run row19941Orientation.signs 1 0x4251) = box19941_26_gram7_run0 :=
  box19941_26_gram7_run0_eq

def box19941_26_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram7_run0 0 0 3 11 (-140865401964690) false).map Grid.toRows)
def box19941_26_gram7_left : Option (Grid 12) := box19941_26_gram7_leftRows.map Grid.ofRows
theorem box19941_26_gram7_left_eq : splitChild? row19941Orientation.signs box19941_26_gram7_run0 0 0 3 11 (-140865401964690) false = box19941_26_gram7_left := by decide +kernel

def box19941_26_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram7_run0 0 0 3 11 (-140865401964690) true).map Grid.toRows)
def box19941_26_gram7_right : Option (Grid 12) := box19941_26_gram7_rightRows.map Grid.ofRows
theorem box19941_26_gram7_right_eq : splitChild? row19941Orientation.signs box19941_26_gram7_run0 0 0 3 11 (-140865401964690) true = box19941_26_gram7_right := by decide +kernel

theorem box19941_26_gram37_run : box19941_26_gram7_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram7_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram7_right

def box19941_26_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram7_right 0 0 1 11 (50318914074800) false).map Grid.toRows)
def box19941_26_gram37_left : Option (Grid 12) := box19941_26_gram37_leftRows.map Grid.ofRows
theorem box19941_26_gram37_left_eq : splitChild? row19941Orientation.signs box19941_26_gram7_right 0 0 1 11 (50318914074800) false = box19941_26_gram37_left := by decide +kernel

def box19941_26_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram7_right 0 0 1 11 (50318914074800) true).map Grid.toRows)
def box19941_26_gram37_right : Option (Grid 12) := box19941_26_gram37_rightRows.map Grid.ofRows
theorem box19941_26_gram37_right_eq : splitChild? row19941Orientation.signs box19941_26_gram7_right 0 0 1 11 (50318914074800) true = box19941_26_gram37_right := by decide +kernel

def box19941_26_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram37_left.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
def box19941_26_gram38_run0 : Option (Grid 12) := box19941_26_gram38_run0Rows.map Grid.ofRows
theorem box19941_26_gram38_run0_eq : (box19941_26_gram37_left.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_26_gram38_run0 := by decide +kernel

theorem box19941_26_gram38_run : box19941_26_gram37_left.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_26_gram38_run0 :=
  box19941_26_gram38_run0_eq

def box19941_26_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram38_run0 0 0 4 11 (50318914074800) false).map Grid.toRows)
def box19941_26_gram38_left : Option (Grid 12) := box19941_26_gram38_leftRows.map Grid.ofRows
theorem box19941_26_gram38_left_eq : splitChild? row19941Orientation.signs box19941_26_gram38_run0 0 0 4 11 (50318914074800) false = box19941_26_gram38_left := by decide +kernel

def box19941_26_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram38_run0 0 0 4 11 (50318914074800) true).map Grid.toRows)
def box19941_26_gram38_right : Option (Grid 12) := box19941_26_gram38_rightRows.map Grid.ofRows
theorem box19941_26_gram38_right_eq : splitChild? row19941Orientation.signs box19941_26_gram38_run0 0 0 4 11 (50318914074800) true = box19941_26_gram38_right := by decide +kernel

theorem box19941_26_gram69_run : box19941_26_gram37_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram37_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram37_right

def box19941_26_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram37_right 0 0 4 11 (50318914074800) false).map Grid.toRows)
def box19941_26_gram69_left : Option (Grid 12) := box19941_26_gram69_leftRows.map Grid.ofRows
theorem box19941_26_gram69_left_eq : splitChild? row19941Orientation.signs box19941_26_gram37_right 0 0 4 11 (50318914074800) false = box19941_26_gram69_left := by decide +kernel

def box19941_26_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram37_right 0 0 4 11 (50318914074800) true).map Grid.toRows)
def box19941_26_gram69_right : Option (Grid 12) := box19941_26_gram69_rightRows.map Grid.ofRows
theorem box19941_26_gram69_right_eq : splitChild? row19941Orientation.signs box19941_26_gram37_right 0 0 4 11 (50318914074800) true = box19941_26_gram69_right := by decide +kernel

theorem box19941_26_gram70_run : box19941_26_gram69_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram69_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram69_left

def box19941_26_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram69_left 0 0 3 11 (-129547090978454) false).map Grid.toRows)
def box19941_26_gram70_left : Option (Grid 12) := box19941_26_gram70_leftRows.map Grid.ofRows
theorem box19941_26_gram70_left_eq : splitChild? row19941Orientation.signs box19941_26_gram69_left 0 0 3 11 (-129547090978454) false = box19941_26_gram70_left := by decide +kernel

def box19941_26_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram69_left 0 0 3 11 (-129547090978454) true).map Grid.toRows)
def box19941_26_gram70_right : Option (Grid 12) := box19941_26_gram70_rightRows.map Grid.ofRows
theorem box19941_26_gram70_right_eq : splitChild? row19941Orientation.signs box19941_26_gram69_left 0 0 3 11 (-129547090978454) true = box19941_26_gram70_right := by decide +kernel

theorem box19941_26_gram153_run : box19941_26_gram3_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram3_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram3_right

def box19941_26_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram3_right 0 0 4 11 (72955536047272) false).map Grid.toRows)
def box19941_26_gram153_left : Option (Grid 12) := box19941_26_gram153_leftRows.map Grid.ofRows
theorem box19941_26_gram153_left_eq : splitChild? row19941Orientation.signs box19941_26_gram3_right 0 0 4 11 (72955536047272) false = box19941_26_gram153_left := by decide +kernel

def box19941_26_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram3_right 0 0 4 11 (72955536047272) true).map Grid.toRows)
def box19941_26_gram153_right : Option (Grid 12) := box19941_26_gram153_rightRows.map Grid.ofRows
theorem box19941_26_gram153_right_eq : splitChild? row19941Orientation.signs box19941_26_gram3_right 0 0 4 11 (72955536047272) true = box19941_26_gram153_right := by decide +kernel

theorem box19941_26_gram209_run : box19941_26_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram1_right

def box19941_26_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram1_right 0 0 4 11 (118228779992217) false).map Grid.toRows)
def box19941_26_gram209_left : Option (Grid 12) := box19941_26_gram209_leftRows.map Grid.ofRows
theorem box19941_26_gram209_left_eq : splitChild? row19941Orientation.signs box19941_26_gram1_right 0 0 4 11 (118228779992217) false = box19941_26_gram209_left := by decide +kernel

def box19941_26_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram1_right 0 0 4 11 (118228779992217) true).map Grid.toRows)
def box19941_26_gram209_right : Option (Grid 12) := box19941_26_gram209_rightRows.map Grid.ofRows
theorem box19941_26_gram209_right_eq : splitChild? row19941Orientation.signs box19941_26_gram1_right 0 0 4 11 (118228779992217) true = box19941_26_gram209_right := by decide +kernel

theorem box19941_26_gram210_run : box19941_26_gram209_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram209_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram209_left

def box19941_26_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram209_left 0 0 1 11 (72955536047272) false).map Grid.toRows)
def box19941_26_gram210_left : Option (Grid 12) := box19941_26_gram210_leftRows.map Grid.ofRows
theorem box19941_26_gram210_left_eq : splitChild? row19941Orientation.signs box19941_26_gram209_left 0 0 1 11 (72955536047272) false = box19941_26_gram210_left := by decide +kernel

def box19941_26_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram209_left 0 0 1 11 (72955536047272) true).map Grid.toRows)
def box19941_26_gram210_right : Option (Grid 12) := box19941_26_gram210_rightRows.map Grid.ofRows
theorem box19941_26_gram210_right_eq : splitChild? row19941Orientation.signs box19941_26_gram209_left 0 0 1 11 (72955536047272) true = box19941_26_gram210_right := by decide +kernel

def box19941_26_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram210_right.bind (run row19941Orientation.signs 2 0x4251b251))).map Grid.toRows)
def box19941_26_gram268_run0 : Option (Grid 12) := box19941_26_gram268_run0Rows.map Grid.ofRows
theorem box19941_26_gram268_run0_eq : (box19941_26_gram210_right.bind (run row19941Orientation.signs 2 0x4251b251)) = box19941_26_gram268_run0 := by decide +kernel

theorem box19941_26_gram268_run : box19941_26_gram210_right.bind (run row19941Orientation.signs 2 0x4251b251) = box19941_26_gram268_run0 :=
  box19941_26_gram268_run0_eq

def box19941_26_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram268_run0 0 0 3 11 (-72955536047273) false).map Grid.toRows)
def box19941_26_gram268_left : Option (Grid 12) := box19941_26_gram268_leftRows.map Grid.ofRows
theorem box19941_26_gram268_left_eq : splitChild? row19941Orientation.signs box19941_26_gram268_run0 0 0 3 11 (-72955536047273) false = box19941_26_gram268_left := by decide +kernel

def box19941_26_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram268_run0 0 0 3 11 (-72955536047273) true).map Grid.toRows)
def box19941_26_gram268_right : Option (Grid 12) := box19941_26_gram268_rightRows.map Grid.ofRows
theorem box19941_26_gram268_right_eq : splitChild? row19941Orientation.signs box19941_26_gram268_run0 0 0 3 11 (-72955536047273) true = box19941_26_gram268_right := by decide +kernel

theorem box19941_26_gram269_run : box19941_26_gram268_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram268_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram268_left

def box19941_26_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram268_left 0 0 4 11 (72955536047272) false).map Grid.toRows)
def box19941_26_gram269_left : Option (Grid 12) := box19941_26_gram269_leftRows.map Grid.ofRows
theorem box19941_26_gram269_left_eq : splitChild? row19941Orientation.signs box19941_26_gram268_left 0 0 4 11 (72955536047272) false = box19941_26_gram269_left := by decide +kernel

def box19941_26_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram268_left 0 0 4 11 (72955536047272) true).map Grid.toRows)
def box19941_26_gram269_right : Option (Grid 12) := box19941_26_gram269_rightRows.map Grid.ofRows
theorem box19941_26_gram269_right_eq : splitChild? row19941Orientation.signs box19941_26_gram268_left 0 0 4 11 (72955536047272) true = box19941_26_gram269_right := by decide +kernel

theorem box19941_26_gram270_run : box19941_26_gram269_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram269_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram269_left

def box19941_26_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram269_left 0 0 1 11 (95592158019744) false).map Grid.toRows)
def box19941_26_gram270_left : Option (Grid 12) := box19941_26_gram270_leftRows.map Grid.ofRows
theorem box19941_26_gram270_left_eq : splitChild? row19941Orientation.signs box19941_26_gram269_left 0 0 1 11 (95592158019744) false = box19941_26_gram270_left := by decide +kernel

def box19941_26_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram269_left 0 0 1 11 (95592158019744) true).map Grid.toRows)
def box19941_26_gram270_right : Option (Grid 12) := box19941_26_gram270_rightRows.map Grid.ofRows
theorem box19941_26_gram270_right_eq : splitChild? row19941Orientation.signs box19941_26_gram269_left 0 0 1 11 (95592158019744) true = box19941_26_gram270_right := by decide +kernel

def box19941_26_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram270_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
def box19941_26_gram271_run0 : Option (Grid 12) := box19941_26_gram271_run0Rows.map Grid.ofRows
theorem box19941_26_gram271_run0_eq : (box19941_26_gram270_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_26_gram271_run0 := by decide +kernel

theorem box19941_26_gram271_run : box19941_26_gram270_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_26_gram271_run0 :=
  box19941_26_gram271_run0_eq

def box19941_26_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram271_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
def box19941_26_gram271_left : Option (Grid 12) := box19941_26_gram271_leftRows.map Grid.ofRows
theorem box19941_26_gram271_left_eq : splitChild? row19941Orientation.signs box19941_26_gram271_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram271_left := by decide +kernel

def box19941_26_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram271_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
def box19941_26_gram271_right : Option (Grid 12) := box19941_26_gram271_rightRows.map Grid.ofRows
theorem box19941_26_gram271_right_eq : splitChild? row19941Orientation.signs box19941_26_gram271_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram271_right := by decide +kernel

theorem box19941_26_gram272_run : box19941_26_gram271_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram271_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram271_left

def box19941_26_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram271_left 0 0 4 11 (50318914074800) false).map Grid.toRows)
def box19941_26_gram272_left : Option (Grid 12) := box19941_26_gram272_leftRows.map Grid.ofRows
theorem box19941_26_gram272_left_eq : splitChild? row19941Orientation.signs box19941_26_gram271_left 0 0 4 11 (50318914074800) false = box19941_26_gram272_left := by decide +kernel

def box19941_26_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram271_left 0 0 4 11 (50318914074800) true).map Grid.toRows)
def box19941_26_gram272_right : Option (Grid 12) := box19941_26_gram272_rightRows.map Grid.ofRows
theorem box19941_26_gram272_right_eq : splitChild? row19941Orientation.signs box19941_26_gram271_left 0 0 4 11 (50318914074800) true = box19941_26_gram272_right := by decide +kernel

theorem box19941_26_gram286_run : box19941_26_gram272_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram272_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram272_right

def box19941_26_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram272_right 0 0 1 11 (84273847033508) false).map Grid.toRows)
def box19941_26_gram286_left : Option (Grid 12) := box19941_26_gram286_leftRows.map Grid.ofRows
theorem box19941_26_gram286_left_eq : splitChild? row19941Orientation.signs box19941_26_gram272_right 0 0 1 11 (84273847033508) false = box19941_26_gram286_left := by decide +kernel

def box19941_26_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram272_right 0 0 1 11 (84273847033508) true).map Grid.toRows)
def box19941_26_gram286_right : Option (Grid 12) := box19941_26_gram286_rightRows.map Grid.ofRows
theorem box19941_26_gram286_right_eq : splitChild? row19941Orientation.signs box19941_26_gram272_right 0 0 1 11 (84273847033508) true = box19941_26_gram286_right := by decide +kernel

theorem box19941_26_gram335_run : box19941_26_gram269_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram269_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram269_right

def box19941_26_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram269_right 0 0 1 11 (95592158019744) false).map Grid.toRows)
def box19941_26_gram335_left : Option (Grid 12) := box19941_26_gram335_leftRows.map Grid.ofRows
theorem box19941_26_gram335_left_eq : splitChild? row19941Orientation.signs box19941_26_gram269_right 0 0 1 11 (95592158019744) false = box19941_26_gram335_left := by decide +kernel

def box19941_26_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram269_right 0 0 1 11 (95592158019744) true).map Grid.toRows)
def box19941_26_gram335_right : Option (Grid 12) := box19941_26_gram335_rightRows.map Grid.ofRows
theorem box19941_26_gram335_right_eq : splitChild? row19941Orientation.signs box19941_26_gram269_right 0 0 1 11 (95592158019744) true = box19941_26_gram335_right := by decide +kernel

def box19941_26_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram0_right.bind (run row19941Orientation.signs 29 0x6571612042107253615360526032b251b05150218230213063203210215360525021213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box19941_26_gram426_run0 : Option (Grid 12) := box19941_26_gram426_run0Rows.map Grid.ofRows
theorem box19941_26_gram426_run0_eq : (box19941_26_gram0_right.bind (run row19941Orientation.signs 29 0x6571612042107253615360526032b251b05150218230213063203210215360525021213032102153213032102153213032102153213032102153)) = box19941_26_gram426_run0 := by decide +kernel

theorem box19941_26_gram426_run : box19941_26_gram0_right.bind (run row19941Orientation.signs 29 0x6571612042107253615360526032b251b05150218230213063203210215360525021213032102153213032102153213032102153213032102153) = box19941_26_gram426_run0 :=
  box19941_26_gram426_run0_eq

def box19941_26_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram426_run0 0 0 4 11 (118228779992217) false).map Grid.toRows)
def box19941_26_gram426_left : Option (Grid 12) := box19941_26_gram426_leftRows.map Grid.ofRows
theorem box19941_26_gram426_left_eq : splitChild? row19941Orientation.signs box19941_26_gram426_run0 0 0 4 11 (118228779992217) false = box19941_26_gram426_left := by decide +kernel

def box19941_26_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram426_run0 0 0 4 11 (118228779992217) true).map Grid.toRows)
def box19941_26_gram426_right : Option (Grid 12) := box19941_26_gram426_rightRows.map Grid.ofRows
theorem box19941_26_gram426_right_eq : splitChild? row19941Orientation.signs box19941_26_gram426_run0 0 0 4 11 (118228779992217) true = box19941_26_gram426_right := by decide +kernel

theorem box19941_26_gram427_run : box19941_26_gram426_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram426_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram426_left

def box19941_26_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram426_left 0 0 3 11 (-79754672605009) false).map Grid.toRows)
def box19941_26_gram427_left : Option (Grid 12) := box19941_26_gram427_leftRows.map Grid.ofRows
theorem box19941_26_gram427_left_eq : splitChild? row19941Orientation.signs box19941_26_gram426_left 0 0 3 11 (-79754672605009) false = box19941_26_gram427_left := by decide +kernel

def box19941_26_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram426_left 0 0 3 11 (-79754672605009) true).map Grid.toRows)
def box19941_26_gram427_right : Option (Grid 12) := box19941_26_gram427_rightRows.map Grid.ofRows
theorem box19941_26_gram427_right_eq : splitChild? row19941Orientation.signs box19941_26_gram426_left 0 0 3 11 (-79754672605009) true = box19941_26_gram427_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
