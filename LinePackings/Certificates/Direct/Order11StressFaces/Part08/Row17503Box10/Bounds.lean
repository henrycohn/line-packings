module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (198516384590305, 198946249656300)))).map Grid.toRows)
def box17503_10_start : Option (Grid 11) := box17503_10_startRows.map Grid.ofRows
theorem box17503_10_start_eq : (some (angleStart row17503Pattern row17503Cuts (198516384590305, 198946249656300))) = box17503_10_start := by decide +kernel

def box17503_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_start.bind (run row17503Orientation.signs 8 0x3210213032102130321021303210213032102130321021303210403121303210))).map Grid.toRows)
def box17503_10_gram0_run0 : Option (Grid 11) := box17503_10_gram0_run0Rows.map Grid.ofRows
theorem box17503_10_gram0_run0_eq : (box17503_10_start.bind (run row17503Orientation.signs 8 0x3210213032102130321021303210213032102130321021303210403121303210)) = box17503_10_gram0_run0 := by decide +kernel

def box17503_10_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram0_run0.bind (run row17503Orientation.signs 8 0x32102130321021303210213032102130))).map Grid.toRows)
def box17503_10_gram0_run8 : Option (Grid 11) := box17503_10_gram0_run8Rows.map Grid.ofRows
theorem box17503_10_gram0_run8_eq : (box17503_10_gram0_run0.bind (run row17503Orientation.signs 8 0x32102130321021303210213032102130)) = box17503_10_gram0_run8 := by decide +kernel

theorem box17503_10_gram0_run : box17503_10_start.bind (run row17503Orientation.signs 16 0x3210213032102130321021303210213032102130321021303210403121303210) = box17503_10_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x3210213032102130321021303210213032102130321021303210403121303210 box17503_10_gram0_run0_eq (box17503_10_gram0_run8_eq)

def box17503_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram0_run8 0 0 1 10 (98743659251047) false).map Grid.toRows)
def box17503_10_gram0_left : Option (Grid 11) := box17503_10_gram0_leftRows.map Grid.ofRows
theorem box17503_10_gram0_left_eq : splitChild? row17503Orientation.signs box17503_10_gram0_run8 0 0 1 10 (98743659251047) false = box17503_10_gram0_left := by decide +kernel

def box17503_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram0_run8 0 0 1 10 (98743659251047) true).map Grid.toRows)
def box17503_10_gram0_right : Option (Grid 11) := box17503_10_gram0_rightRows.map Grid.ofRows
theorem box17503_10_gram0_right_eq : splitChild? row17503Orientation.signs box17503_10_gram0_run8 0 0 1 10 (98743659251047) true = box17503_10_gram0_right := by decide +kernel

theorem box17503_10_gram1_run : box17503_10_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram0_left

def box17503_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram0_left 0 0 8 10 (-98743659251047) false).map Grid.toRows)
def box17503_10_gram1_left : Option (Grid 11) := box17503_10_gram1_leftRows.map Grid.ofRows
theorem box17503_10_gram1_left_eq : splitChild? row17503Orientation.signs box17503_10_gram0_left 0 0 8 10 (-98743659251047) false = box17503_10_gram1_left := by decide +kernel

def box17503_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram0_left 0 0 8 10 (-98743659251047) true).map Grid.toRows)
def box17503_10_gram1_right : Option (Grid 11) := box17503_10_gram1_rightRows.map Grid.ofRows
theorem box17503_10_gram1_right_eq : splitChild? row17503Orientation.signs box17503_10_gram0_left 0 0 8 10 (-98743659251047) true = box17503_10_gram1_right := by decide +kernel

def box17503_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
def box17503_10_gram2_run0 : Option (Grid 11) := box17503_10_gram2_run0Rows.map Grid.ofRows
theorem box17503_10_gram2_run0_eq : (box17503_10_gram1_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_10_gram2_run0 := by decide +kernel

theorem box17503_10_gram2_run : box17503_10_gram1_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_10_gram2_run0 :=
  box17503_10_gram2_run0_eq

def box17503_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram2_run0 0 0 1 8 (101730432819178) false).map Grid.toRows)
def box17503_10_gram2_left : Option (Grid 11) := box17503_10_gram2_leftRows.map Grid.ofRows
theorem box17503_10_gram2_left_eq : splitChild? row17503Orientation.signs box17503_10_gram2_run0 0 0 1 8 (101730432819178) false = box17503_10_gram2_left := by decide +kernel

def box17503_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram2_run0 0 0 1 8 (101730432819178) true).map Grid.toRows)
def box17503_10_gram2_right : Option (Grid 11) := box17503_10_gram2_rightRows.map Grid.ofRows
theorem box17503_10_gram2_right_eq : splitChild? row17503Orientation.signs box17503_10_gram2_run0 0 0 1 8 (101730432819178) true = box17503_10_gram2_right := by decide +kernel

theorem box17503_10_gram42_run : box17503_10_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram2_right

def box17503_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram2_right 0 0 1 10 (48642364048420) false).map Grid.toRows)
def box17503_10_gram42_left : Option (Grid 11) := box17503_10_gram42_leftRows.map Grid.ofRows
theorem box17503_10_gram42_left_eq : splitChild? row17503Orientation.signs box17503_10_gram2_right 0 0 1 10 (48642364048420) false = box17503_10_gram42_left := by decide +kernel

def box17503_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram2_right 0 0 1 10 (48642364048420) true).map Grid.toRows)
def box17503_10_gram42_right : Option (Grid 11) := box17503_10_gram42_rightRows.map Grid.ofRows
theorem box17503_10_gram42_right_eq : splitChild? row17503Orientation.signs box17503_10_gram2_right 0 0 1 10 (48642364048420) true = box17503_10_gram42_right := by decide +kernel

theorem box17503_10_gram43_run : box17503_10_gram42_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram42_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram42_left

def box17503_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram42_left 0 0 8 10 (-148844954453674) false).map Grid.toRows)
def box17503_10_gram43_left : Option (Grid 11) := box17503_10_gram43_leftRows.map Grid.ofRows
theorem box17503_10_gram43_left_eq : splitChild? row17503Orientation.signs box17503_10_gram42_left 0 0 8 10 (-148844954453674) false = box17503_10_gram43_left := by decide +kernel

def box17503_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram42_left 0 0 8 10 (-148844954453674) true).map Grid.toRows)
def box17503_10_gram43_right : Option (Grid 11) := box17503_10_gram43_rightRows.map Grid.ofRows
theorem box17503_10_gram43_right_eq : splitChild? row17503Orientation.signs box17503_10_gram42_left 0 0 8 10 (-148844954453674) true = box17503_10_gram43_right := by decide +kernel

theorem box17503_10_gram144_run : box17503_10_gram42_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram42_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram42_right

def box17503_10_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram42_right 0 0 8 10 (-148844954453674) false).map Grid.toRows)
def box17503_10_gram144_left : Option (Grid 11) := box17503_10_gram144_leftRows.map Grid.ofRows
theorem box17503_10_gram144_left_eq : splitChild? row17503Orientation.signs box17503_10_gram42_right 0 0 8 10 (-148844954453674) false = box17503_10_gram144_left := by decide +kernel

def box17503_10_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram42_right 0 0 8 10 (-148844954453674) true).map Grid.toRows)
def box17503_10_gram144_right : Option (Grid 11) := box17503_10_gram144_rightRows.map Grid.ofRows
theorem box17503_10_gram144_right_eq : splitChild? row17503Orientation.signs box17503_10_gram42_right 0 0 8 10 (-148844954453674) true = box17503_10_gram144_right := by decide +kernel

def box17503_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram144_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a285))).map Grid.toRows)
def box17503_10_gram145_run0 : Option (Grid 11) := box17503_10_gram145_run0Rows.map Grid.ofRows
theorem box17503_10_gram145_run0_eq : (box17503_10_gram144_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a285)) = box17503_10_gram145_run0 := by decide +kernel

def box17503_10_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram145_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
def box17503_10_gram145_run8 : Option (Grid 11) := box17503_10_gram145_run8Rows.map Grid.ofRows
theorem box17503_10_gram145_run8_eq : (box17503_10_gram145_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_10_gram145_run8 := by decide +kernel

theorem box17503_10_gram145_run : box17503_10_gram144_left.bind (run row17503Orientation.signs 9 0xa28582a5a28582a5a28582a5a28582a5a285) = box17503_10_gram145_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a5a28582a5a28582a5a28582a5a285 box17503_10_gram145_run0_eq (box17503_10_gram145_run8_eq)

def box17503_10_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram145_run8 0 0 1 8 (150338341237739) false).map Grid.toRows)
def box17503_10_gram145_left : Option (Grid 11) := box17503_10_gram145_leftRows.map Grid.ofRows
theorem box17503_10_gram145_left_eq : splitChild? row17503Orientation.signs box17503_10_gram145_run8 0 0 1 8 (150338341237739) false = box17503_10_gram145_left := by decide +kernel

def box17503_10_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram145_run8 0 0 1 8 (150338341237739) true).map Grid.toRows)
def box17503_10_gram145_right : Option (Grid 11) := box17503_10_gram145_rightRows.map Grid.ofRows
theorem box17503_10_gram145_right_eq : splitChild? row17503Orientation.signs box17503_10_gram145_run8 0 0 1 8 (150338341237739) true = box17503_10_gram145_right := by decide +kernel

theorem box17503_10_gram146_run : box17503_10_gram145_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram145_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram145_left

def box17503_10_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram145_left 0 0 1 10 (73693011649733) false).map Grid.toRows)
def box17503_10_gram146_left : Option (Grid 11) := box17503_10_gram146_leftRows.map Grid.ofRows
theorem box17503_10_gram146_left_eq : splitChild? row17503Orientation.signs box17503_10_gram145_left 0 0 1 10 (73693011649733) false = box17503_10_gram146_left := by decide +kernel

def box17503_10_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram145_left 0 0 1 10 (73693011649733) true).map Grid.toRows)
def box17503_10_gram146_right : Option (Grid 11) := box17503_10_gram146_rightRows.map Grid.ofRows
theorem box17503_10_gram146_right_eq : splitChild? row17503Orientation.signs box17503_10_gram145_left 0 0 1 10 (73693011649733) true = box17503_10_gram146_right := by decide +kernel

theorem box17503_10_gram270_run : box17503_10_gram144_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram144_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram144_right

def box17503_10_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram144_right 0 0 1 8 (150338341237739) false).map Grid.toRows)
def box17503_10_gram270_left : Option (Grid 11) := box17503_10_gram270_leftRows.map Grid.ofRows
theorem box17503_10_gram270_left_eq : splitChild? row17503Orientation.signs box17503_10_gram144_right 0 0 1 8 (150338341237739) false = box17503_10_gram270_left := by decide +kernel

def box17503_10_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram144_right 0 0 1 8 (150338341237739) true).map Grid.toRows)
def box17503_10_gram270_right : Option (Grid 11) := box17503_10_gram270_rightRows.map Grid.ofRows
theorem box17503_10_gram270_right_eq : splitChild? row17503Orientation.signs box17503_10_gram144_right 0 0 1 8 (150338341237739) true = box17503_10_gram270_right := by decide +kernel

def box17503_10_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram270_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_10_gram306_run0 : Option (Grid 11) := box17503_10_gram306_run0Rows.map Grid.ofRows
theorem box17503_10_gram306_run0_eq : (box17503_10_gram270_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram306_run0 := by decide +kernel

theorem box17503_10_gram306_run : box17503_10_gram270_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram306_run0 :=
  box17503_10_gram306_run0_eq

def box17503_10_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram306_run0 0 0 1 10 (73693011649733) false).map Grid.toRows)
def box17503_10_gram306_left : Option (Grid 11) := box17503_10_gram306_leftRows.map Grid.ofRows
theorem box17503_10_gram306_left_eq : splitChild? row17503Orientation.signs box17503_10_gram306_run0 0 0 1 10 (73693011649733) false = box17503_10_gram306_left := by decide +kernel

def box17503_10_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram306_run0 0 0 1 10 (73693011649733) true).map Grid.toRows)
def box17503_10_gram306_right : Option (Grid 11) := box17503_10_gram306_rightRows.map Grid.ofRows
theorem box17503_10_gram306_right_eq : splitChild? row17503Orientation.signs box17503_10_gram306_run0 0 0 1 10 (73693011649733) true = box17503_10_gram306_right := by decide +kernel

def box17503_10_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram306_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
def box17503_10_gram352_run0 : Option (Grid 11) := box17503_10_gram352_run0Rows.map Grid.ofRows
theorem box17503_10_gram352_run0_eq : (box17503_10_gram306_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_10_gram352_run0 := by decide +kernel

theorem box17503_10_gram352_run : box17503_10_gram306_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_10_gram352_run0 :=
  box17503_10_gram352_run0_eq

def box17503_10_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram352_run0 0 0 8 10 (-123794306852361) false).map Grid.toRows)
def box17503_10_gram352_left : Option (Grid 11) := box17503_10_gram352_leftRows.map Grid.ofRows
theorem box17503_10_gram352_left_eq : splitChild? row17503Orientation.signs box17503_10_gram352_run0 0 0 8 10 (-123794306852361) false = box17503_10_gram352_left := by decide +kernel

def box17503_10_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram352_run0 0 0 8 10 (-123794306852361) true).map Grid.toRows)
def box17503_10_gram352_right : Option (Grid 11) := box17503_10_gram352_rightRows.map Grid.ofRows
theorem box17503_10_gram352_right_eq : splitChild? row17503Orientation.signs box17503_10_gram352_run0 0 0 8 10 (-123794306852361) true = box17503_10_gram352_right := by decide +kernel

theorem box17503_10_gram421_run : box17503_10_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1_right

def box17503_10_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1_right 0 0 1 8 (101730432819178) false).map Grid.toRows)
def box17503_10_gram421_left : Option (Grid 11) := box17503_10_gram421_leftRows.map Grid.ofRows
theorem box17503_10_gram421_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1_right 0 0 1 8 (101730432819178) false = box17503_10_gram421_left := by decide +kernel

def box17503_10_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1_right 0 0 1 8 (101730432819178) true).map Grid.toRows)
def box17503_10_gram421_right : Option (Grid 11) := box17503_10_gram421_rightRows.map Grid.ofRows
theorem box17503_10_gram421_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1_right 0 0 1 8 (101730432819178) true = box17503_10_gram421_right := by decide +kernel

theorem box17503_10_gram427_run : box17503_10_gram421_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram421_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram421_right

def box17503_10_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram421_right 0 0 1 10 (48642364048420) false).map Grid.toRows)
def box17503_10_gram427_left : Option (Grid 11) := box17503_10_gram427_leftRows.map Grid.ofRows
theorem box17503_10_gram427_left_eq : splitChild? row17503Orientation.signs box17503_10_gram421_right 0 0 1 10 (48642364048420) false = box17503_10_gram427_left := by decide +kernel

def box17503_10_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram421_right 0 0 1 10 (48642364048420) true).map Grid.toRows)
def box17503_10_gram427_right : Option (Grid 11) := box17503_10_gram427_rightRows.map Grid.ofRows
theorem box17503_10_gram427_right_eq : splitChild? row17503Orientation.signs box17503_10_gram421_right 0 0 1 10 (48642364048420) true = box17503_10_gram427_right := by decide +kernel

theorem box17503_10_gram441_run : box17503_10_gram427_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram427_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram427_right

def box17503_10_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram427_right 0 0 8 10 (-48642364048421) false).map Grid.toRows)
def box17503_10_gram441_left : Option (Grid 11) := box17503_10_gram441_leftRows.map Grid.ofRows
theorem box17503_10_gram441_left_eq : splitChild? row17503Orientation.signs box17503_10_gram427_right 0 0 8 10 (-48642364048421) false = box17503_10_gram441_left := by decide +kernel

def box17503_10_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram427_right 0 0 8 10 (-48642364048421) true).map Grid.toRows)
def box17503_10_gram441_right : Option (Grid 11) := box17503_10_gram441_rightRows.map Grid.ofRows
theorem box17503_10_gram441_right_eq : splitChild? row17503Orientation.signs box17503_10_gram427_right 0 0 8 10 (-48642364048421) true = box17503_10_gram441_right := by decide +kernel

theorem box17503_10_gram442_run : box17503_10_gram441_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram441_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram441_left

def box17503_10_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram441_left 0 0 1 8 (150338341237739) false).map Grid.toRows)
def box17503_10_gram442_left : Option (Grid 11) := box17503_10_gram442_leftRows.map Grid.ofRows
theorem box17503_10_gram442_left_eq : splitChild? row17503Orientation.signs box17503_10_gram441_left 0 0 1 8 (150338341237739) false = box17503_10_gram442_left := by decide +kernel

def box17503_10_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram441_left 0 0 1 8 (150338341237739) true).map Grid.toRows)
def box17503_10_gram442_right : Option (Grid 11) := box17503_10_gram442_rightRows.map Grid.ofRows
theorem box17503_10_gram442_right_eq : splitChild? row17503Orientation.signs box17503_10_gram441_left 0 0 1 8 (150338341237739) true = box17503_10_gram442_right := by decide +kernel

def box17503_10_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram442_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_10_gram458_run0 : Option (Grid 11) := box17503_10_gram458_run0Rows.map Grid.ofRows
theorem box17503_10_gram458_run0_eq : (box17503_10_gram442_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram458_run0 := by decide +kernel

theorem box17503_10_gram458_run : box17503_10_gram442_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram458_run0 :=
  box17503_10_gram458_run0_eq

def box17503_10_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram458_run0 0 0 1 10 (73693011649733) false).map Grid.toRows)
def box17503_10_gram458_left : Option (Grid 11) := box17503_10_gram458_leftRows.map Grid.ofRows
theorem box17503_10_gram458_left_eq : splitChild? row17503Orientation.signs box17503_10_gram458_run0 0 0 1 10 (73693011649733) false = box17503_10_gram458_left := by decide +kernel

def box17503_10_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram458_run0 0 0 1 10 (73693011649733) true).map Grid.toRows)
def box17503_10_gram458_right : Option (Grid 11) := box17503_10_gram458_rightRows.map Grid.ofRows
theorem box17503_10_gram458_right_eq : splitChild? row17503Orientation.signs box17503_10_gram458_run0 0 0 1 10 (73693011649733) true = box17503_10_gram458_right := by decide +kernel

def box17503_10_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram458_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
def box17503_10_gram476_run0 : Option (Grid 11) := box17503_10_gram476_run0Rows.map Grid.ofRows
theorem box17503_10_gram476_run0_eq : (box17503_10_gram458_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_10_gram476_run0 := by decide +kernel

theorem box17503_10_gram476_run : box17503_10_gram458_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_10_gram476_run0 :=
  box17503_10_gram476_run0_eq

def box17503_10_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram476_run0 0 0 8 10 (-73693011649734) false).map Grid.toRows)
def box17503_10_gram476_left : Option (Grid 11) := box17503_10_gram476_leftRows.map Grid.ofRows
theorem box17503_10_gram476_left_eq : splitChild? row17503Orientation.signs box17503_10_gram476_run0 0 0 8 10 (-73693011649734) false = box17503_10_gram476_left := by decide +kernel

def box17503_10_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram476_run0 0 0 8 10 (-73693011649734) true).map Grid.toRows)
def box17503_10_gram476_right : Option (Grid 11) := box17503_10_gram476_rightRows.map Grid.ofRows
theorem box17503_10_gram476_right_eq : splitChild? row17503Orientation.signs box17503_10_gram476_run0 0 0 8 10 (-73693011649734) true = box17503_10_gram476_right := by decide +kernel

def box17503_10_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_10_gram536_run0 : Option (Grid 11) := box17503_10_gram536_run0Rows.map Grid.ofRows
theorem box17503_10_gram536_run0_eq : (box17503_10_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_10_gram536_run0 := by decide +kernel

theorem box17503_10_gram536_run : box17503_10_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_10_gram536_run0 :=
  box17503_10_gram536_run0_eq

def box17503_10_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram536_run0 0 0 8 10 (-98743659251047) false).map Grid.toRows)
def box17503_10_gram536_left : Option (Grid 11) := box17503_10_gram536_leftRows.map Grid.ofRows
theorem box17503_10_gram536_left_eq : splitChild? row17503Orientation.signs box17503_10_gram536_run0 0 0 8 10 (-98743659251047) false = box17503_10_gram536_left := by decide +kernel

def box17503_10_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram536_run0 0 0 8 10 (-98743659251047) true).map Grid.toRows)
def box17503_10_gram536_right : Option (Grid 11) := box17503_10_gram536_rightRows.map Grid.ofRows
theorem box17503_10_gram536_right_eq : splitChild? row17503Orientation.signs box17503_10_gram536_run0 0 0 8 10 (-98743659251047) true = box17503_10_gram536_right := by decide +kernel

def box17503_10_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram536_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_10_gram537_run0 : Option (Grid 11) := box17503_10_gram537_run0Rows.map Grid.ofRows
theorem box17503_10_gram537_run0_eq : (box17503_10_gram536_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_10_gram537_run0 := by decide +kernel

theorem box17503_10_gram537_run : box17503_10_gram536_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_10_gram537_run0 :=
  box17503_10_gram537_run0_eq

def box17503_10_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram537_run0 0 0 1 8 (101730432819178) false).map Grid.toRows)
def box17503_10_gram537_left : Option (Grid 11) := box17503_10_gram537_leftRows.map Grid.ofRows
theorem box17503_10_gram537_left_eq : splitChild? row17503Orientation.signs box17503_10_gram537_run0 0 0 1 8 (101730432819178) false = box17503_10_gram537_left := by decide +kernel

def box17503_10_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram537_run0 0 0 1 8 (101730432819178) true).map Grid.toRows)
def box17503_10_gram537_right : Option (Grid 11) := box17503_10_gram537_rightRows.map Grid.ofRows
theorem box17503_10_gram537_right_eq : splitChild? row17503Orientation.signs box17503_10_gram537_run0 0 0 1 8 (101730432819178) true = box17503_10_gram537_right := by decide +kernel

def box17503_10_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram537_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_10_gram538_run0 : Option (Grid 11) := box17503_10_gram538_run0Rows.map Grid.ofRows
theorem box17503_10_gram538_run0_eq : (box17503_10_gram537_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_10_gram538_run0 := by decide +kernel

theorem box17503_10_gram538_run : box17503_10_gram537_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_10_gram538_run0 :=
  box17503_10_gram538_run0_eq

def box17503_10_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram538_run0 0 0 1 10 (148844954453673) false).map Grid.toRows)
def box17503_10_gram538_left : Option (Grid 11) := box17503_10_gram538_leftRows.map Grid.ofRows
theorem box17503_10_gram538_left_eq : splitChild? row17503Orientation.signs box17503_10_gram538_run0 0 0 1 10 (148844954453673) false = box17503_10_gram538_left := by decide +kernel

def box17503_10_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram538_run0 0 0 1 10 (148844954453673) true).map Grid.toRows)
def box17503_10_gram538_right : Option (Grid 11) := box17503_10_gram538_rightRows.map Grid.ofRows
theorem box17503_10_gram538_right_eq : splitChild? row17503Orientation.signs box17503_10_gram538_run0 0 0 1 10 (148844954453673) true = box17503_10_gram538_right := by decide +kernel

theorem box17503_10_gram539_run : box17503_10_gram538_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram538_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram538_left

def box17503_10_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram538_left 0 0 8 10 (-148844954453674) false).map Grid.toRows)
def box17503_10_gram539_left : Option (Grid 11) := box17503_10_gram539_leftRows.map Grid.ofRows
theorem box17503_10_gram539_left_eq : splitChild? row17503Orientation.signs box17503_10_gram538_left 0 0 8 10 (-148844954453674) false = box17503_10_gram539_left := by decide +kernel

def box17503_10_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram538_left 0 0 8 10 (-148844954453674) true).map Grid.toRows)
def box17503_10_gram539_right : Option (Grid 11) := box17503_10_gram539_rightRows.map Grid.ofRows
theorem box17503_10_gram539_right_eq : splitChild? row17503Orientation.signs box17503_10_gram538_left 0 0 8 10 (-148844954453674) true = box17503_10_gram539_right := by decide +kernel

def box17503_10_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram538_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_10_gram620_run0 : Option (Grid 11) := box17503_10_gram620_run0Rows.map Grid.ofRows
theorem box17503_10_gram620_run0_eq : (box17503_10_gram538_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram620_run0 := by decide +kernel

theorem box17503_10_gram620_run : box17503_10_gram538_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_10_gram620_run0 :=
  box17503_10_gram620_run0_eq

def box17503_10_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram620_run0 0 0 8 10 (-148844954453674) false).map Grid.toRows)
def box17503_10_gram620_left : Option (Grid 11) := box17503_10_gram620_leftRows.map Grid.ofRows
theorem box17503_10_gram620_left_eq : splitChild? row17503Orientation.signs box17503_10_gram620_run0 0 0 8 10 (-148844954453674) false = box17503_10_gram620_left := by decide +kernel

def box17503_10_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram620_run0 0 0 8 10 (-148844954453674) true).map Grid.toRows)
def box17503_10_gram620_right : Option (Grid 11) := box17503_10_gram620_rightRows.map Grid.ofRows
theorem box17503_10_gram620_right_eq : splitChild? row17503Orientation.signs box17503_10_gram620_run0 0 0 8 10 (-148844954453674) true = box17503_10_gram620_right := by decide +kernel

theorem box17503_10_gram640_run : box17503_10_gram620_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram620_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram620_right

def box17503_10_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram620_right 0 0 1 8 (53122524400617) false).map Grid.toRows)
def box17503_10_gram640_left : Option (Grid 11) := box17503_10_gram640_leftRows.map Grid.ofRows
theorem box17503_10_gram640_left_eq : splitChild? row17503Orientation.signs box17503_10_gram620_right 0 0 1 8 (53122524400617) false = box17503_10_gram640_left := by decide +kernel

def box17503_10_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram620_right 0 0 1 8 (53122524400617) true).map Grid.toRows)
def box17503_10_gram640_right : Option (Grid 11) := box17503_10_gram640_rightRows.map Grid.ofRows
theorem box17503_10_gram640_right_eq : splitChild? row17503Orientation.signs box17503_10_gram620_right 0 0 1 8 (53122524400617) true = box17503_10_gram640_right := by decide +kernel

theorem box17503_10_gram652_run : box17503_10_gram640_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram640_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram640_right

def box17503_10_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram640_right 0 0 1 10 (173895602054986) false).map Grid.toRows)
def box17503_10_gram652_left : Option (Grid 11) := box17503_10_gram652_leftRows.map Grid.ofRows
theorem box17503_10_gram652_left_eq : splitChild? row17503Orientation.signs box17503_10_gram640_right 0 0 1 10 (173895602054986) false = box17503_10_gram652_left := by decide +kernel

def box17503_10_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram640_right 0 0 1 10 (173895602054986) true).map Grid.toRows)
def box17503_10_gram652_right : Option (Grid 11) := box17503_10_gram652_rightRows.map Grid.ofRows
theorem box17503_10_gram652_right_eq : splitChild? row17503Orientation.signs box17503_10_gram640_right 0 0 1 10 (173895602054986) true = box17503_10_gram652_right := by decide +kernel

theorem box17503_10_gram699_run : box17503_10_gram537_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram537_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram537_right

def box17503_10_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram537_right 0 0 1 10 (148844954453673) false).map Grid.toRows)
def box17503_10_gram699_left : Option (Grid 11) := box17503_10_gram699_leftRows.map Grid.ofRows
theorem box17503_10_gram699_left_eq : splitChild? row17503Orientation.signs box17503_10_gram537_right 0 0 1 10 (148844954453673) false = box17503_10_gram699_left := by decide +kernel

def box17503_10_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram537_right 0 0 1 10 (148844954453673) true).map Grid.toRows)
def box17503_10_gram699_right : Option (Grid 11) := box17503_10_gram699_rightRows.map Grid.ofRows
theorem box17503_10_gram699_right_eq : splitChild? row17503Orientation.signs box17503_10_gram537_right 0 0 1 10 (148844954453673) true = box17503_10_gram699_right := by decide +kernel

def box17503_10_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram699_left.bind (run row17503Orientation.signs 1 0x61a4))).map Grid.toRows)
def box17503_10_gram700_run0 : Option (Grid 11) := box17503_10_gram700_run0Rows.map Grid.ofRows
theorem box17503_10_gram700_run0_eq : (box17503_10_gram699_left.bind (run row17503Orientation.signs 1 0x61a4)) = box17503_10_gram700_run0 := by decide +kernel

theorem box17503_10_gram700_run : box17503_10_gram699_left.bind (run row17503Orientation.signs 1 0x61a4) = box17503_10_gram700_run0 :=
  box17503_10_gram700_run0_eq

def box17503_10_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram700_run0 0 0 8 10 (-148844954453674) false).map Grid.toRows)
def box17503_10_gram700_left : Option (Grid 11) := box17503_10_gram700_leftRows.map Grid.ofRows
theorem box17503_10_gram700_left_eq : splitChild? row17503Orientation.signs box17503_10_gram700_run0 0 0 8 10 (-148844954453674) false = box17503_10_gram700_left := by decide +kernel

def box17503_10_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram700_run0 0 0 8 10 (-148844954453674) true).map Grid.toRows)
def box17503_10_gram700_right : Option (Grid 11) := box17503_10_gram700_rightRows.map Grid.ofRows
theorem box17503_10_gram700_right_eq : splitChild? row17503Orientation.signs box17503_10_gram700_run0 0 0 8 10 (-148844954453674) true = box17503_10_gram700_right := by decide +kernel

def box17503_10_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram700_left.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285))).map Grid.toRows)
def box17503_10_gram701_run0 : Option (Grid 11) := box17503_10_gram701_run0Rows.map Grid.ofRows
theorem box17503_10_gram701_run0_eq : (box17503_10_gram700_left.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285)) = box17503_10_gram701_run0 := by decide +kernel

theorem box17503_10_gram701_run : box17503_10_gram700_left.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285) = box17503_10_gram701_run0 :=
  box17503_10_gram701_run0_eq

def box17503_10_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram701_run0 0 0 1 8 (150338341237739) false).map Grid.toRows)
def box17503_10_gram701_left : Option (Grid 11) := box17503_10_gram701_leftRows.map Grid.ofRows
theorem box17503_10_gram701_left_eq : splitChild? row17503Orientation.signs box17503_10_gram701_run0 0 0 1 8 (150338341237739) false = box17503_10_gram701_left := by decide +kernel

def box17503_10_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram701_run0 0 0 1 8 (150338341237739) true).map Grid.toRows)
def box17503_10_gram701_right : Option (Grid 11) := box17503_10_gram701_rightRows.map Grid.ofRows
theorem box17503_10_gram701_right_eq : splitChild? row17503Orientation.signs box17503_10_gram701_run0 0 0 1 8 (150338341237739) true = box17503_10_gram701_right := by decide +kernel

theorem box17503_10_gram702_run : box17503_10_gram701_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram701_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram701_left

def box17503_10_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram701_left 0 0 1 10 (123794306852360) false).map Grid.toRows)
def box17503_10_gram702_left : Option (Grid 11) := box17503_10_gram702_leftRows.map Grid.ofRows
theorem box17503_10_gram702_left_eq : splitChild? row17503Orientation.signs box17503_10_gram701_left 0 0 1 10 (123794306852360) false = box17503_10_gram702_left := by decide +kernel

def box17503_10_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram701_left 0 0 1 10 (123794306852360) true).map Grid.toRows)
def box17503_10_gram702_right : Option (Grid 11) := box17503_10_gram702_rightRows.map Grid.ofRows
theorem box17503_10_gram702_right_eq : splitChild? row17503Orientation.signs box17503_10_gram701_left 0 0 1 10 (123794306852360) true = box17503_10_gram702_right := by decide +kernel

theorem box17503_10_gram760_run : box17503_10_gram700_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram700_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram700_right

def box17503_10_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram700_right 0 0 1 8 (150338341237739) false).map Grid.toRows)
def box17503_10_gram760_left : Option (Grid 11) := box17503_10_gram760_leftRows.map Grid.ofRows
theorem box17503_10_gram760_left_eq : splitChild? row17503Orientation.signs box17503_10_gram700_right 0 0 1 8 (150338341237739) false = box17503_10_gram760_left := by decide +kernel

def box17503_10_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram700_right 0 0 1 8 (150338341237739) true).map Grid.toRows)
def box17503_10_gram760_right : Option (Grid 11) := box17503_10_gram760_rightRows.map Grid.ofRows
theorem box17503_10_gram760_right_eq : splitChild? row17503Orientation.signs box17503_10_gram700_right 0 0 1 8 (150338341237739) true = box17503_10_gram760_right := by decide +kernel

theorem box17503_10_gram761_run : box17503_10_gram760_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram760_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram760_left

def box17503_10_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram760_left 0 0 8 10 (-123794306852361) false).map Grid.toRows)
def box17503_10_gram761_left : Option (Grid 11) := box17503_10_gram761_leftRows.map Grid.ofRows
theorem box17503_10_gram761_left_eq : splitChild? row17503Orientation.signs box17503_10_gram760_left 0 0 8 10 (-123794306852361) false = box17503_10_gram761_left := by decide +kernel

def box17503_10_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram760_left 0 0 8 10 (-123794306852361) true).map Grid.toRows)
def box17503_10_gram761_right : Option (Grid 11) := box17503_10_gram761_rightRows.map Grid.ofRows
theorem box17503_10_gram761_right_eq : splitChild? row17503Orientation.signs box17503_10_gram760_left 0 0 8 10 (-123794306852361) true = box17503_10_gram761_right := by decide +kernel

def box17503_10_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram761_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_10_gram762_run0 : Option (Grid 11) := box17503_10_gram762_run0Rows.map Grid.ofRows
theorem box17503_10_gram762_run0_eq : (box17503_10_gram761_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_10_gram762_run0 := by decide +kernel

theorem box17503_10_gram762_run : box17503_10_gram761_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_10_gram762_run0 :=
  box17503_10_gram762_run0_eq

def box17503_10_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram762_run0 0 0 1 10 (123794306852360) false).map Grid.toRows)
def box17503_10_gram762_left : Option (Grid 11) := box17503_10_gram762_leftRows.map Grid.ofRows
theorem box17503_10_gram762_left_eq : splitChild? row17503Orientation.signs box17503_10_gram762_run0 0 0 1 10 (123794306852360) false = box17503_10_gram762_left := by decide +kernel

def box17503_10_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram762_run0 0 0 1 10 (123794306852360) true).map Grid.toRows)
def box17503_10_gram762_right : Option (Grid 11) := box17503_10_gram762_rightRows.map Grid.ofRows
theorem box17503_10_gram762_right_eq : splitChild? row17503Orientation.signs box17503_10_gram762_run0 0 0 1 10 (123794306852360) true = box17503_10_gram762_right := by decide +kernel

theorem box17503_10_gram817_run : box17503_10_gram761_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram761_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram761_right

def box17503_10_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram761_right 0 0 1 10 (123794306852360) false).map Grid.toRows)
def box17503_10_gram817_left : Option (Grid 11) := box17503_10_gram817_leftRows.map Grid.ofRows
theorem box17503_10_gram817_left_eq : splitChild? row17503Orientation.signs box17503_10_gram761_right 0 0 1 10 (123794306852360) false = box17503_10_gram817_left := by decide +kernel

def box17503_10_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram761_right 0 0 1 10 (123794306852360) true).map Grid.toRows)
def box17503_10_gram817_right : Option (Grid 11) := box17503_10_gram817_rightRows.map Grid.ofRows
theorem box17503_10_gram817_right_eq : splitChild? row17503Orientation.signs box17503_10_gram761_right 0 0 1 10 (123794306852360) true = box17503_10_gram817_right := by decide +kernel

def box17503_10_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram760_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_10_gram866_run0 : Option (Grid 11) := box17503_10_gram866_run0Rows.map Grid.ofRows
theorem box17503_10_gram866_run0_eq : (box17503_10_gram760_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram866_run0 := by decide +kernel

theorem box17503_10_gram866_run : box17503_10_gram760_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram866_run0 :=
  box17503_10_gram866_run0_eq

def box17503_10_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram866_run0 0 0 8 10 (-123794306852361) false).map Grid.toRows)
def box17503_10_gram866_left : Option (Grid 11) := box17503_10_gram866_leftRows.map Grid.ofRows
theorem box17503_10_gram866_left_eq : splitChild? row17503Orientation.signs box17503_10_gram866_run0 0 0 8 10 (-123794306852361) false = box17503_10_gram866_left := by decide +kernel

def box17503_10_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram866_run0 0 0 8 10 (-123794306852361) true).map Grid.toRows)
def box17503_10_gram866_right : Option (Grid 11) := box17503_10_gram866_rightRows.map Grid.ofRows
theorem box17503_10_gram866_right_eq : splitChild? row17503Orientation.signs box17503_10_gram866_run0 0 0 8 10 (-123794306852361) true = box17503_10_gram866_right := by decide +kernel

theorem box17503_10_gram904_run : box17503_10_gram866_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram866_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram866_right

def box17503_10_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram866_right 0 0 1 10 (123794306852360) false).map Grid.toRows)
def box17503_10_gram904_left : Option (Grid 11) := box17503_10_gram904_leftRows.map Grid.ofRows
theorem box17503_10_gram904_left_eq : splitChild? row17503Orientation.signs box17503_10_gram866_right 0 0 1 10 (123794306852360) false = box17503_10_gram904_left := by decide +kernel

def box17503_10_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram866_right 0 0 1 10 (123794306852360) true).map Grid.toRows)
def box17503_10_gram904_right : Option (Grid 11) := box17503_10_gram904_rightRows.map Grid.ofRows
theorem box17503_10_gram904_right_eq : splitChild? row17503Orientation.signs box17503_10_gram866_right 0 0 1 10 (123794306852360) true = box17503_10_gram904_right := by decide +kernel

theorem box17503_10_gram905_run : box17503_10_gram904_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram904_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram904_left

def box17503_10_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram904_left 0 0 1 8 (174642295447019) false).map Grid.toRows)
def box17503_10_gram905_left : Option (Grid 11) := box17503_10_gram905_leftRows.map Grid.ofRows
theorem box17503_10_gram905_left_eq : splitChild? row17503Orientation.signs box17503_10_gram904_left 0 0 1 8 (174642295447019) false = box17503_10_gram905_left := by decide +kernel

def box17503_10_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram904_left 0 0 1 8 (174642295447019) true).map Grid.toRows)
def box17503_10_gram905_right : Option (Grid 11) := box17503_10_gram905_rightRows.map Grid.ofRows
theorem box17503_10_gram905_right_eq : splitChild? row17503Orientation.signs box17503_10_gram904_left 0 0 1 8 (174642295447019) true = box17503_10_gram905_right := by decide +kernel

def box17503_10_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram905_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_10_gram935_run0 : Option (Grid 11) := box17503_10_gram935_run0Rows.map Grid.ofRows
theorem box17503_10_gram935_run0_eq : (box17503_10_gram905_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram935_run0 := by decide +kernel

theorem box17503_10_gram935_run : box17503_10_gram905_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram935_run0 :=
  box17503_10_gram935_run0_eq

def box17503_10_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram935_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
def box17503_10_gram935_left : Option (Grid 11) := box17503_10_gram935_leftRows.map Grid.ofRows
theorem box17503_10_gram935_left_eq : splitChild? row17503Orientation.signs box17503_10_gram935_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram935_left := by decide +kernel

def box17503_10_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram935_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
def box17503_10_gram935_right : Option (Grid 11) := box17503_10_gram935_rightRows.map Grid.ofRows
theorem box17503_10_gram935_right_eq : splitChild? row17503Orientation.signs box17503_10_gram935_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram935_right := by decide +kernel

def box17503_10_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram904_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_10_gram968_run0 : Option (Grid 11) := box17503_10_gram968_run0Rows.map Grid.ofRows
theorem box17503_10_gram968_run0_eq : (box17503_10_gram904_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_10_gram968_run0 := by decide +kernel

theorem box17503_10_gram968_run : box17503_10_gram904_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_10_gram968_run0 :=
  box17503_10_gram968_run0_eq

def box17503_10_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram968_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
def box17503_10_gram968_left : Option (Grid 11) := box17503_10_gram968_leftRows.map Grid.ofRows
theorem box17503_10_gram968_left_eq : splitChild? row17503Orientation.signs box17503_10_gram968_run0 0 0 1 8 (174642295447019) false = box17503_10_gram968_left := by decide +kernel

def box17503_10_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram968_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
def box17503_10_gram968_right : Option (Grid 11) := box17503_10_gram968_rightRows.map Grid.ofRows
theorem box17503_10_gram968_right_eq : splitChild? row17503Orientation.signs box17503_10_gram968_run0 0 0 1 8 (174642295447019) true = box17503_10_gram968_right := by decide +kernel

def box17503_10_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram699_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
def box17503_10_gram999_run0 : Option (Grid 11) := box17503_10_gram999_run0Rows.map Grid.ofRows
theorem box17503_10_gram999_run0_eq : (box17503_10_gram699_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_10_gram999_run0 := by decide +kernel

theorem box17503_10_gram999_run : box17503_10_gram699_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_10_gram999_run0 :=
  box17503_10_gram999_run0_eq

def box17503_10_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram999_run0 0 0 8 10 (-148844954453674) false).map Grid.toRows)
def box17503_10_gram999_left : Option (Grid 11) := box17503_10_gram999_leftRows.map Grid.ofRows
theorem box17503_10_gram999_left_eq : splitChild? row17503Orientation.signs box17503_10_gram999_run0 0 0 8 10 (-148844954453674) false = box17503_10_gram999_left := by decide +kernel

def box17503_10_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram999_run0 0 0 8 10 (-148844954453674) true).map Grid.toRows)
def box17503_10_gram999_right : Option (Grid 11) := box17503_10_gram999_rightRows.map Grid.ofRows
theorem box17503_10_gram999_right_eq : splitChild? row17503Orientation.signs box17503_10_gram999_run0 0 0 8 10 (-148844954453674) true = box17503_10_gram999_right := by decide +kernel

theorem box17503_10_gram1001_run : box17503_10_gram999_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram999_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram999_right

def box17503_10_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram999_right 0 0 1 8 (150338341237739) false).map Grid.toRows)
def box17503_10_gram1001_left : Option (Grid 11) := box17503_10_gram1001_leftRows.map Grid.ofRows
theorem box17503_10_gram1001_left_eq : splitChild? row17503Orientation.signs box17503_10_gram999_right 0 0 1 8 (150338341237739) false = box17503_10_gram1001_left := by decide +kernel

def box17503_10_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram999_right 0 0 1 8 (150338341237739) true).map Grid.toRows)
def box17503_10_gram1001_right : Option (Grid 11) := box17503_10_gram1001_rightRows.map Grid.ofRows
theorem box17503_10_gram1001_right_eq : splitChild? row17503Orientation.signs box17503_10_gram999_right 0 0 1 8 (150338341237739) true = box17503_10_gram1001_right := by decide +kernel

theorem box17503_10_gram1002_run : box17503_10_gram1001_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1001_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1001_left

def box17503_10_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1001_left 0 0 1 10 (173895602054986) false).map Grid.toRows)
def box17503_10_gram1002_left : Option (Grid 11) := box17503_10_gram1002_leftRows.map Grid.ofRows
theorem box17503_10_gram1002_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1001_left 0 0 1 10 (173895602054986) false = box17503_10_gram1002_left := by decide +kernel

def box17503_10_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1001_left 0 0 1 10 (173895602054986) true).map Grid.toRows)
def box17503_10_gram1002_right : Option (Grid 11) := box17503_10_gram1002_rightRows.map Grid.ofRows
theorem box17503_10_gram1002_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1001_left 0 0 1 10 (173895602054986) true = box17503_10_gram1002_right := by decide +kernel

theorem box17503_10_gram1003_run : box17503_10_gram1002_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1002_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1002_left

def box17503_10_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1002_left 0 0 8 10 (-123794306852361) false).map Grid.toRows)
def box17503_10_gram1003_left : Option (Grid 11) := box17503_10_gram1003_leftRows.map Grid.ofRows
theorem box17503_10_gram1003_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1002_left 0 0 8 10 (-123794306852361) false = box17503_10_gram1003_left := by decide +kernel

def box17503_10_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1002_left 0 0 8 10 (-123794306852361) true).map Grid.toRows)
def box17503_10_gram1003_right : Option (Grid 11) := box17503_10_gram1003_rightRows.map Grid.ofRows
theorem box17503_10_gram1003_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1002_left 0 0 8 10 (-123794306852361) true = box17503_10_gram1003_right := by decide +kernel

theorem box17503_10_gram1062_run : box17503_10_gram536_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram536_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram536_right

def box17503_10_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram536_right 0 0 1 8 (101730432819178) false).map Grid.toRows)
def box17503_10_gram1062_left : Option (Grid 11) := box17503_10_gram1062_leftRows.map Grid.ofRows
theorem box17503_10_gram1062_left_eq : splitChild? row17503Orientation.signs box17503_10_gram536_right 0 0 1 8 (101730432819178) false = box17503_10_gram1062_left := by decide +kernel

def box17503_10_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram536_right 0 0 1 8 (101730432819178) true).map Grid.toRows)
def box17503_10_gram1062_right : Option (Grid 11) := box17503_10_gram1062_rightRows.map Grid.ofRows
theorem box17503_10_gram1062_right_eq : splitChild? row17503Orientation.signs box17503_10_gram536_right 0 0 1 8 (101730432819178) true = box17503_10_gram1062_right := by decide +kernel

def box17503_10_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1062_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_10_gram1063_run0 : Option (Grid 11) := box17503_10_gram1063_run0Rows.map Grid.ofRows
theorem box17503_10_gram1063_run0_eq : (box17503_10_gram1062_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_10_gram1063_run0 := by decide +kernel

theorem box17503_10_gram1063_run : box17503_10_gram1062_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_10_gram1063_run0 :=
  box17503_10_gram1063_run0_eq

def box17503_10_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1063_run0 0 0 1 10 (148844954453673) false).map Grid.toRows)
def box17503_10_gram1063_left : Option (Grid 11) := box17503_10_gram1063_leftRows.map Grid.ofRows
theorem box17503_10_gram1063_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1063_run0 0 0 1 10 (148844954453673) false = box17503_10_gram1063_left := by decide +kernel

def box17503_10_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1063_run0 0 0 1 10 (148844954453673) true).map Grid.toRows)
def box17503_10_gram1063_right : Option (Grid 11) := box17503_10_gram1063_rightRows.map Grid.ofRows
theorem box17503_10_gram1063_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1063_run0 0 0 1 10 (148844954453673) true = box17503_10_gram1063_right := by decide +kernel

theorem box17503_10_gram1120_run : box17503_10_gram1062_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1062_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1062_right

def box17503_10_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1062_right 0 0 1 10 (148844954453673) false).map Grid.toRows)
def box17503_10_gram1120_left : Option (Grid 11) := box17503_10_gram1120_leftRows.map Grid.ofRows
theorem box17503_10_gram1120_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1062_right 0 0 1 10 (148844954453673) false = box17503_10_gram1120_left := by decide +kernel

def box17503_10_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1062_right 0 0 1 10 (148844954453673) true).map Grid.toRows)
def box17503_10_gram1120_right : Option (Grid 11) := box17503_10_gram1120_rightRows.map Grid.ofRows
theorem box17503_10_gram1120_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1062_right 0 0 1 10 (148844954453673) true = box17503_10_gram1120_right := by decide +kernel

theorem box17503_10_gram1121_run : box17503_10_gram1120_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1120_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1120_left

def box17503_10_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1120_left 0 0 8 10 (-48642364048421) false).map Grid.toRows)
def box17503_10_gram1121_left : Option (Grid 11) := box17503_10_gram1121_leftRows.map Grid.ofRows
theorem box17503_10_gram1121_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1120_left 0 0 8 10 (-48642364048421) false = box17503_10_gram1121_left := by decide +kernel

def box17503_10_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1120_left 0 0 8 10 (-48642364048421) true).map Grid.toRows)
def box17503_10_gram1121_right : Option (Grid 11) := box17503_10_gram1121_rightRows.map Grid.ofRows
theorem box17503_10_gram1121_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1120_left 0 0 8 10 (-48642364048421) true = box17503_10_gram1121_right := by decide +kernel

theorem box17503_10_gram1122_run : box17503_10_gram1121_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1121_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1121_left

def box17503_10_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1121_left 0 0 1 8 (150338341237739) false).map Grid.toRows)
def box17503_10_gram1122_left : Option (Grid 11) := box17503_10_gram1122_leftRows.map Grid.ofRows
theorem box17503_10_gram1122_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1121_left 0 0 1 8 (150338341237739) false = box17503_10_gram1122_left := by decide +kernel

def box17503_10_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1121_left 0 0 1 8 (150338341237739) true).map Grid.toRows)
def box17503_10_gram1122_right : Option (Grid 11) := box17503_10_gram1122_rightRows.map Grid.ofRows
theorem box17503_10_gram1122_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1121_left 0 0 1 8 (150338341237739) true = box17503_10_gram1122_right := by decide +kernel

def box17503_10_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1122_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_10_gram1123_run0 : Option (Grid 11) := box17503_10_gram1123_run0Rows.map Grid.ofRows
theorem box17503_10_gram1123_run0_eq : (box17503_10_gram1122_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1123_run0 := by decide +kernel

theorem box17503_10_gram1123_run : box17503_10_gram1122_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1123_run0 :=
  box17503_10_gram1123_run0_eq

def box17503_10_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1123_run0 0 0 1 10 (123794306852360) false).map Grid.toRows)
def box17503_10_gram1123_left : Option (Grid 11) := box17503_10_gram1123_leftRows.map Grid.ofRows
theorem box17503_10_gram1123_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1123_run0 0 0 1 10 (123794306852360) false = box17503_10_gram1123_left := by decide +kernel

def box17503_10_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1123_run0 0 0 1 10 (123794306852360) true).map Grid.toRows)
def box17503_10_gram1123_right : Option (Grid 11) := box17503_10_gram1123_rightRows.map Grid.ofRows
theorem box17503_10_gram1123_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1123_run0 0 0 1 10 (123794306852360) true = box17503_10_gram1123_right := by decide +kernel

def box17503_10_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1122_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_10_gram1184_run0 : Option (Grid 11) := box17503_10_gram1184_run0Rows.map Grid.ofRows
theorem box17503_10_gram1184_run0_eq : (box17503_10_gram1122_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram1184_run0 := by decide +kernel

theorem box17503_10_gram1184_run : box17503_10_gram1122_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram1184_run0 :=
  box17503_10_gram1184_run0_eq

def box17503_10_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1184_run0 0 0 1 10 (123794306852360) false).map Grid.toRows)
def box17503_10_gram1184_left : Option (Grid 11) := box17503_10_gram1184_leftRows.map Grid.ofRows
theorem box17503_10_gram1184_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1184_run0 0 0 1 10 (123794306852360) false = box17503_10_gram1184_left := by decide +kernel

def box17503_10_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1184_run0 0 0 1 10 (123794306852360) true).map Grid.toRows)
def box17503_10_gram1184_right : Option (Grid 11) := box17503_10_gram1184_rightRows.map Grid.ofRows
theorem box17503_10_gram1184_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1184_run0 0 0 1 10 (123794306852360) true = box17503_10_gram1184_right := by decide +kernel

theorem box17503_10_gram1185_run : box17503_10_gram1184_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1184_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1184_left

def box17503_10_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1184_left 0 0 8 10 (-73693011649734) false).map Grid.toRows)
def box17503_10_gram1185_left : Option (Grid 11) := box17503_10_gram1185_leftRows.map Grid.ofRows
theorem box17503_10_gram1185_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1184_left 0 0 8 10 (-73693011649734) false = box17503_10_gram1185_left := by decide +kernel

def box17503_10_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1184_left 0 0 8 10 (-73693011649734) true).map Grid.toRows)
def box17503_10_gram1185_right : Option (Grid 11) := box17503_10_gram1185_rightRows.map Grid.ofRows
theorem box17503_10_gram1185_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1184_left 0 0 8 10 (-73693011649734) true = box17503_10_gram1185_right := by decide +kernel

theorem box17503_10_gram1186_run : box17503_10_gram1185_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1185_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1185_left

def box17503_10_gram1186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1185_left 0 0 1 8 (174642295447019) false).map Grid.toRows)
def box17503_10_gram1186_left : Option (Grid 11) := box17503_10_gram1186_leftRows.map Grid.ofRows
theorem box17503_10_gram1186_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1185_left 0 0 1 8 (174642295447019) false = box17503_10_gram1186_left := by decide +kernel

def box17503_10_gram1186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1185_left 0 0 1 8 (174642295447019) true).map Grid.toRows)
def box17503_10_gram1186_right : Option (Grid 11) := box17503_10_gram1186_rightRows.map Grid.ofRows
theorem box17503_10_gram1186_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1185_left 0 0 1 8 (174642295447019) true = box17503_10_gram1186_right := by decide +kernel

def box17503_10_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1186_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_10_gram1204_run0 : Option (Grid 11) := box17503_10_gram1204_run0Rows.map Grid.ofRows
theorem box17503_10_gram1204_run0_eq : (box17503_10_gram1186_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram1204_run0 := by decide +kernel

theorem box17503_10_gram1204_run : box17503_10_gram1186_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram1204_run0 :=
  box17503_10_gram1204_run0_eq

def box17503_10_gram1204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1204_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
def box17503_10_gram1204_left : Option (Grid 11) := box17503_10_gram1204_leftRows.map Grid.ofRows
theorem box17503_10_gram1204_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1204_run0 0 0 1 10 (111268983051703) false = box17503_10_gram1204_left := by decide +kernel

def box17503_10_gram1204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1204_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
def box17503_10_gram1204_right : Option (Grid 11) := box17503_10_gram1204_rightRows.map Grid.ofRows
theorem box17503_10_gram1204_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1204_run0 0 0 1 10 (111268983051703) true = box17503_10_gram1204_right := by decide +kernel

theorem box17503_10_gram1253_run : box17503_10_gram1185_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1185_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1185_right

def box17503_10_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1185_right 0 0 1 8 (174642295447019) false).map Grid.toRows)
def box17503_10_gram1253_left : Option (Grid 11) := box17503_10_gram1253_leftRows.map Grid.ofRows
theorem box17503_10_gram1253_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1185_right 0 0 1 8 (174642295447019) false = box17503_10_gram1253_left := by decide +kernel

def box17503_10_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1185_right 0 0 1 8 (174642295447019) true).map Grid.toRows)
def box17503_10_gram1253_right : Option (Grid 11) := box17503_10_gram1253_rightRows.map Grid.ofRows
theorem box17503_10_gram1253_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1185_right 0 0 1 8 (174642295447019) true = box17503_10_gram1253_right := by decide +kernel

def box17503_10_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1184_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_10_gram1292_run0 : Option (Grid 11) := box17503_10_gram1292_run0Rows.map Grid.ofRows
theorem box17503_10_gram1292_run0_eq : (box17503_10_gram1184_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_10_gram1292_run0 := by decide +kernel

theorem box17503_10_gram1292_run : box17503_10_gram1184_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_10_gram1292_run0 :=
  box17503_10_gram1292_run0_eq

def box17503_10_gram1292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1292_run0 0 0 8 10 (-73693011649734) false).map Grid.toRows)
def box17503_10_gram1292_left : Option (Grid 11) := box17503_10_gram1292_leftRows.map Grid.ofRows
theorem box17503_10_gram1292_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1292_run0 0 0 8 10 (-73693011649734) false = box17503_10_gram1292_left := by decide +kernel

def box17503_10_gram1292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1292_run0 0 0 8 10 (-73693011649734) true).map Grid.toRows)
def box17503_10_gram1292_right : Option (Grid 11) := box17503_10_gram1292_rightRows.map Grid.ofRows
theorem box17503_10_gram1292_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1292_run0 0 0 8 10 (-73693011649734) true = box17503_10_gram1292_right := by decide +kernel

theorem box17503_10_gram1293_run : box17503_10_gram1292_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1292_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1292_left

def box17503_10_gram1293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1292_left 0 0 1 8 (174642295447019) false).map Grid.toRows)
def box17503_10_gram1293_left : Option (Grid 11) := box17503_10_gram1293_leftRows.map Grid.ofRows
theorem box17503_10_gram1293_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1292_left 0 0 1 8 (174642295447019) false = box17503_10_gram1293_left := by decide +kernel

def box17503_10_gram1293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1292_left 0 0 1 8 (174642295447019) true).map Grid.toRows)
def box17503_10_gram1293_right : Option (Grid 11) := box17503_10_gram1293_rightRows.map Grid.ofRows
theorem box17503_10_gram1293_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1292_left 0 0 1 8 (174642295447019) true = box17503_10_gram1293_right := by decide +kernel

theorem box17503_10_gram1294_run : box17503_10_gram1293_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1293_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1293_left

def box17503_10_gram1294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1293_left 0 0 1 10 (136319630653016) false).map Grid.toRows)
def box17503_10_gram1294_left : Option (Grid 11) := box17503_10_gram1294_leftRows.map Grid.ofRows
theorem box17503_10_gram1294_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1293_left 0 0 1 10 (136319630653016) false = box17503_10_gram1294_left := by decide +kernel

def box17503_10_gram1294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1293_left 0 0 1 10 (136319630653016) true).map Grid.toRows)
def box17503_10_gram1294_right : Option (Grid 11) := box17503_10_gram1294_rightRows.map Grid.ofRows
theorem box17503_10_gram1294_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1293_left 0 0 1 10 (136319630653016) true = box17503_10_gram1294_right := by decide +kernel

def box17503_10_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1293_right.bind (run row17503Orientation.signs 3 0x519891a88431))).map Grid.toRows)
def box17503_10_gram1323_run0 : Option (Grid 11) := box17503_10_gram1323_run0Rows.map Grid.ofRows
theorem box17503_10_gram1323_run0_eq : (box17503_10_gram1293_right.bind (run row17503Orientation.signs 3 0x519891a88431)) = box17503_10_gram1323_run0 := by decide +kernel

theorem box17503_10_gram1323_run : box17503_10_gram1293_right.bind (run row17503Orientation.signs 3 0x519891a88431) = box17503_10_gram1323_run0 :=
  box17503_10_gram1323_run0_eq

def box17503_10_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1323_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
def box17503_10_gram1323_left : Option (Grid 11) := box17503_10_gram1323_leftRows.map Grid.ofRows
theorem box17503_10_gram1323_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1323_run0 0 0 1 10 (136319630653016) false = box17503_10_gram1323_left := by decide +kernel

def box17503_10_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1323_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
def box17503_10_gram1323_right : Option (Grid 11) := box17503_10_gram1323_rightRows.map Grid.ofRows
theorem box17503_10_gram1323_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1323_run0 0 0 1 10 (136319630653016) true = box17503_10_gram1323_right := by decide +kernel

theorem box17503_10_gram1352_run : box17503_10_gram1292_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1292_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1292_right

def box17503_10_gram1352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1292_right 0 0 1 8 (174642295447019) false).map Grid.toRows)
def box17503_10_gram1352_left : Option (Grid 11) := box17503_10_gram1352_leftRows.map Grid.ofRows
theorem box17503_10_gram1352_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1292_right 0 0 1 8 (174642295447019) false = box17503_10_gram1352_left := by decide +kernel

def box17503_10_gram1352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1292_right 0 0 1 8 (174642295447019) true).map Grid.toRows)
def box17503_10_gram1352_right : Option (Grid 11) := box17503_10_gram1352_rightRows.map Grid.ofRows
theorem box17503_10_gram1352_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1292_right 0 0 1 8 (174642295447019) true = box17503_10_gram1352_right := by decide +kernel

def box17503_10_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1352_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_10_gram1368_run0 : Option (Grid 11) := box17503_10_gram1368_run0Rows.map Grid.ofRows
theorem box17503_10_gram1368_run0_eq : (box17503_10_gram1352_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram1368_run0 := by decide +kernel

theorem box17503_10_gram1368_run : box17503_10_gram1352_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram1368_run0 :=
  box17503_10_gram1368_run0_eq

def box17503_10_gram1368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1368_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
def box17503_10_gram1368_left : Option (Grid 11) := box17503_10_gram1368_leftRows.map Grid.ofRows
theorem box17503_10_gram1368_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1368_run0 0 0 1 10 (136319630653016) false = box17503_10_gram1368_left := by decide +kernel

def box17503_10_gram1368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1368_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
def box17503_10_gram1368_right : Option (Grid 11) := box17503_10_gram1368_rightRows.map Grid.ofRows
theorem box17503_10_gram1368_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1368_run0 0 0 1 10 (136319630653016) true = box17503_10_gram1368_right := by decide +kernel

theorem box17503_10_gram1369_run : box17503_10_gram1368_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1368_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1368_left

def box17503_10_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1368_left 0 0 8 10 (-61167687849078) false).map Grid.toRows)
def box17503_10_gram1369_left : Option (Grid 11) := box17503_10_gram1369_leftRows.map Grid.ofRows
theorem box17503_10_gram1369_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1368_left 0 0 8 10 (-61167687849078) false = box17503_10_gram1369_left := by decide +kernel

def box17503_10_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1368_left 0 0 8 10 (-61167687849078) true).map Grid.toRows)
def box17503_10_gram1369_right : Option (Grid 11) := box17503_10_gram1369_rightRows.map Grid.ofRows
theorem box17503_10_gram1369_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1368_left 0 0 8 10 (-61167687849078) true = box17503_10_gram1369_right := by decide +kernel

theorem box17503_10_gram1407_run : box17503_10_gram1121_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1121_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1121_right

def box17503_10_gram1407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1121_right 0 0 1 8 (150338341237739) false).map Grid.toRows)
def box17503_10_gram1407_left : Option (Grid 11) := box17503_10_gram1407_leftRows.map Grid.ofRows
theorem box17503_10_gram1407_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1121_right 0 0 1 8 (150338341237739) false = box17503_10_gram1407_left := by decide +kernel

def box17503_10_gram1407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1121_right 0 0 1 8 (150338341237739) true).map Grid.toRows)
def box17503_10_gram1407_right : Option (Grid 11) := box17503_10_gram1407_rightRows.map Grid.ofRows
theorem box17503_10_gram1407_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1121_right 0 0 1 8 (150338341237739) true = box17503_10_gram1407_right := by decide +kernel

def box17503_10_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1407_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_10_gram1437_run0 : Option (Grid 11) := box17503_10_gram1437_run0Rows.map Grid.ofRows
theorem box17503_10_gram1437_run0_eq : (box17503_10_gram1407_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram1437_run0 := by decide +kernel

theorem box17503_10_gram1437_run : box17503_10_gram1407_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram1437_run0 :=
  box17503_10_gram1437_run0_eq

def box17503_10_gram1437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1437_run0 0 0 8 10 (-23591716447108) false).map Grid.toRows)
def box17503_10_gram1437_left : Option (Grid 11) := box17503_10_gram1437_leftRows.map Grid.ofRows
theorem box17503_10_gram1437_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1437_run0 0 0 8 10 (-23591716447108) false = box17503_10_gram1437_left := by decide +kernel

def box17503_10_gram1437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1437_run0 0 0 8 10 (-23591716447108) true).map Grid.toRows)
def box17503_10_gram1437_right : Option (Grid 11) := box17503_10_gram1437_rightRows.map Grid.ofRows
theorem box17503_10_gram1437_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1437_run0 0 0 8 10 (-23591716447108) true = box17503_10_gram1437_right := by decide +kernel

theorem box17503_10_gram1438_run : box17503_10_gram1437_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1437_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1437_left

def box17503_10_gram1438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1437_left 0 0 1 10 (123794306852360) false).map Grid.toRows)
def box17503_10_gram1438_left : Option (Grid 11) := box17503_10_gram1438_leftRows.map Grid.ofRows
theorem box17503_10_gram1438_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1437_left 0 0 1 10 (123794306852360) false = box17503_10_gram1438_left := by decide +kernel

def box17503_10_gram1438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1437_left 0 0 1 10 (123794306852360) true).map Grid.toRows)
def box17503_10_gram1438_right : Option (Grid 11) := box17503_10_gram1438_rightRows.map Grid.ofRows
theorem box17503_10_gram1438_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1437_left 0 0 1 10 (123794306852360) true = box17503_10_gram1438_right := by decide +kernel

def box17503_10_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1438_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_10_gram1466_run0 : Option (Grid 11) := box17503_10_gram1466_run0Rows.map Grid.ofRows
theorem box17503_10_gram1466_run0_eq : (box17503_10_gram1438_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_10_gram1466_run0 := by decide +kernel

theorem box17503_10_gram1466_run : box17503_10_gram1438_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_10_gram1466_run0 :=
  box17503_10_gram1466_run0_eq

def box17503_10_gram1466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1466_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
def box17503_10_gram1466_left : Option (Grid 11) := box17503_10_gram1466_leftRows.map Grid.ofRows
theorem box17503_10_gram1466_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1466_run0 0 0 1 8 (174642295447019) false = box17503_10_gram1466_left := by decide +kernel

def box17503_10_gram1466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1466_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
def box17503_10_gram1466_right : Option (Grid 11) := box17503_10_gram1466_rightRows.map Grid.ofRows
theorem box17503_10_gram1466_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1466_run0 0 0 1 8 (174642295447019) true = box17503_10_gram1466_right := by decide +kernel

def box17503_10_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1437_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
def box17503_10_gram1513_run0 : Option (Grid 11) := box17503_10_gram1513_run0Rows.map Grid.ofRows
theorem box17503_10_gram1513_run0_eq : (box17503_10_gram1437_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_10_gram1513_run0 := by decide +kernel

theorem box17503_10_gram1513_run : box17503_10_gram1437_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_10_gram1513_run0 :=
  box17503_10_gram1513_run0_eq

def box17503_10_gram1513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1513_run0 0 0 1 10 (123794306852360) false).map Grid.toRows)
def box17503_10_gram1513_left : Option (Grid 11) := box17503_10_gram1513_leftRows.map Grid.ofRows
theorem box17503_10_gram1513_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1513_run0 0 0 1 10 (123794306852360) false = box17503_10_gram1513_left := by decide +kernel

def box17503_10_gram1513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1513_run0 0 0 1 10 (123794306852360) true).map Grid.toRows)
def box17503_10_gram1513_right : Option (Grid 11) := box17503_10_gram1513_rightRows.map Grid.ofRows
theorem box17503_10_gram1513_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1513_run0 0 0 1 10 (123794306852360) true = box17503_10_gram1513_right := by decide +kernel

def box17503_10_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1513_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
def box17503_10_gram1533_run0 : Option (Grid 11) := box17503_10_gram1533_run0Rows.map Grid.ofRows
theorem box17503_10_gram1533_run0_eq : (box17503_10_gram1513_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_10_gram1533_run0 := by decide +kernel

theorem box17503_10_gram1533_run : box17503_10_gram1513_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_10_gram1533_run0 :=
  box17503_10_gram1533_run0_eq

def box17503_10_gram1533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1533_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
def box17503_10_gram1533_left : Option (Grid 11) := box17503_10_gram1533_leftRows.map Grid.ofRows
theorem box17503_10_gram1533_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1533_run0 0 0 1 8 (174642295447019) false = box17503_10_gram1533_left := by decide +kernel

def box17503_10_gram1533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1533_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
def box17503_10_gram1533_right : Option (Grid 11) := box17503_10_gram1533_rightRows.map Grid.ofRows
theorem box17503_10_gram1533_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1533_run0 0 0 1 8 (174642295447019) true = box17503_10_gram1533_right := by decide +kernel

def box17503_10_gram1576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1120_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_10_gram1576_run0 : Option (Grid 11) := box17503_10_gram1576_run0Rows.map Grid.ofRows
theorem box17503_10_gram1576_run0_eq : (box17503_10_gram1120_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram1576_run0 := by decide +kernel

theorem box17503_10_gram1576_run : box17503_10_gram1120_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_10_gram1576_run0 :=
  box17503_10_gram1576_run0_eq

def box17503_10_gram1576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1576_run0 0 0 8 10 (-48642364048421) false).map Grid.toRows)
def box17503_10_gram1576_left : Option (Grid 11) := box17503_10_gram1576_leftRows.map Grid.ofRows
theorem box17503_10_gram1576_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1576_run0 0 0 8 10 (-48642364048421) false = box17503_10_gram1576_left := by decide +kernel

def box17503_10_gram1576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1576_run0 0 0 8 10 (-48642364048421) true).map Grid.toRows)
def box17503_10_gram1576_right : Option (Grid 11) := box17503_10_gram1576_rightRows.map Grid.ofRows
theorem box17503_10_gram1576_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1576_run0 0 0 8 10 (-48642364048421) true = box17503_10_gram1576_right := by decide +kernel

theorem box17503_10_gram1577_run : box17503_10_gram1576_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1576_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1576_left

def box17503_10_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1576_left 0 0 1 8 (150338341237739) false).map Grid.toRows)
def box17503_10_gram1577_left : Option (Grid 11) := box17503_10_gram1577_leftRows.map Grid.ofRows
theorem box17503_10_gram1577_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1576_left 0 0 1 8 (150338341237739) false = box17503_10_gram1577_left := by decide +kernel

def box17503_10_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1576_left 0 0 1 8 (150338341237739) true).map Grid.toRows)
def box17503_10_gram1577_right : Option (Grid 11) := box17503_10_gram1577_rightRows.map Grid.ofRows
theorem box17503_10_gram1577_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1576_left 0 0 1 8 (150338341237739) true = box17503_10_gram1577_right := by decide +kernel

theorem box17503_10_gram1578_run : box17503_10_gram1577_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1577_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1577_left

def box17503_10_gram1578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1577_left 0 0 1 10 (173895602054986) false).map Grid.toRows)
def box17503_10_gram1578_left : Option (Grid 11) := box17503_10_gram1578_leftRows.map Grid.ofRows
theorem box17503_10_gram1578_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1577_left 0 0 1 10 (173895602054986) false = box17503_10_gram1578_left := by decide +kernel

def box17503_10_gram1578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1577_left 0 0 1 10 (173895602054986) true).map Grid.toRows)
def box17503_10_gram1578_right : Option (Grid 11) := box17503_10_gram1578_rightRows.map Grid.ofRows
theorem box17503_10_gram1578_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1577_left 0 0 1 10 (173895602054986) true = box17503_10_gram1578_right := by decide +kernel

theorem box17503_10_gram1579_run : box17503_10_gram1578_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1578_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1578_left

def box17503_10_gram1579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1578_left 0 0 8 10 (-73693011649734) false).map Grid.toRows)
def box17503_10_gram1579_left : Option (Grid 11) := box17503_10_gram1579_leftRows.map Grid.ofRows
theorem box17503_10_gram1579_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1578_left 0 0 8 10 (-73693011649734) false = box17503_10_gram1579_left := by decide +kernel

def box17503_10_gram1579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1578_left 0 0 8 10 (-73693011649734) true).map Grid.toRows)
def box17503_10_gram1579_right : Option (Grid 11) := box17503_10_gram1579_rightRows.map Grid.ofRows
theorem box17503_10_gram1579_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1578_left 0 0 8 10 (-73693011649734) true = box17503_10_gram1579_right := by decide +kernel

def box17503_10_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1578_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_10_gram1630_run0 : Option (Grid 11) := box17503_10_gram1630_run0Rows.map Grid.ofRows
theorem box17503_10_gram1630_run0_eq : (box17503_10_gram1578_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram1630_run0 := by decide +kernel

theorem box17503_10_gram1630_run : box17503_10_gram1578_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_10_gram1630_run0 :=
  box17503_10_gram1630_run0_eq

def box17503_10_gram1630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1630_run0 0 0 8 10 (-73693011649734) false).map Grid.toRows)
def box17503_10_gram1630_left : Option (Grid 11) := box17503_10_gram1630_leftRows.map Grid.ofRows
theorem box17503_10_gram1630_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1630_run0 0 0 8 10 (-73693011649734) false = box17503_10_gram1630_left := by decide +kernel

def box17503_10_gram1630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1630_run0 0 0 8 10 (-73693011649734) true).map Grid.toRows)
def box17503_10_gram1630_right : Option (Grid 11) := box17503_10_gram1630_rightRows.map Grid.ofRows
theorem box17503_10_gram1630_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1630_run0 0 0 8 10 (-73693011649734) true = box17503_10_gram1630_right := by decide +kernel

def box17503_10_gram1671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1577_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_10_gram1671_run0 : Option (Grid 11) := box17503_10_gram1671_run0Rows.map Grid.ofRows
theorem box17503_10_gram1671_run0_eq : (box17503_10_gram1577_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1671_run0 := by decide +kernel

theorem box17503_10_gram1671_run : box17503_10_gram1577_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1671_run0 :=
  box17503_10_gram1671_run0_eq

def box17503_10_gram1671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1671_run0 0 0 1 10 (173895602054986) false).map Grid.toRows)
def box17503_10_gram1671_left : Option (Grid 11) := box17503_10_gram1671_leftRows.map Grid.ofRows
theorem box17503_10_gram1671_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1671_run0 0 0 1 10 (173895602054986) false = box17503_10_gram1671_left := by decide +kernel

def box17503_10_gram1671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1671_run0 0 0 1 10 (173895602054986) true).map Grid.toRows)
def box17503_10_gram1671_right : Option (Grid 11) := box17503_10_gram1671_rightRows.map Grid.ofRows
theorem box17503_10_gram1671_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1671_run0 0 0 1 10 (173895602054986) true = box17503_10_gram1671_right := by decide +kernel

theorem box17503_10_gram1672_run : box17503_10_gram1671_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1671_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1671_left

def box17503_10_gram1672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1671_left 0 0 8 10 (-73693011649734) false).map Grid.toRows)
def box17503_10_gram1672_left : Option (Grid 11) := box17503_10_gram1672_leftRows.map Grid.ofRows
theorem box17503_10_gram1672_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1671_left 0 0 8 10 (-73693011649734) false = box17503_10_gram1672_left := by decide +kernel

def box17503_10_gram1672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1671_left 0 0 8 10 (-73693011649734) true).map Grid.toRows)
def box17503_10_gram1672_right : Option (Grid 11) := box17503_10_gram1672_rightRows.map Grid.ofRows
theorem box17503_10_gram1672_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1671_left 0 0 8 10 (-73693011649734) true = box17503_10_gram1672_right := by decide +kernel

theorem box17503_10_gram1690_run : box17503_10_gram1672_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1672_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1672_right

def box17503_10_gram1690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1672_right 0 0 1 8 (174642295447019) false).map Grid.toRows)
def box17503_10_gram1690_left : Option (Grid 11) := box17503_10_gram1690_leftRows.map Grid.ofRows
theorem box17503_10_gram1690_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1672_right 0 0 1 8 (174642295447019) false = box17503_10_gram1690_left := by decide +kernel

def box17503_10_gram1690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1672_right 0 0 1 8 (174642295447019) true).map Grid.toRows)
def box17503_10_gram1690_right : Option (Grid 11) := box17503_10_gram1690_rightRows.map Grid.ofRows
theorem box17503_10_gram1690_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1672_right 0 0 1 8 (174642295447019) true = box17503_10_gram1690_right := by decide +kernel

theorem box17503_10_gram1728_run : box17503_10_gram1576_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1576_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1576_right

def box17503_10_gram1728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1576_right 0 0 1 8 (150338341237739) false).map Grid.toRows)
def box17503_10_gram1728_left : Option (Grid 11) := box17503_10_gram1728_leftRows.map Grid.ofRows
theorem box17503_10_gram1728_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1576_right 0 0 1 8 (150338341237739) false = box17503_10_gram1728_left := by decide +kernel

def box17503_10_gram1728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1576_right 0 0 1 8 (150338341237739) true).map Grid.toRows)
def box17503_10_gram1728_right : Option (Grid 11) := box17503_10_gram1728_rightRows.map Grid.ofRows
theorem box17503_10_gram1728_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1576_right 0 0 1 8 (150338341237739) true = box17503_10_gram1728_right := by decide +kernel

theorem box17503_10_gram1729_run : box17503_10_gram1728_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1728_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1728_left

def box17503_10_gram1729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1728_left 0 0 1 10 (173895602054986) false).map Grid.toRows)
def box17503_10_gram1729_left : Option (Grid 11) := box17503_10_gram1729_leftRows.map Grid.ofRows
theorem box17503_10_gram1729_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1728_left 0 0 1 10 (173895602054986) false = box17503_10_gram1729_left := by decide +kernel

def box17503_10_gram1729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1728_left 0 0 1 10 (173895602054986) true).map Grid.toRows)
def box17503_10_gram1729_right : Option (Grid 11) := box17503_10_gram1729_rightRows.map Grid.ofRows
theorem box17503_10_gram1729_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1728_left 0 0 1 10 (173895602054986) true = box17503_10_gram1729_right := by decide +kernel

def box17503_10_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1729_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
def box17503_10_gram1761_run0 : Option (Grid 11) := box17503_10_gram1761_run0Rows.map Grid.ofRows
theorem box17503_10_gram1761_run0_eq : (box17503_10_gram1729_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_10_gram1761_run0 := by decide +kernel

theorem box17503_10_gram1761_run : box17503_10_gram1729_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_10_gram1761_run0 :=
  box17503_10_gram1761_run0_eq

def box17503_10_gram1761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1761_run0 0 0 8 10 (-23591716447108) false).map Grid.toRows)
def box17503_10_gram1761_left : Option (Grid 11) := box17503_10_gram1761_leftRows.map Grid.ofRows
theorem box17503_10_gram1761_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1761_run0 0 0 8 10 (-23591716447108) false = box17503_10_gram1761_left := by decide +kernel

def box17503_10_gram1761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1761_run0 0 0 8 10 (-23591716447108) true).map Grid.toRows)
def box17503_10_gram1761_right : Option (Grid 11) := box17503_10_gram1761_rightRows.map Grid.ofRows
theorem box17503_10_gram1761_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1761_run0 0 0 8 10 (-23591716447108) true = box17503_10_gram1761_right := by decide +kernel

theorem box17503_10_gram1804_run : box17503_10_gram1728_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1728_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1728_right

def box17503_10_gram1804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1728_right 0 0 1 10 (173895602054986) false).map Grid.toRows)
def box17503_10_gram1804_left : Option (Grid 11) := box17503_10_gram1804_leftRows.map Grid.ofRows
theorem box17503_10_gram1804_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1728_right 0 0 1 10 (173895602054986) false = box17503_10_gram1804_left := by decide +kernel

def box17503_10_gram1804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1728_right 0 0 1 10 (173895602054986) true).map Grid.toRows)
def box17503_10_gram1804_right : Option (Grid 11) := box17503_10_gram1804_rightRows.map Grid.ofRows
theorem box17503_10_gram1804_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1728_right 0 0 1 10 (173895602054986) true = box17503_10_gram1804_right := by decide +kernel

def box17503_10_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1804_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
def box17503_10_gram1805_run0 : Option (Grid 11) := box17503_10_gram1805_run0Rows.map Grid.ofRows
theorem box17503_10_gram1805_run0_eq : (box17503_10_gram1804_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_10_gram1805_run0 := by decide +kernel

theorem box17503_10_gram1805_run : box17503_10_gram1804_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_10_gram1805_run0 :=
  box17503_10_gram1805_run0_eq

def box17503_10_gram1805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1805_run0 0 0 8 10 (-23591716447108) false).map Grid.toRows)
def box17503_10_gram1805_left : Option (Grid 11) := box17503_10_gram1805_leftRows.map Grid.ofRows
theorem box17503_10_gram1805_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1805_run0 0 0 8 10 (-23591716447108) false = box17503_10_gram1805_left := by decide +kernel

def box17503_10_gram1805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1805_run0 0 0 8 10 (-23591716447108) true).map Grid.toRows)
def box17503_10_gram1805_right : Option (Grid 11) := box17503_10_gram1805_rightRows.map Grid.ofRows
theorem box17503_10_gram1805_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1805_run0 0 0 8 10 (-23591716447108) true = box17503_10_gram1805_right := by decide +kernel

theorem box17503_10_gram1806_run : box17503_10_gram1805_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1805_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1805_left

def box17503_10_gram1806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1805_left 0 0 1 8 (174642295447019) false).map Grid.toRows)
def box17503_10_gram1806_left : Option (Grid 11) := box17503_10_gram1806_leftRows.map Grid.ofRows
theorem box17503_10_gram1806_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1805_left 0 0 1 8 (174642295447019) false = box17503_10_gram1806_left := by decide +kernel

def box17503_10_gram1806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1805_left 0 0 1 8 (174642295447019) true).map Grid.toRows)
def box17503_10_gram1806_right : Option (Grid 11) := box17503_10_gram1806_rightRows.map Grid.ofRows
theorem box17503_10_gram1806_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1805_left 0 0 1 8 (174642295447019) true = box17503_10_gram1806_right := by decide +kernel

def box17503_10_gram1843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1805_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8))).map Grid.toRows)
def box17503_10_gram1843_run0 : Option (Grid 11) := box17503_10_gram1843_run0Rows.map Grid.ofRows
theorem box17503_10_gram1843_run0_eq : (box17503_10_gram1805_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8)) = box17503_10_gram1843_run0 := by decide +kernel

theorem box17503_10_gram1843_run : box17503_10_gram1805_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8) = box17503_10_gram1843_run0 :=
  box17503_10_gram1843_run0_eq

def box17503_10_gram1843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1843_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
def box17503_10_gram1843_left : Option (Grid 11) := box17503_10_gram1843_leftRows.map Grid.ofRows
theorem box17503_10_gram1843_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1843_run0 0 0 1 8 (174642295447019) false = box17503_10_gram1843_left := by decide +kernel

def box17503_10_gram1843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1843_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
def box17503_10_gram1843_right : Option (Grid 11) := box17503_10_gram1843_rightRows.map Grid.ofRows
theorem box17503_10_gram1843_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1843_run0 0 0 1 8 (174642295447019) true = box17503_10_gram1843_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
