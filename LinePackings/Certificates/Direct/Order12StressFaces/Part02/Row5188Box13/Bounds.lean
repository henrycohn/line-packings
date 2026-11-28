module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5188 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5188_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5188Pattern row5188Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box5188_13_start : Option (Grid 12) := box5188_13_startRows.map Grid.ofRows
theorem box5188_13_start_eq : (some (angleStart row5188Pattern row5188Cuts (208590549928640, 208959985835573))) = box5188_13_start := by decide +kernel

def box5188_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_start.bind (run row5188Orientation.signs 6 0x40314371b48575a4714365b2))).map Grid.toRows)
def box5188_13_gram0_run0 : Option (Grid 12) := box5188_13_gram0_run0Rows.map Grid.ofRows
theorem box5188_13_gram0_run0_eq : (box5188_13_start.bind (run row5188Orientation.signs 6 0x40314371b48575a4714365b2)) = box5188_13_gram0_run0 := by decide +kernel

theorem box5188_13_gram0_run : box5188_13_start.bind (run row5188Orientation.signs 6 0x40314371b48575a4714365b2) = box5188_13_gram0_run0 :=
  box5188_13_gram0_run0_eq

def box5188_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram0_run0 0 0 2 9 (115210183657349) false).map Grid.toRows)
def box5188_13_gram0_left : Option (Grid 12) := box5188_13_gram0_leftRows.map Grid.ofRows
theorem box5188_13_gram0_left_eq : splitChild? row5188Orientation.signs box5188_13_gram0_run0 0 0 2 9 (115210183657349) false = box5188_13_gram0_left := by decide +kernel

def box5188_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram0_run0 0 0 2 9 (115210183657349) true).map Grid.toRows)
def box5188_13_gram0_right : Option (Grid 12) := box5188_13_gram0_rightRows.map Grid.ofRows
theorem box5188_13_gram0_right_eq : splitChild? row5188Orientation.signs box5188_13_gram0_run0 0 0 2 9 (115210183657349) true = box5188_13_gram0_right := by decide +kernel

def box5188_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram0_left.bind (run row5188Orientation.signs 8 0x421032103261723021303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5188_13_gram1_run0 : Option (Grid 12) := box5188_13_gram1_run0Rows.map Grid.ofRows
theorem box5188_13_gram1_run0_eq : (box5188_13_gram0_left.bind (run row5188Orientation.signs 8 0x421032103261723021303210326121303210326121303210326121303210326121303210)) = box5188_13_gram1_run0 := by decide +kernel

def box5188_13_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram1_run0.bind (run row5188Orientation.signs 8 0x4210321032617230213032103261213032103261))).map Grid.toRows)
def box5188_13_gram1_run8 : Option (Grid 12) := box5188_13_gram1_run8Rows.map Grid.ofRows
theorem box5188_13_gram1_run8_eq : (box5188_13_gram1_run0.bind (run row5188Orientation.signs 8 0x4210321032617230213032103261213032103261)) = box5188_13_gram1_run8 := by decide +kernel

def box5188_13_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram1_run8.bind (run row5188Orientation.signs 2 0x42103210))).map Grid.toRows)
def box5188_13_gram1_run16 : Option (Grid 12) := box5188_13_gram1_run16Rows.map Grid.ofRows
theorem box5188_13_gram1_run16_eq : (box5188_13_gram1_run8.bind (run row5188Orientation.signs 2 0x42103210)) = box5188_13_gram1_run16 := by decide +kernel

theorem box5188_13_gram1_run : box5188_13_gram0_left.bind (run row5188Orientation.signs 18 0x421032103261723021303210326121303210326121303210326121303210326121303210) = box5188_13_gram1_run16 :=
  run_from_eq row5188Orientation.signs 8 10 0x421032103261723021303210326121303210326121303210326121303210326121303210 box5188_13_gram1_run0_eq (run_from_eq row5188Orientation.signs 8 2 0x4210321032617230213032103261213032103261 box5188_13_gram1_run8_eq (box5188_13_gram1_run16_eq))

def box5188_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram1_run16 0 0 3 9 (-110294559908194) false).map Grid.toRows)
def box5188_13_gram1_left : Option (Grid 12) := box5188_13_gram1_leftRows.map Grid.ofRows
theorem box5188_13_gram1_left_eq : splitChild? row5188Orientation.signs box5188_13_gram1_run16 0 0 3 9 (-110294559908194) false = box5188_13_gram1_left := by decide +kernel

def box5188_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram1_run16 0 0 3 9 (-110294559908194) true).map Grid.toRows)
def box5188_13_gram1_right : Option (Grid 12) := box5188_13_gram1_rightRows.map Grid.ofRows
theorem box5188_13_gram1_right_eq : splitChild? row5188Orientation.signs box5188_13_gram1_run16 0 0 3 9 (-110294559908194) true = box5188_13_gram1_right := by decide +kernel

theorem box5188_13_gram15_run : box5188_13_gram1_right.bind (run row5188Orientation.signs 0 0x0) = box5188_13_gram1_right :=
  run_from_zero row5188Orientation.signs 0 box5188_13_gram1_right

def box5188_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram1_right 0 0 2 9 (71446237879838) false).map Grid.toRows)
def box5188_13_gram15_left : Option (Grid 12) := box5188_13_gram15_leftRows.map Grid.ofRows
theorem box5188_13_gram15_left_eq : splitChild? row5188Orientation.signs box5188_13_gram1_right 0 0 2 9 (71446237879838) false = box5188_13_gram15_left := by decide +kernel

def box5188_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram1_right 0 0 2 9 (71446237879838) true).map Grid.toRows)
def box5188_13_gram15_right : Option (Grid 12) := box5188_13_gram15_rightRows.map Grid.ofRows
theorem box5188_13_gram15_right_eq : splitChild? row5188Orientation.signs box5188_13_gram1_right 0 0 2 9 (71446237879838) true = box5188_13_gram15_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
