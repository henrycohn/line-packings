module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box18909_9_start : Option (Grid 12) := box18909_9_startRows.map Grid.ofRows
theorem box18909_9_start_eq : (some (angleStart row18909Pattern row18909Cuts (207112806300908, 207482242207841))) = box18909_9_start := by decide +kernel

def box18909_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_start.bind (run row18909Orientation.signs 17 0x215321303210215321303210215332102153a9719571a47132514380814021303210))).map Grid.toRows)
def box18909_9_gram0_run0 : Option (Grid 12) := box18909_9_gram0_run0Rows.map Grid.ofRows
theorem box18909_9_gram0_run0_eq : (box18909_9_start.bind (run row18909Orientation.signs 17 0x215321303210215321303210215332102153a9719571a47132514380814021303210)) = box18909_9_gram0_run0 := by decide +kernel

theorem box18909_9_gram0_run : box18909_9_start.bind (run row18909Orientation.signs 17 0x215321303210215321303210215332102153a9719571a47132514380814021303210) = box18909_9_gram0_run0 :=
  box18909_9_gram0_run0_eq

def box18909_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram0_run0 0 0 5 9 (63055486524495) false).map Grid.toRows)
def box18909_9_gram0_left : Option (Grid 12) := box18909_9_gram0_leftRows.map Grid.ofRows
theorem box18909_9_gram0_left_eq : splitChild? row18909Orientation.signs box18909_9_gram0_run0 0 0 5 9 (63055486524495) false = box18909_9_gram0_left := by decide +kernel

def box18909_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram0_run0 0 0 5 9 (63055486524495) true).map Grid.toRows)
def box18909_9_gram0_right : Option (Grid 12) := box18909_9_gram0_rightRows.map Grid.ofRows
theorem box18909_9_gram0_right_eq : splitChild? row18909Orientation.signs box18909_9_gram0_run0 0 0 5 9 (63055486524495) true = box18909_9_gram0_right := by decide +kernel

def box18909_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram0_left.bind (run row18909Orientation.signs 21 0x823021303210215360525021213032107253215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_9_gram1_run0 : Option (Grid 12) := box18909_9_gram1_run0Rows.map Grid.ofRows
theorem box18909_9_gram1_run0_eq : (box18909_9_gram0_left.bind (run row18909Orientation.signs 21 0x823021303210215360525021213032107253215321303210215321303210215321303210215321303210)) = box18909_9_gram1_run0 := by decide +kernel

theorem box18909_9_gram1_run : box18909_9_gram0_left.bind (run row18909Orientation.signs 21 0x823021303210215360525021213032107253215321303210215321303210215321303210215321303210) = box18909_9_gram1_run0 :=
  box18909_9_gram1_run0_eq

def box18909_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram1_run0 0 0 3 9 (-100064798108351) false).map Grid.toRows)
def box18909_9_gram1_left : Option (Grid 12) := box18909_9_gram1_leftRows.map Grid.ofRows
theorem box18909_9_gram1_left_eq : splitChild? row18909Orientation.signs box18909_9_gram1_run0 0 0 3 9 (-100064798108351) false = box18909_9_gram1_left := by decide +kernel

def box18909_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram1_run0 0 0 3 9 (-100064798108351) true).map Grid.toRows)
def box18909_9_gram1_right : Option (Grid 12) := box18909_9_gram1_rightRows.map Grid.ofRows
theorem box18909_9_gram1_right_eq : splitChild? row18909Orientation.signs box18909_9_gram1_run0 0 0 3 9 (-100064798108351) true = box18909_9_gram1_right := by decide +kernel

theorem box18909_9_gram19_run : box18909_9_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram1_right

def box18909_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram1_right 0 0 5 9 (-4096939428485) false).map Grid.toRows)
def box18909_9_gram19_left : Option (Grid 12) := box18909_9_gram19_leftRows.map Grid.ofRows
theorem box18909_9_gram19_left_eq : splitChild? row18909Orientation.signs box18909_9_gram1_right 0 0 5 9 (-4096939428485) false = box18909_9_gram19_left := by decide +kernel

def box18909_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram1_right 0 0 5 9 (-4096939428485) true).map Grid.toRows)
def box18909_9_gram19_right : Option (Grid 12) := box18909_9_gram19_rightRows.map Grid.ofRows
theorem box18909_9_gram19_right_eq : splitChild? row18909Orientation.signs box18909_9_gram1_right 0 0 5 9 (-4096939428485) true = box18909_9_gram19_right := by decide +kernel

def box18909_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram19_left.bind (run row18909Orientation.signs 4 0x9153906293759253))).map Grid.toRows)
def box18909_9_gram20_run0 : Option (Grid 12) := box18909_9_gram20_run0Rows.map Grid.ofRows
theorem box18909_9_gram20_run0_eq : (box18909_9_gram19_left.bind (run row18909Orientation.signs 4 0x9153906293759253)) = box18909_9_gram20_run0 := by decide +kernel

theorem box18909_9_gram20_run : box18909_9_gram19_left.bind (run row18909Orientation.signs 4 0x9153906293759253) = box18909_9_gram20_run0 :=
  box18909_9_gram20_run0_eq

def box18909_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram20_run0 0 0 1 9 (66117470103592) false).map Grid.toRows)
def box18909_9_gram20_left : Option (Grid 12) := box18909_9_gram20_leftRows.map Grid.ofRows
theorem box18909_9_gram20_left_eq : splitChild? row18909Orientation.signs box18909_9_gram20_run0 0 0 1 9 (66117470103592) false = box18909_9_gram20_left := by decide +kernel

def box18909_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram20_run0 0 0 1 9 (66117470103592) true).map Grid.toRows)
def box18909_9_gram20_right : Option (Grid 12) := box18909_9_gram20_rightRows.map Grid.ofRows
theorem box18909_9_gram20_right_eq : splitChild? row18909Orientation.signs box18909_9_gram20_run0 0 0 1 9 (66117470103592) true = box18909_9_gram20_right := by decide +kernel

def box18909_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram20_left.bind (run row18909Orientation.signs 4 0x5391435161945491))).map Grid.toRows)
def box18909_9_gram21_run0 : Option (Grid 12) := box18909_9_gram21_run0Rows.map Grid.ofRows
theorem box18909_9_gram21_run0_eq : (box18909_9_gram20_left.bind (run row18909Orientation.signs 4 0x5391435161945491)) = box18909_9_gram21_run0 := by decide +kernel

theorem box18909_9_gram21_run : box18909_9_gram20_left.bind (run row18909Orientation.signs 4 0x5391435161945491) = box18909_9_gram21_run0 :=
  box18909_9_gram21_run0_eq

def box18909_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram21_run0 0 0 3 9 (-65384351566683) false).map Grid.toRows)
def box18909_9_gram21_left : Option (Grid 12) := box18909_9_gram21_leftRows.map Grid.ofRows
theorem box18909_9_gram21_left_eq : splitChild? row18909Orientation.signs box18909_9_gram21_run0 0 0 3 9 (-65384351566683) false = box18909_9_gram21_left := by decide +kernel

def box18909_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram21_run0 0 0 3 9 (-65384351566683) true).map Grid.toRows)
def box18909_9_gram21_right : Option (Grid 12) := box18909_9_gram21_rightRows.map Grid.ofRows
theorem box18909_9_gram21_right_eq : splitChild? row18909Orientation.signs box18909_9_gram21_run0 0 0 3 9 (-65384351566683) true = box18909_9_gram21_right := by decide +kernel

theorem box18909_9_gram49_run : box18909_9_gram19_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram19_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram19_right

def box18909_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram19_right 0 0 1 9 (83436564772828) false).map Grid.toRows)
def box18909_9_gram49_left : Option (Grid 12) := box18909_9_gram49_leftRows.map Grid.ofRows
theorem box18909_9_gram49_left_eq : splitChild? row18909Orientation.signs box18909_9_gram19_right 0 0 1 9 (83436564772828) false = box18909_9_gram49_left := by decide +kernel

def box18909_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram19_right 0 0 1 9 (83436564772828) true).map Grid.toRows)
def box18909_9_gram49_right : Option (Grid 12) := box18909_9_gram49_rightRows.map Grid.ofRows
theorem box18909_9_gram49_right_eq : splitChild? row18909Orientation.signs box18909_9_gram19_right 0 0 1 9 (83436564772828) true = box18909_9_gram49_right := by decide +kernel

def box18909_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram49_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_9_gram50_run0 : Option (Grid 12) := box18909_9_gram50_run0Rows.map Grid.ofRows
theorem box18909_9_gram50_run0_eq : (box18909_9_gram49_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_9_gram50_run0 := by decide +kernel

theorem box18909_9_gram50_run : box18909_9_gram49_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_9_gram50_run0 :=
  box18909_9_gram50_run0_eq

def box18909_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram50_run0 0 0 3 9 (-61691102485133) false).map Grid.toRows)
def box18909_9_gram50_left : Option (Grid 12) := box18909_9_gram50_leftRows.map Grid.ofRows
theorem box18909_9_gram50_left_eq : splitChild? row18909Orientation.signs box18909_9_gram50_run0 0 0 3 9 (-61691102485133) false = box18909_9_gram50_left := by decide +kernel

def box18909_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram50_run0 0 0 3 9 (-61691102485133) true).map Grid.toRows)
def box18909_9_gram50_right : Option (Grid 12) := box18909_9_gram50_rightRows.map Grid.ofRows
theorem box18909_9_gram50_right_eq : splitChild? row18909Orientation.signs box18909_9_gram50_run0 0 0 3 9 (-61691102485133) true = box18909_9_gram50_right := by decide +kernel

def box18909_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram0_right.bind (run row18909Orientation.signs 21 0x605250218230213032102153213042103210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_9_gram130_run0 : Option (Grid 12) := box18909_9_gram130_run0Rows.map Grid.ofRows
theorem box18909_9_gram130_run0_eq : (box18909_9_gram0_right.bind (run row18909Orientation.signs 21 0x605250218230213032102153213042103210215321303210215321303210215321303210215321303210)) = box18909_9_gram130_run0 := by decide +kernel

theorem box18909_9_gram130_run : box18909_9_gram0_right.bind (run row18909Orientation.signs 21 0x605250218230213032102153213042103210215321303210215321303210215321303210215321303210) = box18909_9_gram130_run0 :=
  box18909_9_gram130_run0_eq

def box18909_9_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram130_run0 0 0 3 9 (-115399824534878) false).map Grid.toRows)
def box18909_9_gram130_left : Option (Grid 12) := box18909_9_gram130_leftRows.map Grid.ofRows
theorem box18909_9_gram130_left_eq : splitChild? row18909Orientation.signs box18909_9_gram130_run0 0 0 3 9 (-115399824534878) false = box18909_9_gram130_left := by decide +kernel

def box18909_9_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram130_run0 0 0 3 9 (-115399824534878) true).map Grid.toRows)
def box18909_9_gram130_right : Option (Grid 12) := box18909_9_gram130_rightRows.map Grid.ofRows
theorem box18909_9_gram130_right_eq : splitChild? row18909Orientation.signs box18909_9_gram130_run0 0 0 3 9 (-115399824534878) true = box18909_9_gram130_right := by decide +kernel

theorem box18909_9_gram160_run : box18909_9_gram130_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram130_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram130_right

def box18909_9_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram130_right 0 0 5 9 (130908283497181) false).map Grid.toRows)
def box18909_9_gram160_left : Option (Grid 12) := box18909_9_gram160_leftRows.map Grid.ofRows
theorem box18909_9_gram160_left_eq : splitChild? row18909Orientation.signs box18909_9_gram130_right 0 0 5 9 (130908283497181) false = box18909_9_gram160_left := by decide +kernel

def box18909_9_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram130_right 0 0 5 9 (130908283497181) true).map Grid.toRows)
def box18909_9_gram160_right : Option (Grid 12) := box18909_9_gram160_rightRows.map Grid.ofRows
theorem box18909_9_gram160_right_eq : splitChild? row18909Orientation.signs box18909_9_gram130_right 0 0 5 9 (130908283497181) true = box18909_9_gram160_right := by decide +kernel

theorem box18909_9_gram161_run : box18909_9_gram160_left.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram160_left :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram160_left

def box18909_9_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram160_left 0 0 1 9 (83436564772828) false).map Grid.toRows)
def box18909_9_gram161_left : Option (Grid 12) := box18909_9_gram161_leftRows.map Grid.ofRows
theorem box18909_9_gram161_left_eq : splitChild? row18909Orientation.signs box18909_9_gram160_left 0 0 1 9 (83436564772828) false = box18909_9_gram161_left := by decide +kernel

def box18909_9_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram160_left 0 0 1 9 (83436564772828) true).map Grid.toRows)
def box18909_9_gram161_right : Option (Grid 12) := box18909_9_gram161_rightRows.map Grid.ofRows
theorem box18909_9_gram161_right_eq : splitChild? row18909Orientation.signs box18909_9_gram160_left 0 0 1 9 (83436564772828) true = box18909_9_gram161_right := by decide +kernel

def box18909_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram161_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
def box18909_9_gram162_run0 : Option (Grid 12) := box18909_9_gram162_run0Rows.map Grid.ofRows
theorem box18909_9_gram162_run0_eq : (box18909_9_gram161_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_9_gram162_run0 := by decide +kernel

theorem box18909_9_gram162_run : box18909_9_gram161_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_9_gram162_run0 :=
  box18909_9_gram162_run0_eq

def box18909_9_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram162_run0 0 0 3 9 (-69358615698396) false).map Grid.toRows)
def box18909_9_gram162_left : Option (Grid 12) := box18909_9_gram162_leftRows.map Grid.ofRows
theorem box18909_9_gram162_left_eq : splitChild? row18909Orientation.signs box18909_9_gram162_run0 0 0 3 9 (-69358615698396) false = box18909_9_gram162_left := by decide +kernel

def box18909_9_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram162_run0 0 0 3 9 (-69358615698396) true).map Grid.toRows)
def box18909_9_gram162_right : Option (Grid 12) := box18909_9_gram162_rightRows.map Grid.ofRows
theorem box18909_9_gram162_right_eq : splitChild? row18909Orientation.signs box18909_9_gram162_run0 0 0 3 9 (-69358615698396) true = box18909_9_gram162_right := by decide +kernel

def box18909_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram162_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
def box18909_9_gram163_run0 : Option (Grid 12) := box18909_9_gram163_run0Rows.map Grid.ofRows
theorem box18909_9_gram163_run0_eq : (box18909_9_gram162_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_9_gram163_run0 := by decide +kernel

theorem box18909_9_gram163_run : box18909_9_gram162_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_9_gram163_run0 :=
  box18909_9_gram163_run0_eq

def box18909_9_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram163_run0 0 0 5 9 (96981885010838) false).map Grid.toRows)
def box18909_9_gram163_left : Option (Grid 12) := box18909_9_gram163_leftRows.map Grid.ofRows
theorem box18909_9_gram163_left_eq : splitChild? row18909Orientation.signs box18909_9_gram163_run0 0 0 5 9 (96981885010838) false = box18909_9_gram163_left := by decide +kernel

def box18909_9_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram163_run0 0 0 5 9 (96981885010838) true).map Grid.toRows)
def box18909_9_gram163_right : Option (Grid 12) := box18909_9_gram163_rightRows.map Grid.ofRows
theorem box18909_9_gram163_right_eq : splitChild? row18909Orientation.signs box18909_9_gram163_run0 0 0 5 9 (96981885010838) true = box18909_9_gram163_right := by decide +kernel

def box18909_9_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram161_right.bind (run row18909Orientation.signs 4 0x917474919174a971))).map Grid.toRows)
def box18909_9_gram215_run0 : Option (Grid 12) := box18909_9_gram215_run0Rows.map Grid.ofRows
theorem box18909_9_gram215_run0_eq : (box18909_9_gram161_right.bind (run row18909Orientation.signs 4 0x917474919174a971)) = box18909_9_gram215_run0 := by decide +kernel

theorem box18909_9_gram215_run : box18909_9_gram161_right.bind (run row18909Orientation.signs 4 0x917474919174a971) = box18909_9_gram215_run0 :=
  box18909_9_gram215_run0_eq

def box18909_9_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram215_run0 0 0 3 9 (-69358615698396) false).map Grid.toRows)
def box18909_9_gram215_left : Option (Grid 12) := box18909_9_gram215_leftRows.map Grid.ofRows
theorem box18909_9_gram215_left_eq : splitChild? row18909Orientation.signs box18909_9_gram215_run0 0 0 3 9 (-69358615698396) false = box18909_9_gram215_left := by decide +kernel

def box18909_9_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram215_run0 0 0 3 9 (-69358615698396) true).map Grid.toRows)
def box18909_9_gram215_right : Option (Grid 12) := box18909_9_gram215_rightRows.map Grid.ofRows
theorem box18909_9_gram215_right_eq : splitChild? row18909Orientation.signs box18909_9_gram215_run0 0 0 3 9 (-69358615698396) true = box18909_9_gram215_right := by decide +kernel

theorem box18909_9_gram272_run : box18909_9_gram160_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram160_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram160_right

def box18909_9_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram160_right 0 0 1 9 (83436564772828) false).map Grid.toRows)
def box18909_9_gram272_left : Option (Grid 12) := box18909_9_gram272_leftRows.map Grid.ofRows
theorem box18909_9_gram272_left_eq : splitChild? row18909Orientation.signs box18909_9_gram160_right 0 0 1 9 (83436564772828) false = box18909_9_gram272_left := by decide +kernel

def box18909_9_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram160_right 0 0 1 9 (83436564772828) true).map Grid.toRows)
def box18909_9_gram272_right : Option (Grid 12) := box18909_9_gram272_rightRows.map Grid.ofRows
theorem box18909_9_gram272_right_eq : splitChild? row18909Orientation.signs box18909_9_gram160_right 0 0 1 9 (83436564772828) true = box18909_9_gram272_right := by decide +kernel

def box18909_9_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram272_right.bind (run row18909Orientation.signs 5 0x91747491917474919174))).map Grid.toRows)
def box18909_9_gram280_run0 : Option (Grid 12) := box18909_9_gram280_run0Rows.map Grid.ofRows
theorem box18909_9_gram280_run0_eq : (box18909_9_gram272_right.bind (run row18909Orientation.signs 5 0x91747491917474919174)) = box18909_9_gram280_run0 := by decide +kernel

theorem box18909_9_gram280_run : box18909_9_gram272_right.bind (run row18909Orientation.signs 5 0x91747491917474919174) = box18909_9_gram280_run0 :=
  box18909_9_gram280_run0_eq

def box18909_9_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram280_run0 0 0 3 9 (-69358615698396) false).map Grid.toRows)
def box18909_9_gram280_left : Option (Grid 12) := box18909_9_gram280_leftRows.map Grid.ofRows
theorem box18909_9_gram280_left_eq : splitChild? row18909Orientation.signs box18909_9_gram280_run0 0 0 3 9 (-69358615698396) false = box18909_9_gram280_left := by decide +kernel

def box18909_9_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram280_run0 0 0 3 9 (-69358615698396) true).map Grid.toRows)
def box18909_9_gram280_right : Option (Grid 12) := box18909_9_gram280_rightRows.map Grid.ofRows
theorem box18909_9_gram280_right_eq : splitChild? row18909Orientation.signs box18909_9_gram280_run0 0 0 3 9 (-69358615698396) true = box18909_9_gram280_right := by decide +kernel

def box18909_9_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram280_right.bind (run row18909Orientation.signs 1 0x9532))).map Grid.toRows)
def box18909_9_gram294_run0 : Option (Grid 12) := box18909_9_gram294_run0Rows.map Grid.ofRows
theorem box18909_9_gram294_run0_eq : (box18909_9_gram280_right.bind (run row18909Orientation.signs 1 0x9532)) = box18909_9_gram294_run0 := by decide +kernel

theorem box18909_9_gram294_run : box18909_9_gram280_right.bind (run row18909Orientation.signs 1 0x9532) = box18909_9_gram294_run0 :=
  box18909_9_gram294_run0_eq

def box18909_9_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram294_run0 0 0 5 9 (162098323754940) false).map Grid.toRows)
def box18909_9_gram294_left : Option (Grid 12) := box18909_9_gram294_leftRows.map Grid.ofRows
theorem box18909_9_gram294_left_eq : splitChild? row18909Orientation.signs box18909_9_gram294_run0 0 0 5 9 (162098323754940) false = box18909_9_gram294_left := by decide +kernel

def box18909_9_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram294_run0 0 0 5 9 (162098323754940) true).map Grid.toRows)
def box18909_9_gram294_right : Option (Grid 12) := box18909_9_gram294_rightRows.map Grid.ofRows
theorem box18909_9_gram294_right_eq : splitChild? row18909Orientation.signs box18909_9_gram294_run0 0 0 5 9 (162098323754940) true = box18909_9_gram294_right := by decide +kernel

def box18909_9_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram294_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_9_gram295_run0 : Option (Grid 12) := box18909_9_gram295_run0Rows.map Grid.ofRows
theorem box18909_9_gram295_run0_eq : (box18909_9_gram294_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_9_gram295_run0 := by decide +kernel

theorem box18909_9_gram295_run : box18909_9_gram294_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_9_gram295_run0 :=
  box18909_9_gram295_run0_eq

def box18909_9_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram295_run0 0 0 1 9 (111150878002374) false).map Grid.toRows)
def box18909_9_gram295_left : Option (Grid 12) := box18909_9_gram295_leftRows.map Grid.ofRows
theorem box18909_9_gram295_left_eq : splitChild? row18909Orientation.signs box18909_9_gram295_run0 0 0 1 9 (111150878002374) false = box18909_9_gram295_left := by decide +kernel

def box18909_9_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram295_run0 0 0 1 9 (111150878002374) true).map Grid.toRows)
def box18909_9_gram295_right : Option (Grid 12) := box18909_9_gram295_rightRows.map Grid.ofRows
theorem box18909_9_gram295_right_eq : splitChild? row18909Orientation.signs box18909_9_gram295_run0 0 0 1 9 (111150878002374) true = box18909_9_gram295_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
