module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box18909_11_start : Option (Grid 12) := box18909_11_startRows.map Grid.ofRows
theorem box18909_11_start_eq : (some (angleStart row18909Pattern row18909Cuts (207851678114774, 208221114021707))) = box18909_11_start := by decide +kernel

def box18909_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_start.bind (run row18909Orientation.signs 18 0x213032102153213032102153213032102153213032102153a97195714380814021303210))).map Grid.toRows)
def box18909_11_gram0_run0 : Option (Grid 12) := box18909_11_gram0_run0Rows.map Grid.ofRows
theorem box18909_11_gram0_run0_eq : (box18909_11_start.bind (run row18909Orientation.signs 18 0x213032102153213032102153213032102153213032102153a97195714380814021303210)) = box18909_11_gram0_run0 := by decide +kernel

theorem box18909_11_gram0_run : box18909_11_start.bind (run row18909Orientation.signs 18 0x213032102153213032102153213032102153213032102153a97195714380814021303210) = box18909_11_gram0_run0 :=
  box18909_11_gram0_run0_eq

def box18909_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram0_run0 0 0 5 9 (66848142540506) false).map Grid.toRows)
def box18909_11_gram0_left : Option (Grid 12) := box18909_11_gram0_leftRows.map Grid.ofRows
theorem box18909_11_gram0_left_eq : splitChild? row18909Orientation.signs box18909_11_gram0_run0 0 0 5 9 (66848142540506) false = box18909_11_gram0_left := by decide +kernel

def box18909_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram0_run0 0 0 5 9 (66848142540506) true).map Grid.toRows)
def box18909_11_gram0_right : Option (Grid 12) := box18909_11_gram0_rightRows.map Grid.ofRows
theorem box18909_11_gram0_right_eq : splitChild? row18909Orientation.signs box18909_11_gram0_run0 0 0 5 9 (66848142540506) true = box18909_11_gram0_right := by decide +kernel

def box18909_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram0_left.bind (run row18909Orientation.signs 21 0x605250218230213032102153213032107253215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_11_gram1_run0 : Option (Grid 12) := box18909_11_gram1_run0Rows.map Grid.ofRows
theorem box18909_11_gram1_run0_eq : (box18909_11_gram0_left.bind (run row18909Orientation.signs 21 0x605250218230213032102153213032107253215321303210215321303210215321303210215321303210)) = box18909_11_gram1_run0 := by decide +kernel

theorem box18909_11_gram1_run : box18909_11_gram0_left.bind (run row18909Orientation.signs 21 0x605250218230213032102153213032107253215321303210215321303210215321303210215321303210) = box18909_11_gram1_run0 :=
  box18909_11_gram1_run0_eq

def box18909_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram1_run0 0 0 3 9 (-101154043172582) false).map Grid.toRows)
def box18909_11_gram1_left : Option (Grid 12) := box18909_11_gram1_leftRows.map Grid.ofRows
theorem box18909_11_gram1_left_eq : splitChild? row18909Orientation.signs box18909_11_gram1_run0 0 0 3 9 (-101154043172582) false = box18909_11_gram1_left := by decide +kernel

def box18909_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram1_run0 0 0 3 9 (-101154043172582) true).map Grid.toRows)
def box18909_11_gram1_right : Option (Grid 12) := box18909_11_gram1_rightRows.map Grid.ofRows
theorem box18909_11_gram1_right_eq : splitChild? row18909Orientation.signs box18909_11_gram1_run0 0 0 3 9 (-101154043172582) true = box18909_11_gram1_right := by decide +kernel

theorem box18909_11_gram21_run : box18909_11_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram1_right

def box18909_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram1_right 0 0 5 9 (-3697444856810) false).map Grid.toRows)
def box18909_11_gram21_left : Option (Grid 12) := box18909_11_gram21_leftRows.map Grid.ofRows
theorem box18909_11_gram21_left_eq : splitChild? row18909Orientation.signs box18909_11_gram1_right 0 0 5 9 (-3697444856810) false = box18909_11_gram21_left := by decide +kernel

def box18909_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram1_right 0 0 5 9 (-3697444856810) true).map Grid.toRows)
def box18909_11_gram21_right : Option (Grid 12) := box18909_11_gram21_rightRows.map Grid.ofRows
theorem box18909_11_gram21_right_eq : splitChild? row18909Orientation.signs box18909_11_gram1_right 0 0 5 9 (-3697444856810) true = box18909_11_gram21_right := by decide +kernel

theorem box18909_11_gram47_run : box18909_11_gram21_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram21_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram21_right

def box18909_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram21_right 0 0 1 9 (84530997227913) false).map Grid.toRows)
def box18909_11_gram47_left : Option (Grid 12) := box18909_11_gram47_leftRows.map Grid.ofRows
theorem box18909_11_gram47_left_eq : splitChild? row18909Orientation.signs box18909_11_gram21_right 0 0 1 9 (84530997227913) false = box18909_11_gram47_left := by decide +kernel

def box18909_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram21_right 0 0 1 9 (84530997227913) true).map Grid.toRows)
def box18909_11_gram47_right : Option (Grid 12) := box18909_11_gram47_rightRows.map Grid.ofRows
theorem box18909_11_gram47_right_eq : splitChild? row18909Orientation.signs box18909_11_gram21_right 0 0 1 9 (84530997227913) true = box18909_11_gram47_right := by decide +kernel

def box18909_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram47_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_11_gram48_run0 : Option (Grid 12) := box18909_11_gram48_run0Rows.map Grid.ofRows
theorem box18909_11_gram48_run0_eq : (box18909_11_gram47_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_11_gram48_run0 := by decide +kernel

theorem box18909_11_gram48_run : box18909_11_gram47_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_11_gram48_run0 :=
  box18909_11_gram48_run0_eq

def box18909_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram48_run0 0 0 3 9 (-63325006788840) false).map Grid.toRows)
def box18909_11_gram48_left : Option (Grid 12) := box18909_11_gram48_leftRows.map Grid.ofRows
theorem box18909_11_gram48_left_eq : splitChild? row18909Orientation.signs box18909_11_gram48_run0 0 0 3 9 (-63325006788840) false = box18909_11_gram48_left := by decide +kernel

def box18909_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram48_run0 0 0 3 9 (-63325006788840) true).map Grid.toRows)
def box18909_11_gram48_right : Option (Grid 12) := box18909_11_gram48_rightRows.map Grid.ofRows
theorem box18909_11_gram48_right_eq : splitChild? row18909Orientation.signs box18909_11_gram48_run0 0 0 3 9 (-63325006788840) true = box18909_11_gram48_right := by decide +kernel

def box18909_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram48_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
def box18909_11_gram49_run0 : Option (Grid 12) := box18909_11_gram49_run0Rows.map Grid.ofRows
theorem box18909_11_gram49_run0_eq : (box18909_11_gram48_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_11_gram49_run0 := by decide +kernel

theorem box18909_11_gram49_run : box18909_11_gram48_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_11_gram49_run0 :=
  box18909_11_gram49_run0_eq

def box18909_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram49_run0 0 0 5 9 (31575348841848) false).map Grid.toRows)
def box18909_11_gram49_left : Option (Grid 12) := box18909_11_gram49_leftRows.map Grid.ofRows
theorem box18909_11_gram49_left_eq : splitChild? row18909Orientation.signs box18909_11_gram49_run0 0 0 5 9 (31575348841848) false = box18909_11_gram49_left := by decide +kernel

def box18909_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram49_run0 0 0 5 9 (31575348841848) true).map Grid.toRows)
def box18909_11_gram49_right : Option (Grid 12) := box18909_11_gram49_rightRows.map Grid.ofRows
theorem box18909_11_gram49_right_eq : splitChild? row18909Orientation.signs box18909_11_gram49_run0 0 0 5 9 (31575348841848) true = box18909_11_gram49_right := by decide +kernel

def box18909_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram0_right.bind (run row18909Orientation.signs 15 0x605250218230213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box18909_11_gram148_run0 : Option (Grid 12) := box18909_11_gram148_run0Rows.map Grid.ofRows
theorem box18909_11_gram148_run0_eq : (box18909_11_gram0_right.bind (run row18909Orientation.signs 15 0x605250218230213032102153213032102153213032102153213032102153)) = box18909_11_gram148_run0 := by decide +kernel

theorem box18909_11_gram148_run : box18909_11_gram0_right.bind (run row18909Orientation.signs 15 0x605250218230213032102153213032102153213032102153213032102153) = box18909_11_gram148_run0 :=
  box18909_11_gram148_run0_eq

def box18909_11_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram148_run0 0 0 3 9 (-116858542213403) false).map Grid.toRows)
def box18909_11_gram148_left : Option (Grid 12) := box18909_11_gram148_leftRows.map Grid.ofRows
theorem box18909_11_gram148_left_eq : splitChild? row18909Orientation.signs box18909_11_gram148_run0 0 0 3 9 (-116858542213403) false = box18909_11_gram148_left := by decide +kernel

def box18909_11_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram148_run0 0 0 3 9 (-116858542213403) true).map Grid.toRows)
def box18909_11_gram148_right : Option (Grid 12) := box18909_11_gram148_rightRows.map Grid.ofRows
theorem box18909_11_gram148_right_eq : splitChild? row18909Orientation.signs box18909_11_gram148_run0 0 0 3 9 (-116858542213403) true = box18909_11_gram148_right := by decide +kernel

theorem box18909_11_gram176_run : box18909_11_gram148_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram148_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram148_right

def box18909_11_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram148_right 0 0 5 9 (131973538318943) false).map Grid.toRows)
def box18909_11_gram176_left : Option (Grid 12) := box18909_11_gram176_leftRows.map Grid.ofRows
theorem box18909_11_gram176_left_eq : splitChild? row18909Orientation.signs box18909_11_gram148_right 0 0 5 9 (131973538318943) false = box18909_11_gram176_left := by decide +kernel

def box18909_11_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram148_right 0 0 5 9 (131973538318943) true).map Grid.toRows)
def box18909_11_gram176_right : Option (Grid 12) := box18909_11_gram176_rightRows.map Grid.ofRows
theorem box18909_11_gram176_right_eq : splitChild? row18909Orientation.signs box18909_11_gram148_right 0 0 5 9 (131973538318943) true = box18909_11_gram176_right := by decide +kernel

theorem box18909_11_gram177_run : box18909_11_gram176_left.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram176_left :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram176_left

def box18909_11_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram176_left 0 0 1 9 (84530997227913) false).map Grid.toRows)
def box18909_11_gram177_left : Option (Grid 12) := box18909_11_gram177_leftRows.map Grid.ofRows
theorem box18909_11_gram177_left_eq : splitChild? row18909Orientation.signs box18909_11_gram176_left 0 0 1 9 (84530997227913) false = box18909_11_gram177_left := by decide +kernel

def box18909_11_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram176_left 0 0 1 9 (84530997227913) true).map Grid.toRows)
def box18909_11_gram177_right : Option (Grid 12) := box18909_11_gram177_rightRows.map Grid.ofRows
theorem box18909_11_gram177_right_eq : splitChild? row18909Orientation.signs box18909_11_gram176_left 0 0 1 9 (84530997227913) true = box18909_11_gram177_right := by decide +kernel

theorem box18909_11_gram178_run : box18909_11_gram177_left.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram177_left :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram177_left

def box18909_11_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram177_left 0 0 3 9 (-71177256309251) false).map Grid.toRows)
def box18909_11_gram178_left : Option (Grid 12) := box18909_11_gram178_leftRows.map Grid.ofRows
theorem box18909_11_gram178_left_eq : splitChild? row18909Orientation.signs box18909_11_gram177_left 0 0 3 9 (-71177256309251) false = box18909_11_gram178_left := by decide +kernel

def box18909_11_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram177_left 0 0 3 9 (-71177256309251) true).map Grid.toRows)
def box18909_11_gram178_right : Option (Grid 12) := box18909_11_gram178_rightRows.map Grid.ofRows
theorem box18909_11_gram178_right_eq : splitChild? row18909Orientation.signs box18909_11_gram177_left 0 0 3 9 (-71177256309251) true = box18909_11_gram178_right := by decide +kernel

def box18909_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram178_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
def box18909_11_gram179_run0 : Option (Grid 12) := box18909_11_gram179_run0Rows.map Grid.ofRows
theorem box18909_11_gram179_run0_eq : (box18909_11_gram178_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_11_gram179_run0 := by decide +kernel

theorem box18909_11_gram179_run : box18909_11_gram178_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_11_gram179_run0 :=
  box18909_11_gram179_run0_eq

def box18909_11_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram179_run0 0 0 5 9 (99410840429724) false).map Grid.toRows)
def box18909_11_gram179_left : Option (Grid 12) := box18909_11_gram179_leftRows.map Grid.ofRows
theorem box18909_11_gram179_left_eq : splitChild? row18909Orientation.signs box18909_11_gram179_run0 0 0 5 9 (99410840429724) false = box18909_11_gram179_left := by decide +kernel

def box18909_11_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram179_run0 0 0 5 9 (99410840429724) true).map Grid.toRows)
def box18909_11_gram179_right : Option (Grid 12) := box18909_11_gram179_rightRows.map Grid.ofRows
theorem box18909_11_gram179_right_eq : splitChild? row18909Orientation.signs box18909_11_gram179_run0 0 0 5 9 (99410840429724) true = box18909_11_gram179_right := by decide +kernel

def box18909_11_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram177_right.bind (run row18909Orientation.signs 5 0x9174749142519174a971))).map Grid.toRows)
def box18909_11_gram241_run0 : Option (Grid 12) := box18909_11_gram241_run0Rows.map Grid.ofRows
theorem box18909_11_gram241_run0_eq : (box18909_11_gram177_right.bind (run row18909Orientation.signs 5 0x9174749142519174a971)) = box18909_11_gram241_run0 := by decide +kernel

theorem box18909_11_gram241_run : box18909_11_gram177_right.bind (run row18909Orientation.signs 5 0x9174749142519174a971) = box18909_11_gram241_run0 :=
  box18909_11_gram241_run0_eq

def box18909_11_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram241_run0 0 0 3 9 (-71177256309251) false).map Grid.toRows)
def box18909_11_gram241_left : Option (Grid 12) := box18909_11_gram241_leftRows.map Grid.ofRows
theorem box18909_11_gram241_left_eq : splitChild? row18909Orientation.signs box18909_11_gram241_run0 0 0 3 9 (-71177256309251) false = box18909_11_gram241_left := by decide +kernel

def box18909_11_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram241_run0 0 0 3 9 (-71177256309251) true).map Grid.toRows)
def box18909_11_gram241_right : Option (Grid 12) := box18909_11_gram241_rightRows.map Grid.ofRows
theorem box18909_11_gram241_right_eq : splitChild? row18909Orientation.signs box18909_11_gram241_run0 0 0 3 9 (-71177256309251) true = box18909_11_gram241_right := by decide +kernel

theorem box18909_11_gram263_run : box18909_11_gram241_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram241_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram241_right

def box18909_11_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram241_right 0 0 5 9 (99410840429724) false).map Grid.toRows)
def box18909_11_gram263_left : Option (Grid 12) := box18909_11_gram263_leftRows.map Grid.ofRows
theorem box18909_11_gram263_left_eq : splitChild? row18909Orientation.signs box18909_11_gram241_right 0 0 5 9 (99410840429724) false = box18909_11_gram263_left := by decide +kernel

def box18909_11_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram241_right 0 0 5 9 (99410840429724) true).map Grid.toRows)
def box18909_11_gram263_right : Option (Grid 12) := box18909_11_gram263_rightRows.map Grid.ofRows
theorem box18909_11_gram263_right_eq : splitChild? row18909Orientation.signs box18909_11_gram241_right 0 0 5 9 (99410840429724) true = box18909_11_gram263_right := by decide +kernel

theorem box18909_11_gram302_run : box18909_11_gram176_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram176_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram176_right

def box18909_11_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram176_right 0 0 1 9 (84530997227913) false).map Grid.toRows)
def box18909_11_gram302_left : Option (Grid 12) := box18909_11_gram302_leftRows.map Grid.ofRows
theorem box18909_11_gram302_left_eq : splitChild? row18909Orientation.signs box18909_11_gram176_right 0 0 1 9 (84530997227913) false = box18909_11_gram302_left := by decide +kernel

def box18909_11_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram176_right 0 0 1 9 (84530997227913) true).map Grid.toRows)
def box18909_11_gram302_right : Option (Grid 12) := box18909_11_gram302_rightRows.map Grid.ofRows
theorem box18909_11_gram302_right_eq : splitChild? row18909Orientation.signs box18909_11_gram176_right 0 0 1 9 (84530997227913) true = box18909_11_gram302_right := by decide +kernel

def box18909_11_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram302_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971))).map Grid.toRows)
def box18909_11_gram312_run0 : Option (Grid 12) := box18909_11_gram312_run0Rows.map Grid.ofRows
theorem box18909_11_gram312_run0_eq : (box18909_11_gram302_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971)) = box18909_11_gram312_run0 := by decide +kernel

theorem box18909_11_gram312_run : box18909_11_gram302_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971) = box18909_11_gram312_run0 :=
  box18909_11_gram312_run0_eq

def box18909_11_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram312_run0 0 0 3 9 (-71177256309251) false).map Grid.toRows)
def box18909_11_gram312_left : Option (Grid 12) := box18909_11_gram312_leftRows.map Grid.ofRows
theorem box18909_11_gram312_left_eq : splitChild? row18909Orientation.signs box18909_11_gram312_run0 0 0 3 9 (-71177256309251) false = box18909_11_gram312_left := by decide +kernel

def box18909_11_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram312_run0 0 0 3 9 (-71177256309251) true).map Grid.toRows)
def box18909_11_gram312_right : Option (Grid 12) := box18909_11_gram312_rightRows.map Grid.ofRows
theorem box18909_11_gram312_right_eq : splitChild? row18909Orientation.signs box18909_11_gram312_run0 0 0 3 9 (-71177256309251) true = box18909_11_gram312_right := by decide +kernel

def box18909_11_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram312_right.bind (run row18909Orientation.signs 1 0x9532))).map Grid.toRows)
def box18909_11_gram326_run0 : Option (Grid 12) := box18909_11_gram326_run0Rows.map Grid.ofRows
theorem box18909_11_gram326_run0_eq : (box18909_11_gram312_right.bind (run row18909Orientation.signs 1 0x9532)) = box18909_11_gram326_run0 := by decide +kernel

theorem box18909_11_gram326_run : box18909_11_gram312_right.bind (run row18909Orientation.signs 1 0x9532) = box18909_11_gram326_run0 :=
  box18909_11_gram326_run0_eq

def box18909_11_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram326_run0 0 0 5 9 (161801635775740) false).map Grid.toRows)
def box18909_11_gram326_left : Option (Grid 12) := box18909_11_gram326_leftRows.map Grid.ofRows
theorem box18909_11_gram326_left_eq : splitChild? row18909Orientation.signs box18909_11_gram326_run0 0 0 5 9 (161801635775740) false = box18909_11_gram326_left := by decide +kernel

def box18909_11_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram326_run0 0 0 5 9 (161801635775740) true).map Grid.toRows)
def box18909_11_gram326_right : Option (Grid 12) := box18909_11_gram326_rightRows.map Grid.ofRows
theorem box18909_11_gram326_right_eq : splitChild? row18909Orientation.signs box18909_11_gram326_run0 0 0 5 9 (161801635775740) true = box18909_11_gram326_right := by decide +kernel

def box18909_11_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram326_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_11_gram327_run0 : Option (Grid 12) := box18909_11_gram327_run0Rows.map Grid.ofRows
theorem box18909_11_gram327_run0_eq : (box18909_11_gram326_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_11_gram327_run0 := by decide +kernel

theorem box18909_11_gram327_run : box18909_11_gram326_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_11_gram327_run0 :=
  box18909_11_gram327_run0_eq

def box18909_11_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram327_run0 0 0 1 9 (111461825215968) false).map Grid.toRows)
def box18909_11_gram327_left : Option (Grid 12) := box18909_11_gram327_leftRows.map Grid.ofRows
theorem box18909_11_gram327_left_eq : splitChild? row18909Orientation.signs box18909_11_gram327_run0 0 0 1 9 (111461825215968) false = box18909_11_gram327_left := by decide +kernel

def box18909_11_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram327_run0 0 0 1 9 (111461825215968) true).map Grid.toRows)
def box18909_11_gram327_right : Option (Grid 12) := box18909_11_gram327_rightRows.map Grid.ofRows
theorem box18909_11_gram327_right_eq : splitChild? row18909Orientation.signs box18909_11_gram327_run0 0 0 1 9 (111461825215968) true = box18909_11_gram327_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
