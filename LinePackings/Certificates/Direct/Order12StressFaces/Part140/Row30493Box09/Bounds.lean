module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box30493_9_start : Option (Grid 12) := box30493_9_startRows.map Grid.ofRows
theorem box30493_9_start_eq : (some (angleStart row30493Pattern row30493Cuts (207112806300908, 207482242207841))) = box30493_9_start := by decide +kernel

def box30493_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_9_gram0_run0 : Option (Grid 12) := box30493_9_gram0_run0Rows.map Grid.ofRows
theorem box30493_9_gram0_run0_eq : (box30493_9_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_9_gram0_run0 := by decide +kernel

theorem box30493_9_gram0_run : box30493_9_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_9_gram0_run0 :=
  box30493_9_gram0_run0_eq

def box30493_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram0_run0 0 0 3 5 (-115399824534878) false).map Grid.toRows)
def box30493_9_gram0_left : Option (Grid 12) := box30493_9_gram0_leftRows.map Grid.ofRows
theorem box30493_9_gram0_left_eq : splitChild? row30493Orientation.signs box30493_9_gram0_run0 0 0 3 5 (-115399824534878) false = box30493_9_gram0_left := by decide +kernel

def box30493_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram0_run0 0 0 3 5 (-115399824534878) true).map Grid.toRows)
def box30493_9_gram0_right : Option (Grid 12) := box30493_9_gram0_rightRows.map Grid.ofRows
theorem box30493_9_gram0_right_eq : splitChild? row30493Orientation.signs box30493_9_gram0_run0 0 0 3 5 (-115399824534878) true = box30493_9_gram0_right := by decide +kernel

theorem box30493_9_gram14_run : box30493_9_gram0_right.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram0_right :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram0_right

def box30493_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram0_right 0 0 2 3 (102884888789238) false).map Grid.toRows)
def box30493_9_gram14_left : Option (Grid 12) := box30493_9_gram14_leftRows.map Grid.ofRows
theorem box30493_9_gram14_left_eq : splitChild? row30493Orientation.signs box30493_9_gram0_right 0 0 2 3 (102884888789238) false = box30493_9_gram14_left := by decide +kernel

def box30493_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram0_right 0 0 2 3 (102884888789238) true).map Grid.toRows)
def box30493_9_gram14_right : Option (Grid 12) := box30493_9_gram14_rightRows.map Grid.ofRows
theorem box30493_9_gram14_right_eq : splitChild? row30493Orientation.signs box30493_9_gram0_right 0 0 2 3 (102884888789238) true = box30493_9_gram14_right := by decide +kernel

theorem box30493_9_gram15_run : box30493_9_gram14_left.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram14_left :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram14_left

def box30493_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram14_left 0 0 3 5 (-69358615698396) false).map Grid.toRows)
def box30493_9_gram15_left : Option (Grid 12) := box30493_9_gram15_leftRows.map Grid.ofRows
theorem box30493_9_gram15_left_eq : splitChild? row30493Orientation.signs box30493_9_gram14_left 0 0 3 5 (-69358615698396) false = box30493_9_gram15_left := by decide +kernel

def box30493_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram14_left 0 0 3 5 (-69358615698396) true).map Grid.toRows)
def box30493_9_gram15_right : Option (Grid 12) := box30493_9_gram15_rightRows.map Grid.ofRows
theorem box30493_9_gram15_right_eq : splitChild? row30493Orientation.signs box30493_9_gram14_left 0 0 3 5 (-69358615698396) true = box30493_9_gram15_right := by decide +kernel

theorem box30493_9_gram16_run : box30493_9_gram15_left.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram15_left :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram15_left

def box30493_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram15_left 0 0 2 3 (63101147825576) false).map Grid.toRows)
def box30493_9_gram16_left : Option (Grid 12) := box30493_9_gram16_leftRows.map Grid.ofRows
theorem box30493_9_gram16_left_eq : splitChild? row30493Orientation.signs box30493_9_gram15_left 0 0 2 3 (63101147825576) false = box30493_9_gram16_left := by decide +kernel

def box30493_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram15_left 0 0 2 3 (63101147825576) true).map Grid.toRows)
def box30493_9_gram16_right : Option (Grid 12) := box30493_9_gram16_rightRows.map Grid.ofRows
theorem box30493_9_gram16_right_eq : splitChild? row30493Orientation.signs box30493_9_gram15_left 0 0 2 3 (63101147825576) true = box30493_9_gram16_right := by decide +kernel

theorem box30493_9_gram18_run : box30493_9_gram16_right.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram16_right :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram16_right

def box30493_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram16_right 0 0 3 5 (-92379220116637) false).map Grid.toRows)
def box30493_9_gram18_left : Option (Grid 12) := box30493_9_gram18_leftRows.map Grid.ofRows
theorem box30493_9_gram18_left_eq : splitChild? row30493Orientation.signs box30493_9_gram16_right 0 0 3 5 (-92379220116637) false = box30493_9_gram18_left := by decide +kernel

def box30493_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram16_right 0 0 3 5 (-92379220116637) true).map Grid.toRows)
def box30493_9_gram18_right : Option (Grid 12) := box30493_9_gram18_rightRows.map Grid.ofRows
theorem box30493_9_gram18_right_eq : splitChild? row30493Orientation.signs box30493_9_gram16_right 0 0 3 5 (-92379220116637) true = box30493_9_gram18_right := by decide +kernel

def box30493_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram18_left.bind (run row30493Orientation.signs 3 0xb36131202153))).map Grid.toRows)
def box30493_9_gram19_run0 : Option (Grid 12) := box30493_9_gram19_run0Rows.map Grid.ofRows
theorem box30493_9_gram19_run0_eq : (box30493_9_gram18_left.bind (run row30493Orientation.signs 3 0xb36131202153)) = box30493_9_gram19_run0 := by decide +kernel

theorem box30493_9_gram19_run : box30493_9_gram18_left.bind (run row30493Orientation.signs 3 0xb36131202153) = box30493_9_gram19_run0 :=
  box30493_9_gram19_run0_eq

def box30493_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram19_run0 0 0 2 3 (82993018307407) false).map Grid.toRows)
def box30493_9_gram19_left : Option (Grid 12) := box30493_9_gram19_leftRows.map Grid.ofRows
theorem box30493_9_gram19_left_eq : splitChild? row30493Orientation.signs box30493_9_gram19_run0 0 0 2 3 (82993018307407) false = box30493_9_gram19_left := by decide +kernel

def box30493_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram19_run0 0 0 2 3 (82993018307407) true).map Grid.toRows)
def box30493_9_gram19_right : Option (Grid 12) := box30493_9_gram19_rightRows.map Grid.ofRows
theorem box30493_9_gram19_right_eq : splitChild? row30493Orientation.signs box30493_9_gram19_run0 0 0 2 3 (82993018307407) true = box30493_9_gram19_right := by decide +kernel

theorem box30493_9_gram68_run : box30493_9_gram18_right.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram18_right :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram18_right

def box30493_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram18_right 0 0 2 3 (82993018307407) false).map Grid.toRows)
def box30493_9_gram68_left : Option (Grid 12) := box30493_9_gram68_leftRows.map Grid.ofRows
theorem box30493_9_gram68_left_eq : splitChild? row30493Orientation.signs box30493_9_gram18_right 0 0 2 3 (82993018307407) false = box30493_9_gram68_left := by decide +kernel

def box30493_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram18_right 0 0 2 3 (82993018307407) true).map Grid.toRows)
def box30493_9_gram68_right : Option (Grid 12) := box30493_9_gram68_rightRows.map Grid.ofRows
theorem box30493_9_gram68_right_eq : splitChild? row30493Orientation.signs box30493_9_gram18_right 0 0 2 3 (82993018307407) true = box30493_9_gram68_right := by decide +kernel

def box30493_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram68_right.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
def box30493_9_gram88_run0 : Option (Grid 12) := box30493_9_gram88_run0Rows.map Grid.ofRows
theorem box30493_9_gram88_run0_eq : (box30493_9_gram68_right.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_9_gram88_run0 := by decide +kernel

theorem box30493_9_gram88_run : box30493_9_gram68_right.bind (run row30493Orientation.signs 2 0x87207032) = box30493_9_gram88_run0 :=
  box30493_9_gram88_run0_eq

def box30493_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram88_run0 0 0 3 5 (-80868917907517) false).map Grid.toRows)
def box30493_9_gram88_left : Option (Grid 12) := box30493_9_gram88_leftRows.map Grid.ofRows
theorem box30493_9_gram88_left_eq : splitChild? row30493Orientation.signs box30493_9_gram88_run0 0 0 3 5 (-80868917907517) false = box30493_9_gram88_left := by decide +kernel

def box30493_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram88_run0 0 0 3 5 (-80868917907517) true).map Grid.toRows)
def box30493_9_gram88_right : Option (Grid 12) := box30493_9_gram88_rightRows.map Grid.ofRows
theorem box30493_9_gram88_right_eq : splitChild? row30493Orientation.signs box30493_9_gram88_run0 0 0 3 5 (-80868917907517) true = box30493_9_gram88_right := by decide +kernel

theorem box30493_9_gram115_run : box30493_9_gram15_right.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram15_right :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram15_right

def box30493_9_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram15_right 0 0 2 3 (63101147825576) false).map Grid.toRows)
def box30493_9_gram115_left : Option (Grid 12) := box30493_9_gram115_leftRows.map Grid.ofRows
theorem box30493_9_gram115_left_eq : splitChild? row30493Orientation.signs box30493_9_gram15_right 0 0 2 3 (63101147825576) false = box30493_9_gram115_left := by decide +kernel

def box30493_9_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram15_right 0 0 2 3 (63101147825576) true).map Grid.toRows)
def box30493_9_gram115_right : Option (Grid 12) := box30493_9_gram115_rightRows.map Grid.ofRows
theorem box30493_9_gram115_right_eq : splitChild? row30493Orientation.signs box30493_9_gram15_right 0 0 2 3 (63101147825576) true = box30493_9_gram115_right := by decide +kernel

def box30493_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram115_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_9_gram117_run0 : Option (Grid 12) := box30493_9_gram117_run0Rows.map Grid.ofRows
theorem box30493_9_gram117_run0_eq : (box30493_9_gram115_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_9_gram117_run0 := by decide +kernel

theorem box30493_9_gram117_run : box30493_9_gram115_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_9_gram117_run0 :=
  box30493_9_gram117_run0_eq

def box30493_9_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram117_run0 0 0 3 5 (-46338011280155) false).map Grid.toRows)
def box30493_9_gram117_left : Option (Grid 12) := box30493_9_gram117_leftRows.map Grid.ofRows
theorem box30493_9_gram117_left_eq : splitChild? row30493Orientation.signs box30493_9_gram117_run0 0 0 3 5 (-46338011280155) false = box30493_9_gram117_left := by decide +kernel

def box30493_9_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram117_run0 0 0 3 5 (-46338011280155) true).map Grid.toRows)
def box30493_9_gram117_right : Option (Grid 12) := box30493_9_gram117_rightRows.map Grid.ofRows
theorem box30493_9_gram117_right_eq : splitChild? row30493Orientation.signs box30493_9_gram117_run0 0 0 3 5 (-46338011280155) true = box30493_9_gram117_right := by decide +kernel

theorem box30493_9_gram118_run : box30493_9_gram117_left.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram117_left :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram117_left

def box30493_9_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram117_left 0 0 2 3 (82993018307407) false).map Grid.toRows)
def box30493_9_gram118_left : Option (Grid 12) := box30493_9_gram118_leftRows.map Grid.ofRows
theorem box30493_9_gram118_left_eq : splitChild? row30493Orientation.signs box30493_9_gram117_left 0 0 2 3 (82993018307407) false = box30493_9_gram118_left := by decide +kernel

def box30493_9_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram117_left 0 0 2 3 (82993018307407) true).map Grid.toRows)
def box30493_9_gram118_right : Option (Grid 12) := box30493_9_gram118_rightRows.map Grid.ofRows
theorem box30493_9_gram118_right_eq : splitChild? row30493Orientation.signs box30493_9_gram117_left 0 0 2 3 (82993018307407) true = box30493_9_gram118_right := by decide +kernel

def box30493_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram118_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_9_gram128_run0 : Option (Grid 12) := box30493_9_gram128_run0Rows.map Grid.ofRows
theorem box30493_9_gram128_run0_eq : (box30493_9_gram118_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_9_gram128_run0 := by decide +kernel

theorem box30493_9_gram128_run : box30493_9_gram118_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_9_gram128_run0 :=
  box30493_9_gram128_run0_eq

def box30493_9_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram128_run0 0 0 3 5 (-57848313489276) false).map Grid.toRows)
def box30493_9_gram128_left : Option (Grid 12) := box30493_9_gram128_leftRows.map Grid.ofRows
theorem box30493_9_gram128_left_eq : splitChild? row30493Orientation.signs box30493_9_gram128_run0 0 0 3 5 (-57848313489276) false = box30493_9_gram128_left := by decide +kernel

def box30493_9_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram128_run0 0 0 3 5 (-57848313489276) true).map Grid.toRows)
def box30493_9_gram128_right : Option (Grid 12) := box30493_9_gram128_rightRows.map Grid.ofRows
theorem box30493_9_gram128_right_eq : splitChild? row30493Orientation.signs box30493_9_gram128_run0 0 0 3 5 (-57848313489276) true = box30493_9_gram128_right := by decide +kernel

def box30493_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram14_right.bind (run row30493Orientation.signs 3 0x215398322130))).map Grid.toRows)
def box30493_9_gram154_run0 : Option (Grid 12) := box30493_9_gram154_run0Rows.map Grid.ofRows
theorem box30493_9_gram154_run0_eq : (box30493_9_gram14_right.bind (run row30493Orientation.signs 3 0x215398322130)) = box30493_9_gram154_run0 := by decide +kernel

theorem box30493_9_gram154_run : box30493_9_gram14_right.bind (run row30493Orientation.signs 3 0x215398322130) = box30493_9_gram154_run0 :=
  box30493_9_gram154_run0_eq

def box30493_9_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram154_run0 0 0 3 5 (-69358615698396) false).map Grid.toRows)
def box30493_9_gram154_left : Option (Grid 12) := box30493_9_gram154_leftRows.map Grid.ofRows
theorem box30493_9_gram154_left_eq : splitChild? row30493Orientation.signs box30493_9_gram154_run0 0 0 3 5 (-69358615698396) false = box30493_9_gram154_left := by decide +kernel

def box30493_9_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram154_run0 0 0 3 5 (-69358615698396) true).map Grid.toRows)
def box30493_9_gram154_right : Option (Grid 12) := box30493_9_gram154_rightRows.map Grid.ofRows
theorem box30493_9_gram154_right_eq : splitChild? row30493Orientation.signs box30493_9_gram154_run0 0 0 3 5 (-69358615698396) true = box30493_9_gram154_right := by decide +kernel

def box30493_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram154_right.bind (run row30493Orientation.signs 2 0xb3753265))).map Grid.toRows)
def box30493_9_gram172_run0 : Option (Grid 12) := box30493_9_gram172_run0Rows.map Grid.ofRows
theorem box30493_9_gram172_run0_eq : (box30493_9_gram154_right.bind (run row30493Orientation.signs 2 0xb3753265)) = box30493_9_gram172_run0 := by decide +kernel

theorem box30493_9_gram172_run : box30493_9_gram154_right.bind (run row30493Orientation.signs 2 0xb3753265) = box30493_9_gram172_run0 :=
  box30493_9_gram172_run0_eq

def box30493_9_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram172_run0 0 0 2 3 (135396203095531) false).map Grid.toRows)
def box30493_9_gram172_left : Option (Grid 12) := box30493_9_gram172_leftRows.map Grid.ofRows
theorem box30493_9_gram172_left_eq : splitChild? row30493Orientation.signs box30493_9_gram172_run0 0 0 2 3 (135396203095531) false = box30493_9_gram172_left := by decide +kernel

def box30493_9_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram172_run0 0 0 2 3 (135396203095531) true).map Grid.toRows)
def box30493_9_gram172_right : Option (Grid 12) := box30493_9_gram172_rightRows.map Grid.ofRows
theorem box30493_9_gram172_right_eq : splitChild? row30493Orientation.signs box30493_9_gram172_run0 0 0 2 3 (135396203095531) true = box30493_9_gram172_right := by decide +kernel

def box30493_9_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram172_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_9_gram173_run0 : Option (Grid 12) := box30493_9_gram173_run0Rows.map Grid.ofRows
theorem box30493_9_gram173_run0_eq : (box30493_9_gram172_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_9_gram173_run0 := by decide +kernel

theorem box30493_9_gram173_run : box30493_9_gram172_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_9_gram173_run0 :=
  box30493_9_gram173_run0_eq

def box30493_9_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram173_run0 0 0 3 5 (-46338011280155) false).map Grid.toRows)
def box30493_9_gram173_left : Option (Grid 12) := box30493_9_gram173_leftRows.map Grid.ofRows
theorem box30493_9_gram173_left_eq : splitChild? row30493Orientation.signs box30493_9_gram173_run0 0 0 3 5 (-46338011280155) false = box30493_9_gram173_left := by decide +kernel

def box30493_9_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram173_run0 0 0 3 5 (-46338011280155) true).map Grid.toRows)
def box30493_9_gram173_right : Option (Grid 12) := box30493_9_gram173_rightRows.map Grid.ofRows
theorem box30493_9_gram173_right_eq : splitChild? row30493Orientation.signs box30493_9_gram173_run0 0 0 3 5 (-46338011280155) true = box30493_9_gram173_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
