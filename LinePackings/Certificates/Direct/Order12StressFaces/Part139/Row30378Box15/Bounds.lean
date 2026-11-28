module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30378 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30378_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30378Pattern row30378Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30378_15_start : Option (Grid 12) := box30378_15_startRows.map Grid.ofRows
theorem box30378_15_start_eq : (some (angleStart row30378Pattern row30378Cuts (209329421742506, 209698857649439))) = box30378_15_start := by decide +kernel

def box30378_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_15_start.bind (run row30378Orientation.signs 32 0xa3b987a998b7b3a7a3b987a998b7b3a7a3b987a998b796b7b3a7a9b7a6b797ba87ba96baa3b9b7a987a9b4a9a9b7b3a7ba97a39797ba75b9b7a9a9b7ba97a697b796))).map Grid.toRows)
def box30378_15_gram0_run0 : Option (Grid 12) := box30378_15_gram0_run0Rows.map Grid.ofRows
theorem box30378_15_gram0_run0_eq : (box30378_15_start.bind (run row30378Orientation.signs 32 0xa3b987a998b7b3a7a3b987a998b7b3a7a3b987a998b796b7b3a7a9b7a6b797ba87ba96baa3b9b7a987a9b4a9a9b7b3a7ba97a39797ba75b9b7a9a9b7ba97a697b796)) = box30378_15_gram0_run0 := by decide +kernel

def box30378_15_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_15_gram0_run0.bind (run row30378Orientation.signs 1 0xa3b9))).map Grid.toRows)
def box30378_15_gram0_run32 : Option (Grid 12) := box30378_15_gram0_run32Rows.map Grid.ofRows
theorem box30378_15_gram0_run32_eq : (box30378_15_gram0_run0.bind (run row30378Orientation.signs 1 0xa3b9)) = box30378_15_gram0_run32 := by decide +kernel

theorem box30378_15_gram0_run : box30378_15_start.bind (run row30378Orientation.signs 33 0xa3b987a998b7b3a7a3b987a998b7b3a7a3b987a998b796b7b3a7a9b7a6b797ba87ba96baa3b9b7a987a9b4a9a9b7b3a7ba97a39797ba75b9b7a9a9b7ba97a697b796) = box30378_15_gram0_run32 :=
  run_from_eq row30378Orientation.signs 32 1 0xa3b987a998b7b3a7a3b987a998b7b3a7a3b987a998b796b7b3a7a9b7a6b797ba87ba96baa3b9b7a987a9b4a9a9b7b3a7ba97a39797ba75b9b7a9a9b7ba97a697b796 box30378_15_gram0_run0_eq (box30378_15_gram0_run32_eq)

def box30378_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_15_gram0_run32 0 0 7 8 (122420060686847) false).map Grid.toRows)
def box30378_15_gram0_left : Option (Grid 12) := box30378_15_gram0_leftRows.map Grid.ofRows
theorem box30378_15_gram0_left_eq : splitChild? row30378Orientation.signs box30378_15_gram0_run32 0 0 7 8 (122420060686847) false = box30378_15_gram0_left := by decide +kernel

def box30378_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_15_gram0_run32 0 0 7 8 (122420060686847) true).map Grid.toRows)
def box30378_15_gram0_right : Option (Grid 12) := box30378_15_gram0_rightRows.map Grid.ofRows
theorem box30378_15_gram0_right_eq : splitChild? row30378Orientation.signs box30378_15_gram0_run32 0 0 7 8 (122420060686847) true = box30378_15_gram0_right := by decide +kernel

def box30378_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_15_gram0_right.bind (run row30378Orientation.signs 4 0x96ba98b798a7a697))).map Grid.toRows)
def box30378_15_gram2_run0 : Option (Grid 12) := box30378_15_gram2_run0Rows.map Grid.ofRows
theorem box30378_15_gram2_run0_eq : (box30378_15_gram0_right.bind (run row30378Orientation.signs 4 0x96ba98b798a7a697)) = box30378_15_gram2_run0 := by decide +kernel

theorem box30378_15_gram2_run : box30378_15_gram0_right.bind (run row30378Orientation.signs 4 0x96ba98b798a7a697) = box30378_15_gram2_run0 :=
  box30378_15_gram2_run0_eq

def box30378_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_15_gram2_run0 0 0 7 8 (151017606763340) false).map Grid.toRows)
def box30378_15_gram2_left : Option (Grid 12) := box30378_15_gram2_leftRows.map Grid.ofRows
theorem box30378_15_gram2_left_eq : splitChild? row30378Orientation.signs box30378_15_gram2_run0 0 0 7 8 (151017606763340) false = box30378_15_gram2_left := by decide +kernel

def box30378_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_15_gram2_run0 0 0 7 8 (151017606763340) true).map Grid.toRows)
def box30378_15_gram2_right : Option (Grid 12) := box30378_15_gram2_rightRows.map Grid.ofRows
theorem box30378_15_gram2_right_eq : splitChild? row30378Orientation.signs box30378_15_gram2_run0 0 0 7 8 (151017606763340) true = box30378_15_gram2_right := by decide +kernel

def box30378_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_15_gram2_left.bind (run row30378Orientation.signs 2 0x98a77083))).map Grid.toRows)
def box30378_15_gram3_run0 : Option (Grid 12) := box30378_15_gram3_run0Rows.map Grid.ofRows
theorem box30378_15_gram3_run0_eq : (box30378_15_gram2_left.bind (run row30378Orientation.signs 2 0x98a77083)) = box30378_15_gram3_run0 := by decide +kernel

theorem box30378_15_gram3_run : box30378_15_gram2_left.bind (run row30378Orientation.signs 2 0x98a77083) = box30378_15_gram3_run0 :=
  box30378_15_gram3_run0_eq

def box30378_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_15_gram3_run0 0 0 7 8 (136718833725093) false).map Grid.toRows)
def box30378_15_gram3_left : Option (Grid 12) := box30378_15_gram3_leftRows.map Grid.ofRows
theorem box30378_15_gram3_left_eq : splitChild? row30378Orientation.signs box30378_15_gram3_run0 0 0 7 8 (136718833725093) false = box30378_15_gram3_left := by decide +kernel

def box30378_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_15_gram3_run0 0 0 7 8 (136718833725093) true).map Grid.toRows)
def box30378_15_gram3_right : Option (Grid 12) := box30378_15_gram3_rightRows.map Grid.ofRows
theorem box30378_15_gram3_right_eq : splitChild? row30378Orientation.signs box30378_15_gram3_run0 0 0 7 8 (136718833725093) true = box30378_15_gram3_right := by decide +kernel

def box30378_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_15_gram3_right.bind (run row30378Orientation.signs 32 0x9086b0768093a0636082b4979086b093809374baa597b49790866082605274baa5b8659896b798a763a7ba97a697b497a09350939783a07374a9b3a995b875b853b898b798a7b3a7a38790879783))).map Grid.toRows)
def box30378_15_gram11_run0 : Option (Grid 12) := box30378_15_gram11_run0Rows.map Grid.ofRows
theorem box30378_15_gram11_run0_eq : (box30378_15_gram3_right.bind (run row30378Orientation.signs 32 0x9086b0768093a0636082b4979086b093809374baa597b49790866082605274baa5b8659896b798a763a7ba97a697b497a09350939783a07374a9b3a995b875b853b898b798a7b3a7a38790879783)) = box30378_15_gram11_run0 := by decide +kernel

def box30378_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_15_gram11_run0.bind (run row30378Orientation.signs 7 0x9086b0768093a0636082b4979086))).map Grid.toRows)
def box30378_15_gram11_run32 : Option (Grid 12) := box30378_15_gram11_run32Rows.map Grid.ofRows
theorem box30378_15_gram11_run32_eq : (box30378_15_gram11_run0.bind (run row30378Orientation.signs 7 0x9086b0768093a0636082b4979086)) = box30378_15_gram11_run32 := by decide +kernel

theorem box30378_15_gram11_run : box30378_15_gram3_right.bind (run row30378Orientation.signs 39 0x9086b0768093a0636082b4979086b093809374baa597b49790866082605274baa5b8659896b798a763a7ba97a697b497a09350939783a07374a9b3a995b875b853b898b798a7b3a7a38790879783) = box30378_15_gram11_run32 :=
  run_from_eq row30378Orientation.signs 32 7 0x9086b0768093a0636082b4979086b093809374baa597b49790866082605274baa5b8659896b798a763a7ba97a697b497a09350939783a07374a9b3a995b875b853b898b798a7b3a7a38790879783 box30378_15_gram11_run0_eq (box30378_15_gram11_run32_eq)

def box30378_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_15_gram11_run32 0 0 7 11 (43107991887539) false).map Grid.toRows)
def box30378_15_gram11_left : Option (Grid 12) := box30378_15_gram11_leftRows.map Grid.ofRows
theorem box30378_15_gram11_left_eq : splitChild? row30378Orientation.signs box30378_15_gram11_run32 0 0 7 11 (43107991887539) false = box30378_15_gram11_left := by decide +kernel

def box30378_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_15_gram11_run32 0 0 7 11 (43107991887539) true).map Grid.toRows)
def box30378_15_gram11_right : Option (Grid 12) := box30378_15_gram11_rightRows.map Grid.ofRows
theorem box30378_15_gram11_right_eq : splitChild? row30378Orientation.signs box30378_15_gram11_run32 0 0 7 11 (43107991887539) true = box30378_15_gram11_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
