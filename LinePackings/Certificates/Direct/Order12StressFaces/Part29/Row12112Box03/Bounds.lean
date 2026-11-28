module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (204342036998912, 204526754952379)))).map Grid.toRows)
def box12112_3_start : Option (Grid 12) := box12112_3_startRows.map Grid.ofRows
theorem box12112_3_start_eq : (some (angleStart row12112Pattern row12112Cuts (204342036998912, 204526754952379))) = box12112_3_start := by decide +kernel

def box12112_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_start.bind (run row12112Orientation.signs 3 0x3210b3874031))).map Grid.toRows)
def box12112_3_gram0_run0 : Option (Grid 12) := box12112_3_gram0_run0Rows.map Grid.ofRows
theorem box12112_3_gram0_run0_eq : (box12112_3_start.bind (run row12112Orientation.signs 3 0x3210b3874031)) = box12112_3_gram0_run0 := by decide +kernel

theorem box12112_3_gram0_run : box12112_3_start.bind (run row12112Orientation.signs 3 0x3210b3874031) = box12112_3_gram0_run0 :=
  box12112_3_gram0_run0_eq

def box12112_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram0_run0 0 0 3 6 (10656242429518) false).map Grid.toRows)
def box12112_3_gram0_left : Option (Grid 12) := box12112_3_gram0_leftRows.map Grid.ofRows
theorem box12112_3_gram0_left_eq : splitChild? row12112Orientation.signs box12112_3_gram0_run0 0 0 3 6 (10656242429518) false = box12112_3_gram0_left := by decide +kernel

def box12112_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram0_run0 0 0 3 6 (10656242429518) true).map Grid.toRows)
def box12112_3_gram0_right : Option (Grid 12) := box12112_3_gram0_rightRows.map Grid.ofRows
theorem box12112_3_gram0_right_eq : splitChild? row12112Orientation.signs box12112_3_gram0_run0 0 0 3 6 (10656242429518) true = box12112_3_gram0_right := by decide +kernel

theorem box12112_3_gram1_run : box12112_3_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram0_left

def box12112_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram0_left 0 0 3 6 (-86279013831913) false).map Grid.toRows)
def box12112_3_gram1_left : Option (Grid 12) := box12112_3_gram1_leftRows.map Grid.ofRows
theorem box12112_3_gram1_left_eq : splitChild? row12112Orientation.signs box12112_3_gram0_left 0 0 3 6 (-86279013831913) false = box12112_3_gram1_left := by decide +kernel

def box12112_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram0_left 0 0 3 6 (-86279013831913) true).map Grid.toRows)
def box12112_3_gram1_right : Option (Grid 12) := box12112_3_gram1_rightRows.map Grid.ofRows
theorem box12112_3_gram1_right_eq : splitChild? row12112Orientation.signs box12112_3_gram0_left 0 0 3 6 (-86279013831913) true = box12112_3_gram1_right := by decide +kernel

theorem box12112_3_gram57_run : box12112_3_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram1_right

def box12112_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram1_right 0 0 2 8 (-109871822293414) false).map Grid.toRows)
def box12112_3_gram57_left : Option (Grid 12) := box12112_3_gram57_leftRows.map Grid.ofRows
theorem box12112_3_gram57_left_eq : splitChild? row12112Orientation.signs box12112_3_gram1_right 0 0 2 8 (-109871822293414) false = box12112_3_gram57_left := by decide +kernel

def box12112_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram1_right 0 0 2 8 (-109871822293414) true).map Grid.toRows)
def box12112_3_gram57_right : Option (Grid 12) := box12112_3_gram57_rightRows.map Grid.ofRows
theorem box12112_3_gram57_right_eq : splitChild? row12112Orientation.signs box12112_3_gram1_right 0 0 2 8 (-109871822293414) true = box12112_3_gram57_right := by decide +kernel

def box12112_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram57_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_3_gram58_run0 : Option (Grid 12) := box12112_3_gram58_run0Rows.map Grid.ofRows
theorem box12112_3_gram58_run0_eq : (box12112_3_gram57_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_3_gram58_run0 := by decide +kernel

theorem box12112_3_gram58_run : box12112_3_gram57_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_3_gram58_run0 :=
  box12112_3_gram58_run0_eq

def box12112_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram58_run0 0 0 2 3 (77375014354418) false).map Grid.toRows)
def box12112_3_gram58_left : Option (Grid 12) := box12112_3_gram58_leftRows.map Grid.ofRows
theorem box12112_3_gram58_left_eq : splitChild? row12112Orientation.signs box12112_3_gram58_run0 0 0 2 3 (77375014354418) false = box12112_3_gram58_left := by decide +kernel

def box12112_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram58_run0 0 0 2 3 (77375014354418) true).map Grid.toRows)
def box12112_3_gram58_right : Option (Grid 12) := box12112_3_gram58_rightRows.map Grid.ofRows
theorem box12112_3_gram58_right_eq : splitChild? row12112Orientation.signs box12112_3_gram58_run0 0 0 2 3 (77375014354418) true = box12112_3_gram58_right := by decide +kernel

def box12112_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram58_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_3_gram59_run0 : Option (Grid 12) := box12112_3_gram59_run0Rows.map Grid.ofRows
theorem box12112_3_gram59_run0_eq : (box12112_3_gram58_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_3_gram59_run0 := by decide +kernel

theorem box12112_3_gram59_run : box12112_3_gram58_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_3_gram59_run0 :=
  box12112_3_gram59_run0_eq

def box12112_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram59_run0 0 0 3 6 (-37811385701198) false).map Grid.toRows)
def box12112_3_gram59_left : Option (Grid 12) := box12112_3_gram59_leftRows.map Grid.ofRows
theorem box12112_3_gram59_left_eq : splitChild? row12112Orientation.signs box12112_3_gram59_run0 0 0 3 6 (-37811385701198) false = box12112_3_gram59_left := by decide +kernel

def box12112_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram59_run0 0 0 3 6 (-37811385701198) true).map Grid.toRows)
def box12112_3_gram59_right : Option (Grid 12) := box12112_3_gram59_rightRows.map Grid.ofRows
theorem box12112_3_gram59_right_eq : splitChild? row12112Orientation.signs box12112_3_gram59_run0 0 0 3 6 (-37811385701198) true = box12112_3_gram59_right := by decide +kernel

def box12112_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram59_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_3_gram103_run0 : Option (Grid 12) := box12112_3_gram103_run0Rows.map Grid.ofRows
theorem box12112_3_gram103_run0_eq : (box12112_3_gram59_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_3_gram103_run0 := by decide +kernel

theorem box12112_3_gram103_run : box12112_3_gram59_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_3_gram103_run0 :=
  box12112_3_gram103_run0_eq

def box12112_3_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram103_run0 0 0 2 8 (-157199288622897) false).map Grid.toRows)
def box12112_3_gram103_left : Option (Grid 12) := box12112_3_gram103_leftRows.map Grid.ofRows
theorem box12112_3_gram103_left_eq : splitChild? row12112Orientation.signs box12112_3_gram103_run0 0 0 2 8 (-157199288622897) false = box12112_3_gram103_left := by decide +kernel

def box12112_3_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram103_run0 0 0 2 8 (-157199288622897) true).map Grid.toRows)
def box12112_3_gram103_right : Option (Grid 12) := box12112_3_gram103_rightRows.map Grid.ofRows
theorem box12112_3_gram103_right_eq : splitChild? row12112Orientation.signs box12112_3_gram103_run0 0 0 2 8 (-157199288622897) true = box12112_3_gram103_right := by decide +kernel

theorem box12112_3_gram135_run : box12112_3_gram103_right.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram103_right :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram103_right

def box12112_3_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram103_right 0 0 2 3 (46295951994433) false).map Grid.toRows)
def box12112_3_gram135_left : Option (Grid 12) := box12112_3_gram135_leftRows.map Grid.ofRows
theorem box12112_3_gram135_left_eq : splitChild? row12112Orientation.signs box12112_3_gram103_right 0 0 2 3 (46295951994433) false = box12112_3_gram135_left := by decide +kernel

def box12112_3_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram103_right 0 0 2 3 (46295951994433) true).map Grid.toRows)
def box12112_3_gram135_right : Option (Grid 12) := box12112_3_gram135_rightRows.map Grid.ofRows
theorem box12112_3_gram135_right_eq : splitChild? row12112Orientation.signs box12112_3_gram103_right 0 0 2 3 (46295951994433) true = box12112_3_gram135_right := by decide +kernel

theorem box12112_3_gram177_run : box12112_3_gram57_right.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram57_right :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram57_right

def box12112_3_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram57_right 0 0 2 3 (81848427330980) false).map Grid.toRows)
def box12112_3_gram177_left : Option (Grid 12) := box12112_3_gram177_leftRows.map Grid.ofRows
theorem box12112_3_gram177_left_eq : splitChild? row12112Orientation.signs box12112_3_gram57_right 0 0 2 3 (81848427330980) false = box12112_3_gram177_left := by decide +kernel

def box12112_3_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram57_right 0 0 2 3 (81848427330980) true).map Grid.toRows)
def box12112_3_gram177_right : Option (Grid 12) := box12112_3_gram177_rightRows.map Grid.ofRows
theorem box12112_3_gram177_right_eq : splitChild? row12112Orientation.signs box12112_3_gram57_right 0 0 2 3 (81848427330980) true = box12112_3_gram177_right := by decide +kernel

theorem box12112_3_gram258_run : box12112_3_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram0_right

def box12112_3_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram0_right 0 0 3 6 (107591498690948) false).map Grid.toRows)
def box12112_3_gram258_left : Option (Grid 12) := box12112_3_gram258_leftRows.map Grid.ofRows
theorem box12112_3_gram258_left_eq : splitChild? row12112Orientation.signs box12112_3_gram0_right 0 0 3 6 (107591498690948) false = box12112_3_gram258_left := by decide +kernel

def box12112_3_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram0_right 0 0 3 6 (107591498690948) true).map Grid.toRows)
def box12112_3_gram258_right : Option (Grid 12) := box12112_3_gram258_rightRows.map Grid.ofRows
theorem box12112_3_gram258_right_eq : splitChild? row12112Orientation.signs box12112_3_gram0_right 0 0 3 6 (107591498690948) true = box12112_3_gram258_right := by decide +kernel

theorem box12112_3_gram259_run : box12112_3_gram258_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram258_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram258_left

def box12112_3_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram258_left 0 0 2 8 (-109871822293414) false).map Grid.toRows)
def box12112_3_gram259_left : Option (Grid 12) := box12112_3_gram259_leftRows.map Grid.ofRows
theorem box12112_3_gram259_left_eq : splitChild? row12112Orientation.signs box12112_3_gram258_left 0 0 2 8 (-109871822293414) false = box12112_3_gram259_left := by decide +kernel

def box12112_3_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram258_left 0 0 2 8 (-109871822293414) true).map Grid.toRows)
def box12112_3_gram259_right : Option (Grid 12) := box12112_3_gram259_rightRows.map Grid.ofRows
theorem box12112_3_gram259_right_eq : splitChild? row12112Orientation.signs box12112_3_gram258_left 0 0 2 8 (-109871822293414) true = box12112_3_gram259_right := by decide +kernel

theorem box12112_3_gram260_run : box12112_3_gram259_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram259_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram259_left

def box12112_3_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram259_left 0 0 2 3 (77375014354418) false).map Grid.toRows)
def box12112_3_gram260_left : Option (Grid 12) := box12112_3_gram260_leftRows.map Grid.ofRows
theorem box12112_3_gram260_left_eq : splitChild? row12112Orientation.signs box12112_3_gram259_left 0 0 2 3 (77375014354418) false = box12112_3_gram260_left := by decide +kernel

def box12112_3_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram259_left 0 0 2 3 (77375014354418) true).map Grid.toRows)
def box12112_3_gram260_right : Option (Grid 12) := box12112_3_gram260_rightRows.map Grid.ofRows
theorem box12112_3_gram260_right_eq : splitChild? row12112Orientation.signs box12112_3_gram259_left 0 0 2 3 (77375014354418) true = box12112_3_gram260_right := by decide +kernel

theorem box12112_3_gram261_run : box12112_3_gram260_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram260_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram260_left

def box12112_3_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram260_left 0 0 3 6 (59123870560233) false).map Grid.toRows)
def box12112_3_gram261_left : Option (Grid 12) := box12112_3_gram261_leftRows.map Grid.ofRows
theorem box12112_3_gram261_left_eq : splitChild? row12112Orientation.signs box12112_3_gram260_left 0 0 3 6 (59123870560233) false = box12112_3_gram261_left := by decide +kernel

def box12112_3_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram260_left 0 0 3 6 (59123870560233) true).map Grid.toRows)
def box12112_3_gram261_right : Option (Grid 12) := box12112_3_gram261_rightRows.map Grid.ofRows
theorem box12112_3_gram261_right_eq : splitChild? row12112Orientation.signs box12112_3_gram260_left 0 0 3 6 (59123870560233) true = box12112_3_gram261_right := by decide +kernel

def box12112_3_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram261_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_3_gram262_run0 : Option (Grid 12) := box12112_3_gram262_run0Rows.map Grid.ofRows
theorem box12112_3_gram262_run0_eq : (box12112_3_gram261_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_3_gram262_run0 := by decide +kernel

theorem box12112_3_gram262_run : box12112_3_gram261_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_3_gram262_run0 :=
  box12112_3_gram262_run0_eq

def box12112_3_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram262_run0 0 0 2 8 (-157199288622897) false).map Grid.toRows)
def box12112_3_gram262_left : Option (Grid 12) := box12112_3_gram262_leftRows.map Grid.ofRows
theorem box12112_3_gram262_left_eq : splitChild? row12112Orientation.signs box12112_3_gram262_run0 0 0 2 8 (-157199288622897) false = box12112_3_gram262_left := by decide +kernel

def box12112_3_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram262_run0 0 0 2 8 (-157199288622897) true).map Grid.toRows)
def box12112_3_gram262_right : Option (Grid 12) := box12112_3_gram262_rightRows.map Grid.ofRows
theorem box12112_3_gram262_right_eq : splitChild? row12112Orientation.signs box12112_3_gram262_run0 0 0 2 8 (-157199288622897) true = box12112_3_gram262_right := by decide +kernel

def box12112_3_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram261_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_3_gram309_run0 : Option (Grid 12) := box12112_3_gram309_run0Rows.map Grid.ofRows
theorem box12112_3_gram309_run0_eq : (box12112_3_gram261_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_3_gram309_run0 := by decide +kernel

theorem box12112_3_gram309_run : box12112_3_gram261_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_3_gram309_run0 :=
  box12112_3_gram309_run0_eq

def box12112_3_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram309_run0 0 0 2 8 (-157199288622897) false).map Grid.toRows)
def box12112_3_gram309_left : Option (Grid 12) := box12112_3_gram309_leftRows.map Grid.ofRows
theorem box12112_3_gram309_left_eq : splitChild? row12112Orientation.signs box12112_3_gram309_run0 0 0 2 8 (-157199288622897) false = box12112_3_gram309_left := by decide +kernel

def box12112_3_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram309_run0 0 0 2 8 (-157199288622897) true).map Grid.toRows)
def box12112_3_gram309_right : Option (Grid 12) := box12112_3_gram309_rightRows.map Grid.ofRows
theorem box12112_3_gram309_right_eq : splitChild? row12112Orientation.signs box12112_3_gram309_run0 0 0 2 8 (-157199288622897) true = box12112_3_gram309_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
