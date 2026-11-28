module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (198086519524310, 198516384590305)))).map Grid.toRows)
def box17503_9_start : Option (Grid 11) := box17503_9_startRows.map Grid.ofRows
theorem box17503_9_start_eq : (some (angleStart row17503Pattern row17503Cuts (198086519524310, 198516384590305))) = box17503_9_start := by decide +kernel

def box17503_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_start.bind (run row17503Orientation.signs 8 0x6120213032102130321021303210213032102130321040312130))).map Grid.toRows)
def box17503_9_gram0_run0 : Option (Grid 11) := box17503_9_gram0_run0Rows.map Grid.ofRows
theorem box17503_9_gram0_run0_eq : (box17503_9_start.bind (run row17503Orientation.signs 8 0x6120213032102130321021303210213032102130321040312130)) = box17503_9_gram0_run0 := by decide +kernel

def box17503_9_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram0_run0.bind (run row17503Orientation.signs 5 0x61202130321021303210))).map Grid.toRows)
def box17503_9_gram0_run8 : Option (Grid 11) := box17503_9_gram0_run8Rows.map Grid.ofRows
theorem box17503_9_gram0_run8_eq : (box17503_9_gram0_run0.bind (run row17503Orientation.signs 5 0x61202130321021303210)) = box17503_9_gram0_run8 := by decide +kernel

theorem box17503_9_gram0_run : box17503_9_start.bind (run row17503Orientation.signs 13 0x6120213032102130321021303210213032102130321040312130) = box17503_9_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x6120213032102130321021303210213032102130321040312130 box17503_9_gram0_run0_eq (box17503_9_gram0_run8_eq)

def box17503_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram0_run8 0 0 1 10 (97923039720421) false).map Grid.toRows)
def box17503_9_gram0_left : Option (Grid 11) := box17503_9_gram0_leftRows.map Grid.ofRows
theorem box17503_9_gram0_left_eq : splitChild? row17503Orientation.signs box17503_9_gram0_run8 0 0 1 10 (97923039720421) false = box17503_9_gram0_left := by decide +kernel

def box17503_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram0_run8 0 0 1 10 (97923039720421) true).map Grid.toRows)
def box17503_9_gram0_right : Option (Grid 11) := box17503_9_gram0_rightRows.map Grid.ofRows
theorem box17503_9_gram0_right_eq : splitChild? row17503Orientation.signs box17503_9_gram0_run8 0 0 1 10 (97923039720421) true = box17503_9_gram0_right := by decide +kernel

theorem box17503_9_gram1_run : box17503_9_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram0_left

def box17503_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram0_left 0 0 8 10 (-97923039720422) false).map Grid.toRows)
def box17503_9_gram1_left : Option (Grid 11) := box17503_9_gram1_leftRows.map Grid.ofRows
theorem box17503_9_gram1_left_eq : splitChild? row17503Orientation.signs box17503_9_gram0_left 0 0 8 10 (-97923039720422) false = box17503_9_gram1_left := by decide +kernel

def box17503_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram0_left 0 0 8 10 (-97923039720422) true).map Grid.toRows)
def box17503_9_gram1_right : Option (Grid 11) := box17503_9_gram1_rightRows.map Grid.ofRows
theorem box17503_9_gram1_right_eq : splitChild? row17503Orientation.signs box17503_9_gram0_left 0 0 8 10 (-97923039720422) true = box17503_9_gram1_right := by decide +kernel

def box17503_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_9_gram2_run0 : Option (Grid 11) := box17503_9_gram2_run0Rows.map Grid.ofRows
theorem box17503_9_gram2_run0_eq : (box17503_9_gram1_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_9_gram2_run0 := by decide +kernel

theorem box17503_9_gram2_run : box17503_9_gram1_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_9_gram2_run0 :=
  box17503_9_gram2_run0_eq

def box17503_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram2_run0 0 0 1 8 (100958073903363) false).map Grid.toRows)
def box17503_9_gram2_left : Option (Grid 11) := box17503_9_gram2_leftRows.map Grid.ofRows
theorem box17503_9_gram2_left_eq : splitChild? row17503Orientation.signs box17503_9_gram2_run0 0 0 1 8 (100958073903363) false = box17503_9_gram2_left := by decide +kernel

def box17503_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram2_run0 0 0 1 8 (100958073903363) true).map Grid.toRows)
def box17503_9_gram2_right : Option (Grid 11) := box17503_9_gram2_rightRows.map Grid.ofRows
theorem box17503_9_gram2_right_eq : splitChild? row17503Orientation.signs box17503_9_gram2_run0 0 0 1 8 (100958073903363) true = box17503_9_gram2_right := by decide +kernel

theorem box17503_9_gram34_run : box17503_9_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram2_right

def box17503_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram2_right 0 0 1 10 (47626367285479) false).map Grid.toRows)
def box17503_9_gram34_left : Option (Grid 11) := box17503_9_gram34_leftRows.map Grid.ofRows
theorem box17503_9_gram34_left_eq : splitChild? row17503Orientation.signs box17503_9_gram2_right 0 0 1 10 (47626367285479) false = box17503_9_gram34_left := by decide +kernel

def box17503_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram2_right 0 0 1 10 (47626367285479) true).map Grid.toRows)
def box17503_9_gram34_right : Option (Grid 11) := box17503_9_gram34_rightRows.map Grid.ofRows
theorem box17503_9_gram34_right_eq : splitChild? row17503Orientation.signs box17503_9_gram2_right 0 0 1 10 (47626367285479) true = box17503_9_gram34_right := by decide +kernel

theorem box17503_9_gram35_run : box17503_9_gram34_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram34_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram34_left

def box17503_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram34_left 0 0 8 10 (-148219712155364) false).map Grid.toRows)
def box17503_9_gram35_left : Option (Grid 11) := box17503_9_gram35_leftRows.map Grid.ofRows
theorem box17503_9_gram35_left_eq : splitChild? row17503Orientation.signs box17503_9_gram34_left 0 0 8 10 (-148219712155364) false = box17503_9_gram35_left := by decide +kernel

def box17503_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram34_left 0 0 8 10 (-148219712155364) true).map Grid.toRows)
def box17503_9_gram35_right : Option (Grid 11) := box17503_9_gram35_rightRows.map Grid.ofRows
theorem box17503_9_gram35_right_eq : splitChild? row17503Orientation.signs box17503_9_gram34_left 0 0 8 10 (-148219712155364) true = box17503_9_gram35_right := by decide +kernel

theorem box17503_9_gram112_run : box17503_9_gram34_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram34_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram34_right

def box17503_9_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram34_right 0 0 8 10 (-148219712155364) false).map Grid.toRows)
def box17503_9_gram112_left : Option (Grid 11) := box17503_9_gram112_leftRows.map Grid.ofRows
theorem box17503_9_gram112_left_eq : splitChild? row17503Orientation.signs box17503_9_gram34_right 0 0 8 10 (-148219712155364) false = box17503_9_gram112_left := by decide +kernel

def box17503_9_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram34_right 0 0 8 10 (-148219712155364) true).map Grid.toRows)
def box17503_9_gram112_right : Option (Grid 11) := box17503_9_gram112_rightRows.map Grid.ofRows
theorem box17503_9_gram112_right_eq : splitChild? row17503Orientation.signs box17503_9_gram34_right 0 0 8 10 (-148219712155364) true = box17503_9_gram112_right := by decide +kernel

def box17503_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram112_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285))).map Grid.toRows)
def box17503_9_gram113_run0 : Option (Grid 11) := box17503_9_gram113_run0Rows.map Grid.ofRows
theorem box17503_9_gram113_run0_eq : (box17503_9_gram112_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285)) = box17503_9_gram113_run0 := by decide +kernel

theorem box17503_9_gram113_run : box17503_9_gram112_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285) = box17503_9_gram113_run0 :=
  box17503_9_gram113_run0_eq

def box17503_9_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram113_run0 0 0 1 8 (149737229246834) false).map Grid.toRows)
def box17503_9_gram113_left : Option (Grid 11) := box17503_9_gram113_leftRows.map Grid.ofRows
theorem box17503_9_gram113_left_eq : splitChild? row17503Orientation.signs box17503_9_gram113_run0 0 0 1 8 (149737229246834) false = box17503_9_gram113_left := by decide +kernel

def box17503_9_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram113_run0 0 0 1 8 (149737229246834) true).map Grid.toRows)
def box17503_9_gram113_right : Option (Grid 11) := box17503_9_gram113_rightRows.map Grid.ofRows
theorem box17503_9_gram113_right_eq : splitChild? row17503Orientation.signs box17503_9_gram113_run0 0 0 1 8 (149737229246834) true = box17503_9_gram113_right := by decide +kernel

theorem box17503_9_gram114_run : box17503_9_gram113_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram113_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram113_left

def box17503_9_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram113_left 0 0 1 10 (72774703502950) false).map Grid.toRows)
def box17503_9_gram114_left : Option (Grid 11) := box17503_9_gram114_leftRows.map Grid.ofRows
theorem box17503_9_gram114_left_eq : splitChild? row17503Orientation.signs box17503_9_gram113_left 0 0 1 10 (72774703502950) false = box17503_9_gram114_left := by decide +kernel

def box17503_9_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram113_left 0 0 1 10 (72774703502950) true).map Grid.toRows)
def box17503_9_gram114_right : Option (Grid 11) := box17503_9_gram114_rightRows.map Grid.ofRows
theorem box17503_9_gram114_right_eq : splitChild? row17503Orientation.signs box17503_9_gram113_left 0 0 1 10 (72774703502950) true = box17503_9_gram114_right := by decide +kernel

theorem box17503_9_gram234_run : box17503_9_gram112_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram112_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram112_right

def box17503_9_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram112_right 0 0 1 8 (149737229246834) false).map Grid.toRows)
def box17503_9_gram234_left : Option (Grid 11) := box17503_9_gram234_leftRows.map Grid.ofRows
theorem box17503_9_gram234_left_eq : splitChild? row17503Orientation.signs box17503_9_gram112_right 0 0 1 8 (149737229246834) false = box17503_9_gram234_left := by decide +kernel

def box17503_9_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram112_right 0 0 1 8 (149737229246834) true).map Grid.toRows)
def box17503_9_gram234_right : Option (Grid 11) := box17503_9_gram234_rightRows.map Grid.ofRows
theorem box17503_9_gram234_right_eq : splitChild? row17503Orientation.signs box17503_9_gram112_right 0 0 1 8 (149737229246834) true = box17503_9_gram234_right := by decide +kernel

def box17503_9_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram234_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_9_gram268_run0 : Option (Grid 11) := box17503_9_gram268_run0Rows.map Grid.ofRows
theorem box17503_9_gram268_run0_eq : (box17503_9_gram234_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram268_run0 := by decide +kernel

theorem box17503_9_gram268_run : box17503_9_gram234_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram268_run0 :=
  box17503_9_gram268_run0_eq

def box17503_9_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram268_run0 0 0 1 10 (72774703502950) false).map Grid.toRows)
def box17503_9_gram268_left : Option (Grid 11) := box17503_9_gram268_leftRows.map Grid.ofRows
theorem box17503_9_gram268_left_eq : splitChild? row17503Orientation.signs box17503_9_gram268_run0 0 0 1 10 (72774703502950) false = box17503_9_gram268_left := by decide +kernel

def box17503_9_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram268_run0 0 0 1 10 (72774703502950) true).map Grid.toRows)
def box17503_9_gram268_right : Option (Grid 11) := box17503_9_gram268_rightRows.map Grid.ofRows
theorem box17503_9_gram268_right_eq : splitChild? row17503Orientation.signs box17503_9_gram268_run0 0 0 1 10 (72774703502950) true = box17503_9_gram268_right := by decide +kernel

def box17503_9_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram268_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
def box17503_9_gram312_run0 : Option (Grid 11) := box17503_9_gram312_run0Rows.map Grid.ofRows
theorem box17503_9_gram312_run0_eq : (box17503_9_gram268_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_9_gram312_run0 := by decide +kernel

theorem box17503_9_gram312_run : box17503_9_gram268_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_9_gram312_run0 :=
  box17503_9_gram312_run0_eq

def box17503_9_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram312_run0 0 0 8 10 (-123071375937893) false).map Grid.toRows)
def box17503_9_gram312_left : Option (Grid 11) := box17503_9_gram312_leftRows.map Grid.ofRows
theorem box17503_9_gram312_left_eq : splitChild? row17503Orientation.signs box17503_9_gram312_run0 0 0 8 10 (-123071375937893) false = box17503_9_gram312_left := by decide +kernel

def box17503_9_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram312_run0 0 0 8 10 (-123071375937893) true).map Grid.toRows)
def box17503_9_gram312_right : Option (Grid 11) := box17503_9_gram312_rightRows.map Grid.ofRows
theorem box17503_9_gram312_right_eq : splitChild? row17503Orientation.signs box17503_9_gram312_run0 0 0 8 10 (-123071375937893) true = box17503_9_gram312_right := by decide +kernel

theorem box17503_9_gram377_run : box17503_9_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1_right

def box17503_9_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1_right 0 0 1 8 (100958073903363) false).map Grid.toRows)
def box17503_9_gram377_left : Option (Grid 11) := box17503_9_gram377_leftRows.map Grid.ofRows
theorem box17503_9_gram377_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1_right 0 0 1 8 (100958073903363) false = box17503_9_gram377_left := by decide +kernel

def box17503_9_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1_right 0 0 1 8 (100958073903363) true).map Grid.toRows)
def box17503_9_gram377_right : Option (Grid 11) := box17503_9_gram377_rightRows.map Grid.ofRows
theorem box17503_9_gram377_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1_right 0 0 1 8 (100958073903363) true = box17503_9_gram377_right := by decide +kernel

theorem box17503_9_gram383_run : box17503_9_gram377_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram377_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram377_right

def box17503_9_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram377_right 0 0 8 10 (-47626367285480) false).map Grid.toRows)
def box17503_9_gram383_left : Option (Grid 11) := box17503_9_gram383_leftRows.map Grid.ofRows
theorem box17503_9_gram383_left_eq : splitChild? row17503Orientation.signs box17503_9_gram377_right 0 0 8 10 (-47626367285480) false = box17503_9_gram383_left := by decide +kernel

def box17503_9_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram377_right 0 0 8 10 (-47626367285480) true).map Grid.toRows)
def box17503_9_gram383_right : Option (Grid 11) := box17503_9_gram383_rightRows.map Grid.ofRows
theorem box17503_9_gram383_right_eq : splitChild? row17503Orientation.signs box17503_9_gram377_right 0 0 8 10 (-47626367285480) true = box17503_9_gram383_right := by decide +kernel

theorem box17503_9_gram384_run : box17503_9_gram383_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram383_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram383_left

def box17503_9_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram383_left 0 0 1 10 (47626367285479) false).map Grid.toRows)
def box17503_9_gram384_left : Option (Grid 11) := box17503_9_gram384_leftRows.map Grid.ofRows
theorem box17503_9_gram384_left_eq : splitChild? row17503Orientation.signs box17503_9_gram383_left 0 0 1 10 (47626367285479) false = box17503_9_gram384_left := by decide +kernel

def box17503_9_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram383_left 0 0 1 10 (47626367285479) true).map Grid.toRows)
def box17503_9_gram384_right : Option (Grid 11) := box17503_9_gram384_rightRows.map Grid.ofRows
theorem box17503_9_gram384_right_eq : splitChild? row17503Orientation.signs box17503_9_gram383_left 0 0 1 10 (47626367285479) true = box17503_9_gram384_right := by decide +kernel

theorem box17503_9_gram394_run : box17503_9_gram384_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram384_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram384_right

def box17503_9_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram384_right 0 0 1 8 (149737229246834) false).map Grid.toRows)
def box17503_9_gram394_left : Option (Grid 11) := box17503_9_gram394_leftRows.map Grid.ofRows
theorem box17503_9_gram394_left_eq : splitChild? row17503Orientation.signs box17503_9_gram384_right 0 0 1 8 (149737229246834) false = box17503_9_gram394_left := by decide +kernel

def box17503_9_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram384_right 0 0 1 8 (149737229246834) true).map Grid.toRows)
def box17503_9_gram394_right : Option (Grid 11) := box17503_9_gram394_rightRows.map Grid.ofRows
theorem box17503_9_gram394_right_eq : splitChild? row17503Orientation.signs box17503_9_gram384_right 0 0 1 8 (149737229246834) true = box17503_9_gram394_right := by decide +kernel

def box17503_9_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram394_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_9_gram408_run0 : Option (Grid 11) := box17503_9_gram408_run0Rows.map Grid.ofRows
theorem box17503_9_gram408_run0_eq : (box17503_9_gram394_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram408_run0 := by decide +kernel

theorem box17503_9_gram408_run : box17503_9_gram394_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram408_run0 :=
  box17503_9_gram408_run0_eq

def box17503_9_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram408_run0 0 0 1 10 (72774703502950) false).map Grid.toRows)
def box17503_9_gram408_left : Option (Grid 11) := box17503_9_gram408_leftRows.map Grid.ofRows
theorem box17503_9_gram408_left_eq : splitChild? row17503Orientation.signs box17503_9_gram408_run0 0 0 1 10 (72774703502950) false = box17503_9_gram408_left := by decide +kernel

def box17503_9_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram408_run0 0 0 1 10 (72774703502950) true).map Grid.toRows)
def box17503_9_gram408_right : Option (Grid 11) := box17503_9_gram408_rightRows.map Grid.ofRows
theorem box17503_9_gram408_right_eq : splitChild? row17503Orientation.signs box17503_9_gram408_run0 0 0 1 10 (72774703502950) true = box17503_9_gram408_right := by decide +kernel

def box17503_9_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_9_gram480_run0 : Option (Grid 11) := box17503_9_gram480_run0Rows.map Grid.ofRows
theorem box17503_9_gram480_run0_eq : (box17503_9_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_9_gram480_run0 := by decide +kernel

theorem box17503_9_gram480_run : box17503_9_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_9_gram480_run0 :=
  box17503_9_gram480_run0_eq

def box17503_9_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram480_run0 0 0 8 10 (-97923039720422) false).map Grid.toRows)
def box17503_9_gram480_left : Option (Grid 11) := box17503_9_gram480_leftRows.map Grid.ofRows
theorem box17503_9_gram480_left_eq : splitChild? row17503Orientation.signs box17503_9_gram480_run0 0 0 8 10 (-97923039720422) false = box17503_9_gram480_left := by decide +kernel

def box17503_9_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram480_run0 0 0 8 10 (-97923039720422) true).map Grid.toRows)
def box17503_9_gram480_right : Option (Grid 11) := box17503_9_gram480_rightRows.map Grid.ofRows
theorem box17503_9_gram480_right_eq : splitChild? row17503Orientation.signs box17503_9_gram480_run0 0 0 8 10 (-97923039720422) true = box17503_9_gram480_right := by decide +kernel

def box17503_9_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram480_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_9_gram481_run0 : Option (Grid 11) := box17503_9_gram481_run0Rows.map Grid.ofRows
theorem box17503_9_gram481_run0_eq : (box17503_9_gram480_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_9_gram481_run0 := by decide +kernel

theorem box17503_9_gram481_run : box17503_9_gram480_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_9_gram481_run0 :=
  box17503_9_gram481_run0_eq

def box17503_9_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram481_run0 0 0 1 8 (100958073903363) false).map Grid.toRows)
def box17503_9_gram481_left : Option (Grid 11) := box17503_9_gram481_leftRows.map Grid.ofRows
theorem box17503_9_gram481_left_eq : splitChild? row17503Orientation.signs box17503_9_gram481_run0 0 0 1 8 (100958073903363) false = box17503_9_gram481_left := by decide +kernel

def box17503_9_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram481_run0 0 0 1 8 (100958073903363) true).map Grid.toRows)
def box17503_9_gram481_right : Option (Grid 11) := box17503_9_gram481_rightRows.map Grid.ofRows
theorem box17503_9_gram481_right_eq : splitChild? row17503Orientation.signs box17503_9_gram481_run0 0 0 1 8 (100958073903363) true = box17503_9_gram481_right := by decide +kernel

def box17503_9_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram481_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_9_gram482_run0 : Option (Grid 11) := box17503_9_gram482_run0Rows.map Grid.ofRows
theorem box17503_9_gram482_run0_eq : (box17503_9_gram481_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_9_gram482_run0 := by decide +kernel

theorem box17503_9_gram482_run : box17503_9_gram481_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_9_gram482_run0 :=
  box17503_9_gram482_run0_eq

def box17503_9_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram482_run0 0 0 1 10 (148219712155363) false).map Grid.toRows)
def box17503_9_gram482_left : Option (Grid 11) := box17503_9_gram482_leftRows.map Grid.ofRows
theorem box17503_9_gram482_left_eq : splitChild? row17503Orientation.signs box17503_9_gram482_run0 0 0 1 10 (148219712155363) false = box17503_9_gram482_left := by decide +kernel

def box17503_9_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram482_run0 0 0 1 10 (148219712155363) true).map Grid.toRows)
def box17503_9_gram482_right : Option (Grid 11) := box17503_9_gram482_rightRows.map Grid.ofRows
theorem box17503_9_gram482_right_eq : splitChild? row17503Orientation.signs box17503_9_gram482_run0 0 0 1 10 (148219712155363) true = box17503_9_gram482_right := by decide +kernel

theorem box17503_9_gram483_run : box17503_9_gram482_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram482_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram482_left

def box17503_9_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram482_left 0 0 8 10 (-148219712155364) false).map Grid.toRows)
def box17503_9_gram483_left : Option (Grid 11) := box17503_9_gram483_leftRows.map Grid.ofRows
theorem box17503_9_gram483_left_eq : splitChild? row17503Orientation.signs box17503_9_gram482_left 0 0 8 10 (-148219712155364) false = box17503_9_gram483_left := by decide +kernel

def box17503_9_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram482_left 0 0 8 10 (-148219712155364) true).map Grid.toRows)
def box17503_9_gram483_right : Option (Grid 11) := box17503_9_gram483_rightRows.map Grid.ofRows
theorem box17503_9_gram483_right_eq : splitChild? row17503Orientation.signs box17503_9_gram482_left 0 0 8 10 (-148219712155364) true = box17503_9_gram483_right := by decide +kernel

def box17503_9_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram482_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_9_gram538_run0 : Option (Grid 11) := box17503_9_gram538_run0Rows.map Grid.ofRows
theorem box17503_9_gram538_run0_eq : (box17503_9_gram482_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_9_gram538_run0 := by decide +kernel

theorem box17503_9_gram538_run : box17503_9_gram482_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_9_gram538_run0 :=
  box17503_9_gram538_run0_eq

def box17503_9_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram538_run0 0 0 8 10 (-148219712155364) false).map Grid.toRows)
def box17503_9_gram538_left : Option (Grid 11) := box17503_9_gram538_leftRows.map Grid.ofRows
theorem box17503_9_gram538_left_eq : splitChild? row17503Orientation.signs box17503_9_gram538_run0 0 0 8 10 (-148219712155364) false = box17503_9_gram538_left := by decide +kernel

def box17503_9_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram538_run0 0 0 8 10 (-148219712155364) true).map Grid.toRows)
def box17503_9_gram538_right : Option (Grid 11) := box17503_9_gram538_rightRows.map Grid.ofRows
theorem box17503_9_gram538_right_eq : splitChild? row17503Orientation.signs box17503_9_gram538_run0 0 0 8 10 (-148219712155364) true = box17503_9_gram538_right := by decide +kernel

theorem box17503_9_gram558_run : box17503_9_gram538_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram538_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram538_right

def box17503_9_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram538_right 0 0 1 8 (52178918559892) false).map Grid.toRows)
def box17503_9_gram558_left : Option (Grid 11) := box17503_9_gram558_leftRows.map Grid.ofRows
theorem box17503_9_gram558_left_eq : splitChild? row17503Orientation.signs box17503_9_gram538_right 0 0 1 8 (52178918559892) false = box17503_9_gram558_left := by decide +kernel

def box17503_9_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram538_right 0 0 1 8 (52178918559892) true).map Grid.toRows)
def box17503_9_gram558_right : Option (Grid 11) := box17503_9_gram558_rightRows.map Grid.ofRows
theorem box17503_9_gram558_right_eq : splitChild? row17503Orientation.signs box17503_9_gram538_right 0 0 1 8 (52178918559892) true = box17503_9_gram558_right := by decide +kernel

theorem box17503_9_gram570_run : box17503_9_gram558_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram558_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram558_right

def box17503_9_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram558_right 0 0 1 10 (173368048372834) false).map Grid.toRows)
def box17503_9_gram570_left : Option (Grid 11) := box17503_9_gram570_leftRows.map Grid.ofRows
theorem box17503_9_gram570_left_eq : splitChild? row17503Orientation.signs box17503_9_gram558_right 0 0 1 10 (173368048372834) false = box17503_9_gram570_left := by decide +kernel

def box17503_9_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram558_right 0 0 1 10 (173368048372834) true).map Grid.toRows)
def box17503_9_gram570_right : Option (Grid 11) := box17503_9_gram570_rightRows.map Grid.ofRows
theorem box17503_9_gram570_right_eq : splitChild? row17503Orientation.signs box17503_9_gram558_right 0 0 1 10 (173368048372834) true = box17503_9_gram570_right := by decide +kernel

theorem box17503_9_gram617_run : box17503_9_gram481_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram481_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram481_right

def box17503_9_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram481_right 0 0 1 10 (148219712155363) false).map Grid.toRows)
def box17503_9_gram617_left : Option (Grid 11) := box17503_9_gram617_leftRows.map Grid.ofRows
theorem box17503_9_gram617_left_eq : splitChild? row17503Orientation.signs box17503_9_gram481_right 0 0 1 10 (148219712155363) false = box17503_9_gram617_left := by decide +kernel

def box17503_9_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram481_right 0 0 1 10 (148219712155363) true).map Grid.toRows)
def box17503_9_gram617_right : Option (Grid 11) := box17503_9_gram617_rightRows.map Grid.ofRows
theorem box17503_9_gram617_right_eq : splitChild? row17503Orientation.signs box17503_9_gram481_right 0 0 1 10 (148219712155363) true = box17503_9_gram617_right := by decide +kernel

theorem box17503_9_gram618_run : box17503_9_gram617_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram617_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram617_left

def box17503_9_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram617_left 0 0 8 10 (-148219712155364) false).map Grid.toRows)
def box17503_9_gram618_left : Option (Grid 11) := box17503_9_gram618_leftRows.map Grid.ofRows
theorem box17503_9_gram618_left_eq : splitChild? row17503Orientation.signs box17503_9_gram617_left 0 0 8 10 (-148219712155364) false = box17503_9_gram618_left := by decide +kernel

def box17503_9_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram617_left 0 0 8 10 (-148219712155364) true).map Grid.toRows)
def box17503_9_gram618_right : Option (Grid 11) := box17503_9_gram618_rightRows.map Grid.ofRows
theorem box17503_9_gram618_right_eq : splitChild? row17503Orientation.signs box17503_9_gram617_left 0 0 8 10 (-148219712155364) true = box17503_9_gram618_right := by decide +kernel

def box17503_9_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram618_left.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285))).map Grid.toRows)
def box17503_9_gram619_run0 : Option (Grid 11) := box17503_9_gram619_run0Rows.map Grid.ofRows
theorem box17503_9_gram619_run0_eq : (box17503_9_gram618_left.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285)) = box17503_9_gram619_run0 := by decide +kernel

theorem box17503_9_gram619_run : box17503_9_gram618_left.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285) = box17503_9_gram619_run0 :=
  box17503_9_gram619_run0_eq

def box17503_9_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram619_run0 0 0 1 8 (149737229246834) false).map Grid.toRows)
def box17503_9_gram619_left : Option (Grid 11) := box17503_9_gram619_leftRows.map Grid.ofRows
theorem box17503_9_gram619_left_eq : splitChild? row17503Orientation.signs box17503_9_gram619_run0 0 0 1 8 (149737229246834) false = box17503_9_gram619_left := by decide +kernel

def box17503_9_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram619_run0 0 0 1 8 (149737229246834) true).map Grid.toRows)
def box17503_9_gram619_right : Option (Grid 11) := box17503_9_gram619_rightRows.map Grid.ofRows
theorem box17503_9_gram619_right_eq : splitChild? row17503Orientation.signs box17503_9_gram619_run0 0 0 1 8 (149737229246834) true = box17503_9_gram619_right := by decide +kernel

def box17503_9_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram619_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_9_gram620_run0 : Option (Grid 11) := box17503_9_gram620_run0Rows.map Grid.ofRows
theorem box17503_9_gram620_run0_eq : (box17503_9_gram619_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram620_run0 := by decide +kernel

theorem box17503_9_gram620_run : box17503_9_gram619_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram620_run0 :=
  box17503_9_gram620_run0_eq

def box17503_9_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram620_run0 0 0 1 10 (123071375937892) false).map Grid.toRows)
def box17503_9_gram620_left : Option (Grid 11) := box17503_9_gram620_leftRows.map Grid.ofRows
theorem box17503_9_gram620_left_eq : splitChild? row17503Orientation.signs box17503_9_gram620_run0 0 0 1 10 (123071375937892) false = box17503_9_gram620_left := by decide +kernel

def box17503_9_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram620_run0 0 0 1 10 (123071375937892) true).map Grid.toRows)
def box17503_9_gram620_right : Option (Grid 11) := box17503_9_gram620_rightRows.map Grid.ofRows
theorem box17503_9_gram620_right_eq : splitChild? row17503Orientation.signs box17503_9_gram620_run0 0 0 1 10 (123071375937892) true = box17503_9_gram620_right := by decide +kernel

theorem box17503_9_gram676_run : box17503_9_gram618_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram618_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram618_right

def box17503_9_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram618_right 0 0 1 8 (149737229246834) false).map Grid.toRows)
def box17503_9_gram676_left : Option (Grid 11) := box17503_9_gram676_leftRows.map Grid.ofRows
theorem box17503_9_gram676_left_eq : splitChild? row17503Orientation.signs box17503_9_gram618_right 0 0 1 8 (149737229246834) false = box17503_9_gram676_left := by decide +kernel

def box17503_9_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram618_right 0 0 1 8 (149737229246834) true).map Grid.toRows)
def box17503_9_gram676_right : Option (Grid 11) := box17503_9_gram676_rightRows.map Grid.ofRows
theorem box17503_9_gram676_right_eq : splitChild? row17503Orientation.signs box17503_9_gram618_right 0 0 1 8 (149737229246834) true = box17503_9_gram676_right := by decide +kernel

theorem box17503_9_gram677_run : box17503_9_gram676_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram676_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram676_left

def box17503_9_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram676_left 0 0 1 10 (123071375937892) false).map Grid.toRows)
def box17503_9_gram677_left : Option (Grid 11) := box17503_9_gram677_leftRows.map Grid.ofRows
theorem box17503_9_gram677_left_eq : splitChild? row17503Orientation.signs box17503_9_gram676_left 0 0 1 10 (123071375937892) false = box17503_9_gram677_left := by decide +kernel

def box17503_9_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram676_left 0 0 1 10 (123071375937892) true).map Grid.toRows)
def box17503_9_gram677_right : Option (Grid 11) := box17503_9_gram677_rightRows.map Grid.ofRows
theorem box17503_9_gram677_right_eq : splitChild? row17503Orientation.signs box17503_9_gram676_left 0 0 1 10 (123071375937892) true = box17503_9_gram677_right := by decide +kernel

def box17503_9_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram677_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_9_gram721_run0 : Option (Grid 11) := box17503_9_gram721_run0Rows.map Grid.ofRows
theorem box17503_9_gram721_run0_eq : (box17503_9_gram677_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_9_gram721_run0 := by decide +kernel

theorem box17503_9_gram721_run : box17503_9_gram677_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_9_gram721_run0 :=
  box17503_9_gram721_run0_eq

def box17503_9_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram721_run0 0 0 8 10 (-123071375937893) false).map Grid.toRows)
def box17503_9_gram721_left : Option (Grid 11) := box17503_9_gram721_leftRows.map Grid.ofRows
theorem box17503_9_gram721_left_eq : splitChild? row17503Orientation.signs box17503_9_gram721_run0 0 0 8 10 (-123071375937893) false = box17503_9_gram721_left := by decide +kernel

def box17503_9_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram721_run0 0 0 8 10 (-123071375937893) true).map Grid.toRows)
def box17503_9_gram721_right : Option (Grid 11) := box17503_9_gram721_rightRows.map Grid.ofRows
theorem box17503_9_gram721_right_eq : splitChild? row17503Orientation.signs box17503_9_gram721_run0 0 0 8 10 (-123071375937893) true = box17503_9_gram721_right := by decide +kernel

def box17503_9_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram676_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_9_gram776_run0 : Option (Grid 11) := box17503_9_gram776_run0Rows.map Grid.ofRows
theorem box17503_9_gram776_run0_eq : (box17503_9_gram676_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram776_run0 := by decide +kernel

theorem box17503_9_gram776_run : box17503_9_gram676_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram776_run0 :=
  box17503_9_gram776_run0_eq

def box17503_9_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram776_run0 0 0 1 10 (123071375937892) false).map Grid.toRows)
def box17503_9_gram776_left : Option (Grid 11) := box17503_9_gram776_leftRows.map Grid.ofRows
theorem box17503_9_gram776_left_eq : splitChild? row17503Orientation.signs box17503_9_gram776_run0 0 0 1 10 (123071375937892) false = box17503_9_gram776_left := by decide +kernel

def box17503_9_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram776_run0 0 0 1 10 (123071375937892) true).map Grid.toRows)
def box17503_9_gram776_right : Option (Grid 11) := box17503_9_gram776_rightRows.map Grid.ofRows
theorem box17503_9_gram776_right_eq : splitChild? row17503Orientation.signs box17503_9_gram776_run0 0 0 1 10 (123071375937892) true = box17503_9_gram776_right := by decide +kernel

theorem box17503_9_gram777_run : box17503_9_gram776_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram776_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram776_left

def box17503_9_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram776_left 0 0 8 10 (-123071375937893) false).map Grid.toRows)
def box17503_9_gram777_left : Option (Grid 11) := box17503_9_gram777_leftRows.map Grid.ofRows
theorem box17503_9_gram777_left_eq : splitChild? row17503Orientation.signs box17503_9_gram776_left 0 0 8 10 (-123071375937893) false = box17503_9_gram777_left := by decide +kernel

def box17503_9_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram776_left 0 0 8 10 (-123071375937893) true).map Grid.toRows)
def box17503_9_gram777_right : Option (Grid 11) := box17503_9_gram777_rightRows.map Grid.ofRows
theorem box17503_9_gram777_right_eq : splitChild? row17503Orientation.signs box17503_9_gram776_left 0 0 8 10 (-123071375937893) true = box17503_9_gram777_right := by decide +kernel

theorem box17503_9_gram807_run : box17503_9_gram777_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram777_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram777_right

def box17503_9_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram777_right 0 0 1 8 (174126806918569) false).map Grid.toRows)
def box17503_9_gram807_left : Option (Grid 11) := box17503_9_gram807_leftRows.map Grid.ofRows
theorem box17503_9_gram807_left_eq : splitChild? row17503Orientation.signs box17503_9_gram777_right 0 0 1 8 (174126806918569) false = box17503_9_gram807_left := by decide +kernel

def box17503_9_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram777_right 0 0 1 8 (174126806918569) true).map Grid.toRows)
def box17503_9_gram807_right : Option (Grid 11) := box17503_9_gram807_rightRows.map Grid.ofRows
theorem box17503_9_gram807_right_eq : splitChild? row17503Orientation.signs box17503_9_gram777_right 0 0 1 8 (174126806918569) true = box17503_9_gram807_right := by decide +kernel

def box17503_9_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram617_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_9_gram899_run0 : Option (Grid 11) := box17503_9_gram899_run0Rows.map Grid.ofRows
theorem box17503_9_gram899_run0_eq : (box17503_9_gram617_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_9_gram899_run0 := by decide +kernel

theorem box17503_9_gram899_run : box17503_9_gram617_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_9_gram899_run0 :=
  box17503_9_gram899_run0_eq

def box17503_9_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram899_run0 0 0 8 10 (-148219712155364) false).map Grid.toRows)
def box17503_9_gram899_left : Option (Grid 11) := box17503_9_gram899_leftRows.map Grid.ofRows
theorem box17503_9_gram899_left_eq : splitChild? row17503Orientation.signs box17503_9_gram899_run0 0 0 8 10 (-148219712155364) false = box17503_9_gram899_left := by decide +kernel

def box17503_9_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram899_run0 0 0 8 10 (-148219712155364) true).map Grid.toRows)
def box17503_9_gram899_right : Option (Grid 11) := box17503_9_gram899_rightRows.map Grid.ofRows
theorem box17503_9_gram899_right_eq : splitChild? row17503Orientation.signs box17503_9_gram899_run0 0 0 8 10 (-148219712155364) true = box17503_9_gram899_right := by decide +kernel

theorem box17503_9_gram901_run : box17503_9_gram899_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram899_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram899_right

def box17503_9_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram899_right 0 0 1 8 (149737229246834) false).map Grid.toRows)
def box17503_9_gram901_left : Option (Grid 11) := box17503_9_gram901_leftRows.map Grid.ofRows
theorem box17503_9_gram901_left_eq : splitChild? row17503Orientation.signs box17503_9_gram899_right 0 0 1 8 (149737229246834) false = box17503_9_gram901_left := by decide +kernel

def box17503_9_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram899_right 0 0 1 8 (149737229246834) true).map Grid.toRows)
def box17503_9_gram901_right : Option (Grid 11) := box17503_9_gram901_rightRows.map Grid.ofRows
theorem box17503_9_gram901_right_eq : splitChild? row17503Orientation.signs box17503_9_gram899_right 0 0 1 8 (149737229246834) true = box17503_9_gram901_right := by decide +kernel

def box17503_9_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram901_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_9_gram902_run0 : Option (Grid 11) := box17503_9_gram902_run0Rows.map Grid.ofRows
theorem box17503_9_gram902_run0_eq : (box17503_9_gram901_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram902_run0 := by decide +kernel

theorem box17503_9_gram902_run : box17503_9_gram901_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram902_run0 :=
  box17503_9_gram902_run0_eq

def box17503_9_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram902_run0 0 0 1 10 (173368048372834) false).map Grid.toRows)
def box17503_9_gram902_left : Option (Grid 11) := box17503_9_gram902_leftRows.map Grid.ofRows
theorem box17503_9_gram902_left_eq : splitChild? row17503Orientation.signs box17503_9_gram902_run0 0 0 1 10 (173368048372834) false = box17503_9_gram902_left := by decide +kernel

def box17503_9_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram902_run0 0 0 1 10 (173368048372834) true).map Grid.toRows)
def box17503_9_gram902_right : Option (Grid 11) := box17503_9_gram902_rightRows.map Grid.ofRows
theorem box17503_9_gram902_right_eq : splitChild? row17503Orientation.signs box17503_9_gram902_run0 0 0 1 10 (173368048372834) true = box17503_9_gram902_right := by decide +kernel

theorem box17503_9_gram903_run : box17503_9_gram902_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram902_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram902_left

def box17503_9_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram902_left 0 0 8 10 (-123071375937893) false).map Grid.toRows)
def box17503_9_gram903_left : Option (Grid 11) := box17503_9_gram903_leftRows.map Grid.ofRows
theorem box17503_9_gram903_left_eq : splitChild? row17503Orientation.signs box17503_9_gram902_left 0 0 8 10 (-123071375937893) false = box17503_9_gram903_left := by decide +kernel

def box17503_9_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram902_left 0 0 8 10 (-123071375937893) true).map Grid.toRows)
def box17503_9_gram903_right : Option (Grid 11) := box17503_9_gram903_rightRows.map Grid.ofRows
theorem box17503_9_gram903_right_eq : splitChild? row17503Orientation.signs box17503_9_gram902_left 0 0 8 10 (-123071375937893) true = box17503_9_gram903_right := by decide +kernel

theorem box17503_9_gram964_run : box17503_9_gram480_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram480_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram480_right

def box17503_9_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram480_right 0 0 1 8 (100958073903363) false).map Grid.toRows)
def box17503_9_gram964_left : Option (Grid 11) := box17503_9_gram964_leftRows.map Grid.ofRows
theorem box17503_9_gram964_left_eq : splitChild? row17503Orientation.signs box17503_9_gram480_right 0 0 1 8 (100958073903363) false = box17503_9_gram964_left := by decide +kernel

def box17503_9_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram480_right 0 0 1 8 (100958073903363) true).map Grid.toRows)
def box17503_9_gram964_right : Option (Grid 11) := box17503_9_gram964_rightRows.map Grid.ofRows
theorem box17503_9_gram964_right_eq : splitChild? row17503Orientation.signs box17503_9_gram480_right 0 0 1 8 (100958073903363) true = box17503_9_gram964_right := by decide +kernel

def box17503_9_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram964_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_9_gram965_run0 : Option (Grid 11) := box17503_9_gram965_run0Rows.map Grid.ofRows
theorem box17503_9_gram965_run0_eq : (box17503_9_gram964_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_9_gram965_run0 := by decide +kernel

theorem box17503_9_gram965_run : box17503_9_gram964_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_9_gram965_run0 :=
  box17503_9_gram965_run0_eq

def box17503_9_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram965_run0 0 0 1 10 (148219712155363) false).map Grid.toRows)
def box17503_9_gram965_left : Option (Grid 11) := box17503_9_gram965_leftRows.map Grid.ofRows
theorem box17503_9_gram965_left_eq : splitChild? row17503Orientation.signs box17503_9_gram965_run0 0 0 1 10 (148219712155363) false = box17503_9_gram965_left := by decide +kernel

def box17503_9_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram965_run0 0 0 1 10 (148219712155363) true).map Grid.toRows)
def box17503_9_gram965_right : Option (Grid 11) := box17503_9_gram965_rightRows.map Grid.ofRows
theorem box17503_9_gram965_right_eq : splitChild? row17503Orientation.signs box17503_9_gram965_run0 0 0 1 10 (148219712155363) true = box17503_9_gram965_right := by decide +kernel

theorem box17503_9_gram1020_run : box17503_9_gram964_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram964_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram964_right

def box17503_9_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram964_right 0 0 1 10 (148219712155363) false).map Grid.toRows)
def box17503_9_gram1020_left : Option (Grid 11) := box17503_9_gram1020_leftRows.map Grid.ofRows
theorem box17503_9_gram1020_left_eq : splitChild? row17503Orientation.signs box17503_9_gram964_right 0 0 1 10 (148219712155363) false = box17503_9_gram1020_left := by decide +kernel

def box17503_9_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram964_right 0 0 1 10 (148219712155363) true).map Grid.toRows)
def box17503_9_gram1020_right : Option (Grid 11) := box17503_9_gram1020_rightRows.map Grid.ofRows
theorem box17503_9_gram1020_right_eq : splitChild? row17503Orientation.signs box17503_9_gram964_right 0 0 1 10 (148219712155363) true = box17503_9_gram1020_right := by decide +kernel

theorem box17503_9_gram1021_run : box17503_9_gram1020_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1020_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1020_left

def box17503_9_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1020_left 0 0 8 10 (-47626367285480) false).map Grid.toRows)
def box17503_9_gram1021_left : Option (Grid 11) := box17503_9_gram1021_leftRows.map Grid.ofRows
theorem box17503_9_gram1021_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1020_left 0 0 8 10 (-47626367285480) false = box17503_9_gram1021_left := by decide +kernel

def box17503_9_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1020_left 0 0 8 10 (-47626367285480) true).map Grid.toRows)
def box17503_9_gram1021_right : Option (Grid 11) := box17503_9_gram1021_rightRows.map Grid.ofRows
theorem box17503_9_gram1021_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1020_left 0 0 8 10 (-47626367285480) true = box17503_9_gram1021_right := by decide +kernel

theorem box17503_9_gram1022_run : box17503_9_gram1021_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1021_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1021_left

def box17503_9_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1021_left 0 0 1 8 (149737229246834) false).map Grid.toRows)
def box17503_9_gram1022_left : Option (Grid 11) := box17503_9_gram1022_leftRows.map Grid.ofRows
theorem box17503_9_gram1022_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1021_left 0 0 1 8 (149737229246834) false = box17503_9_gram1022_left := by decide +kernel

def box17503_9_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1021_left 0 0 1 8 (149737229246834) true).map Grid.toRows)
def box17503_9_gram1022_right : Option (Grid 11) := box17503_9_gram1022_rightRows.map Grid.ofRows
theorem box17503_9_gram1022_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1021_left 0 0 1 8 (149737229246834) true = box17503_9_gram1022_right := by decide +kernel

def box17503_9_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1022_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_9_gram1023_run0 : Option (Grid 11) := box17503_9_gram1023_run0Rows.map Grid.ofRows
theorem box17503_9_gram1023_run0_eq : (box17503_9_gram1022_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram1023_run0 := by decide +kernel

theorem box17503_9_gram1023_run : box17503_9_gram1022_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram1023_run0 :=
  box17503_9_gram1023_run0_eq

def box17503_9_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1023_run0 0 0 1 10 (123071375937892) false).map Grid.toRows)
def box17503_9_gram1023_left : Option (Grid 11) := box17503_9_gram1023_leftRows.map Grid.ofRows
theorem box17503_9_gram1023_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1023_run0 0 0 1 10 (123071375937892) false = box17503_9_gram1023_left := by decide +kernel

def box17503_9_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1023_run0 0 0 1 10 (123071375937892) true).map Grid.toRows)
def box17503_9_gram1023_right : Option (Grid 11) := box17503_9_gram1023_rightRows.map Grid.ofRows
theorem box17503_9_gram1023_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1023_run0 0 0 1 10 (123071375937892) true = box17503_9_gram1023_right := by decide +kernel

def box17503_9_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1022_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_9_gram1080_run0 : Option (Grid 11) := box17503_9_gram1080_run0Rows.map Grid.ofRows
theorem box17503_9_gram1080_run0_eq : (box17503_9_gram1022_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram1080_run0 := by decide +kernel

theorem box17503_9_gram1080_run : box17503_9_gram1022_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram1080_run0 :=
  box17503_9_gram1080_run0_eq

def box17503_9_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1080_run0 0 0 1 10 (123071375937892) false).map Grid.toRows)
def box17503_9_gram1080_left : Option (Grid 11) := box17503_9_gram1080_leftRows.map Grid.ofRows
theorem box17503_9_gram1080_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1080_run0 0 0 1 10 (123071375937892) false = box17503_9_gram1080_left := by decide +kernel

def box17503_9_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1080_run0 0 0 1 10 (123071375937892) true).map Grid.toRows)
def box17503_9_gram1080_right : Option (Grid 11) := box17503_9_gram1080_rightRows.map Grid.ofRows
theorem box17503_9_gram1080_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1080_run0 0 0 1 10 (123071375937892) true = box17503_9_gram1080_right := by decide +kernel

theorem box17503_9_gram1081_run : box17503_9_gram1080_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1080_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1080_left

def box17503_9_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1080_left 0 0 8 10 (-72774703502951) false).map Grid.toRows)
def box17503_9_gram1081_left : Option (Grid 11) := box17503_9_gram1081_leftRows.map Grid.ofRows
theorem box17503_9_gram1081_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1080_left 0 0 8 10 (-72774703502951) false = box17503_9_gram1081_left := by decide +kernel

def box17503_9_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1080_left 0 0 8 10 (-72774703502951) true).map Grid.toRows)
def box17503_9_gram1081_right : Option (Grid 11) := box17503_9_gram1081_rightRows.map Grid.ofRows
theorem box17503_9_gram1081_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1080_left 0 0 8 10 (-72774703502951) true = box17503_9_gram1081_right := by decide +kernel

theorem box17503_9_gram1082_run : box17503_9_gram1081_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1081_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1081_left

def box17503_9_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1081_left 0 0 1 8 (174126806918569) false).map Grid.toRows)
def box17503_9_gram1082_left : Option (Grid 11) := box17503_9_gram1082_leftRows.map Grid.ofRows
theorem box17503_9_gram1082_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1081_left 0 0 1 8 (174126806918569) false = box17503_9_gram1082_left := by decide +kernel

def box17503_9_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1081_left 0 0 1 8 (174126806918569) true).map Grid.toRows)
def box17503_9_gram1082_right : Option (Grid 11) := box17503_9_gram1082_rightRows.map Grid.ofRows
theorem box17503_9_gram1082_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1081_left 0 0 1 8 (174126806918569) true = box17503_9_gram1082_right := by decide +kernel

def box17503_9_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1082_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
def box17503_9_gram1100_run0 : Option (Grid 11) := box17503_9_gram1100_run0Rows.map Grid.ofRows
theorem box17503_9_gram1100_run0_eq : (box17503_9_gram1082_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_9_gram1100_run0 := by decide +kernel

theorem box17503_9_gram1100_run : box17503_9_gram1082_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_9_gram1100_run0 :=
  box17503_9_gram1100_run0_eq

def box17503_9_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1100_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
def box17503_9_gram1100_left : Option (Grid 11) := box17503_9_gram1100_leftRows.map Grid.ofRows
theorem box17503_9_gram1100_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1100_run0 0 0 1 10 (110497207829156) false = box17503_9_gram1100_left := by decide +kernel

def box17503_9_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1100_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
def box17503_9_gram1100_right : Option (Grid 11) := box17503_9_gram1100_rightRows.map Grid.ofRows
theorem box17503_9_gram1100_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1100_run0 0 0 1 10 (110497207829156) true = box17503_9_gram1100_right := by decide +kernel

theorem box17503_9_gram1141_run : box17503_9_gram1081_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1081_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1081_right

def box17503_9_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1081_right 0 0 1 8 (174126806918569) false).map Grid.toRows)
def box17503_9_gram1141_left : Option (Grid 11) := box17503_9_gram1141_leftRows.map Grid.ofRows
theorem box17503_9_gram1141_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1081_right 0 0 1 8 (174126806918569) false = box17503_9_gram1141_left := by decide +kernel

def box17503_9_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1081_right 0 0 1 8 (174126806918569) true).map Grid.toRows)
def box17503_9_gram1141_right : Option (Grid 11) := box17503_9_gram1141_rightRows.map Grid.ofRows
theorem box17503_9_gram1141_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1081_right 0 0 1 8 (174126806918569) true = box17503_9_gram1141_right := by decide +kernel

def box17503_9_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1080_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_9_gram1178_run0 : Option (Grid 11) := box17503_9_gram1178_run0Rows.map Grid.ofRows
theorem box17503_9_gram1178_run0_eq : (box17503_9_gram1080_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_9_gram1178_run0 := by decide +kernel

theorem box17503_9_gram1178_run : box17503_9_gram1080_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_9_gram1178_run0 :=
  box17503_9_gram1178_run0_eq

def box17503_9_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1178_run0 0 0 8 10 (-72774703502951) false).map Grid.toRows)
def box17503_9_gram1178_left : Option (Grid 11) := box17503_9_gram1178_leftRows.map Grid.ofRows
theorem box17503_9_gram1178_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1178_run0 0 0 8 10 (-72774703502951) false = box17503_9_gram1178_left := by decide +kernel

def box17503_9_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1178_run0 0 0 8 10 (-72774703502951) true).map Grid.toRows)
def box17503_9_gram1178_right : Option (Grid 11) := box17503_9_gram1178_rightRows.map Grid.ofRows
theorem box17503_9_gram1178_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1178_run0 0 0 8 10 (-72774703502951) true = box17503_9_gram1178_right := by decide +kernel

theorem box17503_9_gram1179_run : box17503_9_gram1178_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1178_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1178_left

def box17503_9_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1178_left 0 0 1 8 (174126806918569) false).map Grid.toRows)
def box17503_9_gram1179_left : Option (Grid 11) := box17503_9_gram1179_leftRows.map Grid.ofRows
theorem box17503_9_gram1179_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1178_left 0 0 1 8 (174126806918569) false = box17503_9_gram1179_left := by decide +kernel

def box17503_9_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1178_left 0 0 1 8 (174126806918569) true).map Grid.toRows)
def box17503_9_gram1179_right : Option (Grid 11) := box17503_9_gram1179_rightRows.map Grid.ofRows
theorem box17503_9_gram1179_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1178_left 0 0 1 8 (174126806918569) true = box17503_9_gram1179_right := by decide +kernel

theorem box17503_9_gram1232_run : box17503_9_gram1178_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1178_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1178_right

def box17503_9_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1178_right 0 0 1 8 (174126806918569) false).map Grid.toRows)
def box17503_9_gram1232_left : Option (Grid 11) := box17503_9_gram1232_leftRows.map Grid.ofRows
theorem box17503_9_gram1232_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1178_right 0 0 1 8 (174126806918569) false = box17503_9_gram1232_left := by decide +kernel

def box17503_9_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1178_right 0 0 1 8 (174126806918569) true).map Grid.toRows)
def box17503_9_gram1232_right : Option (Grid 11) := box17503_9_gram1232_rightRows.map Grid.ofRows
theorem box17503_9_gram1232_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1178_right 0 0 1 8 (174126806918569) true = box17503_9_gram1232_right := by decide +kernel

def box17503_9_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1232_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_9_gram1248_run0 : Option (Grid 11) := box17503_9_gram1248_run0Rows.map Grid.ofRows
theorem box17503_9_gram1248_run0_eq : (box17503_9_gram1232_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram1248_run0 := by decide +kernel

theorem box17503_9_gram1248_run : box17503_9_gram1232_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram1248_run0 :=
  box17503_9_gram1248_run0_eq

def box17503_9_gram1248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1248_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
def box17503_9_gram1248_left : Option (Grid 11) := box17503_9_gram1248_leftRows.map Grid.ofRows
theorem box17503_9_gram1248_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1248_run0 0 0 1 10 (135645544046627) false = box17503_9_gram1248_left := by decide +kernel

def box17503_9_gram1248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1248_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
def box17503_9_gram1248_right : Option (Grid 11) := box17503_9_gram1248_rightRows.map Grid.ofRows
theorem box17503_9_gram1248_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1248_run0 0 0 1 10 (135645544046627) true = box17503_9_gram1248_right := by decide +kernel

theorem box17503_9_gram1281_run : box17503_9_gram1021_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1021_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1021_right

def box17503_9_gram1281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1021_right 0 0 1 8 (149737229246834) false).map Grid.toRows)
def box17503_9_gram1281_left : Option (Grid 11) := box17503_9_gram1281_leftRows.map Grid.ofRows
theorem box17503_9_gram1281_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1021_right 0 0 1 8 (149737229246834) false = box17503_9_gram1281_left := by decide +kernel

def box17503_9_gram1281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1021_right 0 0 1 8 (149737229246834) true).map Grid.toRows)
def box17503_9_gram1281_right : Option (Grid 11) := box17503_9_gram1281_rightRows.map Grid.ofRows
theorem box17503_9_gram1281_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1021_right 0 0 1 8 (149737229246834) true = box17503_9_gram1281_right := by decide +kernel

def box17503_9_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1281_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_9_gram1309_run0 : Option (Grid 11) := box17503_9_gram1309_run0Rows.map Grid.ofRows
theorem box17503_9_gram1309_run0_eq : (box17503_9_gram1281_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram1309_run0 := by decide +kernel

theorem box17503_9_gram1309_run : box17503_9_gram1281_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram1309_run0 :=
  box17503_9_gram1309_run0_eq

def box17503_9_gram1309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1309_run0 0 0 1 10 (123071375937892) false).map Grid.toRows)
def box17503_9_gram1309_left : Option (Grid 11) := box17503_9_gram1309_leftRows.map Grid.ofRows
theorem box17503_9_gram1309_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1309_run0 0 0 1 10 (123071375937892) false = box17503_9_gram1309_left := by decide +kernel

def box17503_9_gram1309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1309_run0 0 0 1 10 (123071375937892) true).map Grid.toRows)
def box17503_9_gram1309_right : Option (Grid 11) := box17503_9_gram1309_rightRows.map Grid.ofRows
theorem box17503_9_gram1309_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1309_run0 0 0 1 10 (123071375937892) true = box17503_9_gram1309_right := by decide +kernel

theorem box17503_9_gram1310_run : box17503_9_gram1309_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1309_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1309_left

def box17503_9_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1309_left 0 0 8 10 (-22478031068009) false).map Grid.toRows)
def box17503_9_gram1310_left : Option (Grid 11) := box17503_9_gram1310_leftRows.map Grid.ofRows
theorem box17503_9_gram1310_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1309_left 0 0 8 10 (-22478031068009) false = box17503_9_gram1310_left := by decide +kernel

def box17503_9_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1309_left 0 0 8 10 (-22478031068009) true).map Grid.toRows)
def box17503_9_gram1310_right : Option (Grid 11) := box17503_9_gram1310_rightRows.map Grid.ofRows
theorem box17503_9_gram1310_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1309_left 0 0 8 10 (-22478031068009) true = box17503_9_gram1310_right := by decide +kernel

def box17503_9_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1309_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_9_gram1351_run0 : Option (Grid 11) := box17503_9_gram1351_run0Rows.map Grid.ofRows
theorem box17503_9_gram1351_run0_eq : (box17503_9_gram1309_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_9_gram1351_run0 := by decide +kernel

theorem box17503_9_gram1351_run : box17503_9_gram1309_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_9_gram1351_run0 :=
  box17503_9_gram1351_run0_eq

def box17503_9_gram1351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1351_run0 0 0 8 10 (-22478031068009) false).map Grid.toRows)
def box17503_9_gram1351_left : Option (Grid 11) := box17503_9_gram1351_leftRows.map Grid.ofRows
theorem box17503_9_gram1351_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1351_run0 0 0 8 10 (-22478031068009) false = box17503_9_gram1351_left := by decide +kernel

def box17503_9_gram1351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1351_run0 0 0 8 10 (-22478031068009) true).map Grid.toRows)
def box17503_9_gram1351_right : Option (Grid 11) := box17503_9_gram1351_rightRows.map Grid.ofRows
theorem box17503_9_gram1351_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1351_run0 0 0 8 10 (-22478031068009) true = box17503_9_gram1351_right := by decide +kernel

theorem box17503_9_gram1352_run : box17503_9_gram1351_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1351_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1351_left

def box17503_9_gram1352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1351_left 0 0 1 8 (174126806918569) false).map Grid.toRows)
def box17503_9_gram1352_left : Option (Grid 11) := box17503_9_gram1352_leftRows.map Grid.ofRows
theorem box17503_9_gram1352_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1351_left 0 0 1 8 (174126806918569) false = box17503_9_gram1352_left := by decide +kernel

def box17503_9_gram1352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1351_left 0 0 1 8 (174126806918569) true).map Grid.toRows)
def box17503_9_gram1352_right : Option (Grid 11) := box17503_9_gram1352_rightRows.map Grid.ofRows
theorem box17503_9_gram1352_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1351_left 0 0 1 8 (174126806918569) true = box17503_9_gram1352_right := by decide +kernel

def box17503_9_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1351_right.bind (run row17503Orientation.signs 4 0x84a554a151a8a083))).map Grid.toRows)
def box17503_9_gram1397_run0 : Option (Grid 11) := box17503_9_gram1397_run0Rows.map Grid.ofRows
theorem box17503_9_gram1397_run0_eq : (box17503_9_gram1351_right.bind (run row17503Orientation.signs 4 0x84a554a151a8a083)) = box17503_9_gram1397_run0 := by decide +kernel

theorem box17503_9_gram1397_run : box17503_9_gram1351_right.bind (run row17503Orientation.signs 4 0x84a554a151a8a083) = box17503_9_gram1397_run0 :=
  box17503_9_gram1397_run0_eq

def box17503_9_gram1397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1397_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
def box17503_9_gram1397_left : Option (Grid 11) := box17503_9_gram1397_leftRows.map Grid.ofRows
theorem box17503_9_gram1397_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1397_run0 0 0 1 8 (174126806918569) false = box17503_9_gram1397_left := by decide +kernel

def box17503_9_gram1397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1397_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
def box17503_9_gram1397_right : Option (Grid 11) := box17503_9_gram1397_rightRows.map Grid.ofRows
theorem box17503_9_gram1397_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1397_run0 0 0 1 8 (174126806918569) true = box17503_9_gram1397_right := by decide +kernel

def box17503_9_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1020_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_9_gram1434_run0 : Option (Grid 11) := box17503_9_gram1434_run0Rows.map Grid.ofRows
theorem box17503_9_gram1434_run0_eq : (box17503_9_gram1020_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_9_gram1434_run0 := by decide +kernel

theorem box17503_9_gram1434_run : box17503_9_gram1020_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_9_gram1434_run0 :=
  box17503_9_gram1434_run0_eq

def box17503_9_gram1434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1434_run0 0 0 8 10 (-47626367285480) false).map Grid.toRows)
def box17503_9_gram1434_left : Option (Grid 11) := box17503_9_gram1434_leftRows.map Grid.ofRows
theorem box17503_9_gram1434_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1434_run0 0 0 8 10 (-47626367285480) false = box17503_9_gram1434_left := by decide +kernel

def box17503_9_gram1434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1434_run0 0 0 8 10 (-47626367285480) true).map Grid.toRows)
def box17503_9_gram1434_right : Option (Grid 11) := box17503_9_gram1434_rightRows.map Grid.ofRows
theorem box17503_9_gram1434_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1434_run0 0 0 8 10 (-47626367285480) true = box17503_9_gram1434_right := by decide +kernel

theorem box17503_9_gram1435_run : box17503_9_gram1434_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1434_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1434_left

def box17503_9_gram1435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1434_left 0 0 1 8 (149737229246834) false).map Grid.toRows)
def box17503_9_gram1435_left : Option (Grid 11) := box17503_9_gram1435_leftRows.map Grid.ofRows
theorem box17503_9_gram1435_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1434_left 0 0 1 8 (149737229246834) false = box17503_9_gram1435_left := by decide +kernel

def box17503_9_gram1435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1434_left 0 0 1 8 (149737229246834) true).map Grid.toRows)
def box17503_9_gram1435_right : Option (Grid 11) := box17503_9_gram1435_rightRows.map Grid.ofRows
theorem box17503_9_gram1435_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1434_left 0 0 1 8 (149737229246834) true = box17503_9_gram1435_right := by decide +kernel

theorem box17503_9_gram1436_run : box17503_9_gram1435_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1435_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1435_left

def box17503_9_gram1436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1435_left 0 0 1 10 (173368048372834) false).map Grid.toRows)
def box17503_9_gram1436_left : Option (Grid 11) := box17503_9_gram1436_leftRows.map Grid.ofRows
theorem box17503_9_gram1436_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1435_left 0 0 1 10 (173368048372834) false = box17503_9_gram1436_left := by decide +kernel

def box17503_9_gram1436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1435_left 0 0 1 10 (173368048372834) true).map Grid.toRows)
def box17503_9_gram1436_right : Option (Grid 11) := box17503_9_gram1436_rightRows.map Grid.ofRows
theorem box17503_9_gram1436_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1435_left 0 0 1 10 (173368048372834) true = box17503_9_gram1436_right := by decide +kernel

theorem box17503_9_gram1437_run : box17503_9_gram1436_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1436_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1436_left

def box17503_9_gram1437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1436_left 0 0 8 10 (-72774703502951) false).map Grid.toRows)
def box17503_9_gram1437_left : Option (Grid 11) := box17503_9_gram1437_leftRows.map Grid.ofRows
theorem box17503_9_gram1437_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1436_left 0 0 8 10 (-72774703502951) false = box17503_9_gram1437_left := by decide +kernel

def box17503_9_gram1437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1436_left 0 0 8 10 (-72774703502951) true).map Grid.toRows)
def box17503_9_gram1437_right : Option (Grid 11) := box17503_9_gram1437_rightRows.map Grid.ofRows
theorem box17503_9_gram1437_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1436_left 0 0 8 10 (-72774703502951) true = box17503_9_gram1437_right := by decide +kernel

def box17503_9_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1436_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
def box17503_9_gram1486_run0 : Option (Grid 11) := box17503_9_gram1486_run0Rows.map Grid.ofRows
theorem box17503_9_gram1486_run0_eq : (box17503_9_gram1436_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_9_gram1486_run0 := by decide +kernel

theorem box17503_9_gram1486_run : box17503_9_gram1436_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_9_gram1486_run0 :=
  box17503_9_gram1486_run0_eq

def box17503_9_gram1486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1486_run0 0 0 8 10 (-72774703502951) false).map Grid.toRows)
def box17503_9_gram1486_left : Option (Grid 11) := box17503_9_gram1486_leftRows.map Grid.ofRows
theorem box17503_9_gram1486_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1486_run0 0 0 8 10 (-72774703502951) false = box17503_9_gram1486_left := by decide +kernel

def box17503_9_gram1486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1486_run0 0 0 8 10 (-72774703502951) true).map Grid.toRows)
def box17503_9_gram1486_right : Option (Grid 11) := box17503_9_gram1486_rightRows.map Grid.ofRows
theorem box17503_9_gram1486_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1486_run0 0 0 8 10 (-72774703502951) true = box17503_9_gram1486_right := by decide +kernel

def box17503_9_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1435_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_9_gram1531_run0 : Option (Grid 11) := box17503_9_gram1531_run0Rows.map Grid.ofRows
theorem box17503_9_gram1531_run0_eq : (box17503_9_gram1435_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram1531_run0 := by decide +kernel

theorem box17503_9_gram1531_run : box17503_9_gram1435_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram1531_run0 :=
  box17503_9_gram1531_run0_eq

def box17503_9_gram1531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1531_run0 0 0 1 10 (173368048372834) false).map Grid.toRows)
def box17503_9_gram1531_left : Option (Grid 11) := box17503_9_gram1531_leftRows.map Grid.ofRows
theorem box17503_9_gram1531_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1531_run0 0 0 1 10 (173368048372834) false = box17503_9_gram1531_left := by decide +kernel

def box17503_9_gram1531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1531_run0 0 0 1 10 (173368048372834) true).map Grid.toRows)
def box17503_9_gram1531_right : Option (Grid 11) := box17503_9_gram1531_rightRows.map Grid.ofRows
theorem box17503_9_gram1531_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1531_run0 0 0 1 10 (173368048372834) true = box17503_9_gram1531_right := by decide +kernel

theorem box17503_9_gram1532_run : box17503_9_gram1531_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1531_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1531_left

def box17503_9_gram1532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1531_left 0 0 8 10 (-72774703502951) false).map Grid.toRows)
def box17503_9_gram1532_left : Option (Grid 11) := box17503_9_gram1532_leftRows.map Grid.ofRows
theorem box17503_9_gram1532_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1531_left 0 0 8 10 (-72774703502951) false = box17503_9_gram1532_left := by decide +kernel

def box17503_9_gram1532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1531_left 0 0 8 10 (-72774703502951) true).map Grid.toRows)
def box17503_9_gram1532_right : Option (Grid 11) := box17503_9_gram1532_rightRows.map Grid.ofRows
theorem box17503_9_gram1532_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1531_left 0 0 8 10 (-72774703502951) true = box17503_9_gram1532_right := by decide +kernel

theorem box17503_9_gram1548_run : box17503_9_gram1532_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1532_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1532_right

def box17503_9_gram1548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1532_right 0 0 1 8 (174126806918569) false).map Grid.toRows)
def box17503_9_gram1548_left : Option (Grid 11) := box17503_9_gram1548_leftRows.map Grid.ofRows
theorem box17503_9_gram1548_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1532_right 0 0 1 8 (174126806918569) false = box17503_9_gram1548_left := by decide +kernel

def box17503_9_gram1548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1532_right 0 0 1 8 (174126806918569) true).map Grid.toRows)
def box17503_9_gram1548_right : Option (Grid 11) := box17503_9_gram1548_rightRows.map Grid.ofRows
theorem box17503_9_gram1548_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1532_right 0 0 1 8 (174126806918569) true = box17503_9_gram1548_right := by decide +kernel

theorem box17503_9_gram1584_run : box17503_9_gram1434_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1434_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1434_right

def box17503_9_gram1584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1434_right 0 0 1 8 (149737229246834) false).map Grid.toRows)
def box17503_9_gram1584_left : Option (Grid 11) := box17503_9_gram1584_leftRows.map Grid.ofRows
theorem box17503_9_gram1584_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1434_right 0 0 1 8 (149737229246834) false = box17503_9_gram1584_left := by decide +kernel

def box17503_9_gram1584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1434_right 0 0 1 8 (149737229246834) true).map Grid.toRows)
def box17503_9_gram1584_right : Option (Grid 11) := box17503_9_gram1584_rightRows.map Grid.ofRows
theorem box17503_9_gram1584_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1434_right 0 0 1 8 (149737229246834) true = box17503_9_gram1584_right := by decide +kernel

def box17503_9_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1584_left.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
def box17503_9_gram1585_run0 : Option (Grid 11) := box17503_9_gram1585_run0Rows.map Grid.ofRows
theorem box17503_9_gram1585_run0_eq : (box17503_9_gram1584_left.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_9_gram1585_run0 := by decide +kernel

theorem box17503_9_gram1585_run : box17503_9_gram1584_left.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_9_gram1585_run0 :=
  box17503_9_gram1585_run0_eq

def box17503_9_gram1585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1585_run0 0 0 1 10 (173368048372834) false).map Grid.toRows)
def box17503_9_gram1585_left : Option (Grid 11) := box17503_9_gram1585_leftRows.map Grid.ofRows
theorem box17503_9_gram1585_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1585_run0 0 0 1 10 (173368048372834) false = box17503_9_gram1585_left := by decide +kernel

def box17503_9_gram1585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1585_run0 0 0 1 10 (173368048372834) true).map Grid.toRows)
def box17503_9_gram1585_right : Option (Grid 11) := box17503_9_gram1585_rightRows.map Grid.ofRows
theorem box17503_9_gram1585_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1585_run0 0 0 1 10 (173368048372834) true = box17503_9_gram1585_right := by decide +kernel

def box17503_9_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1584_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_9_gram1656_run0 : Option (Grid 11) := box17503_9_gram1656_run0Rows.map Grid.ofRows
theorem box17503_9_gram1656_run0_eq : (box17503_9_gram1584_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram1656_run0 := by decide +kernel

theorem box17503_9_gram1656_run : box17503_9_gram1584_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram1656_run0 :=
  box17503_9_gram1656_run0_eq

def box17503_9_gram1656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1656_run0 0 0 1 10 (173368048372834) false).map Grid.toRows)
def box17503_9_gram1656_left : Option (Grid 11) := box17503_9_gram1656_leftRows.map Grid.ofRows
theorem box17503_9_gram1656_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1656_run0 0 0 1 10 (173368048372834) false = box17503_9_gram1656_left := by decide +kernel

def box17503_9_gram1656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1656_run0 0 0 1 10 (173368048372834) true).map Grid.toRows)
def box17503_9_gram1656_right : Option (Grid 11) := box17503_9_gram1656_rightRows.map Grid.ofRows
theorem box17503_9_gram1656_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1656_run0 0 0 1 10 (173368048372834) true = box17503_9_gram1656_right := by decide +kernel

theorem box17503_9_gram1657_run : box17503_9_gram1656_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1656_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1656_left

def box17503_9_gram1657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1656_left 0 0 8 10 (-22478031068009) false).map Grid.toRows)
def box17503_9_gram1657_left : Option (Grid 11) := box17503_9_gram1657_leftRows.map Grid.ofRows
theorem box17503_9_gram1657_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1656_left 0 0 8 10 (-22478031068009) false = box17503_9_gram1657_left := by decide +kernel

def box17503_9_gram1657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1656_left 0 0 8 10 (-22478031068009) true).map Grid.toRows)
def box17503_9_gram1657_right : Option (Grid 11) := box17503_9_gram1657_rightRows.map Grid.ofRows
theorem box17503_9_gram1657_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1656_left 0 0 8 10 (-22478031068009) true = box17503_9_gram1657_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
