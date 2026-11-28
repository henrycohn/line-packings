module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram143_right.bind (run row30328Orientation.signs 2 0x65b765a7))).map Grid.toRows)
private def box30328_21_gram403_run0 : Option (Grid 12) := box30328_21_gram403_run0Rows.map Grid.ofRows
private theorem box30328_21_gram403_run0_eq : (box30328_21_gram143_right.bind (run row30328Orientation.signs 2 0x65b765a7)) = box30328_21_gram403_run0 := by decide +kernel

private theorem box30328_21_gram403_run : box30328_21_gram143_right.bind (run row30328Orientation.signs 2 0x65b765a7) = box30328_21_gram403_run0 :=
  box30328_21_gram403_run0_eq

private def box30328_21_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram403_run0 0 0 0 5 (162126409134170) false).map Grid.toRows)
private def box30328_21_gram403_left : Option (Grid 12) := box30328_21_gram403_leftRows.map Grid.ofRows
private theorem box30328_21_gram403_left_eq : splitChild? row30328Orientation.signs box30328_21_gram403_run0 0 0 0 5 (162126409134170) false = box30328_21_gram403_left := by decide +kernel

private def box30328_21_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram403_run0 0 0 0 5 (162126409134170) true).map Grid.toRows)
private def box30328_21_gram403_right : Option (Grid 12) := box30328_21_gram403_rightRows.map Grid.ofRows
private theorem box30328_21_gram403_right_eq : splitChild? row30328Orientation.signs box30328_21_gram403_run0 0 0 0 5 (162126409134170) true = box30328_21_gram403_right := by decide +kernel

private def box30328_21_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram403_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_21_gram404_run0 : Option (Grid 12) := box30328_21_gram404_run0Rows.map Grid.ofRows
private theorem box30328_21_gram404_run0_eq : (box30328_21_gram403_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_21_gram404_run0 := by decide +kernel

private theorem box30328_21_gram404_run : box30328_21_gram403_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_21_gram404_run0 :=
  box30328_21_gram404_run0_eq

private def box30328_21_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram404_run0 0 0 0 7 (70675871172963) false).map Grid.toRows)
private def box30328_21_gram404_left : Option (Grid 12) := box30328_21_gram404_leftRows.map Grid.ofRows
private theorem box30328_21_gram404_left_eq : splitChild? row30328Orientation.signs box30328_21_gram404_run0 0 0 0 7 (70675871172963) false = box30328_21_gram404_left := by decide +kernel

private def box30328_21_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram404_run0 0 0 0 7 (70675871172963) true).map Grid.toRows)
private def box30328_21_gram404_right : Option (Grid 12) := box30328_21_gram404_rightRows.map Grid.ofRows
private theorem box30328_21_gram404_right_eq : splitChild? row30328Orientation.signs box30328_21_gram404_run0 0 0 0 7 (70675871172963) true = box30328_21_gram404_right := by decide +kernel

private def box30328_21_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram404_left.bind (run row30328Orientation.signs 4 0x7065605265707650))).map Grid.toRows)
private def box30328_21_gram405_run0 : Option (Grid 12) := box30328_21_gram405_run0Rows.map Grid.ofRows
private theorem box30328_21_gram405_run0_eq : (box30328_21_gram404_left.bind (run row30328Orientation.signs 4 0x7065605265707650)) = box30328_21_gram405_run0 := by decide +kernel

private theorem box30328_21_gram405_run : box30328_21_gram404_left.bind (run row30328Orientation.signs 4 0x7065605265707650) = box30328_21_gram405_run0 :=
  box30328_21_gram405_run0_eq

def box30328_21_gram405 : Tree 12 := .close 4 0x7065605265707650
private theorem box30328_21_gram405_checked : box30328_21_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram404_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram405_run (by decide +kernel)

private theorem box30328_21_gram406_run : box30328_21_gram404_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram404_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram404_right

private def box30328_21_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram404_right 0 0 5 7 (-85203249883937) false).map Grid.toRows)
private def box30328_21_gram406_left : Option (Grid 12) := box30328_21_gram406_leftRows.map Grid.ofRows
private theorem box30328_21_gram406_left_eq : splitChild? row30328Orientation.signs box30328_21_gram404_right 0 0 5 7 (-85203249883937) false = box30328_21_gram406_left := by decide +kernel

private def box30328_21_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram404_right 0 0 5 7 (-85203249883937) true).map Grid.toRows)
private def box30328_21_gram406_right : Option (Grid 12) := box30328_21_gram406_rightRows.map Grid.ofRows
private theorem box30328_21_gram406_right_eq : splitChild? row30328Orientation.signs box30328_21_gram404_right 0 0 5 7 (-85203249883937) true = box30328_21_gram406_right := by decide +kernel

private def box30328_21_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram406_left.bind (run row30328Orientation.signs 10 0xa07272b5b2a672a66052a6b765b787b5ba758675))).map Grid.toRows)
private def box30328_21_gram407_run0 : Option (Grid 12) := box30328_21_gram407_run0Rows.map Grid.ofRows
private theorem box30328_21_gram407_run0_eq : (box30328_21_gram406_left.bind (run row30328Orientation.signs 10 0xa07272b5b2a672a66052a6b765b787b5ba758675)) = box30328_21_gram407_run0 := by decide +kernel

private theorem box30328_21_gram407_run : box30328_21_gram406_left.bind (run row30328Orientation.signs 10 0xa07272b5b2a672a66052a6b765b787b5ba758675) = box30328_21_gram407_run0 :=
  box30328_21_gram407_run0_eq

private def box30328_21_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram407_run0 0 0 0 7 (93538505663265) false).map Grid.toRows)
private def box30328_21_gram407_left : Option (Grid 12) := box30328_21_gram407_leftRows.map Grid.ofRows
private theorem box30328_21_gram407_left_eq : splitChild? row30328Orientation.signs box30328_21_gram407_run0 0 0 0 7 (93538505663265) false = box30328_21_gram407_left := by decide +kernel

private def box30328_21_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram407_run0 0 0 0 7 (93538505663265) true).map Grid.toRows)
private def box30328_21_gram407_right : Option (Grid 12) := box30328_21_gram407_rightRows.map Grid.ofRows
private theorem box30328_21_gram407_right_eq : splitChild? row30328Orientation.signs box30328_21_gram407_run0 0 0 0 7 (93538505663265) true = box30328_21_gram407_right := by decide +kernel

private def box30328_21_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram407_left.bind (run row30328Orientation.signs 9 0x605165706170765071a56075a16561526570))).map Grid.toRows)
private def box30328_21_gram408_run0 : Option (Grid 12) := box30328_21_gram408_run0Rows.map Grid.ofRows
private theorem box30328_21_gram408_run0_eq : (box30328_21_gram407_left.bind (run row30328Orientation.signs 9 0x605165706170765071a56075a16561526570)) = box30328_21_gram408_run0 := by decide +kernel

private theorem box30328_21_gram408_run : box30328_21_gram407_left.bind (run row30328Orientation.signs 9 0x605165706170765071a56075a16561526570) = box30328_21_gram408_run0 :=
  box30328_21_gram408_run0_eq

def box30328_21_gram408 : Tree 12 := .close 9 0x605165706170765071a56075a16561526570
private theorem box30328_21_gram408_checked : box30328_21_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram407_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram408_run (by decide +kernel)

private def box30328_21_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram407_right.bind (run row30328Orientation.signs 11 0x72b5b2a6a6b072a0a0b7b052a07272a0b0a7a0738073))).map Grid.toRows)
private def box30328_21_gram409_run0 : Option (Grid 12) := box30328_21_gram409_run0Rows.map Grid.ofRows
private theorem box30328_21_gram409_run0_eq : (box30328_21_gram407_right.bind (run row30328Orientation.signs 11 0x72b5b2a6a6b072a0a0b7b052a07272a0b0a7a0738073)) = box30328_21_gram409_run0 := by decide +kernel

private theorem box30328_21_gram409_run : box30328_21_gram407_right.bind (run row30328Orientation.signs 11 0x72b5b2a6a6b072a0a0b7b052a07272a0b0a7a0738073) = box30328_21_gram409_run0 :=
  box30328_21_gram409_run0_eq

private def box30328_21_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram409_run0 0 0 0 5 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram409_left : Option (Grid 12) := box30328_21_gram409_leftRows.map Grid.ofRows
private theorem box30328_21_gram409_left_eq : splitChild? row30328Orientation.signs box30328_21_gram409_run0 0 0 0 5 (139263774643868) false = box30328_21_gram409_left := by decide +kernel

private def box30328_21_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram409_run0 0 0 0 5 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram409_right : Option (Grid 12) := box30328_21_gram409_rightRows.map Grid.ofRows
private theorem box30328_21_gram409_right_eq : splitChild? row30328Orientation.signs box30328_21_gram409_run0 0 0 0 5 (139263774643868) true = box30328_21_gram409_right := by decide +kernel

private def box30328_21_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram409_left.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_21_gram410_run0 : Option (Grid 12) := box30328_21_gram410_run0Rows.map Grid.ofRows
private theorem box30328_21_gram410_run0_eq : (box30328_21_gram409_left.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_21_gram410_run0 := by decide +kernel

private theorem box30328_21_gram410_run : box30328_21_gram409_left.bind (run row30328Orientation.signs 2 0x60756570) = box30328_21_gram410_run0 :=
  box30328_21_gram410_run0_eq

def box30328_21_gram410 : Tree 12 := .close 2 0x60756570
private theorem box30328_21_gram410_checked : box30328_21_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram409_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram410_run (by decide +kernel)

private def box30328_21_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram409_right.bind (run row30328Orientation.signs 32 0x85208576827672858275876580736572805286b072a08670825087308765807365728052a05182a072a0a120a8b7a0b7b0a782b672b5867587656572b05272a0ba608730b2a68052a051a6b08230a120a0b782b6b052605232702150))).map Grid.toRows)
private def box30328_21_gram411_run0 : Option (Grid 12) := box30328_21_gram411_run0Rows.map Grid.ofRows
private theorem box30328_21_gram411_run0_eq : (box30328_21_gram409_right.bind (run row30328Orientation.signs 32 0x85208576827672858275876580736572805286b072a08670825087308765807365728052a05182a072a0a120a8b7a0b7b0a782b672b5867587656572b05272a0ba608730b2a68052a051a6b08230a120a0b782b6b052605232702150)) = box30328_21_gram411_run0 := by decide +kernel

private def box30328_21_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram411_run0.bind (run row30328Orientation.signs 14 0x85208576827672858275876580736572805286b072a0867082508730))).map Grid.toRows)
private def box30328_21_gram411_run32 : Option (Grid 12) := box30328_21_gram411_run32Rows.map Grid.ofRows
private theorem box30328_21_gram411_run32_eq : (box30328_21_gram411_run0.bind (run row30328Orientation.signs 14 0x85208576827672858275876580736572805286b072a0867082508730)) = box30328_21_gram411_run32 := by decide +kernel

private theorem box30328_21_gram411_run : box30328_21_gram409_right.bind (run row30328Orientation.signs 46 0x85208576827672858275876580736572805286b072a08670825087308765807365728052a05182a072a0a120a8b7a0b7b0a782b672b5867587656572b05272a0ba608730b2a68052a051a6b08230a120a0b782b6b052605232702150) = box30328_21_gram411_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x85208576827672858275876580736572805286b072a08670825087308765807365728052a05182a072a0a120a8b7a0b7b0a782b672b5867587656572b05272a0ba608730b2a68052a051a6b08230a120a0b782b6b052605232702150 box30328_21_gram411_run0_eq (box30328_21_gram411_run32_eq)

def box30328_21_gram411 : Tree 12 := .close 46 0x85208576827672858275876580736572805286b072a08670825087308765807365728052a05182a072a0a120a8b7a0b7b0a782b672b5867587656572b05272a0ba608730b2a68052a051a6b08230a120a0b782b6b052605232702150
private theorem box30328_21_gram411_checked : box30328_21_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram409_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram411_run (by decide +kernel)

def box30328_21_gram409 : Tree 12 := .split 11 0x72b5b2a6a6b072a0a0b7b052a07272a0b0a7a0738073 0 5 (139263774643868) box30328_21_gram410 box30328_21_gram411
private theorem box30328_21_gram409_checked : box30328_21_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram407_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram409_run box30328_21_gram409_left_eq box30328_21_gram409_right_eq box30328_21_gram410_checked box30328_21_gram411_checked

def box30328_21_gram407 : Tree 12 := .split 10 0xa07272b5b2a672a66052a6b765b787b5ba758675 0 7 (93538505663265) box30328_21_gram408 box30328_21_gram409
private theorem box30328_21_gram407_checked : box30328_21_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram406_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram407_run box30328_21_gram407_left_eq box30328_21_gram407_right_eq box30328_21_gram408_checked box30328_21_gram409_checked

private def box30328_21_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram406_right.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_21_gram412_run0 : Option (Grid 12) := box30328_21_gram412_run0Rows.map Grid.ofRows
private theorem box30328_21_gram412_run0_eq : (box30328_21_gram406_right.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_21_gram412_run0 := by decide +kernel

private theorem box30328_21_gram412_run : box30328_21_gram406_right.bind (run row30328Orientation.signs 2 0x60756570) = box30328_21_gram412_run0 :=
  box30328_21_gram412_run0_eq

def box30328_21_gram412 : Tree 12 := .close 2 0x60756570
private theorem box30328_21_gram412_checked : box30328_21_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram406_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram412_run (by decide +kernel)

def box30328_21_gram406 : Tree 12 := .split 0 0x0 5 7 (-85203249883937) box30328_21_gram407 box30328_21_gram412
private theorem box30328_21_gram406_checked : box30328_21_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram404_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram406_run box30328_21_gram406_left_eq box30328_21_gram406_right_eq box30328_21_gram407_checked box30328_21_gram412_checked

def box30328_21_gram404 : Tree 12 := .split 2 0x60522150 0 7 (70675871172963) box30328_21_gram405 box30328_21_gram406
private theorem box30328_21_gram404_checked : box30328_21_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram403_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram404_run box30328_21_gram404_left_eq box30328_21_gram404_right_eq box30328_21_gram405_checked box30328_21_gram406_checked

private def box30328_21_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram403_right.bind (run row30328Orientation.signs 2 0xa0526052))).map Grid.toRows)
private def box30328_21_gram413_run0 : Option (Grid 12) := box30328_21_gram413_run0Rows.map Grid.ofRows
private theorem box30328_21_gram413_run0_eq : (box30328_21_gram403_right.bind (run row30328Orientation.signs 2 0xa0526052)) = box30328_21_gram413_run0 := by decide +kernel

private theorem box30328_21_gram413_run : box30328_21_gram403_right.bind (run row30328Orientation.signs 2 0xa0526052) = box30328_21_gram413_run0 :=
  box30328_21_gram413_run0_eq

private def box30328_21_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram413_run0 0 0 0 7 (70675871172963) false).map Grid.toRows)
private def box30328_21_gram413_left : Option (Grid 12) := box30328_21_gram413_leftRows.map Grid.ofRows
private theorem box30328_21_gram413_left_eq : splitChild? row30328Orientation.signs box30328_21_gram413_run0 0 0 0 7 (70675871172963) false = box30328_21_gram413_left := by decide +kernel

private def box30328_21_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram413_run0 0 0 0 7 (70675871172963) true).map Grid.toRows)
private def box30328_21_gram413_right : Option (Grid 12) := box30328_21_gram413_rightRows.map Grid.ofRows
private theorem box30328_21_gram413_right_eq : splitChild? row30328Orientation.signs box30328_21_gram413_run0 0 0 0 7 (70675871172963) true = box30328_21_gram413_right := by decide +kernel

private theorem box30328_21_gram414_run : box30328_21_gram413_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram413_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram413_left

private def box30328_21_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram413_left 0 0 5 7 (-85203249883937) false).map Grid.toRows)
private def box30328_21_gram414_left : Option (Grid 12) := box30328_21_gram414_leftRows.map Grid.ofRows
private theorem box30328_21_gram414_left_eq : splitChild? row30328Orientation.signs box30328_21_gram413_left 0 0 5 7 (-85203249883937) false = box30328_21_gram414_left := by decide +kernel

private def box30328_21_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram413_left 0 0 5 7 (-85203249883937) true).map Grid.toRows)
private def box30328_21_gram414_right : Option (Grid 12) := box30328_21_gram414_rightRows.map Grid.ofRows
private theorem box30328_21_gram414_right_eq : splitChild? row30328Orientation.signs box30328_21_gram413_left 0 0 5 7 (-85203249883937) true = box30328_21_gram414_right := by decide +kernel

private def box30328_21_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram414_left.bind (run row30328Orientation.signs 7 0x72b5605265b7b2a672a6a6b5ba75))).map Grid.toRows)
private def box30328_21_gram415_run0 : Option (Grid 12) := box30328_21_gram415_run0Rows.map Grid.ofRows
private theorem box30328_21_gram415_run0_eq : (box30328_21_gram414_left.bind (run row30328Orientation.signs 7 0x72b5605265b7b2a672a6a6b5ba75)) = box30328_21_gram415_run0 := by decide +kernel

private theorem box30328_21_gram415_run : box30328_21_gram414_left.bind (run row30328Orientation.signs 7 0x72b5605265b7b2a672a6a6b5ba75) = box30328_21_gram415_run0 :=
  box30328_21_gram415_run0_eq

private def box30328_21_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram415_run0 0 0 0 5 (184989043624472) false).map Grid.toRows)
private def box30328_21_gram415_left : Option (Grid 12) := box30328_21_gram415_leftRows.map Grid.ofRows
private theorem box30328_21_gram415_left_eq : splitChild? row30328Orientation.signs box30328_21_gram415_run0 0 0 0 5 (184989043624472) false = box30328_21_gram415_left := by decide +kernel

private def box30328_21_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram415_run0 0 0 0 5 (184989043624472) true).map Grid.toRows)
private def box30328_21_gram415_right : Option (Grid 12) := box30328_21_gram415_rightRows.map Grid.ofRows
private theorem box30328_21_gram415_right_eq : splitChild? row30328Orientation.signs box30328_21_gram415_run0 0 0 0 5 (184989043624472) true = box30328_21_gram415_right := by decide +kernel

private def box30328_21_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram415_left.bind (run row30328Orientation.signs 12 0x5170756071506520712071a57265a1656152605265702150))).map Grid.toRows)
private def box30328_21_gram416_run0 : Option (Grid 12) := box30328_21_gram416_run0Rows.map Grid.ofRows
private theorem box30328_21_gram416_run0_eq : (box30328_21_gram415_left.bind (run row30328Orientation.signs 12 0x5170756071506520712071a57265a1656152605265702150)) = box30328_21_gram416_run0 := by decide +kernel

private theorem box30328_21_gram416_run : box30328_21_gram415_left.bind (run row30328Orientation.signs 12 0x5170756071506520712071a57265a1656152605265702150) = box30328_21_gram416_run0 :=
  box30328_21_gram416_run0_eq

def box30328_21_gram416 : Tree 12 := .close 12 0x5170756071506520712071a57265a1656152605265702150
private theorem box30328_21_gram416_checked : box30328_21_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram415_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram416_run (by decide +kernel)

private def box30328_21_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram415_right.bind (run row30328Orientation.signs 3 0x71a5a1522150))).map Grid.toRows)
private def box30328_21_gram417_run0 : Option (Grid 12) := box30328_21_gram417_run0Rows.map Grid.ofRows
private theorem box30328_21_gram417_run0_eq : (box30328_21_gram415_right.bind (run row30328Orientation.signs 3 0x71a5a1522150)) = box30328_21_gram417_run0 := by decide +kernel

private theorem box30328_21_gram417_run : box30328_21_gram415_right.bind (run row30328Orientation.signs 3 0x71a5a1522150) = box30328_21_gram417_run0 :=
  box30328_21_gram417_run0_eq

private def box30328_21_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram417_run0 0 0 0 7 (47813236682661) false).map Grid.toRows)
private def box30328_21_gram417_left : Option (Grid 12) := box30328_21_gram417_leftRows.map Grid.ofRows
private theorem box30328_21_gram417_left_eq : splitChild? row30328Orientation.signs box30328_21_gram417_run0 0 0 0 7 (47813236682661) false = box30328_21_gram417_left := by decide +kernel

private def box30328_21_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram417_run0 0 0 0 7 (47813236682661) true).map Grid.toRows)
private def box30328_21_gram417_right : Option (Grid 12) := box30328_21_gram417_rightRows.map Grid.ofRows
private theorem box30328_21_gram417_right_eq : splitChild? row30328Orientation.signs box30328_21_gram417_run0 0 0 0 7 (47813236682661) true = box30328_21_gram417_right := by decide +kernel

private def box30328_21_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram417_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120))).map Grid.toRows)
private def box30328_21_gram418_run0 : Option (Grid 12) := box30328_21_gram418_run0Rows.map Grid.ofRows
private theorem box30328_21_gram418_run0_eq : (box30328_21_gram417_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120)) = box30328_21_gram418_run0 := by decide +kernel

private theorem box30328_21_gram418_run : box30328_21_gram417_left.bind (run row30328Orientation.signs 6 0x506250216570217072507120) = box30328_21_gram418_run0 :=
  box30328_21_gram418_run0_eq

def box30328_21_gram418 : Tree 12 := .close 6 0x506250216570217072507120
private theorem box30328_21_gram418_checked : box30328_21_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram417_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram418_run (by decide +kernel)

private theorem box30328_21_gram419_run : box30328_21_gram417_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram417_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram417_right

private def box30328_21_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram417_right 0 0 5 7 (-104499330397779) false).map Grid.toRows)
private def box30328_21_gram419_left : Option (Grid 12) := box30328_21_gram419_leftRows.map Grid.ofRows
private theorem box30328_21_gram419_left_eq : splitChild? row30328Orientation.signs box30328_21_gram417_right 0 0 5 7 (-104499330397779) false = box30328_21_gram419_left := by decide +kernel

private def box30328_21_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram417_right 0 0 5 7 (-104499330397779) true).map Grid.toRows)
private def box30328_21_gram419_right : Option (Grid 12) := box30328_21_gram419_rightRows.map Grid.ofRows
private theorem box30328_21_gram419_right_eq : splitChild? row30328Orientation.signs box30328_21_gram417_right 0 0 5 7 (-104499330397779) true = box30328_21_gram419_right := by decide +kernel

private def box30328_21_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram419_left.bind (run row30328Orientation.signs 32 0x71b887658194918498a2a87265729172817271b082a072a065702170a86076508730a8b782b692a6a6b5867587657265807397a280a26572a072b0526052b071a05171b082a072a065708730a8b782b692a68675b275a1758765807380a26572a07260728752b052b271a051a6b071b082a072a0a8b782b68675a175876580736572a0726072b052b071a05171b072a0b275a17587656572b052b271b071a05171b072a02170a0b7a2b572b5a152b052b071b251a05121707120a2b572b5b1a571a5a1522170b2a6a2b572b571a5b0a5a152a6b765b7b2a6a6b5a2b5ba75))).map Grid.toRows)
private def box30328_21_gram420_run0 : Option (Grid 12) := box30328_21_gram420_run0Rows.map Grid.ofRows
private theorem box30328_21_gram420_run0_eq : (box30328_21_gram419_left.bind (run row30328Orientation.signs 32 0x71b887658194918498a2a87265729172817271b082a072a065702170a86076508730a8b782b692a6a6b5867587657265807397a280a26572a072b0526052b071a05171b082a072a065708730a8b782b692a68675b275a1758765807380a26572a07260728752b052b271a051a6b071b082a072a0a8b782b68675a175876580736572a0726072b052b071a05171b072a0b275a17587656572b052b271b071a05171b072a02170a0b7a2b572b5a152b052b071b251a05121707120a2b572b5b1a571a5a1522170b2a6a2b572b571a5b0a5a152a6b765b7b2a6a6b5a2b5ba75)) = box30328_21_gram420_run0 := by decide +kernel

private def box30328_21_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram420_run0.bind (run row30328Orientation.signs 32 0x71b887658194918498a2a87265729172817271b082a072a065702170a86076508730a8b782b692a6a6b5867587657265807397a280a26572a072b0526052b071a05171b082a072a065708730a8b782b692a68675b275a1758765807380a26572a07260728752b052b271a051a6b071b082a072a0a8b782b68675a175876580736572a0726072b052b071a05171b072a0b275a17587656572b052b271b071))).map Grid.toRows)
private def box30328_21_gram420_run32 : Option (Grid 12) := box30328_21_gram420_run32Rows.map Grid.ofRows
private theorem box30328_21_gram420_run32_eq : (box30328_21_gram420_run0.bind (run row30328Orientation.signs 32 0x71b887658194918498a2a87265729172817271b082a072a065702170a86076508730a8b782b692a6a6b5867587657265807397a280a26572a072b0526052b071a05171b082a072a065708730a8b782b692a68675b275a1758765807380a26572a07260728752b052b271a051a6b071b082a072a0a8b782b68675a175876580736572a0726072b052b071a05171b072a0b275a17587656572b052b271b071)) = box30328_21_gram420_run32 := by decide +kernel

private def box30328_21_gram420_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram420_run32.bind (run row30328Orientation.signs 32 0x71b887658194918498a2a87265729172817271b082a072a065702170a86076508730a8b782b692a6a6b5867587657265807397a280a26572a072b0526052b071a05171b082a072a065708730a8b782b692a68675b275a1758765807380a2))).map Grid.toRows)
private def box30328_21_gram420_run64 : Option (Grid 12) := box30328_21_gram420_run64Rows.map Grid.ofRows
private theorem box30328_21_gram420_run64_eq : (box30328_21_gram420_run32.bind (run row30328Orientation.signs 32 0x71b887658194918498a2a87265729172817271b082a072a065702170a86076508730a8b782b692a6a6b5867587657265807397a280a26572a072b0526052b071a05171b082a072a065708730a8b782b692a68675b275a1758765807380a2)) = box30328_21_gram420_run64 := by decide +kernel

private def box30328_21_gram420_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram420_run64.bind (run row30328Orientation.signs 15 0x71b887658194918498a2a87265729172817271b082a072a065702170a860))).map Grid.toRows)
private def box30328_21_gram420_run96 : Option (Grid 12) := box30328_21_gram420_run96Rows.map Grid.ofRows
private theorem box30328_21_gram420_run96_eq : (box30328_21_gram420_run64.bind (run row30328Orientation.signs 15 0x71b887658194918498a2a87265729172817271b082a072a065702170a860)) = box30328_21_gram420_run96 := by decide +kernel

private theorem box30328_21_gram420_run : box30328_21_gram419_left.bind (run row30328Orientation.signs 111 0x71b887658194918498a2a87265729172817271b082a072a065702170a86076508730a8b782b692a6a6b5867587657265807397a280a26572a072b0526052b071a05171b082a072a065708730a8b782b692a68675b275a1758765807380a26572a07260728752b052b271a051a6b071b082a072a0a8b782b68675a175876580736572a0726072b052b071a05171b072a0b275a17587656572b052b271b071a05171b072a02170a0b7a2b572b5a152b052b071b251a05121707120a2b572b5b1a571a5a1522170b2a6a2b572b571a5b0a5a152a6b765b7b2a6a6b5a2b5ba75) = box30328_21_gram420_run96 :=
  run_from_eq row30328Orientation.signs 32 79 0x71b887658194918498a2a87265729172817271b082a072a065702170a86076508730a8b782b692a6a6b5867587657265807397a280a26572a072b0526052b071a05171b082a072a065708730a8b782b692a68675b275a1758765807380a26572a07260728752b052b271a051a6b071b082a072a0a8b782b68675a175876580736572a0726072b052b071a05171b072a0b275a17587656572b052b271b071a05171b072a02170a0b7a2b572b5a152b052b071b251a05121707120a2b572b5b1a571a5a1522170b2a6a2b572b571a5b0a5a152a6b765b7b2a6a6b5a2b5ba75 box30328_21_gram420_run0_eq (run_from_eq row30328Orientation.signs 32 47 0x71b887658194918498a2a87265729172817271b082a072a065702170a86076508730a8b782b692a6a6b5867587657265807397a280a26572a072b0526052b071a05171b082a072a065708730a8b782b692a68675b275a1758765807380a26572a07260728752b052b271a051a6b071b082a072a0a8b782b68675a175876580736572a0726072b052b071a05171b072a0b275a17587656572b052b271b071 box30328_21_gram420_run32_eq (run_from_eq row30328Orientation.signs 32 15 0x71b887658194918498a2a87265729172817271b082a072a065702170a86076508730a8b782b692a6a6b5867587657265807397a280a26572a072b0526052b071a05171b082a072a065708730a8b782b692a68675b275a1758765807380a2 box30328_21_gram420_run64_eq (box30328_21_gram420_run96_eq)))

def box30328_21_gram420 : Tree 12 := .close 111 0x71b887658194918498a2a87265729172817271b082a072a065702170a86076508730a8b782b692a6a6b5867587657265807397a280a26572a072b0526052b071a05171b082a072a065708730a8b782b692a68675b275a1758765807380a26572a07260728752b052b271a051a6b071b082a072a0a8b782b68675a175876580736572a0726072b052b071a05171b072a0b275a17587656572b052b271b071a05171b072a02170a0b7a2b572b5a152b052b071b251a05121707120a2b572b5b1a571a5a1522170b2a6a2b572b571a5b0a5a152a6b765b7b2a6a6b5a2b5ba75
private theorem box30328_21_gram420_checked : box30328_21_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram419_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram420_run (by decide +kernel)

private def box30328_21_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram419_right.bind (run row30328Orientation.signs 5 0x71507120726550626570))).map Grid.toRows)
private def box30328_21_gram421_run0 : Option (Grid 12) := box30328_21_gram421_run0Rows.map Grid.ofRows
private theorem box30328_21_gram421_run0_eq : (box30328_21_gram419_right.bind (run row30328Orientation.signs 5 0x71507120726550626570)) = box30328_21_gram421_run0 := by decide +kernel

private theorem box30328_21_gram421_run : box30328_21_gram419_right.bind (run row30328Orientation.signs 5 0x71507120726550626570) = box30328_21_gram421_run0 :=
  box30328_21_gram421_run0_eq

def box30328_21_gram421 : Tree 12 := .close 5 0x71507120726550626570
private theorem box30328_21_gram421_checked : box30328_21_gram421.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram419_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram421_run (by decide +kernel)

def box30328_21_gram419 : Tree 12 := .split 0 0x0 5 7 (-104499330397779) box30328_21_gram420 box30328_21_gram421
private theorem box30328_21_gram419_checked : box30328_21_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram417_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram419_run box30328_21_gram419_left_eq box30328_21_gram419_right_eq box30328_21_gram420_checked box30328_21_gram421_checked

def box30328_21_gram417 : Tree 12 := .split 3 0x71a5a1522150 0 7 (47813236682661) box30328_21_gram418 box30328_21_gram419
private theorem box30328_21_gram417_checked : box30328_21_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram415_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram417_run box30328_21_gram417_left_eq box30328_21_gram417_right_eq box30328_21_gram418_checked box30328_21_gram419_checked

def box30328_21_gram415 : Tree 12 := .split 7 0x72b5605265b7b2a672a6a6b5ba75 0 5 (184989043624472) box30328_21_gram416 box30328_21_gram417
private theorem box30328_21_gram415_checked : box30328_21_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram414_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram415_run box30328_21_gram415_left_eq box30328_21_gram415_right_eq box30328_21_gram416_checked box30328_21_gram417_checked

private def box30328_21_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram414_right.bind (run row30328Orientation.signs 3 0x607550626570))).map Grid.toRows)
private def box30328_21_gram422_run0 : Option (Grid 12) := box30328_21_gram422_run0Rows.map Grid.ofRows
private theorem box30328_21_gram422_run0_eq : (box30328_21_gram414_right.bind (run row30328Orientation.signs 3 0x607550626570)) = box30328_21_gram422_run0 := by decide +kernel

private theorem box30328_21_gram422_run : box30328_21_gram414_right.bind (run row30328Orientation.signs 3 0x607550626570) = box30328_21_gram422_run0 :=
  box30328_21_gram422_run0_eq

def box30328_21_gram422 : Tree 12 := .close 3 0x607550626570
private theorem box30328_21_gram422_checked : box30328_21_gram422.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram414_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram422_run (by decide +kernel)

def box30328_21_gram414 : Tree 12 := .split 0 0x0 5 7 (-85203249883937) box30328_21_gram415 box30328_21_gram422
private theorem box30328_21_gram414_checked : box30328_21_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram413_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram414_run box30328_21_gram414_left_eq box30328_21_gram414_right_eq box30328_21_gram415_checked box30328_21_gram422_checked

private def box30328_21_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram413_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_21_gram423_run0 : Option (Grid 12) := box30328_21_gram423_run0Rows.map Grid.ofRows
private theorem box30328_21_gram423_run0_eq : (box30328_21_gram413_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_21_gram423_run0 := by decide +kernel

private theorem box30328_21_gram423_run : box30328_21_gram413_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_21_gram423_run0 :=
  box30328_21_gram423_run0_eq

private def box30328_21_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram423_run0 0 0 5 7 (-85203249883937) false).map Grid.toRows)
private def box30328_21_gram423_left : Option (Grid 12) := box30328_21_gram423_leftRows.map Grid.ofRows
private theorem box30328_21_gram423_left_eq : splitChild? row30328Orientation.signs box30328_21_gram423_run0 0 0 5 7 (-85203249883937) false = box30328_21_gram423_left := by decide +kernel

private def box30328_21_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram423_run0 0 0 5 7 (-85203249883937) true).map Grid.toRows)
private def box30328_21_gram423_right : Option (Grid 12) := box30328_21_gram423_rightRows.map Grid.ofRows
private theorem box30328_21_gram423_right_eq : splitChild? row30328Orientation.signs box30328_21_gram423_run0 0 0 5 7 (-85203249883937) true = box30328_21_gram423_right := by decide +kernel

private def box30328_21_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram423_left.bind (run row30328Orientation.signs 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_21_gram424_run0 : Option (Grid 12) := box30328_21_gram424_run0Rows.map Grid.ofRows
private theorem box30328_21_gram424_run0_eq : (box30328_21_gram423_left.bind (run row30328Orientation.signs 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75)) = box30328_21_gram424_run0 := by decide +kernel

private theorem box30328_21_gram424_run : box30328_21_gram423_left.bind (run row30328Orientation.signs 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75) = box30328_21_gram424_run0 :=
  box30328_21_gram424_run0_eq

private def box30328_21_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram424_run0 0 0 0 5 (184989043624472) false).map Grid.toRows)
private def box30328_21_gram424_left : Option (Grid 12) := box30328_21_gram424_leftRows.map Grid.ofRows
private theorem box30328_21_gram424_left_eq : splitChild? row30328Orientation.signs box30328_21_gram424_run0 0 0 0 5 (184989043624472) false = box30328_21_gram424_left := by decide +kernel

private def box30328_21_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram424_run0 0 0 0 5 (184989043624472) true).map Grid.toRows)
private def box30328_21_gram424_right : Option (Grid 12) := box30328_21_gram424_rightRows.map Grid.ofRows
private theorem box30328_21_gram424_right_eq : splitChild? row30328Orientation.signs box30328_21_gram424_run0 0 0 0 5 (184989043624472) true = box30328_21_gram424_right := by decide +kernel

private def box30328_21_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram424_left.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_21_gram425_run0 : Option (Grid 12) := box30328_21_gram425_run0Rows.map Grid.ofRows
private theorem box30328_21_gram425_run0_eq : (box30328_21_gram424_left.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_21_gram425_run0 := by decide +kernel

private theorem box30328_21_gram425_run : box30328_21_gram424_left.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_21_gram425_run0 :=
  box30328_21_gram425_run0_eq

private def box30328_21_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram425_run0 0 0 0 7 (93538505663265) false).map Grid.toRows)
private def box30328_21_gram425_left : Option (Grid 12) := box30328_21_gram425_leftRows.map Grid.ofRows
private theorem box30328_21_gram425_left_eq : splitChild? row30328Orientation.signs box30328_21_gram425_run0 0 0 0 7 (93538505663265) false = box30328_21_gram425_left := by decide +kernel

private def box30328_21_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram425_run0 0 0 0 7 (93538505663265) true).map Grid.toRows)
private def box30328_21_gram425_right : Option (Grid 12) := box30328_21_gram425_rightRows.map Grid.ofRows
private theorem box30328_21_gram425_right_eq : splitChild? row30328Orientation.signs box30328_21_gram425_run0 0 0 0 7 (93538505663265) true = box30328_21_gram425_right := by decide +kernel

private theorem box30328_21_gram426_run : box30328_21_gram425_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram425_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram425_left

private def box30328_21_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram425_left 0 0 5 7 (-104499330397779) false).map Grid.toRows)
private def box30328_21_gram426_left : Option (Grid 12) := box30328_21_gram426_leftRows.map Grid.ofRows
private theorem box30328_21_gram426_left_eq : splitChild? row30328Orientation.signs box30328_21_gram425_left 0 0 5 7 (-104499330397779) false = box30328_21_gram426_left := by decide +kernel

private def box30328_21_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram425_left 0 0 5 7 (-104499330397779) true).map Grid.toRows)
private def box30328_21_gram426_right : Option (Grid 12) := box30328_21_gram426_rightRows.map Grid.ofRows
private theorem box30328_21_gram426_right_eq : splitChild? row30328Orientation.signs box30328_21_gram425_left 0 0 5 7 (-104499330397779) true = box30328_21_gram426_right := by decide +kernel

private def box30328_21_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram426_left.bind (run row30328Orientation.signs 32 0x80738752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052a05182a072a0b0a782b6a2b58675b275a17580a26572a05171b072a08230a120a0b7b0a782b6b2a6a2b572b5b1a571a586758073b052a0513270a1207120a8b7a6b765b7a0b7b2a687b5a6b5a2b572b5ba75))).map Grid.toRows)
private def box30328_21_gram427_run0 : Option (Grid 12) := box30328_21_gram427_run0Rows.map Grid.ofRows
private theorem box30328_21_gram427_run0_eq : (box30328_21_gram426_left.bind (run row30328Orientation.signs 32 0x80738752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052a05182a072a0b0a782b6a2b58675b275a17580a26572a05171b072a08230a120a0b7b0a782b6b2a6a2b572b5b1a571a586758073b052a0513270a1207120a8b7a6b765b7a0b7b2a687b5a6b5a2b572b5ba75)) = box30328_21_gram427_run0 := by decide +kernel

private def box30328_21_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram427_run0.bind (run row30328Orientation.signs 26 0x80738752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052a05182a072a0b0a782b6a2b58675b275a175))).map Grid.toRows)
private def box30328_21_gram427_run32 : Option (Grid 12) := box30328_21_gram427_run32Rows.map Grid.ofRows
private theorem box30328_21_gram427_run32_eq : (box30328_21_gram427_run0.bind (run row30328Orientation.signs 26 0x80738752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052a05182a072a0b0a782b6a2b58675b275a175)) = box30328_21_gram427_run32 := by decide +kernel

private theorem box30328_21_gram427_run : box30328_21_gram426_left.bind (run row30328Orientation.signs 58 0x80738752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052a05182a072a0b0a782b6a2b58675b275a17580a26572a05171b072a08230a120a0b7b0a782b6b2a6a2b572b5b1a571a586758073b052a0513270a1207120a8b7a6b765b7a0b7b2a687b5a6b5a2b572b5ba75) = box30328_21_gram427_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x80738752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052a05182a072a0b0a782b6a2b58675b275a17580a26572a05171b072a08230a120a0b7b0a782b6b2a6a2b572b5b1a571a586758073b052a0513270a1207120a8b7a6b765b7a0b7b2a687b5a6b5a2b572b5ba75 box30328_21_gram427_run0_eq (box30328_21_gram427_run32_eq)

def box30328_21_gram427 : Tree 12 := .close 58 0x80738752805282a072a08730a8b7a0b782b680b6867587658073657260728752b052a05182a072a0b0a782b6a2b58675b275a17580a26572a05171b072a08230a120a0b7b0a782b6b2a6a2b572b5b1a571a586758073b052a0513270a1207120a8b7a6b765b7a0b7b2a687b5a6b5a2b572b5ba75
private theorem box30328_21_gram427_checked : box30328_21_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram426_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram427_run (by decide +kernel)

private def box30328_21_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram426_right.bind (run row30328Orientation.signs 9 0x7520721072a671a57265a165506261526570))).map Grid.toRows)
private def box30328_21_gram428_run0 : Option (Grid 12) := box30328_21_gram428_run0Rows.map Grid.ofRows
private theorem box30328_21_gram428_run0_eq : (box30328_21_gram426_right.bind (run row30328Orientation.signs 9 0x7520721072a671a57265a165506261526570)) = box30328_21_gram428_run0 := by decide +kernel

private theorem box30328_21_gram428_run : box30328_21_gram426_right.bind (run row30328Orientation.signs 9 0x7520721072a671a57265a165506261526570) = box30328_21_gram428_run0 :=
  box30328_21_gram428_run0_eq

def box30328_21_gram428 : Tree 12 := .close 9 0x7520721072a671a57265a165506261526570
private theorem box30328_21_gram428_checked : box30328_21_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram426_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram428_run (by decide +kernel)

def box30328_21_gram426 : Tree 12 := .split 0 0x0 5 7 (-104499330397779) box30328_21_gram427 box30328_21_gram428
private theorem box30328_21_gram426_checked : box30328_21_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram425_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram426_run box30328_21_gram426_left_eq box30328_21_gram426_right_eq box30328_21_gram427_checked box30328_21_gram428_checked

private def box30328_21_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram425_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073))).map Grid.toRows)
private def box30328_21_gram429_run0 : Option (Grid 12) := box30328_21_gram429_run0Rows.map Grid.ofRows
private theorem box30328_21_gram429_run0_eq : (box30328_21_gram425_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073)) = box30328_21_gram429_run0 := by decide +kernel

private theorem box30328_21_gram429_run : box30328_21_gram425_right.bind (run row30328Orientation.signs 6 0x8230327072a0b0a7a0738073) = box30328_21_gram429_run0 :=
  box30328_21_gram429_run0_eq

private def box30328_21_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram429_run0 0 0 5 7 (-104499330397779) false).map Grid.toRows)
private def box30328_21_gram429_left : Option (Grid 12) := box30328_21_gram429_leftRows.map Grid.ofRows
private theorem box30328_21_gram429_left_eq : splitChild? row30328Orientation.signs box30328_21_gram429_run0 0 0 5 7 (-104499330397779) false = box30328_21_gram429_left := by decide +kernel

private def box30328_21_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram429_run0 0 0 5 7 (-104499330397779) true).map Grid.toRows)
private def box30328_21_gram429_right : Option (Grid 12) := box30328_21_gram429_rightRows.map Grid.ofRows
private theorem box30328_21_gram429_right_eq : splitChild? row30328Orientation.signs box30328_21_gram429_run0 0 0 5 7 (-104499330397779) true = box30328_21_gram429_right := by decide +kernel

private def box30328_21_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram429_left.bind (run row30328Orientation.signs 32 0x63b8b387b37676b57685867587658670637087307630652063b8b37686736073805282a063b8a8b782b6b376a2b5867563a2a07272a063708730b2a6a2b580736372a0728052605282a0a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675))).map Grid.toRows)
private def box30328_21_gram430_run0 : Option (Grid 12) := box30328_21_gram430_run0Rows.map Grid.ofRows
private theorem box30328_21_gram430_run0_eq : (box30328_21_gram429_left.bind (run row30328Orientation.signs 32 0x63b8b387b37676b57685867587658670637087307630652063b8b37686736073805282a063b8a8b782b6b376a2b5867563a2a07272a063708730b2a6a2b580736372a0728052605282a0a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675)) = box30328_21_gram430_run0 := by decide +kernel

private def box30328_21_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram430_run0.bind (run row30328Orientation.signs 19 0x63b8b387b37676b57685867587658670637087307630652063b8b37686736073805282a063b8))).map Grid.toRows)
private def box30328_21_gram430_run32 : Option (Grid 12) := box30328_21_gram430_run32Rows.map Grid.ofRows
private theorem box30328_21_gram430_run32_eq : (box30328_21_gram430_run0.bind (run row30328Orientation.signs 19 0x63b8b387b37676b57685867587658670637087307630652063b8b37686736073805282a063b8)) = box30328_21_gram430_run32 := by decide +kernel

private theorem box30328_21_gram430_run : box30328_21_gram429_left.bind (run row30328Orientation.signs 51 0x63b8b387b37676b57685867587658670637087307630652063b8b37686736073805282a063b8a8b782b6b376a2b5867563a2a07272a063708730b2a6a2b580736372a0728052605282a0a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675) = box30328_21_gram430_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x63b8b387b37676b57685867587658670637087307630652063b8b37686736073805282a063b8a8b782b6b376a2b5867563a2a07272a063708730b2a6a2b580736372a0728052605282a0a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675 box30328_21_gram430_run0_eq (box30328_21_gram430_run32_eq)

def box30328_21_gram430 : Tree 12 := .close 51 0x63b8b387b37676b57685867587658670637087307630652063b8b37686736073805282a063b8a8b782b6b376a2b5867563a2a07272a063708730b2a6a2b580736372a0728052605282a0a8b7a6b765b7b3a782b6b2a6a8b587b5a6b5a2b572b5a0b5ba758675
private theorem box30328_21_gram430_checked : box30328_21_gram430.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram429_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram430_run (by decide +kernel)

private def box30328_21_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram429_right.bind (run row30328Orientation.signs 17 0x87608650873080b68073b052605265b765a7b0a7b2a6a07687b5a6b5ba7586758765))).map Grid.toRows)
private def box30328_21_gram431_run0 : Option (Grid 12) := box30328_21_gram431_run0Rows.map Grid.ofRows
private theorem box30328_21_gram431_run0_eq : (box30328_21_gram429_right.bind (run row30328Orientation.signs 17 0x87608650873080b68073b052605265b765a7b0a7b2a6a07687b5a6b5ba7586758765)) = box30328_21_gram431_run0 := by decide +kernel

private theorem box30328_21_gram431_run : box30328_21_gram429_right.bind (run row30328Orientation.signs 17 0x87608650873080b68073b052605265b765a7b0a7b2a6a07687b5a6b5ba7586758765) = box30328_21_gram431_run0 :=
  box30328_21_gram431_run0_eq

def box30328_21_gram431 : Tree 12 := .close 17 0x87608650873080b68073b052605265b765a7b0a7b2a6a07687b5a6b5ba7586758765
private theorem box30328_21_gram431_checked : box30328_21_gram431.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram429_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram431_run (by decide +kernel)

def box30328_21_gram429 : Tree 12 := .split 6 0x8230327072a0b0a7a0738073 5 7 (-104499330397779) box30328_21_gram430 box30328_21_gram431
private theorem box30328_21_gram429_checked : box30328_21_gram429.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram425_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram429_run box30328_21_gram429_left_eq box30328_21_gram429_right_eq box30328_21_gram430_checked box30328_21_gram431_checked

def box30328_21_gram425 : Tree 12 := .split 3 0xb05260522150 0 7 (93538505663265) box30328_21_gram426 box30328_21_gram429
private theorem box30328_21_gram425_checked : box30328_21_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram424_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram425_run box30328_21_gram425_left_eq box30328_21_gram425_right_eq box30328_21_gram426_checked box30328_21_gram429_checked

private def box30328_21_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram424_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_21_gram432_run0 : Option (Grid 12) := box30328_21_gram432_run0Rows.map Grid.ofRows
private theorem box30328_21_gram432_run0_eq : (box30328_21_gram424_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_21_gram432_run0 := by decide +kernel

private theorem box30328_21_gram432_run : box30328_21_gram424_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_21_gram432_run0 :=
  box30328_21_gram432_run0_eq

private def box30328_21_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram432_run0 0 0 0 7 (93538505663265) false).map Grid.toRows)
private def box30328_21_gram432_left : Option (Grid 12) := box30328_21_gram432_leftRows.map Grid.ofRows
private theorem box30328_21_gram432_left_eq : splitChild? row30328Orientation.signs box30328_21_gram432_run0 0 0 0 7 (93538505663265) false = box30328_21_gram432_left := by decide +kernel

private def box30328_21_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram432_run0 0 0 0 7 (93538505663265) true).map Grid.toRows)
private def box30328_21_gram432_right : Option (Grid 12) := box30328_21_gram432_rightRows.map Grid.ofRows
private theorem box30328_21_gram432_right_eq : splitChild? row30328Orientation.signs box30328_21_gram432_run0 0 0 0 7 (93538505663265) true = box30328_21_gram432_right := by decide +kernel

private theorem box30328_21_gram433_run : box30328_21_gram432_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram432_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram432_left

private def box30328_21_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram432_left 0 0 5 7 (-104499330397779) false).map Grid.toRows)
private def box30328_21_gram433_left : Option (Grid 12) := box30328_21_gram433_leftRows.map Grid.ofRows
private theorem box30328_21_gram433_left_eq : splitChild? row30328Orientation.signs box30328_21_gram432_left 0 0 5 7 (-104499330397779) false = box30328_21_gram433_left := by decide +kernel

private def box30328_21_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram432_left 0 0 5 7 (-104499330397779) true).map Grid.toRows)
private def box30328_21_gram433_right : Option (Grid 12) := box30328_21_gram433_rightRows.map Grid.ofRows
private theorem box30328_21_gram433_right_eq : splitChild? row30328Orientation.signs box30328_21_gram432_left 0 0 5 7 (-104499330397779) true = box30328_21_gram433_right := by decide +kernel

private def box30328_21_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram433_left.bind (run row30328Orientation.signs 8 0xb1a5a152a2b5605265b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_21_gram434_run0 : Option (Grid 12) := box30328_21_gram434_run0Rows.map Grid.ofRows
private theorem box30328_21_gram434_run0_eq : (box30328_21_gram433_left.bind (run row30328Orientation.signs 8 0xb1a5a152a2b5605265b7b3a7b2a6ba75)) = box30328_21_gram434_run0 := by decide +kernel

private theorem box30328_21_gram434_run : box30328_21_gram433_left.bind (run row30328Orientation.signs 8 0xb1a5a152a2b5605265b7b3a7b2a6ba75) = box30328_21_gram434_run0 :=
  box30328_21_gram434_run0_eq

private def box30328_21_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram434_run0 0 0 0 5 (196420360869623) false).map Grid.toRows)
private def box30328_21_gram434_left : Option (Grid 12) := box30328_21_gram434_leftRows.map Grid.ofRows
private theorem box30328_21_gram434_left_eq : splitChild? row30328Orientation.signs box30328_21_gram434_run0 0 0 0 5 (196420360869623) false = box30328_21_gram434_left := by decide +kernel

private def box30328_21_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram434_run0 0 0 0 5 (196420360869623) true).map Grid.toRows)
private def box30328_21_gram434_right : Option (Grid 12) := box30328_21_gram434_rightRows.map Grid.ofRows
private theorem box30328_21_gram434_right_eq : splitChild? row30328Orientation.signs box30328_21_gram434_run0 0 0 0 5 (196420360869623) true = box30328_21_gram434_right := by decide +kernel

private def box30328_21_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram434_left.bind (run row30328Orientation.signs 32 0x65b775b676b57685867587658730652060736072805282a072a063b88073a0516370b310a8b782b68675a1758765657263723172a0726072b052b271b071b05132707120721072b5b1a571a5a152b2512150))).map Grid.toRows)
private def box30328_21_gram435_run0 : Option (Grid 12) := box30328_21_gram435_run0Rows.map Grid.ofRows
private theorem box30328_21_gram435_run0_eq : (box30328_21_gram434_left.bind (run row30328Orientation.signs 32 0x65b775b676b57685867587658730652060736072805282a072a063b88073a0516370b310a8b782b68675a1758765657263723172a0726072b052b271b071b05132707120721072b5b1a571a5a152b2512150)) = box30328_21_gram435_run0 := by decide +kernel

private def box30328_21_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram435_run0.bind (run row30328Orientation.signs 9 0x65b775b676b5768586758765873065206073))).map Grid.toRows)
private def box30328_21_gram435_run32 : Option (Grid 12) := box30328_21_gram435_run32Rows.map Grid.ofRows
private theorem box30328_21_gram435_run32_eq : (box30328_21_gram435_run0.bind (run row30328Orientation.signs 9 0x65b775b676b5768586758765873065206073)) = box30328_21_gram435_run32 := by decide +kernel

private theorem box30328_21_gram435_run : box30328_21_gram434_left.bind (run row30328Orientation.signs 41 0x65b775b676b57685867587658730652060736072805282a072a063b88073a0516370b310a8b782b68675a1758765657263723172a0726072b052b271b071b05132707120721072b5b1a571a5a152b2512150) = box30328_21_gram435_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x65b775b676b57685867587658730652060736072805282a072a063b88073a0516370b310a8b782b68675a1758765657263723172a0726072b052b271b071b05132707120721072b5b1a571a5a152b2512150 box30328_21_gram435_run0_eq (box30328_21_gram435_run32_eq)

def box30328_21_gram435 : Tree 12 := .close 41 0x65b775b676b57685867587658730652060736072805282a072a063b88073a0516370b310a8b782b68675a1758765657263723172a0726072b052b271b071b05132707120721072b5b1a571a5a152b2512150
private theorem box30328_21_gram435_checked : box30328_21_gram435.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram434_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram435_run (by decide +kernel)

private def box30328_21_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram434_right.bind (run row30328Orientation.signs 32 0x5280852082b686738073805282a0637063b8a8b782b6b3768765867380736052637087306520876560738052605282a0652063b8a8b782b6b376867380736073637063b8b3768765867360526370652063b8b3768765867360526370652063b8b376867587656052a0516370652063a26372a152a052605232706520721072b571a56052b25121506520))).map Grid.toRows)
private def box30328_21_gram436_run0 : Option (Grid 12) := box30328_21_gram436_run0Rows.map Grid.ofRows
private theorem box30328_21_gram436_run0_eq : (box30328_21_gram434_right.bind (run row30328Orientation.signs 32 0x5280852082b686738073805282a0637063b8a8b782b6b3768765867380736052637087306520876560738052605282a0652063b8a8b782b6b376867380736073637063b8b3768765867360526370652063b8b3768765867360526370652063b8b376867587656052a0516370652063a26372a152a052605232706520721072b571a56052b25121506520)) = box30328_21_gram436_run0 := by decide +kernel

private def box30328_21_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram436_run0.bind (run row30328Orientation.signs 32 0x5280852082b686738073805282a0637063b8a8b782b6b3768765867380736052637087306520876560738052605282a0652063b8a8b782b6b376867380736073637063b8b37687658673))).map Grid.toRows)
private def box30328_21_gram436_run32 : Option (Grid 12) := box30328_21_gram436_run32Rows.map Grid.ofRows
private theorem box30328_21_gram436_run32_eq : (box30328_21_gram436_run0.bind (run row30328Orientation.signs 32 0x5280852082b686738073805282a0637063b8a8b782b6b3768765867380736052637087306520876560738052605282a0652063b8a8b782b6b376867380736073637063b8b37687658673)) = box30328_21_gram436_run32 := by decide +kernel

private def box30328_21_gram436_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram436_run32.bind (run row30328Orientation.signs 5 0x5280852082b686738073))).map Grid.toRows)
private def box30328_21_gram436_run64 : Option (Grid 12) := box30328_21_gram436_run64Rows.map Grid.ofRows
private theorem box30328_21_gram436_run64_eq : (box30328_21_gram436_run32.bind (run row30328Orientation.signs 5 0x5280852082b686738073)) = box30328_21_gram436_run64 := by decide +kernel

private theorem box30328_21_gram436_run : box30328_21_gram434_right.bind (run row30328Orientation.signs 69 0x5280852082b686738073805282a0637063b8a8b782b6b3768765867380736052637087306520876560738052605282a0652063b8a8b782b6b376867380736073637063b8b3768765867360526370652063b8b3768765867360526370652063b8b376867587656052a0516370652063a26372a152a052605232706520721072b571a56052b25121506520) = box30328_21_gram436_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x5280852082b686738073805282a0637063b8a8b782b6b3768765867380736052637087306520876560738052605282a0652063b8a8b782b6b376867380736073637063b8b3768765867360526370652063b8b3768765867360526370652063b8b376867587656052a0516370652063a26372a152a052605232706520721072b571a56052b25121506520 box30328_21_gram436_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x5280852082b686738073805282a0637063b8a8b782b6b3768765867380736052637087306520876560738052605282a0652063b8a8b782b6b376867380736073637063b8b37687658673 box30328_21_gram436_run32_eq (box30328_21_gram436_run64_eq))

def box30328_21_gram436 : Tree 12 := .close 69 0x5280852082b686738073805282a0637063b8a8b782b6b3768765867380736052637087306520876560738052605282a0652063b8a8b782b6b376867380736073637063b8b3768765867360526370652063b8b3768765867360526370652063b8b376867587656052a0516370652063a26372a152a052605232706520721072b571a56052b25121506520
private theorem box30328_21_gram436_checked : box30328_21_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram434_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram436_run (by decide +kernel)

def box30328_21_gram434 : Tree 12 := .split 8 0xb1a5a152a2b5605265b7b3a7b2a6ba75 0 5 (196420360869623) box30328_21_gram435 box30328_21_gram436
private theorem box30328_21_gram434_checked : box30328_21_gram434.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram433_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram434_run box30328_21_gram434_left_eq box30328_21_gram434_right_eq box30328_21_gram435_checked box30328_21_gram436_checked

private def box30328_21_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram433_right.bind (run row30328Orientation.signs 27 0x708670838073805282a07680867087608730a8b78073805282a08760a8b782b6a076a6b5867580736052a2b5876565b765a7b2a6ba75))).map Grid.toRows)
private def box30328_21_gram437_run0 : Option (Grid 12) := box30328_21_gram437_run0Rows.map Grid.ofRows
private theorem box30328_21_gram437_run0_eq : (box30328_21_gram433_right.bind (run row30328Orientation.signs 27 0x708670838073805282a07680867087608730a8b78073805282a08760a8b782b6a076a6b5867580736052a2b5876565b765a7b2a6ba75)) = box30328_21_gram437_run0 := by decide +kernel

private theorem box30328_21_gram437_run : box30328_21_gram433_right.bind (run row30328Orientation.signs 27 0x708670838073805282a07680867087608730a8b78073805282a08760a8b782b6a076a6b5867580736052a2b5876565b765a7b2a6ba75) = box30328_21_gram437_run0 :=
  box30328_21_gram437_run0_eq

def box30328_21_gram437 : Tree 12 := .close 27 0x708670838073805282a07680867087608730a8b78073805282a08760a8b782b6a076a6b5867580736052a2b5876565b765a7b2a6ba75
private theorem box30328_21_gram437_checked : box30328_21_gram437.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram433_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram437_run (by decide +kernel)

def box30328_21_gram433 : Tree 12 := .split 0 0x0 5 7 (-104499330397779) box30328_21_gram434 box30328_21_gram437
private theorem box30328_21_gram433_checked : box30328_21_gram433.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram432_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram433_run box30328_21_gram433_left_eq box30328_21_gram433_right_eq box30328_21_gram434_checked box30328_21_gram437_checked

private def box30328_21_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram432_right.bind (run row30328Orientation.signs 2 0x72a0a073))).map Grid.toRows)
private def box30328_21_gram438_run0 : Option (Grid 12) := box30328_21_gram438_run0Rows.map Grid.ofRows
private theorem box30328_21_gram438_run0_eq : (box30328_21_gram432_right.bind (run row30328Orientation.signs 2 0x72a0a073)) = box30328_21_gram438_run0 := by decide +kernel

private theorem box30328_21_gram438_run : box30328_21_gram432_right.bind (run row30328Orientation.signs 2 0x72a0a073) = box30328_21_gram438_run0 :=
  box30328_21_gram438_run0_eq

private def box30328_21_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram438_run0 0 0 5 7 (-104499330397779) false).map Grid.toRows)
private def box30328_21_gram438_left : Option (Grid 12) := box30328_21_gram438_leftRows.map Grid.ofRows
private theorem box30328_21_gram438_left_eq : splitChild? row30328Orientation.signs box30328_21_gram438_run0 0 0 5 7 (-104499330397779) false = box30328_21_gram438_left := by decide +kernel

private def box30328_21_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram438_run0 0 0 5 7 (-104499330397779) true).map Grid.toRows)
private def box30328_21_gram438_right : Option (Grid 12) := box30328_21_gram438_rightRows.map Grid.ofRows
private theorem box30328_21_gram438_right_eq : splitChild? row30328Orientation.signs box30328_21_gram438_run0 0 0 5 7 (-104499330397779) true = box30328_21_gram438_right := by decide +kernel

private def box30328_21_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram438_left.bind (run row30328Orientation.signs 32 0x87638752873282a06370327072608730763063b8a8b782b680b6b3768675b2656073b0626052652063b8b3768673607363b8b3766370807363a26372605272a0327065b7b3a787b5a2b572b5a0b5b0a5ba758675))).map Grid.toRows)
private def box30328_21_gram439_run0 : Option (Grid 12) := box30328_21_gram439_run0Rows.map Grid.ofRows
private theorem box30328_21_gram439_run0_eq : (box30328_21_gram438_left.bind (run row30328Orientation.signs 32 0x87638752873282a06370327072608730763063b8a8b782b680b6b3768675b2656073b0626052652063b8b3768673607363b8b3766370807363a26372605272a0327065b7b3a787b5a2b572b5a0b5b0a5ba758675)) = box30328_21_gram439_run0 := by decide +kernel

private def box30328_21_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram439_run0.bind (run row30328Orientation.signs 10 0x87638752873282a06370327072608730763063b8))).map Grid.toRows)
private def box30328_21_gram439_run32 : Option (Grid 12) := box30328_21_gram439_run32Rows.map Grid.ofRows
private theorem box30328_21_gram439_run32_eq : (box30328_21_gram439_run0.bind (run row30328Orientation.signs 10 0x87638752873282a06370327072608730763063b8)) = box30328_21_gram439_run32 := by decide +kernel

private theorem box30328_21_gram439_run : box30328_21_gram438_left.bind (run row30328Orientation.signs 42 0x87638752873282a06370327072608730763063b8a8b782b680b6b3768675b2656073b0626052652063b8b3768673607363b8b3766370807363a26372605272a0327065b7b3a787b5a2b572b5a0b5b0a5ba758675) = box30328_21_gram439_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x87638752873282a06370327072608730763063b8a8b782b680b6b3768675b2656073b0626052652063b8b3768673607363b8b3766370807363a26372605272a0327065b7b3a787b5a2b572b5a0b5b0a5ba758675 box30328_21_gram439_run0_eq (box30328_21_gram439_run32_eq)

def box30328_21_gram439 : Tree 12 := .close 42 0x87638752873282a06370327072608730763063b8a8b782b680b6b3768675b2656073b0626052652063b8b3768673607363b8b3766370807363a26372605272a0327065b7b3a787b5a2b572b5a0b5b0a5ba758675
private theorem box30328_21_gram439_checked : box30328_21_gram439.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram438_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram439_run (by decide +kernel)

private def box30328_21_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram438_right.bind (run row30328Orientation.signs 20 0x60b8b0a770838073b052805282a0876082b6b2a6a076a6b5867580736052a8b765b765a787b5ba75))).map Grid.toRows)
private def box30328_21_gram440_run0 : Option (Grid 12) := box30328_21_gram440_run0Rows.map Grid.ofRows
private theorem box30328_21_gram440_run0_eq : (box30328_21_gram438_right.bind (run row30328Orientation.signs 20 0x60b8b0a770838073b052805282a0876082b6b2a6a076a6b5867580736052a8b765b765a787b5ba75)) = box30328_21_gram440_run0 := by decide +kernel

private theorem box30328_21_gram440_run : box30328_21_gram438_right.bind (run row30328Orientation.signs 20 0x60b8b0a770838073b052805282a0876082b6b2a6a076a6b5867580736052a8b765b765a787b5ba75) = box30328_21_gram440_run0 :=
  box30328_21_gram440_run0_eq

def box30328_21_gram440 : Tree 12 := .close 20 0x60b8b0a770838073b052805282a0876082b6b2a6a076a6b5867580736052a8b765b765a787b5ba75
private theorem box30328_21_gram440_checked : box30328_21_gram440.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram438_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram440_run (by decide +kernel)

def box30328_21_gram438 : Tree 12 := .split 2 0x72a0a073 5 7 (-104499330397779) box30328_21_gram439 box30328_21_gram440
private theorem box30328_21_gram438_checked : box30328_21_gram438.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram432_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram438_run box30328_21_gram438_left_eq box30328_21_gram438_right_eq box30328_21_gram439_checked box30328_21_gram440_checked

def box30328_21_gram432 : Tree 12 := .split 1 0x2150 0 7 (93538505663265) box30328_21_gram433 box30328_21_gram438
private theorem box30328_21_gram432_checked : box30328_21_gram432.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram424_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram432_run box30328_21_gram432_left_eq box30328_21_gram432_right_eq box30328_21_gram433_checked box30328_21_gram438_checked

def box30328_21_gram424 : Tree 12 := .split 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75 0 5 (184989043624472) box30328_21_gram425 box30328_21_gram432
private theorem box30328_21_gram424_checked : box30328_21_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram423_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram424_run box30328_21_gram424_left_eq box30328_21_gram424_right_eq box30328_21_gram425_checked box30328_21_gram432_checked

private def box30328_21_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram423_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_21_gram441_run0 : Option (Grid 12) := box30328_21_gram441_run0Rows.map Grid.ofRows
private theorem box30328_21_gram441_run0_eq : (box30328_21_gram423_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_21_gram441_run0 := by decide +kernel

private theorem box30328_21_gram441_run : box30328_21_gram423_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_21_gram441_run0 :=
  box30328_21_gram441_run0_eq

def box30328_21_gram441 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_21_gram441_checked : box30328_21_gram441.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram423_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram441_run (by decide +kernel)

def box30328_21_gram423 : Tree 12 := .split 1 0xa073 5 7 (-85203249883937) box30328_21_gram424 box30328_21_gram441
private theorem box30328_21_gram423_checked : box30328_21_gram423.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram413_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram423_run box30328_21_gram423_left_eq box30328_21_gram423_right_eq box30328_21_gram424_checked box30328_21_gram441_checked

def box30328_21_gram413 : Tree 12 := .split 2 0xa0526052 0 7 (70675871172963) box30328_21_gram414 box30328_21_gram423
private theorem box30328_21_gram413_checked : box30328_21_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram403_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram413_run box30328_21_gram413_left_eq box30328_21_gram413_right_eq box30328_21_gram414_checked box30328_21_gram423_checked

def box30328_21_gram403 : Tree 12 := .split 2 0x65b765a7 0 5 (162126409134170) box30328_21_gram404 box30328_21_gram413
theorem box30328_21_gram403_checked : box30328_21_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram143_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram403_run box30328_21_gram403_left_eq box30328_21_gram403_right_eq box30328_21_gram404_checked box30328_21_gram413_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
