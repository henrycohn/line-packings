module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box11.Bounds

/-! # Gram checks for row 19921 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram0_right.bind (run row19921Orientation.signs 10 0x6052423150212130321021532130321021533210))).map Grid.toRows)
private def box19921_11_gram28_run0 : Option (Grid 12) := box19921_11_gram28_run0Rows.map Grid.ofRows
private theorem box19921_11_gram28_run0_eq : (box19921_11_gram0_right.bind (run row19921Orientation.signs 10 0x6052423150212130321021532130321021533210)) = box19921_11_gram28_run0 := by decide +kernel

private theorem box19921_11_gram28_run : box19921_11_gram0_right.bind (run row19921Orientation.signs 10 0x6052423150212130321021532130321021533210) = box19921_11_gram28_run0 :=
  box19921_11_gram28_run0_eq

private def box19921_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram28_run0 0 0 1 11 (159801660432115) false).map Grid.toRows)
private def box19921_11_gram28_left : Option (Grid 12) := box19921_11_gram28_leftRows.map Grid.ofRows
private theorem box19921_11_gram28_left_eq : splitChild? row19921Orientation.signs box19921_11_gram28_run0 0 0 1 11 (159801660432115) false = box19921_11_gram28_left := by decide +kernel

private def box19921_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram28_run0 0 0 1 11 (159801660432115) true).map Grid.toRows)
private def box19921_11_gram28_right : Option (Grid 12) := box19921_11_gram28_rightRows.map Grid.ofRows
private theorem box19921_11_gram28_right_eq : splitChild? row19921Orientation.signs box19921_11_gram28_run0 0 0 1 11 (159801660432115) true = box19921_11_gram28_right := by decide +kernel

private theorem box19921_11_gram29_run : box19921_11_gram28_left.bind (run row19921Orientation.signs 0 0x0) = box19921_11_gram28_left :=
  run_from_zero row19921Orientation.signs 0 box19921_11_gram28_left

private def box19921_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram28_left 0 0 3 11 (-86148966538073) false).map Grid.toRows)
private def box19921_11_gram29_left : Option (Grid 12) := box19921_11_gram29_leftRows.map Grid.ofRows
private theorem box19921_11_gram29_left_eq : splitChild? row19921Orientation.signs box19921_11_gram28_left 0 0 3 11 (-86148966538073) false = box19921_11_gram29_left := by decide +kernel

private def box19921_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram28_left 0 0 3 11 (-86148966538073) true).map Grid.toRows)
private def box19921_11_gram29_right : Option (Grid 12) := box19921_11_gram29_rightRows.map Grid.ofRows
private theorem box19921_11_gram29_right_eq : splitChild? row19921Orientation.signs box19921_11_gram28_left 0 0 3 11 (-86148966538073) true = box19921_11_gram29_right := by decide +kernel

private def box19921_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram29_left.bind (run row19921Orientation.signs 7 0x63a8b3a7a3b7b3a7a3b7b3a7a3b7))).map Grid.toRows)
private def box19921_11_gram30_run0 : Option (Grid 12) := box19921_11_gram30_run0Rows.map Grid.ofRows
private theorem box19921_11_gram30_run0_eq : (box19921_11_gram29_left.bind (run row19921Orientation.signs 7 0x63a8b3a7a3b7b3a7a3b7b3a7a3b7)) = box19921_11_gram30_run0 := by decide +kernel

private theorem box19921_11_gram30_run : box19921_11_gram29_left.bind (run row19921Orientation.signs 7 0x63a8b3a7a3b7b3a7a3b7b3a7a3b7) = box19921_11_gram30_run0 :=
  box19921_11_gram30_run0_eq

private def box19921_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram30_run0 0 0 1 11 (137417378760945) false).map Grid.toRows)
private def box19921_11_gram30_left : Option (Grid 12) := box19921_11_gram30_leftRows.map Grid.ofRows
private theorem box19921_11_gram30_left_eq : splitChild? row19921Orientation.signs box19921_11_gram30_run0 0 0 1 11 (137417378760945) false = box19921_11_gram30_left := by decide +kernel

private def box19921_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram30_run0 0 0 1 11 (137417378760945) true).map Grid.toRows)
private def box19921_11_gram30_right : Option (Grid 12) := box19921_11_gram30_rightRows.map Grid.ofRows
private theorem box19921_11_gram30_right_eq : splitChild? row19921Orientation.signs box19921_11_gram30_run0 0 0 1 11 (137417378760945) true = box19921_11_gram30_right := by decide +kernel

private theorem box19921_11_gram31_run : box19921_11_gram30_left.bind (run row19921Orientation.signs 0 0x0) = box19921_11_gram30_left :=
  run_from_zero row19921Orientation.signs 0 box19921_11_gram30_left

private def box19921_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram30_left 0 0 1 11 (126225237925360) false).map Grid.toRows)
private def box19921_11_gram31_left : Option (Grid 12) := box19921_11_gram31_leftRows.map Grid.ofRows
private theorem box19921_11_gram31_left_eq : splitChild? row19921Orientation.signs box19921_11_gram30_left 0 0 1 11 (126225237925360) false = box19921_11_gram31_left := by decide +kernel

private def box19921_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram30_left 0 0 1 11 (126225237925360) true).map Grid.toRows)
private def box19921_11_gram31_right : Option (Grid 12) := box19921_11_gram31_rightRows.map Grid.ofRows
private theorem box19921_11_gram31_right_eq : splitChild? row19921Orientation.signs box19921_11_gram30_left 0 0 1 11 (126225237925360) true = box19921_11_gram31_right := by decide +kernel

private def box19921_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram31_left.bind (run row19921Orientation.signs 17 0x61a4215360b164b021306120321061a4b4a164b0a1b32153605253b150b1b051b031))).map Grid.toRows)
private def box19921_11_gram32_run0 : Option (Grid 12) := box19921_11_gram32_run0Rows.map Grid.ofRows
private theorem box19921_11_gram32_run0_eq : (box19921_11_gram31_left.bind (run row19921Orientation.signs 17 0x61a4215360b164b021306120321061a4b4a164b0a1b32153605253b150b1b051b031)) = box19921_11_gram32_run0 := by decide +kernel

private theorem box19921_11_gram32_run : box19921_11_gram31_left.bind (run row19921Orientation.signs 17 0x61a4215360b164b021306120321061a4b4a164b0a1b32153605253b150b1b051b031) = box19921_11_gram32_run0 :=
  box19921_11_gram32_run0_eq

private def box19921_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram32_run0 0 0 3 11 (-95515725522344) false).map Grid.toRows)
private def box19921_11_gram32_left : Option (Grid 12) := box19921_11_gram32_leftRows.map Grid.ofRows
private theorem box19921_11_gram32_left_eq : splitChild? row19921Orientation.signs box19921_11_gram32_run0 0 0 3 11 (-95515725522344) false = box19921_11_gram32_left := by decide +kernel

private def box19921_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram32_run0 0 0 3 11 (-95515725522344) true).map Grid.toRows)
private def box19921_11_gram32_right : Option (Grid 12) := box19921_11_gram32_rightRows.map Grid.ofRows
private theorem box19921_11_gram32_right_eq : splitChild? row19921Orientation.signs box19921_11_gram32_run0 0 0 3 11 (-95515725522344) true = box19921_11_gram32_right := by decide +kernel

private def box19921_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram32_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_11_gram33_run0 : Option (Grid 12) := box19921_11_gram33_run0Rows.map Grid.ofRows
private theorem box19921_11_gram33_run0_eq : (box19921_11_gram32_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_11_gram33_run0 := by decide +kernel

private theorem box19921_11_gram33_run : box19921_11_gram32_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_11_gram33_run0 :=
  box19921_11_gram33_run0_eq

def box19921_11_gram33 : Tree 12 := .close 1 0xb031
private theorem box19921_11_gram33_checked : box19921_11_gram33.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram33_run (by decide +kernel)

private def box19921_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram32_right.bind (run row19921Orientation.signs 32 0xa4323261a2414231432161b021306310321042a661b543a561a421a4a1b3a263a2536052653265b164b154b163b142b160b1b4a161b021303210a3b721b642a661b561a4a5b3a2b3a1b3a263b2536052653263b153b150b1b03163b021303210))).map Grid.toRows)
private def box19921_11_gram34_run0 : Option (Grid 12) := box19921_11_gram34_run0Rows.map Grid.ofRows
private theorem box19921_11_gram34_run0_eq : (box19921_11_gram32_right.bind (run row19921Orientation.signs 32 0xa4323261a2414231432161b021306310321042a661b543a561a421a4a1b3a263a2536052653265b164b154b163b142b160b1b4a161b021303210a3b721b642a661b561a4a5b3a2b3a1b3a263b2536052653263b153b150b1b03163b021303210)) = box19921_11_gram34_run0 := by decide +kernel

private def box19921_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram34_run0.bind (run row19921Orientation.signs 16 0xa4323261a2414231432161b021306310321042a661b543a561a421a4a1b3a263))).map Grid.toRows)
private def box19921_11_gram34_run32 : Option (Grid 12) := box19921_11_gram34_run32Rows.map Grid.ofRows
private theorem box19921_11_gram34_run32_eq : (box19921_11_gram34_run0.bind (run row19921Orientation.signs 16 0xa4323261a2414231432161b021306310321042a661b543a561a421a4a1b3a263)) = box19921_11_gram34_run32 := by decide +kernel

private theorem box19921_11_gram34_run : box19921_11_gram32_right.bind (run row19921Orientation.signs 48 0xa4323261a2414231432161b021306310321042a661b543a561a421a4a1b3a263a2536052653265b164b154b163b142b160b1b4a161b021303210a3b721b642a661b561a4a5b3a2b3a1b3a263b2536052653263b153b150b1b03163b021303210) = box19921_11_gram34_run32 :=
  run_from_eq row19921Orientation.signs 32 16 0xa4323261a2414231432161b021306310321042a661b543a561a421a4a1b3a263a2536052653265b164b154b163b142b160b1b4a161b021303210a3b721b642a661b561a4a5b3a2b3a1b3a263b2536052653263b153b150b1b03163b021303210 box19921_11_gram34_run0_eq (box19921_11_gram34_run32_eq)

def box19921_11_gram34 : Tree 12 := .close 48 0xa4323261a2414231432161b021306310321042a661b543a561a421a4a1b3a263a2536052653265b164b154b163b142b160b1b4a161b021303210a3b721b642a661b561a4a5b3a2b3a1b3a263b2536052653263b153b150b1b03163b021303210
private theorem box19921_11_gram34_checked : box19921_11_gram34.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram34_run (by decide +kernel)

def box19921_11_gram32 : Tree 12 := .split 17 0x61a4215360b164b021306120321061a4b4a164b0a1b32153605253b150b1b051b031 3 11 (-95515725522344) box19921_11_gram33 box19921_11_gram34
private theorem box19921_11_gram32_checked : box19921_11_gram32.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box19921_11_gram32_run box19921_11_gram32_left_eq box19921_11_gram32_right_eq box19921_11_gram33_checked box19921_11_gram34_checked

private def box19921_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram31_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_11_gram35_run0 : Option (Grid 12) := box19921_11_gram35_run0Rows.map Grid.ofRows
private theorem box19921_11_gram35_run0_eq : (box19921_11_gram31_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_11_gram35_run0 := by decide +kernel

private theorem box19921_11_gram35_run : box19921_11_gram31_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_11_gram35_run0 :=
  box19921_11_gram35_run0_eq

def box19921_11_gram35 : Tree 12 := .close 1 0xb031
private theorem box19921_11_gram35_checked : box19921_11_gram35.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram35_run (by decide +kernel)

def box19921_11_gram31 : Tree 12 := .split 0 0x0 1 11 (126225237925360) box19921_11_gram32 box19921_11_gram35
private theorem box19921_11_gram31_checked : box19921_11_gram31.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box19921_11_gram31_run box19921_11_gram31_left_eq box19921_11_gram31_right_eq box19921_11_gram32_checked box19921_11_gram35_checked

private def box19921_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram30_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_11_gram36_run0 : Option (Grid 12) := box19921_11_gram36_run0Rows.map Grid.ofRows
private theorem box19921_11_gram36_run0_eq : (box19921_11_gram30_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_11_gram36_run0 := by decide +kernel

private theorem box19921_11_gram36_run : box19921_11_gram30_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_11_gram36_run0 :=
  box19921_11_gram36_run0_eq

def box19921_11_gram36 : Tree 12 := .close 1 0xb031
private theorem box19921_11_gram36_checked : box19921_11_gram36.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram36_run (by decide +kernel)

def box19921_11_gram30 : Tree 12 := .split 7 0x63a8b3a7a3b7b3a7a3b7b3a7a3b7 1 11 (137417378760945) box19921_11_gram31 box19921_11_gram36
private theorem box19921_11_gram30_checked : box19921_11_gram30.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box19921_11_gram30_run box19921_11_gram30_left_eq box19921_11_gram30_right_eq box19921_11_gram31_checked box19921_11_gram36_checked

private def box19921_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram29_right.bind (run row19921Orientation.signs 3 0x72a363b8a3b7))).map Grid.toRows)
private def box19921_11_gram37_run0 : Option (Grid 12) := box19921_11_gram37_run0Rows.map Grid.ofRows
private theorem box19921_11_gram37_run0_eq : (box19921_11_gram29_right.bind (run row19921Orientation.signs 3 0x72a363b8a3b7)) = box19921_11_gram37_run0 := by decide +kernel

private theorem box19921_11_gram37_run : box19921_11_gram29_right.bind (run row19921Orientation.signs 3 0x72a363b8a3b7) = box19921_11_gram37_run0 :=
  box19921_11_gram37_run0_eq

private def box19921_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram37_run0 0 0 1 11 (137417378760945) false).map Grid.toRows)
private def box19921_11_gram37_left : Option (Grid 12) := box19921_11_gram37_leftRows.map Grid.ofRows
private theorem box19921_11_gram37_left_eq : splitChild? row19921Orientation.signs box19921_11_gram37_run0 0 0 1 11 (137417378760945) false = box19921_11_gram37_left := by decide +kernel

private def box19921_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram37_run0 0 0 1 11 (137417378760945) true).map Grid.toRows)
private def box19921_11_gram37_right : Option (Grid 12) := box19921_11_gram37_rightRows.map Grid.ofRows
private theorem box19921_11_gram37_right_eq : splitChild? row19921Orientation.signs box19921_11_gram37_run0 0 0 1 11 (137417378760945) true = box19921_11_gram37_right := by decide +kernel

private def box19921_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram37_left.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_11_gram38_run0 : Option (Grid 12) := box19921_11_gram38_run0Rows.map Grid.ofRows
private theorem box19921_11_gram38_run0_eq : (box19921_11_gram37_left.bind (run row19921Orientation.signs 1 0xb051)) = box19921_11_gram38_run0 := by decide +kernel

private theorem box19921_11_gram38_run : box19921_11_gram37_left.bind (run row19921Orientation.signs 1 0xb051) = box19921_11_gram38_run0 :=
  box19921_11_gram38_run0_eq

private def box19921_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram38_run0 0 0 3 11 (-71895825458362) false).map Grid.toRows)
private def box19921_11_gram38_left : Option (Grid 12) := box19921_11_gram38_leftRows.map Grid.ofRows
private theorem box19921_11_gram38_left_eq : splitChild? row19921Orientation.signs box19921_11_gram38_run0 0 0 3 11 (-71895825458362) false = box19921_11_gram38_left := by decide +kernel

private def box19921_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram38_run0 0 0 3 11 (-71895825458362) true).map Grid.toRows)
private def box19921_11_gram38_right : Option (Grid 12) := box19921_11_gram38_rightRows.map Grid.ofRows
private theorem box19921_11_gram38_right_eq : splitChild? row19921Orientation.signs box19921_11_gram38_run0 0 0 3 11 (-71895825458362) true = box19921_11_gram38_right := by decide +kernel

private def box19921_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram38_left.bind (run row19921Orientation.signs 6 0x63b286b970b8a3b787b3b253))).map Grid.toRows)
private def box19921_11_gram39_run0 : Option (Grid 12) := box19921_11_gram39_run0Rows.map Grid.ofRows
private theorem box19921_11_gram39_run0_eq : (box19921_11_gram38_left.bind (run row19921Orientation.signs 6 0x63b286b970b8a3b787b3b253)) = box19921_11_gram39_run0 := by decide +kernel

private theorem box19921_11_gram39_run : box19921_11_gram38_left.bind (run row19921Orientation.signs 6 0x63b286b970b8a3b787b3b253) = box19921_11_gram39_run0 :=
  box19921_11_gram39_run0_eq

private def box19921_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram39_run0 0 0 1 11 (126225237925360) false).map Grid.toRows)
private def box19921_11_gram39_left : Option (Grid 12) := box19921_11_gram39_leftRows.map Grid.ofRows
private theorem box19921_11_gram39_left_eq : splitChild? row19921Orientation.signs box19921_11_gram39_run0 0 0 1 11 (126225237925360) false = box19921_11_gram39_left := by decide +kernel

private def box19921_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram39_run0 0 0 1 11 (126225237925360) true).map Grid.toRows)
private def box19921_11_gram39_right : Option (Grid 12) := box19921_11_gram39_rightRows.map Grid.ofRows
private theorem box19921_11_gram39_right_eq : splitChild? row19921Orientation.signs box19921_11_gram39_run0 0 0 1 11 (126225237925360) true = box19921_11_gram39_right := by decide +kernel

private def box19921_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram39_left.bind (run row19921Orientation.signs 7 0x21b5b25365b22130321021b5b051))).map Grid.toRows)
private def box19921_11_gram40_run0 : Option (Grid 12) := box19921_11_gram40_run0Rows.map Grid.ofRows
private theorem box19921_11_gram40_run0_eq : (box19921_11_gram39_left.bind (run row19921Orientation.signs 7 0x21b5b25365b22130321021b5b051)) = box19921_11_gram40_run0 := by decide +kernel

private theorem box19921_11_gram40_run : box19921_11_gram39_left.bind (run row19921Orientation.signs 7 0x21b5b25365b22130321021b5b051) = box19921_11_gram40_run0 :=
  box19921_11_gram40_run0_eq

private def box19921_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram40_run0 0 0 3 11 (-79022395998218) false).map Grid.toRows)
private def box19921_11_gram40_left : Option (Grid 12) := box19921_11_gram40_leftRows.map Grid.ofRows
private theorem box19921_11_gram40_left_eq : splitChild? row19921Orientation.signs box19921_11_gram40_run0 0 0 3 11 (-79022395998218) false = box19921_11_gram40_left := by decide +kernel

private def box19921_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram40_run0 0 0 3 11 (-79022395998218) true).map Grid.toRows)
private def box19921_11_gram40_right : Option (Grid 12) := box19921_11_gram40_rightRows.map Grid.ofRows
private theorem box19921_11_gram40_right_eq : splitChild? row19921Orientation.signs box19921_11_gram40_run0 0 0 3 11 (-79022395998218) true = box19921_11_gram40_right := by decide +kernel

private def box19921_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram40_left.bind (run row19921Orientation.signs 18 0x61a464b161a4a1b361b264b021303210a3b7a1b521b587b3a5b361b3b073b25363b23210))).map Grid.toRows)
private def box19921_11_gram41_run0 : Option (Grid 12) := box19921_11_gram41_run0Rows.map Grid.ofRows
private theorem box19921_11_gram41_run0_eq : (box19921_11_gram40_left.bind (run row19921Orientation.signs 18 0x61a464b161a4a1b361b264b021303210a3b7a1b521b587b3a5b361b3b073b25363b23210)) = box19921_11_gram41_run0 := by decide +kernel

private theorem box19921_11_gram41_run : box19921_11_gram40_left.bind (run row19921Orientation.signs 18 0x61a464b161a4a1b361b264b021303210a3b7a1b521b587b3a5b361b3b073b25363b23210) = box19921_11_gram41_run0 :=
  box19921_11_gram41_run0_eq

private def box19921_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram41_run0 0 0 1 11 (120629167507568) false).map Grid.toRows)
private def box19921_11_gram41_left : Option (Grid 12) := box19921_11_gram41_leftRows.map Grid.ofRows
private theorem box19921_11_gram41_left_eq : splitChild? row19921Orientation.signs box19921_11_gram41_run0 0 0 1 11 (120629167507568) false = box19921_11_gram41_left := by decide +kernel

private def box19921_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram41_run0 0 0 1 11 (120629167507568) true).map Grid.toRows)
private def box19921_11_gram41_right : Option (Grid 12) := box19921_11_gram41_rightRows.map Grid.ofRows
private theorem box19921_11_gram41_right_eq : splitChild? row19921Orientation.signs box19921_11_gram41_run0 0 0 1 11 (120629167507568) true = box19921_11_gram41_right := by decide +kernel

private def box19921_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram41_left.bind (run row19921Orientation.signs 32 0x743272413241423143212130321074ba43ba21b642a661a4a154a2b372b3b6a3b253a253635265b164b154b1b261b42161b021306320321021b642a6a2b3b253605265b164b160b1b261b4802130321021b561a48073b253a25361b2547121303210a1b521b5a5b375b370b3b25364b153b150b1b051))).map Grid.toRows)
private def box19921_11_gram42_run0 : Option (Grid 12) := box19921_11_gram42_run0Rows.map Grid.ofRows
private theorem box19921_11_gram42_run0_eq : (box19921_11_gram41_left.bind (run row19921Orientation.signs 32 0x743272413241423143212130321074ba43ba21b642a661a4a154a2b372b3b6a3b253a253635265b164b154b1b261b42161b021306320321021b642a6a2b3b253605265b164b160b1b261b4802130321021b561a48073b253a25361b2547121303210a1b521b5a5b375b370b3b25364b153b150b1b051)) = box19921_11_gram42_run0 := by decide +kernel

private def box19921_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram42_run0.bind (run row19921Orientation.signs 27 0x743272413241423143212130321074ba43ba21b642a661a4a154a2b372b3b6a3b253a253635265b164b154b1b261b42161b021306320))).map Grid.toRows)
private def box19921_11_gram42_run32 : Option (Grid 12) := box19921_11_gram42_run32Rows.map Grid.ofRows
private theorem box19921_11_gram42_run32_eq : (box19921_11_gram42_run0.bind (run row19921Orientation.signs 27 0x743272413241423143212130321074ba43ba21b642a661a4a154a2b372b3b6a3b253a253635265b164b154b1b261b42161b021306320)) = box19921_11_gram42_run32 := by decide +kernel

private theorem box19921_11_gram42_run : box19921_11_gram41_left.bind (run row19921Orientation.signs 59 0x743272413241423143212130321074ba43ba21b642a661a4a154a2b372b3b6a3b253a253635265b164b154b1b261b42161b021306320321021b642a6a2b3b253605265b164b160b1b261b4802130321021b561a48073b253a25361b2547121303210a1b521b5a5b375b370b3b25364b153b150b1b051) = box19921_11_gram42_run32 :=
  run_from_eq row19921Orientation.signs 32 27 0x743272413241423143212130321074ba43ba21b642a661a4a154a2b372b3b6a3b253a253635265b164b154b1b261b42161b021306320321021b642a6a2b3b253605265b164b160b1b261b4802130321021b561a48073b253a25361b2547121303210a1b521b5a5b375b370b3b25364b153b150b1b051 box19921_11_gram42_run0_eq (box19921_11_gram42_run32_eq)

def box19921_11_gram42 : Tree 12 := .close 59 0x743272413241423143212130321074ba43ba21b642a661a4a154a2b372b3b6a3b253a253635265b164b154b1b261b42161b021306320321021b642a6a2b3b253605265b164b160b1b261b4802130321021b561a48073b253a25361b2547121303210a1b521b5a5b375b370b3b25364b153b150b1b051
private theorem box19921_11_gram42_checked : box19921_11_gram42.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram42_run (by decide +kernel)

private def box19921_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram41_right.bind (run row19921Orientation.signs 26 0x76317621632161b021306310321021b661a472b3a1b371b3b6a376a3b253725363526052653265b164b163b153b160b150b1b031))).map Grid.toRows)
private def box19921_11_gram43_run0 : Option (Grid 12) := box19921_11_gram43_run0Rows.map Grid.ofRows
private theorem box19921_11_gram43_run0_eq : (box19921_11_gram41_right.bind (run row19921Orientation.signs 26 0x76317621632161b021306310321021b661a472b3a1b371b3b6a376a3b253725363526052653265b164b163b153b160b150b1b031)) = box19921_11_gram43_run0 := by decide +kernel

private theorem box19921_11_gram43_run : box19921_11_gram41_right.bind (run row19921Orientation.signs 26 0x76317621632161b021306310321021b661a472b3a1b371b3b6a376a3b253725363526052653265b164b163b153b160b150b1b031) = box19921_11_gram43_run0 :=
  box19921_11_gram43_run0_eq

def box19921_11_gram43 : Tree 12 := .close 26 0x76317621632161b021306310321021b661a472b3a1b371b3b6a376a3b253725363526052653265b164b163b153b160b150b1b031
private theorem box19921_11_gram43_checked : box19921_11_gram43.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram43_run (by decide +kernel)

def box19921_11_gram41 : Tree 12 := .split 18 0x61a464b161a4a1b361b264b021303210a3b7a1b521b587b3a5b361b3b073b25363b23210 1 11 (120629167507568) box19921_11_gram42 box19921_11_gram43
private theorem box19921_11_gram41_checked : box19921_11_gram41.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box19921_11_gram41_run box19921_11_gram41_left_eq box19921_11_gram41_right_eq box19921_11_gram42_checked box19921_11_gram43_checked

private def box19921_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram40_right.bind (run row19921Orientation.signs 19 0x61b22130321021b5b25361a4615264b0b48021303210a3b7a1b521b5a5b3a1b3b073b2536032))).map Grid.toRows)
private def box19921_11_gram44_run0 : Option (Grid 12) := box19921_11_gram44_run0Rows.map Grid.ofRows
private theorem box19921_11_gram44_run0_eq : (box19921_11_gram40_right.bind (run row19921Orientation.signs 19 0x61b22130321021b5b25361a4615264b0b48021303210a3b7a1b521b5a5b3a1b3b073b2536032)) = box19921_11_gram44_run0 := by decide +kernel

private theorem box19921_11_gram44_run : box19921_11_gram40_right.bind (run row19921Orientation.signs 19 0x61b22130321021b5b25361a4615264b0b48021303210a3b7a1b521b5a5b3a1b3b073b2536032) = box19921_11_gram44_run0 :=
  box19921_11_gram44_run0_eq

private def box19921_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram44_run0 0 0 1 11 (120629167507568) false).map Grid.toRows)
private def box19921_11_gram44_left : Option (Grid 12) := box19921_11_gram44_leftRows.map Grid.ofRows
private theorem box19921_11_gram44_left_eq : splitChild? row19921Orientation.signs box19921_11_gram44_run0 0 0 1 11 (120629167507568) false = box19921_11_gram44_left := by decide +kernel

private def box19921_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram44_run0 0 0 1 11 (120629167507568) true).map Grid.toRows)
private def box19921_11_gram44_right : Option (Grid 12) := box19921_11_gram44_rightRows.map Grid.ofRows
private theorem box19921_11_gram44_right_eq : splitChild? row19921Orientation.signs box19921_11_gram44_run0 0 0 1 11 (120629167507568) true = box19921_11_gram44_right := by decide +kernel

private def box19921_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram44_left.bind (run row19921Orientation.signs 25 0x7043437274327032427172417431423140314321723071302130321042a621b543a5a5b3a2b372b370b3b25364b153b1b031))).map Grid.toRows)
private def box19921_11_gram45_run0 : Option (Grid 12) := box19921_11_gram45_run0Rows.map Grid.ofRows
private theorem box19921_11_gram45_run0_eq : (box19921_11_gram44_left.bind (run row19921Orientation.signs 25 0x7043437274327032427172417431423140314321723071302130321042a621b543a5a5b3a2b372b370b3b25364b153b1b031)) = box19921_11_gram45_run0 := by decide +kernel

private theorem box19921_11_gram45_run : box19921_11_gram44_left.bind (run row19921Orientation.signs 25 0x7043437274327032427172417431423140314321723071302130321042a621b543a5a5b3a2b372b370b3b25364b153b1b031) = box19921_11_gram45_run0 :=
  box19921_11_gram45_run0_eq

def box19921_11_gram45 : Tree 12 := .close 25 0x7043437274327032427172417431423140314321723071302130321042a621b543a5a5b3a2b372b370b3b25364b153b1b031
private theorem box19921_11_gram45_checked : box19921_11_gram45.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram45_run (by decide +kernel)

private def box19921_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram44_right.bind (run row19921Orientation.signs 32 0x716276527532653265b163b153417241b621742143212130321021b642a661a4a2b372b376a3b253a25361b2635265b163b1b26142312130321021b6a1b561a4a5b375b3a1b3b25361b264b153b1))).map Grid.toRows)
private def box19921_11_gram46_run0 : Option (Grid 12) := box19921_11_gram46_run0Rows.map Grid.ofRows
private theorem box19921_11_gram46_run0_eq : (box19921_11_gram44_right.bind (run row19921Orientation.signs 32 0x716276527532653265b163b153417241b621742143212130321021b642a661a4a2b372b376a3b253a25361b2635265b163b1b26142312130321021b6a1b561a4a5b375b3a1b3b25361b264b153b1)) = box19921_11_gram46_run0 := by decide +kernel

private def box19921_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram46_run0.bind (run row19921Orientation.signs 7 0x716276527532653265b163b15341))).map Grid.toRows)
private def box19921_11_gram46_run32 : Option (Grid 12) := box19921_11_gram46_run32Rows.map Grid.ofRows
private theorem box19921_11_gram46_run32_eq : (box19921_11_gram46_run0.bind (run row19921Orientation.signs 7 0x716276527532653265b163b15341)) = box19921_11_gram46_run32 := by decide +kernel

private theorem box19921_11_gram46_run : box19921_11_gram44_right.bind (run row19921Orientation.signs 39 0x716276527532653265b163b153417241b621742143212130321021b642a661a4a2b372b376a3b253a25361b2635265b163b1b26142312130321021b6a1b561a4a5b375b3a1b3b25361b264b153b1) = box19921_11_gram46_run32 :=
  run_from_eq row19921Orientation.signs 32 7 0x716276527532653265b163b153417241b621742143212130321021b642a661a4a2b372b376a3b253a25361b2635265b163b1b26142312130321021b6a1b561a4a5b375b3a1b3b25361b264b153b1 box19921_11_gram46_run0_eq (box19921_11_gram46_run32_eq)

def box19921_11_gram46 : Tree 12 := .close 39 0x716276527532653265b163b153417241b621742143212130321021b642a661a4a2b372b376a3b253a25361b2635265b163b1b26142312130321021b6a1b561a4a5b375b3a1b3b25361b264b153b1
private theorem box19921_11_gram46_checked : box19921_11_gram46.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram46_run (by decide +kernel)

def box19921_11_gram44 : Tree 12 := .split 19 0x61b22130321021b5b25361a4615264b0b48021303210a3b7a1b521b5a5b3a1b3b073b2536032 1 11 (120629167507568) box19921_11_gram45 box19921_11_gram46
private theorem box19921_11_gram44_checked : box19921_11_gram44.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box19921_11_gram44_run box19921_11_gram44_left_eq box19921_11_gram44_right_eq box19921_11_gram45_checked box19921_11_gram46_checked

def box19921_11_gram40 : Tree 12 := .split 7 0x21b5b25365b22130321021b5b051 3 11 (-79022395998218) box19921_11_gram41 box19921_11_gram44
private theorem box19921_11_gram40_checked : box19921_11_gram40.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box19921_11_gram40_run box19921_11_gram40_left_eq box19921_11_gram40_right_eq box19921_11_gram41_checked box19921_11_gram44_checked

private def box19921_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram39_right.bind (run row19921Orientation.signs 15 0x61a461b264b0b4806180a1b381b361b3b253215360b253b1b471b051b031))).map Grid.toRows)
private def box19921_11_gram47_run0 : Option (Grid 12) := box19921_11_gram47_run0Rows.map Grid.ofRows
private theorem box19921_11_gram47_run0_eq : (box19921_11_gram39_right.bind (run row19921Orientation.signs 15 0x61a461b264b0b4806180a1b381b361b3b253215360b253b1b471b051b031)) = box19921_11_gram47_run0 := by decide +kernel

private theorem box19921_11_gram47_run : box19921_11_gram39_right.bind (run row19921Orientation.signs 15 0x61a461b264b0b4806180a1b381b361b3b253215360b253b1b471b051b031) = box19921_11_gram47_run0 :=
  box19921_11_gram47_run0_eq

private def box19921_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram47_run0 0 0 3 11 (-79022395998218) false).map Grid.toRows)
private def box19921_11_gram47_left : Option (Grid 12) := box19921_11_gram47_leftRows.map Grid.ofRows
private theorem box19921_11_gram47_left_eq : splitChild? row19921Orientation.signs box19921_11_gram47_run0 0 0 3 11 (-79022395998218) false = box19921_11_gram47_left := by decide +kernel

private def box19921_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram47_run0 0 0 3 11 (-79022395998218) true).map Grid.toRows)
private def box19921_11_gram47_right : Option (Grid 12) := box19921_11_gram47_rightRows.map Grid.ofRows
private theorem box19921_11_gram47_right_eq : splitChild? row19921Orientation.signs box19921_11_gram47_run0 0 0 3 11 (-79022395998218) true = box19921_11_gram47_right := by decide +kernel

private def box19921_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram47_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_11_gram48_run0 : Option (Grid 12) := box19921_11_gram48_run0Rows.map Grid.ofRows
private theorem box19921_11_gram48_run0_eq : (box19921_11_gram47_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_11_gram48_run0 := by decide +kernel

private theorem box19921_11_gram48_run : box19921_11_gram47_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_11_gram48_run0 :=
  box19921_11_gram48_run0_eq

def box19921_11_gram48 : Tree 12 := .close 1 0xb031
private theorem box19921_11_gram48_checked : box19921_11_gram48.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram48_run (by decide +kernel)

private def box19921_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram47_right.bind (run row19921Orientation.signs 32 0xa34242717241742143212130321021b642a661a472b3a1b3b6a3a263b253a253725363b264b163b1b261423121303210a3b721b6a1b543a561a4a5b3a1b371b3b25361b264b153b132b021303210))).map Grid.toRows)
private def box19921_11_gram49_run0 : Option (Grid 12) := box19921_11_gram49_run0Rows.map Grid.ofRows
private theorem box19921_11_gram49_run0_eq : (box19921_11_gram47_right.bind (run row19921Orientation.signs 32 0xa34242717241742143212130321021b642a661a472b3a1b3b6a3a263b253a253725363b264b163b1b261423121303210a3b721b6a1b543a561a4a5b3a1b371b3b25361b264b153b132b021303210)) = box19921_11_gram49_run0 := by decide +kernel

private def box19921_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram49_run0.bind (run row19921Orientation.signs 7 0xa342427172417421432121303210))).map Grid.toRows)
private def box19921_11_gram49_run32 : Option (Grid 12) := box19921_11_gram49_run32Rows.map Grid.ofRows
private theorem box19921_11_gram49_run32_eq : (box19921_11_gram49_run0.bind (run row19921Orientation.signs 7 0xa342427172417421432121303210)) = box19921_11_gram49_run32 := by decide +kernel

private theorem box19921_11_gram49_run : box19921_11_gram47_right.bind (run row19921Orientation.signs 39 0xa34242717241742143212130321021b642a661a472b3a1b3b6a3a263b253a253725363b264b163b1b261423121303210a3b721b6a1b543a561a4a5b3a1b371b3b25361b264b153b132b021303210) = box19921_11_gram49_run32 :=
  run_from_eq row19921Orientation.signs 32 7 0xa34242717241742143212130321021b642a661a472b3a1b3b6a3a263b253a253725363b264b163b1b261423121303210a3b721b6a1b543a561a4a5b3a1b371b3b25361b264b153b132b021303210 box19921_11_gram49_run0_eq (box19921_11_gram49_run32_eq)

def box19921_11_gram49 : Tree 12 := .close 39 0xa34242717241742143212130321021b642a661a472b3a1b3b6a3a263b253a253725363b264b163b1b261423121303210a3b721b6a1b543a561a4a5b3a1b371b3b25361b264b153b132b021303210
private theorem box19921_11_gram49_checked : box19921_11_gram49.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram49_run (by decide +kernel)

def box19921_11_gram47 : Tree 12 := .split 15 0x61a461b264b0b4806180a1b381b361b3b253215360b253b1b471b051b031 3 11 (-79022395998218) box19921_11_gram48 box19921_11_gram49
private theorem box19921_11_gram47_checked : box19921_11_gram47.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box19921_11_gram47_run box19921_11_gram47_left_eq box19921_11_gram47_right_eq box19921_11_gram48_checked box19921_11_gram49_checked

def box19921_11_gram39 : Tree 12 := .split 6 0x63b286b970b8a3b787b3b253 1 11 (126225237925360) box19921_11_gram40 box19921_11_gram47
private theorem box19921_11_gram39_checked : box19921_11_gram39.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box19921_11_gram39_run box19921_11_gram39_left_eq box19921_11_gram39_right_eq box19921_11_gram40_checked box19921_11_gram47_checked

private def box19921_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram38_right.bind (run row19921Orientation.signs 32 0xa54343725432534172414231742143212130321021b642a643a561a4a5b3a2b372b3b253a25364b1b26142312130b4203210b4a8a8b7a3b743a7b38721b642a6a1b584a543a561a487b3a5b3a2b385a3b253a25361b264b021303210b4a8a8b7a3b7b387a1b521b587b3a5b372a361a3a173b25363b260b221303210a3b8b3a8a8b784b721b587b3b083b253))).map Grid.toRows)
private def box19921_11_gram50_run0 : Option (Grid 12) := box19921_11_gram50_run0Rows.map Grid.ofRows
private theorem box19921_11_gram50_run0_eq : (box19921_11_gram38_right.bind (run row19921Orientation.signs 32 0xa54343725432534172414231742143212130321021b642a643a561a4a5b3a2b372b3b253a25364b1b26142312130b4203210b4a8a8b7a3b743a7b38721b642a6a1b584a543a561a487b3a5b3a2b385a3b253a25361b264b021303210b4a8a8b7a3b7b387a1b521b587b3a5b372a361a3a173b25363b260b221303210a3b8b3a8a8b784b721b587b3b083b253)) = box19921_11_gram50_run0 := by decide +kernel

private def box19921_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram50_run0.bind (run row19921Orientation.signs 32 0xa54343725432534172414231742143212130321021b642a643a561a4a5b3a2b372b3b253a25364b1b26142312130b4203210b4a8a8b7a3b743a7b38721b642a6a1b584a543a561a487b3a5b3))).map Grid.toRows)
private def box19921_11_gram50_run32 : Option (Grid 12) := box19921_11_gram50_run32Rows.map Grid.ofRows
private theorem box19921_11_gram50_run32_eq : (box19921_11_gram50_run0.bind (run row19921Orientation.signs 32 0xa54343725432534172414231742143212130321021b642a643a561a4a5b3a2b372b3b253a25364b1b26142312130b4203210b4a8a8b7a3b743a7b38721b642a6a1b584a543a561a487b3a5b3)) = box19921_11_gram50_run32 := by decide +kernel

private def box19921_11_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram50_run32.bind (run row19921Orientation.signs 6 0xa54343725432534172414231))).map Grid.toRows)
private def box19921_11_gram50_run64 : Option (Grid 12) := box19921_11_gram50_run64Rows.map Grid.ofRows
private theorem box19921_11_gram50_run64_eq : (box19921_11_gram50_run32.bind (run row19921Orientation.signs 6 0xa54343725432534172414231)) = box19921_11_gram50_run64 := by decide +kernel

private theorem box19921_11_gram50_run : box19921_11_gram38_right.bind (run row19921Orientation.signs 70 0xa54343725432534172414231742143212130321021b642a643a561a4a5b3a2b372b3b253a25364b1b26142312130b4203210b4a8a8b7a3b743a7b38721b642a6a1b584a543a561a487b3a5b3a2b385a3b253a25361b264b021303210b4a8a8b7a3b7b387a1b521b587b3a5b372a361a3a173b25363b260b221303210a3b8b3a8a8b784b721b587b3b083b253) = box19921_11_gram50_run64 :=
  run_from_eq row19921Orientation.signs 32 38 0xa54343725432534172414231742143212130321021b642a643a561a4a5b3a2b372b3b253a25364b1b26142312130b4203210b4a8a8b7a3b743a7b38721b642a6a1b584a543a561a487b3a5b3a2b385a3b253a25361b264b021303210b4a8a8b7a3b7b387a1b521b587b3a5b372a361a3a173b25363b260b221303210a3b8b3a8a8b784b721b587b3b083b253 box19921_11_gram50_run0_eq (run_from_eq row19921Orientation.signs 32 6 0xa54343725432534172414231742143212130321021b642a643a561a4a5b3a2b372b3b253a25364b1b26142312130b4203210b4a8a8b7a3b743a7b38721b642a6a1b584a543a561a487b3a5b3 box19921_11_gram50_run32_eq (box19921_11_gram50_run64_eq))

def box19921_11_gram50 : Tree 12 := .close 70 0xa54343725432534172414231742143212130321021b642a643a561a4a5b3a2b372b3b253a25364b1b26142312130b4203210b4a8a8b7a3b743a7b38721b642a6a1b584a543a561a487b3a5b3a2b385a3b253a25361b264b021303210b4a8a8b7a3b7b387a1b521b587b3a5b372a361a3a173b25363b260b221303210a3b8b3a8a8b784b721b587b3b083b253
private theorem box19921_11_gram50_checked : box19921_11_gram50.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram50_run (by decide +kernel)

def box19921_11_gram38 : Tree 12 := .split 1 0xb051 3 11 (-71895825458362) box19921_11_gram39 box19921_11_gram50
private theorem box19921_11_gram38_checked : box19921_11_gram38.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box19921_11_gram38_run box19921_11_gram38_left_eq box19921_11_gram38_right_eq box19921_11_gram39_checked box19921_11_gram50_checked

private theorem box19921_11_gram51_run : box19921_11_gram37_right.bind (run row19921Orientation.signs 0 0x0) = box19921_11_gram37_right :=
  run_from_zero row19921Orientation.signs 0 box19921_11_gram37_right

private def box19921_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram37_right 0 0 3 11 (-72048953037473) false).map Grid.toRows)
private def box19921_11_gram51_left : Option (Grid 12) := box19921_11_gram51_leftRows.map Grid.ofRows
private theorem box19921_11_gram51_left_eq : splitChild? row19921Orientation.signs box19921_11_gram37_right 0 0 3 11 (-72048953037473) false = box19921_11_gram51_left := by decide +kernel

private def box19921_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_11_gram37_right 0 0 3 11 (-72048953037473) true).map Grid.toRows)
private def box19921_11_gram51_right : Option (Grid 12) := box19921_11_gram51_rightRows.map Grid.ofRows
private theorem box19921_11_gram51_right_eq : splitChild? row19921Orientation.signs box19921_11_gram37_right 0 0 3 11 (-72048953037473) true = box19921_11_gram51_right := by decide +kernel

private def box19921_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram51_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_11_gram52_run0 : Option (Grid 12) := box19921_11_gram52_run0Rows.map Grid.ofRows
private theorem box19921_11_gram52_run0_eq : (box19921_11_gram51_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_11_gram52_run0 := by decide +kernel

private theorem box19921_11_gram52_run : box19921_11_gram51_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_11_gram52_run0 :=
  box19921_11_gram52_run0_eq

def box19921_11_gram52 : Tree 12 := .close 1 0xb031
private theorem box19921_11_gram52_checked : box19921_11_gram52.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box19921_11_gram52_run (by decide +kernel)

private def box19921_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram51_right.bind (run row19921Orientation.signs 4 0xb031b3a8a8b787b3))).map Grid.toRows)
private def box19921_11_gram53_run0 : Option (Grid 12) := box19921_11_gram53_run0Rows.map Grid.ofRows
private theorem box19921_11_gram53_run0_eq : (box19921_11_gram51_right.bind (run row19921Orientation.signs 4 0xb031b3a8a8b787b3)) = box19921_11_gram53_run0 := by decide +kernel

private theorem box19921_11_gram53_run : box19921_11_gram51_right.bind (run row19921Orientation.signs 4 0xb031b3a8a8b787b3) = box19921_11_gram53_run0 :=
  box19921_11_gram53_run0_eq

def box19921_11_gram53 : Tree 12 := .close 4 0xb031b3a8a8b787b3
private theorem box19921_11_gram53_checked : box19921_11_gram53.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram53_run (by decide +kernel)

def box19921_11_gram51 : Tree 12 := .split 0 0x0 3 11 (-72048953037473) box19921_11_gram52 box19921_11_gram53
private theorem box19921_11_gram51_checked : box19921_11_gram51.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box19921_11_gram51_run box19921_11_gram51_left_eq box19921_11_gram51_right_eq box19921_11_gram52_checked box19921_11_gram53_checked

def box19921_11_gram37 : Tree 12 := .split 3 0x72a363b8a3b7 1 11 (137417378760945) box19921_11_gram38 box19921_11_gram51
private theorem box19921_11_gram37_checked : box19921_11_gram37.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box19921_11_gram37_run box19921_11_gram37_left_eq box19921_11_gram37_right_eq box19921_11_gram38_checked box19921_11_gram51_checked

def box19921_11_gram29 : Tree 12 := .split 0 0x0 3 11 (-86148966538073) box19921_11_gram30 box19921_11_gram37
private theorem box19921_11_gram29_checked : box19921_11_gram29.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box19921_11_gram29_run box19921_11_gram29_left_eq box19921_11_gram29_right_eq box19921_11_gram30_checked box19921_11_gram37_checked

private def box19921_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_11_gram28_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_11_gram54_run0 : Option (Grid 12) := box19921_11_gram54_run0Rows.map Grid.ofRows
private theorem box19921_11_gram54_run0_eq : (box19921_11_gram28_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_11_gram54_run0 := by decide +kernel

private theorem box19921_11_gram54_run : box19921_11_gram28_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_11_gram54_run0 :=
  box19921_11_gram54_run0_eq

def box19921_11_gram54 : Tree 12 := .close 1 0xb031
private theorem box19921_11_gram54_checked : box19921_11_gram54.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box19921_11_gram54_run (by decide +kernel)

def box19921_11_gram28 : Tree 12 := .split 10 0x6052423150212130321021532130321021533210 1 11 (159801660432115) box19921_11_gram29 box19921_11_gram54
theorem box19921_11_gram28_checked : box19921_11_gram28.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_11_gram28_run box19921_11_gram28_left_eq box19921_11_gram28_right_eq box19921_11_gram29_checked box19921_11_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
