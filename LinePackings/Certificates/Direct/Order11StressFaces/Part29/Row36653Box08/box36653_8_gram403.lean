module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_8_gram403_run : box36653_8_gram402_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram402_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram402_left

private def box36653_8_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram402_left 0 0 0 8 (147595126341609) false).map Grid.toRows)
private def box36653_8_gram403_left : Option (Grid 11) := box36653_8_gram403_leftRows.map Grid.ofRows
private theorem box36653_8_gram403_left_eq : splitChild? row36653Orientation.signs box36653_8_gram402_left 0 0 0 8 (147595126341609) false = box36653_8_gram403_left := by decide +kernel

private def box36653_8_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram402_left 0 0 0 8 (147595126341609) true).map Grid.toRows)
private def box36653_8_gram403_right : Option (Grid 11) := box36653_8_gram403_rightRows.map Grid.ofRows
private theorem box36653_8_gram403_right_eq : splitChild? row36653Orientation.signs box36653_8_gram402_left 0 0 0 8 (147595126341609) true = box36653_8_gram403_right := by decide +kernel

private theorem box36653_8_gram404_run : box36653_8_gram403_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram403_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram403_left

private def box36653_8_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram403_left 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram404_left : Option (Grid 11) := box36653_8_gram404_leftRows.map Grid.ofRows
private theorem box36653_8_gram404_left_eq : splitChild? row36653Orientation.signs box36653_8_gram403_left 0 0 5 8 (-46612339976207) false = box36653_8_gram404_left := by decide +kernel

private def box36653_8_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram403_left 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram404_right : Option (Grid 11) := box36653_8_gram404_rightRows.map Grid.ofRows
private theorem box36653_8_gram404_right_eq : splitChild? row36653Orientation.signs box36653_8_gram403_left 0 0 5 8 (-46612339976207) true = box36653_8_gram404_right := by decide +kernel

private def box36653_8_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram404_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_8_gram405_run0 : Option (Grid 11) := box36653_8_gram405_run0Rows.map Grid.ofRows
private theorem box36653_8_gram405_run0_eq : (box36653_8_gram404_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_8_gram405_run0 := by decide +kernel

private theorem box36653_8_gram405_run : box36653_8_gram404_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_8_gram405_run0 :=
  box36653_8_gram405_run0_eq

private def box36653_8_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram405_run0 0 0 0 5 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram405_left : Option (Grid 11) := box36653_8_gram405_leftRows.map Grid.ofRows
private theorem box36653_8_gram405_left_eq : splitChild? row36653Orientation.signs box36653_8_gram405_run0 0 0 0 5 (122349429750258) false = box36653_8_gram405_left := by decide +kernel

private def box36653_8_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram405_run0 0 0 0 5 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram405_right : Option (Grid 11) := box36653_8_gram405_rightRows.map Grid.ofRows
private theorem box36653_8_gram405_right_eq : splitChild? row36653Orientation.signs box36653_8_gram405_run0 0 0 0 5 (122349429750258) true = box36653_8_gram405_right := by decide +kernel

private def box36653_8_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram405_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram406_run0 : Option (Grid 11) := box36653_8_gram406_run0Rows.map Grid.ofRows
private theorem box36653_8_gram406_run0_eq : (box36653_8_gram405_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram406_run0 := by decide +kernel

private theorem box36653_8_gram406_run : box36653_8_gram405_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram406_run0 :=
  box36653_8_gram406_run0_eq

private def box36653_8_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram406_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram406_left : Option (Grid 11) := box36653_8_gram406_leftRows.map Grid.ofRows
private theorem box36653_8_gram406_left_eq : splitChild? row36653Orientation.signs box36653_8_gram406_run0 0 0 0 8 (122349429750258) false = box36653_8_gram406_left := by decide +kernel

private def box36653_8_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram406_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram406_right : Option (Grid 11) := box36653_8_gram406_rightRows.map Grid.ofRows
private theorem box36653_8_gram406_right_eq : splitChild? row36653Orientation.signs box36653_8_gram406_run0 0 0 0 8 (122349429750258) true = box36653_8_gram406_right := by decide +kernel

private def box36653_8_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram406_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_8_gram407_run0 : Option (Grid 11) := box36653_8_gram407_run0Rows.map Grid.ofRows
private theorem box36653_8_gram407_run0_eq : (box36653_8_gram406_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_8_gram407_run0 := by decide +kernel

private theorem box36653_8_gram407_run : box36653_8_gram406_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_8_gram407_run0 :=
  box36653_8_gram407_run0_eq

private def box36653_8_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram407_run0 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram407_left : Option (Grid 11) := box36653_8_gram407_leftRows.map Grid.ofRows
private theorem box36653_8_gram407_left_eq : splitChild? row36653Orientation.signs box36653_8_gram407_run0 0 0 5 8 (-71858036567558) false = box36653_8_gram407_left := by decide +kernel

private def box36653_8_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram407_run0 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram407_right : Option (Grid 11) := box36653_8_gram407_rightRows.map Grid.ofRows
private theorem box36653_8_gram407_right_eq : splitChild? row36653Orientation.signs box36653_8_gram407_run0 0 0 5 8 (-71858036567558) true = box36653_8_gram407_right := by decide +kernel

private def box36653_8_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram407_left.bind (run row36653Orientation.signs 7 0x853053a8a385508353a8a3855380))).map Grid.toRows)
private def box36653_8_gram408_run0 : Option (Grid 11) := box36653_8_gram408_run0Rows.map Grid.ofRows
private theorem box36653_8_gram408_run0_eq : (box36653_8_gram407_left.bind (run row36653Orientation.signs 7 0x853053a8a385508353a8a3855380)) = box36653_8_gram408_run0 := by decide +kernel

private theorem box36653_8_gram408_run : box36653_8_gram407_left.bind (run row36653Orientation.signs 7 0x853053a8a385508353a8a3855380) = box36653_8_gram408_run0 :=
  box36653_8_gram408_run0_eq

def box36653_8_gram408 : Tree 11 := .close 7 0x853053a8a385508353a8a3855380
private theorem box36653_8_gram408_checked : box36653_8_gram408.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram407_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram408_run (by decide +kernel)

private def box36653_8_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram407_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_8_gram409_run0 : Option (Grid 11) := box36653_8_gram409_run0Rows.map Grid.ofRows
private theorem box36653_8_gram409_run0_eq : (box36653_8_gram407_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_8_gram409_run0 := by decide +kernel

private theorem box36653_8_gram409_run : box36653_8_gram407_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_8_gram409_run0 :=
  box36653_8_gram409_run0_eq

def box36653_8_gram409 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_8_gram409_checked : box36653_8_gram409.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram407_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram409_run (by decide +kernel)

def box36653_8_gram407 : Tree 11 := .split 3 0x531031808150 5 8 (-71858036567558) box36653_8_gram408 box36653_8_gram409
private theorem box36653_8_gram407_checked : box36653_8_gram407.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram406_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram407_run box36653_8_gram407_left_eq box36653_8_gram407_right_eq box36653_8_gram408_checked box36653_8_gram409_checked

private def box36653_8_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram406_right.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_8_gram410_run0 : Option (Grid 11) := box36653_8_gram410_run0Rows.map Grid.ofRows
private theorem box36653_8_gram410_run0_eq : (box36653_8_gram406_right.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_8_gram410_run0 := by decide +kernel

private theorem box36653_8_gram410_run : box36653_8_gram406_right.bind (run row36653Orientation.signs 2 0x53103180) = box36653_8_gram410_run0 :=
  box36653_8_gram410_run0_eq

private def box36653_8_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram410_run0 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram410_left : Option (Grid 11) := box36653_8_gram410_leftRows.map Grid.ofRows
private theorem box36653_8_gram410_left_eq : splitChild? row36653Orientation.signs box36653_8_gram410_run0 0 0 5 8 (-71858036567558) false = box36653_8_gram410_left := by decide +kernel

private def box36653_8_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram410_run0 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram410_right : Option (Grid 11) := box36653_8_gram410_rightRows.map Grid.ofRows
private theorem box36653_8_gram410_right_eq : splitChild? row36653Orientation.signs box36653_8_gram410_run0 0 0 5 8 (-71858036567558) true = box36653_8_gram410_right := by decide +kernel

private def box36653_8_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram410_left.bind (run row36653Orientation.signs 8 0x853053a8a321538031803210a18581502150a285508353805310821053a831808150))).map Grid.toRows)
private def box36653_8_gram411_run0 : Option (Grid 11) := box36653_8_gram411_run0Rows.map Grid.ofRows
private theorem box36653_8_gram411_run0_eq : (box36653_8_gram410_left.bind (run row36653Orientation.signs 8 0x853053a8a321538031803210a18581502150a285508353805310821053a831808150)) = box36653_8_gram411_run0 := by decide +kernel

private def box36653_8_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram411_run0.bind (run row36653Orientation.signs 8 0x853053a8a321538031803210a18581502150))).map Grid.toRows)
private def box36653_8_gram411_run8 : Option (Grid 11) := box36653_8_gram411_run8Rows.map Grid.ofRows
private theorem box36653_8_gram411_run8_eq : (box36653_8_gram411_run0.bind (run row36653Orientation.signs 8 0x853053a8a321538031803210a18581502150)) = box36653_8_gram411_run8 := by decide +kernel

private def box36653_8_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram411_run8.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_8_gram411_run16 : Option (Grid 11) := box36653_8_gram411_run16Rows.map Grid.ofRows
private theorem box36653_8_gram411_run16_eq : (box36653_8_gram411_run8.bind (run row36653Orientation.signs 1 0x8530)) = box36653_8_gram411_run16 := by decide +kernel

private theorem box36653_8_gram411_run : box36653_8_gram410_left.bind (run row36653Orientation.signs 17 0x853053a8a321538031803210a18581502150a285508353805310821053a831808150) = box36653_8_gram411_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x853053a8a321538031803210a18581502150a285508353805310821053a831808150 box36653_8_gram411_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x853053a8a321538031803210a18581502150 box36653_8_gram411_run8_eq (box36653_8_gram411_run16_eq))

def box36653_8_gram411 : Tree 11 := .close 17 0x853053a8a321538031803210a18581502150a285508353805310821053a831808150
private theorem box36653_8_gram411_checked : box36653_8_gram411.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram410_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram411_run (by decide +kernel)

private def box36653_8_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram410_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_8_gram412_run0 : Option (Grid 11) := box36653_8_gram412_run0Rows.map Grid.ofRows
private theorem box36653_8_gram412_run0_eq : (box36653_8_gram410_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_8_gram412_run0 := by decide +kernel

private theorem box36653_8_gram412_run : box36653_8_gram410_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_8_gram412_run0 :=
  box36653_8_gram412_run0_eq

def box36653_8_gram412 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_8_gram412_checked : box36653_8_gram412.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram410_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram412_run (by decide +kernel)

def box36653_8_gram410 : Tree 11 := .split 2 0x53103180 5 8 (-71858036567558) box36653_8_gram411 box36653_8_gram412
private theorem box36653_8_gram410_checked : box36653_8_gram410.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram406_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram410_run box36653_8_gram410_left_eq box36653_8_gram410_right_eq box36653_8_gram411_checked box36653_8_gram412_checked

def box36653_8_gram406 : Tree 11 := .split 1 0x2150 0 8 (122349429750258) box36653_8_gram407 box36653_8_gram410
private theorem box36653_8_gram406_checked : box36653_8_gram406.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram405_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram406_run box36653_8_gram406_left_eq box36653_8_gram406_right_eq box36653_8_gram407_checked box36653_8_gram410_checked

private def box36653_8_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram405_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_8_gram413_run0 : Option (Grid 11) := box36653_8_gram413_run0Rows.map Grid.ofRows
private theorem box36653_8_gram413_run0_eq : (box36653_8_gram405_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_8_gram413_run0 := by decide +kernel

private theorem box36653_8_gram413_run : box36653_8_gram405_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_8_gram413_run0 :=
  box36653_8_gram413_run0_eq

private def box36653_8_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram413_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram413_left : Option (Grid 11) := box36653_8_gram413_leftRows.map Grid.ofRows
private theorem box36653_8_gram413_left_eq : splitChild? row36653Orientation.signs box36653_8_gram413_run0 0 0 0 8 (122349429750258) false = box36653_8_gram413_left := by decide +kernel

private def box36653_8_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram413_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram413_right : Option (Grid 11) := box36653_8_gram413_rightRows.map Grid.ofRows
private theorem box36653_8_gram413_right_eq : splitChild? row36653Orientation.signs box36653_8_gram413_run0 0 0 0 8 (122349429750258) true = box36653_8_gram413_right := by decide +kernel

private def box36653_8_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram413_left.bind (run row36653Orientation.signs 3 0xa083a3844380))).map Grid.toRows)
private def box36653_8_gram414_run0 : Option (Grid 11) := box36653_8_gram414_run0Rows.map Grid.ofRows
private theorem box36653_8_gram414_run0_eq : (box36653_8_gram413_left.bind (run row36653Orientation.signs 3 0xa083a3844380)) = box36653_8_gram414_run0 := by decide +kernel

private theorem box36653_8_gram414_run : box36653_8_gram413_left.bind (run row36653Orientation.signs 3 0xa083a3844380) = box36653_8_gram414_run0 :=
  box36653_8_gram414_run0_eq

private def box36653_8_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram414_run0 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram414_left : Option (Grid 11) := box36653_8_gram414_leftRows.map Grid.ofRows
private theorem box36653_8_gram414_left_eq : splitChild? row36653Orientation.signs box36653_8_gram414_run0 0 0 5 8 (-71858036567558) false = box36653_8_gram414_left := by decide +kernel

private def box36653_8_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram414_run0 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram414_right : Option (Grid 11) := box36653_8_gram414_rightRows.map Grid.ofRows
private theorem box36653_8_gram414_right_eq : splitChild? row36653Orientation.signs box36653_8_gram414_run0 0 0 5 8 (-71858036567558) true = box36653_8_gram414_right := by decide +kernel

private def box36653_8_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram414_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_8_gram415_run0 : Option (Grid 11) := box36653_8_gram415_run0Rows.map Grid.ofRows
private theorem box36653_8_gram415_run0_eq : (box36653_8_gram414_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_8_gram415_run0 := by decide +kernel

private theorem box36653_8_gram415_run : box36653_8_gram414_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_8_gram415_run0 :=
  box36653_8_gram415_run0_eq

private def box36653_8_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram415_run0 0 0 0 5 (134972278045933) false).map Grid.toRows)
private def box36653_8_gram415_left : Option (Grid 11) := box36653_8_gram415_leftRows.map Grid.ofRows
private theorem box36653_8_gram415_left_eq : splitChild? row36653Orientation.signs box36653_8_gram415_run0 0 0 0 5 (134972278045933) false = box36653_8_gram415_left := by decide +kernel

private def box36653_8_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram415_run0 0 0 0 5 (134972278045933) true).map Grid.toRows)
private def box36653_8_gram415_right : Option (Grid 11) := box36653_8_gram415_rightRows.map Grid.ofRows
private theorem box36653_8_gram415_right_eq : splitChild? row36653Orientation.signs box36653_8_gram415_run0 0 0 0 5 (134972278045933) true = box36653_8_gram415_right := by decide +kernel

private def box36653_8_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram415_left.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150))).map Grid.toRows)
private def box36653_8_gram416_run0 : Option (Grid 11) := box36653_8_gram416_run0Rows.map Grid.ofRows
private theorem box36653_8_gram416_run0_eq : (box36653_8_gram415_left.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150)) = box36653_8_gram416_run0 := by decide +kernel

private theorem box36653_8_gram416_run : box36653_8_gram415_left.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150) = box36653_8_gram416_run0 :=
  box36653_8_gram416_run0_eq

def box36653_8_gram416 : Tree 11 := .close 6 0xa083a340a085a05240818150
private theorem box36653_8_gram416_checked : box36653_8_gram416.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram415_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram416_run (by decide +kernel)

private def box36653_8_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram415_right.bind (run row36653Orientation.signs 8 0xa083a340a085a052a285408182508150))).map Grid.toRows)
private def box36653_8_gram417_run0 : Option (Grid 11) := box36653_8_gram417_run0Rows.map Grid.ofRows
private theorem box36653_8_gram417_run0_eq : (box36653_8_gram415_right.bind (run row36653Orientation.signs 8 0xa083a340a085a052a285408182508150)) = box36653_8_gram417_run0 := by decide +kernel

private theorem box36653_8_gram417_run : box36653_8_gram415_right.bind (run row36653Orientation.signs 8 0xa083a340a085a052a285408182508150) = box36653_8_gram417_run0 :=
  box36653_8_gram417_run0_eq

def box36653_8_gram417 : Tree 11 := .close 8 0xa083a340a085a052a285408182508150
private theorem box36653_8_gram417_checked : box36653_8_gram417.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram415_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram417_run (by decide +kernel)

def box36653_8_gram415 : Tree 11 := .split 2 0xa2858250 0 5 (134972278045933) box36653_8_gram416 box36653_8_gram417
private theorem box36653_8_gram415_checked : box36653_8_gram415.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram414_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram415_run box36653_8_gram415_left_eq box36653_8_gram415_right_eq box36653_8_gram416_checked box36653_8_gram417_checked

private def box36653_8_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram414_right.bind (run row36653Orientation.signs 8 0xa083a340a085a052a285408182508150))).map Grid.toRows)
private def box36653_8_gram418_run0 : Option (Grid 11) := box36653_8_gram418_run0Rows.map Grid.ofRows
private theorem box36653_8_gram418_run0_eq : (box36653_8_gram414_right.bind (run row36653Orientation.signs 8 0xa083a340a085a052a285408182508150)) = box36653_8_gram418_run0 := by decide +kernel

private theorem box36653_8_gram418_run : box36653_8_gram414_right.bind (run row36653Orientation.signs 8 0xa083a340a085a052a285408182508150) = box36653_8_gram418_run0 :=
  box36653_8_gram418_run0_eq

def box36653_8_gram418 : Tree 11 := .close 8 0xa083a340a085a052a285408182508150
private theorem box36653_8_gram418_checked : box36653_8_gram418.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram414_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram418_run (by decide +kernel)

def box36653_8_gram414 : Tree 11 := .split 3 0xa083a3844380 5 8 (-71858036567558) box36653_8_gram415 box36653_8_gram418
private theorem box36653_8_gram414_checked : box36653_8_gram414.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram413_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram414_run box36653_8_gram414_left_eq box36653_8_gram414_right_eq box36653_8_gram415_checked box36653_8_gram418_checked

private def box36653_8_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram413_right.bind (run row36653Orientation.signs 8 0xa083532053a8a3844380321040833180))).map Grid.toRows)
private def box36653_8_gram419_run0 : Option (Grid 11) := box36653_8_gram419_run0Rows.map Grid.ofRows
private theorem box36653_8_gram419_run0_eq : (box36653_8_gram413_right.bind (run row36653Orientation.signs 8 0xa083532053a8a3844380321040833180)) = box36653_8_gram419_run0 := by decide +kernel

private theorem box36653_8_gram419_run : box36653_8_gram413_right.bind (run row36653Orientation.signs 8 0xa083532053a8a3844380321040833180) = box36653_8_gram419_run0 :=
  box36653_8_gram419_run0_eq

private def box36653_8_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram419_run0 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram419_left : Option (Grid 11) := box36653_8_gram419_leftRows.map Grid.ofRows
private theorem box36653_8_gram419_left_eq : splitChild? row36653Orientation.signs box36653_8_gram419_run0 0 0 5 8 (-71858036567558) false = box36653_8_gram419_left := by decide +kernel

private def box36653_8_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram419_run0 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram419_right : Option (Grid 11) := box36653_8_gram419_rightRows.map Grid.ofRows
private theorem box36653_8_gram419_right_eq : splitChild? row36653Orientation.signs box36653_8_gram419_run0 0 0 5 8 (-71858036567558) true = box36653_8_gram419_right := by decide +kernel

private def box36653_8_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram419_left.bind (run row36653Orientation.signs 4 0x321053a831808150))).map Grid.toRows)
private def box36653_8_gram420_run0 : Option (Grid 11) := box36653_8_gram420_run0Rows.map Grid.ofRows
private theorem box36653_8_gram420_run0_eq : (box36653_8_gram419_left.bind (run row36653Orientation.signs 4 0x321053a831808150)) = box36653_8_gram420_run0 := by decide +kernel

private theorem box36653_8_gram420_run : box36653_8_gram419_left.bind (run row36653Orientation.signs 4 0x321053a831808150) = box36653_8_gram420_run0 :=
  box36653_8_gram420_run0_eq

private def box36653_8_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram420_run0 0 0 0 5 (134972278045933) false).map Grid.toRows)
private def box36653_8_gram420_left : Option (Grid 11) := box36653_8_gram420_leftRows.map Grid.ofRows
private theorem box36653_8_gram420_left_eq : splitChild? row36653Orientation.signs box36653_8_gram420_run0 0 0 0 5 (134972278045933) false = box36653_8_gram420_left := by decide +kernel

private def box36653_8_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram420_run0 0 0 0 5 (134972278045933) true).map Grid.toRows)
private def box36653_8_gram420_right : Option (Grid 11) := box36653_8_gram420_rightRows.map Grid.ofRows
private theorem box36653_8_gram420_right_eq : splitChild? row36653Orientation.signs box36653_8_gram420_run0 0 0 0 5 (134972278045933) true = box36653_8_gram420_right := by decide +kernel

private def box36653_8_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram420_left.bind (run row36653Orientation.signs 5 0x83508530508353805320))).map Grid.toRows)
private def box36653_8_gram421_run0 : Option (Grid 11) := box36653_8_gram421_run0Rows.map Grid.ofRows
private theorem box36653_8_gram421_run0_eq : (box36653_8_gram420_left.bind (run row36653Orientation.signs 5 0x83508530508353805320)) = box36653_8_gram421_run0 := by decide +kernel

private theorem box36653_8_gram421_run : box36653_8_gram420_left.bind (run row36653Orientation.signs 5 0x83508530508353805320) = box36653_8_gram421_run0 :=
  box36653_8_gram421_run0_eq

def box36653_8_gram421 : Tree 11 := .close 5 0x83508530508353805320
private theorem box36653_8_gram421_checked : box36653_8_gram421.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram420_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram421_run (by decide +kernel)

private def box36653_8_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram420_right.bind (run row36653Orientation.signs 8 0x853053a8a354543153804380532054103210405131808150))).map Grid.toRows)
private def box36653_8_gram422_run0 : Option (Grid 11) := box36653_8_gram422_run0Rows.map Grid.ofRows
private theorem box36653_8_gram422_run0_eq : (box36653_8_gram420_right.bind (run row36653Orientation.signs 8 0x853053a8a354543153804380532054103210405131808150)) = box36653_8_gram422_run0 := by decide +kernel

private def box36653_8_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram422_run0.bind (run row36653Orientation.signs 4 0x853053a8a3545431))).map Grid.toRows)
private def box36653_8_gram422_run8 : Option (Grid 11) := box36653_8_gram422_run8Rows.map Grid.ofRows
private theorem box36653_8_gram422_run8_eq : (box36653_8_gram422_run0.bind (run row36653Orientation.signs 4 0x853053a8a3545431)) = box36653_8_gram422_run8 := by decide +kernel

private theorem box36653_8_gram422_run : box36653_8_gram420_right.bind (run row36653Orientation.signs 12 0x853053a8a354543153804380532054103210405131808150) = box36653_8_gram422_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x853053a8a354543153804380532054103210405131808150 box36653_8_gram422_run0_eq (box36653_8_gram422_run8_eq)

def box36653_8_gram422 : Tree 11 := .close 12 0x853053a8a354543153804380532054103210405131808150
private theorem box36653_8_gram422_checked : box36653_8_gram422.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram420_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram422_run (by decide +kernel)

def box36653_8_gram420 : Tree 11 := .split 4 0x321053a831808150 0 5 (134972278045933) box36653_8_gram421 box36653_8_gram422
private theorem box36653_8_gram420_checked : box36653_8_gram420.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram419_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram420_run box36653_8_gram420_left_eq box36653_8_gram420_right_eq box36653_8_gram421_checked box36653_8_gram422_checked

private def box36653_8_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram419_right.bind (run row36653Orientation.signs 8 0x853053a85083a340a052405153a8a285508353808250))).map Grid.toRows)
private def box36653_8_gram423_run0 : Option (Grid 11) := box36653_8_gram423_run0Rows.map Grid.ofRows
private theorem box36653_8_gram423_run0_eq : (box36653_8_gram419_right.bind (run row36653Orientation.signs 8 0x853053a85083a340a052405153a8a285508353808250)) = box36653_8_gram423_run0 := by decide +kernel

private def box36653_8_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram423_run0.bind (run row36653Orientation.signs 3 0x853053a85083))).map Grid.toRows)
private def box36653_8_gram423_run8 : Option (Grid 11) := box36653_8_gram423_run8Rows.map Grid.ofRows
private theorem box36653_8_gram423_run8_eq : (box36653_8_gram423_run0.bind (run row36653Orientation.signs 3 0x853053a85083)) = box36653_8_gram423_run8 := by decide +kernel

private theorem box36653_8_gram423_run : box36653_8_gram419_right.bind (run row36653Orientation.signs 11 0x853053a85083a340a052405153a8a285508353808250) = box36653_8_gram423_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a85083a340a052405153a8a285508353808250 box36653_8_gram423_run0_eq (box36653_8_gram423_run8_eq)

def box36653_8_gram423 : Tree 11 := .close 11 0x853053a85083a340a052405153a8a285508353808250
private theorem box36653_8_gram423_checked : box36653_8_gram423.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram419_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram423_run (by decide +kernel)

def box36653_8_gram419 : Tree 11 := .split 8 0xa083532053a8a3844380321040833180 5 8 (-71858036567558) box36653_8_gram420 box36653_8_gram423
private theorem box36653_8_gram419_checked : box36653_8_gram419.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram413_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram419_run box36653_8_gram419_left_eq box36653_8_gram419_right_eq box36653_8_gram420_checked box36653_8_gram423_checked

def box36653_8_gram413 : Tree 11 := .split 2 0x40512150 0 8 (122349429750258) box36653_8_gram414 box36653_8_gram419
private theorem box36653_8_gram413_checked : box36653_8_gram413.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram405_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram413_run box36653_8_gram413_left_eq box36653_8_gram413_right_eq box36653_8_gram414_checked box36653_8_gram419_checked

def box36653_8_gram405 : Tree 11 := .split 1 0x53a8 0 5 (122349429750258) box36653_8_gram406 box36653_8_gram413
private theorem box36653_8_gram405_checked : box36653_8_gram405.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram404_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram405_run box36653_8_gram405_left_eq box36653_8_gram405_right_eq box36653_8_gram406_checked box36653_8_gram413_checked

private theorem box36653_8_gram424_run : box36653_8_gram404_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram404_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram404_right

private def box36653_8_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram404_right 0 0 0 5 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram424_left : Option (Grid 11) := box36653_8_gram424_leftRows.map Grid.ofRows
private theorem box36653_8_gram424_left_eq : splitChild? row36653Orientation.signs box36653_8_gram404_right 0 0 0 5 (122349429750258) false = box36653_8_gram424_left := by decide +kernel

private def box36653_8_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram404_right 0 0 0 5 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram424_right : Option (Grid 11) := box36653_8_gram424_rightRows.map Grid.ofRows
private theorem box36653_8_gram424_right_eq : splitChild? row36653Orientation.signs box36653_8_gram404_right 0 0 0 5 (122349429750258) true = box36653_8_gram424_right := by decide +kernel

private def box36653_8_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram424_left.bind (run row36653Orientation.signs 5 0xa052a285405154802150))).map Grid.toRows)
private def box36653_8_gram425_run0 : Option (Grid 11) := box36653_8_gram425_run0Rows.map Grid.ofRows
private theorem box36653_8_gram425_run0_eq : (box36653_8_gram424_left.bind (run row36653Orientation.signs 5 0xa052a285405154802150)) = box36653_8_gram425_run0 := by decide +kernel

private theorem box36653_8_gram425_run : box36653_8_gram424_left.bind (run row36653Orientation.signs 5 0xa052a285405154802150) = box36653_8_gram425_run0 :=
  box36653_8_gram425_run0_eq

private def box36653_8_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram425_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram425_left : Option (Grid 11) := box36653_8_gram425_leftRows.map Grid.ofRows
private theorem box36653_8_gram425_left_eq : splitChild? row36653Orientation.signs box36653_8_gram425_run0 0 0 0 8 (122349429750258) false = box36653_8_gram425_left := by decide +kernel

private def box36653_8_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram425_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram425_right : Option (Grid 11) := box36653_8_gram425_rightRows.map Grid.ofRows
private theorem box36653_8_gram425_right_eq : splitChild? row36653Orientation.signs box36653_8_gram425_run0 0 0 0 8 (122349429750258) true = box36653_8_gram425_right := by decide +kernel

private def box36653_8_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram425_left.bind (run row36653Orientation.signs 8 0x4362425154a03240a0834263a052643254a142514380a34032104286a285a1856483a083405154804380318082508150))).map Grid.toRows)
private def box36653_8_gram426_run0 : Option (Grid 11) := box36653_8_gram426_run0Rows.map Grid.ofRows
private theorem box36653_8_gram426_run0_eq : (box36653_8_gram425_left.bind (run row36653Orientation.signs 8 0x4362425154a03240a0834263a052643254a142514380a34032104286a285a1856483a083405154804380318082508150)) = box36653_8_gram426_run0 := by decide +kernel

private def box36653_8_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram426_run0.bind (run row36653Orientation.signs 8 0x4362425154a03240a0834263a052643254a142514380a34032104286a285a185))).map Grid.toRows)
private def box36653_8_gram426_run8 : Option (Grid 11) := box36653_8_gram426_run8Rows.map Grid.ofRows
private theorem box36653_8_gram426_run8_eq : (box36653_8_gram426_run0.bind (run row36653Orientation.signs 8 0x4362425154a03240a0834263a052643254a142514380a34032104286a285a185)) = box36653_8_gram426_run8 := by decide +kernel

private def box36653_8_gram426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram426_run8.bind (run row36653Orientation.signs 8 0x4362425154a03240a0834263a0526432))).map Grid.toRows)
private def box36653_8_gram426_run16 : Option (Grid 11) := box36653_8_gram426_run16Rows.map Grid.ofRows
private theorem box36653_8_gram426_run16_eq : (box36653_8_gram426_run8.bind (run row36653Orientation.signs 8 0x4362425154a03240a0834263a0526432)) = box36653_8_gram426_run16 := by decide +kernel

private theorem box36653_8_gram426_run : box36653_8_gram425_left.bind (run row36653Orientation.signs 24 0x4362425154a03240a0834263a052643254a142514380a34032104286a285a1856483a083405154804380318082508150) = box36653_8_gram426_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x4362425154a03240a0834263a052643254a142514380a34032104286a285a1856483a083405154804380318082508150 box36653_8_gram426_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x4362425154a03240a0834263a052643254a142514380a34032104286a285a185 box36653_8_gram426_run8_eq (box36653_8_gram426_run16_eq))

def box36653_8_gram426 : Tree 11 := .close 24 0x4362425154a03240a0834263a052643254a142514380a34032104286a285a1856483a083405154804380318082508150
private theorem box36653_8_gram426_checked : box36653_8_gram426.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram425_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram426_run (by decide +kernel)

private def box36653_8_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram425_right.bind (run row36653Orientation.signs 8 0x504154a0a083a052405154a0a340a240421042866483a083405154804380a340a08340834081438082508150))).map Grid.toRows)
private def box36653_8_gram427_run0 : Option (Grid 11) := box36653_8_gram427_run0Rows.map Grid.ofRows
private theorem box36653_8_gram427_run0_eq : (box36653_8_gram425_right.bind (run row36653Orientation.signs 8 0x504154a0a083a052405154a0a340a240421042866483a083405154804380a340a08340834081438082508150)) = box36653_8_gram427_run0 := by decide +kernel

private def box36653_8_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram427_run0.bind (run row36653Orientation.signs 8 0x504154a0a083a052405154a0a340a240421042866483a08340515480))).map Grid.toRows)
private def box36653_8_gram427_run8 : Option (Grid 11) := box36653_8_gram427_run8Rows.map Grid.ofRows
private theorem box36653_8_gram427_run8_eq : (box36653_8_gram427_run0.bind (run row36653Orientation.signs 8 0x504154a0a083a052405154a0a340a240421042866483a08340515480)) = box36653_8_gram427_run8 := by decide +kernel

private def box36653_8_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram427_run8.bind (run row36653Orientation.signs 6 0x504154a0a083a052405154a0))).map Grid.toRows)
private def box36653_8_gram427_run16 : Option (Grid 11) := box36653_8_gram427_run16Rows.map Grid.ofRows
private theorem box36653_8_gram427_run16_eq : (box36653_8_gram427_run8.bind (run row36653Orientation.signs 6 0x504154a0a083a052405154a0)) = box36653_8_gram427_run16 := by decide +kernel

private theorem box36653_8_gram427_run : box36653_8_gram425_right.bind (run row36653Orientation.signs 22 0x504154a0a083a052405154a0a340a240421042866483a083405154804380a340a08340834081438082508150) = box36653_8_gram427_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x504154a0a083a052405154a0a340a240421042866483a083405154804380a340a08340834081438082508150 box36653_8_gram427_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x504154a0a083a052405154a0a340a240421042866483a08340515480 box36653_8_gram427_run8_eq (box36653_8_gram427_run16_eq))

def box36653_8_gram427 : Tree 11 := .close 22 0x504154a0a083a052405154a0a340a240421042866483a083405154804380a340a08340834081438082508150
private theorem box36653_8_gram427_checked : box36653_8_gram427.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram425_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram427_run (by decide +kernel)

def box36653_8_gram425 : Tree 11 := .split 5 0xa052a285405154802150 0 8 (122349429750258) box36653_8_gram426 box36653_8_gram427
private theorem box36653_8_gram425_checked : box36653_8_gram425.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram424_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram425_run box36653_8_gram425_left_eq box36653_8_gram425_right_eq box36653_8_gram426_checked box36653_8_gram427_checked

private def box36653_8_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram424_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_8_gram428_run0 : Option (Grid 11) := box36653_8_gram428_run0Rows.map Grid.ofRows
private theorem box36653_8_gram428_run0_eq : (box36653_8_gram424_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_8_gram428_run0 := by decide +kernel

private theorem box36653_8_gram428_run : box36653_8_gram424_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_8_gram428_run0 :=
  box36653_8_gram428_run0_eq

private def box36653_8_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram428_run0 0 0 0 8 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram428_left : Option (Grid 11) := box36653_8_gram428_leftRows.map Grid.ofRows
private theorem box36653_8_gram428_left_eq : splitChild? row36653Orientation.signs box36653_8_gram428_run0 0 0 0 8 (122349429750258) false = box36653_8_gram428_left := by decide +kernel

private def box36653_8_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram428_run0 0 0 0 8 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram428_right : Option (Grid 11) := box36653_8_gram428_rightRows.map Grid.ofRows
private theorem box36653_8_gram428_right_eq : splitChild? row36653Orientation.signs box36653_8_gram428_run0 0 0 0 8 (122349429750258) true = box36653_8_gram428_right := by decide +kernel

private def box36653_8_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram428_left.bind (run row36653Orientation.signs 8 0x6432326142516321324054206184426364324251405154a03240612042866483a0436043a0524380a285a083425140515480318082508150))).map Grid.toRows)
private def box36653_8_gram429_run0 : Option (Grid 11) := box36653_8_gram429_run0Rows.map Grid.ofRows
private theorem box36653_8_gram429_run0_eq : (box36653_8_gram428_left.bind (run row36653Orientation.signs 8 0x6432326142516321324054206184426364324251405154a03240612042866483a0436043a0524380a285a083425140515480318082508150)) = box36653_8_gram429_run0 := by decide +kernel

private def box36653_8_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram429_run0.bind (run row36653Orientation.signs 8 0x6432326142516321324054206184426364324251405154a03240612042866483a0436043a0524380))).map Grid.toRows)
private def box36653_8_gram429_run8 : Option (Grid 11) := box36653_8_gram429_run8Rows.map Grid.ofRows
private theorem box36653_8_gram429_run8_eq : (box36653_8_gram429_run0.bind (run row36653Orientation.signs 8 0x6432326142516321324054206184426364324251405154a03240612042866483a0436043a0524380)) = box36653_8_gram429_run8 := by decide +kernel

private def box36653_8_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram429_run8.bind (run row36653Orientation.signs 8 0x6432326142516321324054206184426364324251405154a0))).map Grid.toRows)
private def box36653_8_gram429_run16 : Option (Grid 11) := box36653_8_gram429_run16Rows.map Grid.ofRows
private theorem box36653_8_gram429_run16_eq : (box36653_8_gram429_run8.bind (run row36653Orientation.signs 8 0x6432326142516321324054206184426364324251405154a0)) = box36653_8_gram429_run16 := by decide +kernel

private def box36653_8_gram429_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram429_run16.bind (run row36653Orientation.signs 4 0x6432326142516321))).map Grid.toRows)
private def box36653_8_gram429_run24 : Option (Grid 11) := box36653_8_gram429_run24Rows.map Grid.ofRows
private theorem box36653_8_gram429_run24_eq : (box36653_8_gram429_run16.bind (run row36653Orientation.signs 4 0x6432326142516321)) = box36653_8_gram429_run24 := by decide +kernel

private theorem box36653_8_gram429_run : box36653_8_gram428_left.bind (run row36653Orientation.signs 28 0x6432326142516321324054206184426364324251405154a03240612042866483a0436043a0524380a285a083425140515480318082508150) = box36653_8_gram429_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x6432326142516321324054206184426364324251405154a03240612042866483a0436043a0524380a285a083425140515480318082508150 box36653_8_gram429_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x6432326142516321324054206184426364324251405154a03240612042866483a0436043a0524380 box36653_8_gram429_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x6432326142516321324054206184426364324251405154a0 box36653_8_gram429_run16_eq (box36653_8_gram429_run24_eq)))

def box36653_8_gram429 : Tree 11 := .close 28 0x6432326142516321324054206184426364324251405154a03240612042866483a0436043a0524380a285a083425140515480318082508150
private theorem box36653_8_gram429_checked : box36653_8_gram429.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram428_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram429_run (by decide +kernel)

private def box36653_8_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram428_right.bind (run row36653Orientation.signs 8 0xa051504154a0a150a140a084a083405154a0a340a083a340a083a052405154804380a285a38440834081438082508150))).map Grid.toRows)
private def box36653_8_gram430_run0 : Option (Grid 11) := box36653_8_gram430_run0Rows.map Grid.ofRows
private theorem box36653_8_gram430_run0_eq : (box36653_8_gram428_right.bind (run row36653Orientation.signs 8 0xa051504154a0a150a140a084a083405154a0a340a083a340a083a052405154804380a285a38440834081438082508150)) = box36653_8_gram430_run0 := by decide +kernel

private def box36653_8_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram430_run0.bind (run row36653Orientation.signs 8 0xa051504154a0a150a140a084a083405154a0a340a083a340a083a05240515480))).map Grid.toRows)
private def box36653_8_gram430_run8 : Option (Grid 11) := box36653_8_gram430_run8Rows.map Grid.ofRows
private theorem box36653_8_gram430_run8_eq : (box36653_8_gram430_run0.bind (run row36653Orientation.signs 8 0xa051504154a0a150a140a084a083405154a0a340a083a340a083a05240515480)) = box36653_8_gram430_run8 := by decide +kernel

private def box36653_8_gram430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram430_run8.bind (run row36653Orientation.signs 8 0xa051504154a0a150a140a084a0834051))).map Grid.toRows)
private def box36653_8_gram430_run16 : Option (Grid 11) := box36653_8_gram430_run16Rows.map Grid.ofRows
private theorem box36653_8_gram430_run16_eq : (box36653_8_gram430_run8.bind (run row36653Orientation.signs 8 0xa051504154a0a150a140a084a0834051)) = box36653_8_gram430_run16 := by decide +kernel

private theorem box36653_8_gram430_run : box36653_8_gram428_right.bind (run row36653Orientation.signs 24 0xa051504154a0a150a140a084a083405154a0a340a083a340a083a052405154804380a285a38440834081438082508150) = box36653_8_gram430_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa051504154a0a150a140a084a083405154a0a340a083a340a083a052405154804380a285a38440834081438082508150 box36653_8_gram430_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa051504154a0a150a140a084a083405154a0a340a083a340a083a05240515480 box36653_8_gram430_run8_eq (box36653_8_gram430_run16_eq))

def box36653_8_gram430 : Tree 11 := .close 24 0xa051504154a0a150a140a084a083405154a0a340a083a340a083a052405154804380a285a38440834081438082508150
private theorem box36653_8_gram430_checked : box36653_8_gram430.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram428_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram430_run (by decide +kernel)

def box36653_8_gram428 : Tree 11 := .split 2 0x40512150 0 8 (122349429750258) box36653_8_gram429 box36653_8_gram430
private theorem box36653_8_gram428_checked : box36653_8_gram428.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram424_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram428_run box36653_8_gram428_left_eq box36653_8_gram428_right_eq box36653_8_gram429_checked box36653_8_gram430_checked

def box36653_8_gram424 : Tree 11 := .split 0 0x0 0 5 (122349429750258) box36653_8_gram425 box36653_8_gram428
private theorem box36653_8_gram424_checked : box36653_8_gram424.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram404_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram424_run box36653_8_gram424_left_eq box36653_8_gram424_right_eq box36653_8_gram425_checked box36653_8_gram428_checked

def box36653_8_gram404 : Tree 11 := .split 0 0x0 5 8 (-46612339976207) box36653_8_gram405 box36653_8_gram424
private theorem box36653_8_gram404_checked : box36653_8_gram404.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram403_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram404_run box36653_8_gram404_left_eq box36653_8_gram404_right_eq box36653_8_gram405_checked box36653_8_gram424_checked

private def box36653_8_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram403_right.bind (run row36653Orientation.signs 3 0x408360838130))).map Grid.toRows)
private def box36653_8_gram431_run0 : Option (Grid 11) := box36653_8_gram431_run0Rows.map Grid.ofRows
private theorem box36653_8_gram431_run0_eq : (box36653_8_gram403_right.bind (run row36653Orientation.signs 3 0x408360838130)) = box36653_8_gram431_run0 := by decide +kernel

private theorem box36653_8_gram431_run : box36653_8_gram403_right.bind (run row36653Orientation.signs 3 0x408360838130) = box36653_8_gram431_run0 :=
  box36653_8_gram431_run0_eq

private def box36653_8_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram431_run0 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram431_left : Option (Grid 11) := box36653_8_gram431_leftRows.map Grid.ofRows
private theorem box36653_8_gram431_left_eq : splitChild? row36653Orientation.signs box36653_8_gram431_run0 0 0 5 8 (-46612339976207) false = box36653_8_gram431_left := by decide +kernel

private def box36653_8_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram431_run0 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram431_right : Option (Grid 11) := box36653_8_gram431_rightRows.map Grid.ofRows
private theorem box36653_8_gram431_right_eq : splitChild? row36653Orientation.signs box36653_8_gram431_run0 0 0 5 8 (-46612339976207) true = box36653_8_gram431_right := by decide +kernel

private theorem box36653_8_gram432_run : box36653_8_gram431_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram431_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram431_left

private def box36653_8_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram431_left 0 0 0 5 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram432_left : Option (Grid 11) := box36653_8_gram432_leftRows.map Grid.ofRows
private theorem box36653_8_gram432_left_eq : splitChild? row36653Orientation.signs box36653_8_gram431_left 0 0 0 5 (122349429750258) false = box36653_8_gram432_left := by decide +kernel

private def box36653_8_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram431_left 0 0 0 5 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram432_right : Option (Grid 11) := box36653_8_gram432_rightRows.map Grid.ofRows
private theorem box36653_8_gram432_right_eq : splitChild? row36653Orientation.signs box36653_8_gram431_left 0 0 0 5 (122349429750258) true = box36653_8_gram432_right := by decide +kernel

private def box36653_8_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram432_left.bind (run row36653Orientation.signs 3 0x815282102150))).map Grid.toRows)
private def box36653_8_gram433_run0 : Option (Grid 11) := box36653_8_gram433_run0Rows.map Grid.ofRows
private theorem box36653_8_gram433_run0_eq : (box36653_8_gram432_left.bind (run row36653Orientation.signs 3 0x815282102150)) = box36653_8_gram433_run0 := by decide +kernel

private theorem box36653_8_gram433_run : box36653_8_gram432_left.bind (run row36653Orientation.signs 3 0x815282102150) = box36653_8_gram433_run0 :=
  box36653_8_gram433_run0_eq

private def box36653_8_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram433_run0 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram433_left : Option (Grid 11) := box36653_8_gram433_leftRows.map Grid.ofRows
private theorem box36653_8_gram433_left_eq : splitChild? row36653Orientation.signs box36653_8_gram433_run0 0 0 0 8 (172840822932959) false = box36653_8_gram433_left := by decide +kernel

private def box36653_8_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram433_run0 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram433_right : Option (Grid 11) := box36653_8_gram433_rightRows.map Grid.ofRows
private theorem box36653_8_gram433_right_eq : splitChild? row36653Orientation.signs box36653_8_gram433_run0 0 0 0 8 (172840822932959) true = box36653_8_gram433_right := by decide +kernel

private def box36653_8_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram433_left.bind (run row36653Orientation.signs 5 0xa3844380531040833180))).map Grid.toRows)
private def box36653_8_gram434_run0 : Option (Grid 11) := box36653_8_gram434_run0Rows.map Grid.ofRows
private theorem box36653_8_gram434_run0_eq : (box36653_8_gram433_left.bind (run row36653Orientation.signs 5 0xa3844380531040833180)) = box36653_8_gram434_run0 := by decide +kernel

private theorem box36653_8_gram434_run : box36653_8_gram433_left.bind (run row36653Orientation.signs 5 0xa3844380531040833180) = box36653_8_gram434_run0 :=
  box36653_8_gram434_run0_eq

private def box36653_8_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram434_run0 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram434_left : Option (Grid 11) := box36653_8_gram434_leftRows.map Grid.ofRows
private theorem box36653_8_gram434_left_eq : splitChild? row36653Orientation.signs box36653_8_gram434_run0 0 0 5 8 (-71858036567558) false = box36653_8_gram434_left := by decide +kernel

private def box36653_8_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram434_run0 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram434_right : Option (Grid 11) := box36653_8_gram434_rightRows.map Grid.ofRows
private theorem box36653_8_gram434_right_eq : splitChild? row36653Orientation.signs box36653_8_gram434_run0 0 0 5 8 (-71858036567558) true = box36653_8_gram434_right := by decide +kernel

private def box36653_8_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram434_left.bind (run row36653Orientation.signs 8 0x83a5a385a3545431538053603150531053a831808150))).map Grid.toRows)
private def box36653_8_gram435_run0 : Option (Grid 11) := box36653_8_gram435_run0Rows.map Grid.ofRows
private theorem box36653_8_gram435_run0_eq : (box36653_8_gram434_left.bind (run row36653Orientation.signs 8 0x83a5a385a3545431538053603150531053a831808150)) = box36653_8_gram435_run0 := by decide +kernel

private def box36653_8_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram435_run0.bind (run row36653Orientation.signs 3 0x83a5a385a354))).map Grid.toRows)
private def box36653_8_gram435_run8 : Option (Grid 11) := box36653_8_gram435_run8Rows.map Grid.ofRows
private theorem box36653_8_gram435_run8_eq : (box36653_8_gram435_run0.bind (run row36653Orientation.signs 3 0x83a5a385a354)) = box36653_8_gram435_run8 := by decide +kernel

private theorem box36653_8_gram435_run : box36653_8_gram434_left.bind (run row36653Orientation.signs 11 0x83a5a385a3545431538053603150531053a831808150) = box36653_8_gram435_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x83a5a385a3545431538053603150531053a831808150 box36653_8_gram435_run0_eq (box36653_8_gram435_run8_eq)

def box36653_8_gram435 : Tree 11 := .close 11 0x83a5a385a3545431538053603150531053a831808150
private theorem box36653_8_gram435_checked : box36653_8_gram435.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram434_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram435_run (by decide +kernel)

private def box36653_8_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram434_right.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_8_gram436_run0 : Option (Grid 11) := box36653_8_gram436_run0Rows.map Grid.ofRows
private theorem box36653_8_gram436_run0_eq : (box36653_8_gram434_right.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_8_gram436_run0 := by decide +kernel

private theorem box36653_8_gram436_run : box36653_8_gram434_right.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_8_gram436_run0 :=
  box36653_8_gram436_run0_eq

def box36653_8_gram436 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_8_gram436_checked : box36653_8_gram436.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram434_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram436_run (by decide +kernel)

def box36653_8_gram434 : Tree 11 := .split 5 0xa3844380531040833180 5 8 (-71858036567558) box36653_8_gram435 box36653_8_gram436
private theorem box36653_8_gram434_checked : box36653_8_gram434.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram433_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram434_run box36653_8_gram434_left_eq box36653_8_gram434_right_eq box36653_8_gram435_checked box36653_8_gram436_checked

private def box36653_8_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram433_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354541053a84083a34243805360531042104286a2856083408331808210))).map Grid.toRows)
private def box36653_8_gram437_run0 : Option (Grid 11) := box36653_8_gram437_run0Rows.map Grid.ofRows
private theorem box36653_8_gram437_run0_eq : (box36653_8_gram433_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354541053a84083a34243805360531042104286a2856083408331808210)) = box36653_8_gram437_run0 := by decide +kernel

private def box36653_8_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram437_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354541053a84083a34243805360))).map Grid.toRows)
private def box36653_8_gram437_run8 : Option (Grid 11) := box36653_8_gram437_run8Rows.map Grid.ofRows
private theorem box36653_8_gram437_run8_eq : (box36653_8_gram437_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354541053a84083a34243805360)) = box36653_8_gram437_run8 := by decide +kernel

private def box36653_8_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram437_run8.bind (run row36653Orientation.signs 3 0x5032325053a8))).map Grid.toRows)
private def box36653_8_gram437_run16 : Option (Grid 11) := box36653_8_gram437_run16Rows.map Grid.ofRows
private theorem box36653_8_gram437_run16_eq : (box36653_8_gram437_run8.bind (run row36653Orientation.signs 3 0x5032325053a8)) = box36653_8_gram437_run16 := by decide +kernel

private theorem box36653_8_gram437_run : box36653_8_gram433_right.bind (run row36653Orientation.signs 19 0x5032325053a832a8a354541053a84083a34243805360531042104286a2856083408331808210) = box36653_8_gram437_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x5032325053a832a8a354541053a84083a34243805360531042104286a2856083408331808210 box36653_8_gram437_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x5032325053a832a8a354541053a84083a34243805360 box36653_8_gram437_run8_eq (box36653_8_gram437_run16_eq))

def box36653_8_gram437 : Tree 11 := .close 19 0x5032325053a832a8a354541053a84083a34243805360531042104286a2856083408331808210
private theorem box36653_8_gram437_checked : box36653_8_gram437.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram433_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram437_run (by decide +kernel)

def box36653_8_gram433 : Tree 11 := .split 3 0x815282102150 0 8 (172840822932959) box36653_8_gram434 box36653_8_gram437
private theorem box36653_8_gram433_checked : box36653_8_gram433.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram432_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram433_run box36653_8_gram433_left_eq box36653_8_gram433_right_eq box36653_8_gram434_checked box36653_8_gram437_checked

private def box36653_8_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram432_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_8_gram438_run0 : Option (Grid 11) := box36653_8_gram438_run0Rows.map Grid.ofRows
private theorem box36653_8_gram438_run0_eq : (box36653_8_gram432_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_8_gram438_run0 := by decide +kernel

private theorem box36653_8_gram438_run : box36653_8_gram432_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_8_gram438_run0 :=
  box36653_8_gram438_run0_eq

private def box36653_8_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram438_run0 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram438_left : Option (Grid 11) := box36653_8_gram438_leftRows.map Grid.ofRows
private theorem box36653_8_gram438_left_eq : splitChild? row36653Orientation.signs box36653_8_gram438_run0 0 0 0 8 (172840822932959) false = box36653_8_gram438_left := by decide +kernel

private def box36653_8_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram438_run0 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram438_right : Option (Grid 11) := box36653_8_gram438_rightRows.map Grid.ofRows
private theorem box36653_8_gram438_right_eq : splitChild? row36653Orientation.signs box36653_8_gram438_run0 0 0 0 8 (172840822932959) true = box36653_8_gram438_right := by decide +kernel

private def box36653_8_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram438_left.bind (run row36653Orientation.signs 8 0x5041546065204086645340536052543131506530652053a8a354605253606543605253a8a3546543438053405320541053a8a384408343803180))).map Grid.toRows)
private def box36653_8_gram439_run0 : Option (Grid 11) := box36653_8_gram439_run0Rows.map Grid.ofRows
private theorem box36653_8_gram439_run0_eq : (box36653_8_gram438_left.bind (run row36653Orientation.signs 8 0x5041546065204086645340536052543131506530652053a8a354605253606543605253a8a3546543438053405320541053a8a384408343803180)) = box36653_8_gram439_run0 := by decide +kernel

private def box36653_8_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram439_run0.bind (run row36653Orientation.signs 8 0x5041546065204086645340536052543131506530652053a8a354605253606543605253a8a35465434380))).map Grid.toRows)
private def box36653_8_gram439_run8 : Option (Grid 11) := box36653_8_gram439_run8Rows.map Grid.ofRows
private theorem box36653_8_gram439_run8_eq : (box36653_8_gram439_run0.bind (run row36653Orientation.signs 8 0x5041546065204086645340536052543131506530652053a8a354605253606543605253a8a35465434380)) = box36653_8_gram439_run8 := by decide +kernel

private def box36653_8_gram439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram439_run8.bind (run row36653Orientation.signs 8 0x5041546065204086645340536052543131506530652053a8a354))).map Grid.toRows)
private def box36653_8_gram439_run16 : Option (Grid 11) := box36653_8_gram439_run16Rows.map Grid.ofRows
private theorem box36653_8_gram439_run16_eq : (box36653_8_gram439_run8.bind (run row36653Orientation.signs 8 0x5041546065204086645340536052543131506530652053a8a354)) = box36653_8_gram439_run16 := by decide +kernel

private def box36653_8_gram439_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram439_run16.bind (run row36653Orientation.signs 5 0x50415460652040866453))).map Grid.toRows)
private def box36653_8_gram439_run24 : Option (Grid 11) := box36653_8_gram439_run24Rows.map Grid.ofRows
private theorem box36653_8_gram439_run24_eq : (box36653_8_gram439_run16.bind (run row36653Orientation.signs 5 0x50415460652040866453)) = box36653_8_gram439_run24 := by decide +kernel

private theorem box36653_8_gram439_run : box36653_8_gram438_left.bind (run row36653Orientation.signs 29 0x5041546065204086645340536052543131506530652053a8a354605253606543605253a8a3546543438053405320541053a8a384408343803180) = box36653_8_gram439_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x5041546065204086645340536052543131506530652053a8a354605253606543605253a8a3546543438053405320541053a8a384408343803180 box36653_8_gram439_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x5041546065204086645340536052543131506530652053a8a354605253606543605253a8a35465434380 box36653_8_gram439_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x5041546065204086645340536052543131506530652053a8a354 box36653_8_gram439_run16_eq (box36653_8_gram439_run24_eq)))

def box36653_8_gram439 : Tree 11 := .close 29 0x5041546065204086645340536052543131506530652053a8a354605253606543605253a8a3546543438053405320541053a8a384408343803180
private theorem box36653_8_gram439_checked : box36653_8_gram439.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram438_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram439_run (by decide +kernel)

private def box36653_8_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram438_right.bind (run row36653Orientation.signs 8 0x65326341653132603160635065206120438553a46143605264315431438031506530532053a832a86184a354408343805360532061205410321053a8a285a38464834083605265804380318081308210))).map Grid.toRows)
private def box36653_8_gram440_run0 : Option (Grid 11) := box36653_8_gram440_run0Rows.map Grid.ofRows
private theorem box36653_8_gram440_run0_eq : (box36653_8_gram438_right.bind (run row36653Orientation.signs 8 0x65326341653132603160635065206120438553a46143605264315431438031506530532053a832a86184a354408343805360532061205410321053a8a285a38464834083605265804380318081308210)) = box36653_8_gram440_run0 := by decide +kernel

private def box36653_8_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram440_run0.bind (run row36653Orientation.signs 8 0x65326341653132603160635065206120438553a46143605264315431438031506530532053a832a86184a354408343805360532061205410321053a8a285a384))).map Grid.toRows)
private def box36653_8_gram440_run8 : Option (Grid 11) := box36653_8_gram440_run8Rows.map Grid.ofRows
private theorem box36653_8_gram440_run8_eq : (box36653_8_gram440_run0.bind (run row36653Orientation.signs 8 0x65326341653132603160635065206120438553a46143605264315431438031506530532053a832a86184a354408343805360532061205410321053a8a285a384)) = box36653_8_gram440_run8 := by decide +kernel

private def box36653_8_gram440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram440_run8.bind (run row36653Orientation.signs 8 0x65326341653132603160635065206120438553a46143605264315431438031506530532053a832a86184a35440834380))).map Grid.toRows)
private def box36653_8_gram440_run16 : Option (Grid 11) := box36653_8_gram440_run16Rows.map Grid.ofRows
private theorem box36653_8_gram440_run16_eq : (box36653_8_gram440_run8.bind (run row36653Orientation.signs 8 0x65326341653132603160635065206120438553a46143605264315431438031506530532053a832a86184a35440834380)) = box36653_8_gram440_run16 := by decide +kernel

private def box36653_8_gram440_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram440_run16.bind (run row36653Orientation.signs 8 0x65326341653132603160635065206120438553a4614360526431543143803150))).map Grid.toRows)
private def box36653_8_gram440_run24 : Option (Grid 11) := box36653_8_gram440_run24Rows.map Grid.ofRows
private theorem box36653_8_gram440_run24_eq : (box36653_8_gram440_run16.bind (run row36653Orientation.signs 8 0x65326341653132603160635065206120438553a4614360526431543143803150)) = box36653_8_gram440_run24 := by decide +kernel

private def box36653_8_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram440_run24.bind (run row36653Orientation.signs 8 0x65326341653132603160635065206120))).map Grid.toRows)
private def box36653_8_gram440_run32 : Option (Grid 11) := box36653_8_gram440_run32Rows.map Grid.ofRows
private theorem box36653_8_gram440_run32_eq : (box36653_8_gram440_run24.bind (run row36653Orientation.signs 8 0x65326341653132603160635065206120)) = box36653_8_gram440_run32 := by decide +kernel

private theorem box36653_8_gram440_run : box36653_8_gram438_right.bind (run row36653Orientation.signs 40 0x65326341653132603160635065206120438553a46143605264315431438031506530532053a832a86184a354408343805360532061205410321053a8a285a38464834083605265804380318081308210) = box36653_8_gram440_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x65326341653132603160635065206120438553a46143605264315431438031506530532053a832a86184a354408343805360532061205410321053a8a285a38464834083605265804380318081308210 box36653_8_gram440_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x65326341653132603160635065206120438553a46143605264315431438031506530532053a832a86184a354408343805360532061205410321053a8a285a384 box36653_8_gram440_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x65326341653132603160635065206120438553a46143605264315431438031506530532053a832a86184a35440834380 box36653_8_gram440_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x65326341653132603160635065206120438553a4614360526431543143803150 box36653_8_gram440_run24_eq (box36653_8_gram440_run32_eq))))

def box36653_8_gram440 : Tree 11 := .close 40 0x65326341653132603160635065206120438553a46143605264315431438031506530532053a832a86184a354408343805360532061205410321053a8a285a38464834083605265804380318081308210
private theorem box36653_8_gram440_checked : box36653_8_gram440.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram438_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram440_run (by decide +kernel)

def box36653_8_gram438 : Tree 11 := .split 2 0x40512150 0 8 (172840822932959) box36653_8_gram439 box36653_8_gram440
private theorem box36653_8_gram438_checked : box36653_8_gram438.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram432_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram438_run box36653_8_gram438_left_eq box36653_8_gram438_right_eq box36653_8_gram439_checked box36653_8_gram440_checked

def box36653_8_gram432 : Tree 11 := .split 0 0x0 0 5 (122349429750258) box36653_8_gram433 box36653_8_gram438
private theorem box36653_8_gram432_checked : box36653_8_gram432.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram431_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram432_run box36653_8_gram432_left_eq box36653_8_gram432_right_eq box36653_8_gram433_checked box36653_8_gram438_checked

private def box36653_8_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram431_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_8_gram441_run0 : Option (Grid 11) := box36653_8_gram441_run0Rows.map Grid.ofRows
private theorem box36653_8_gram441_run0_eq : (box36653_8_gram431_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_8_gram441_run0 := by decide +kernel

private theorem box36653_8_gram441_run : box36653_8_gram431_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_8_gram441_run0 :=
  box36653_8_gram441_run0_eq

private def box36653_8_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram441_run0 0 0 0 5 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram441_left : Option (Grid 11) := box36653_8_gram441_leftRows.map Grid.ofRows
private theorem box36653_8_gram441_left_eq : splitChild? row36653Orientation.signs box36653_8_gram441_run0 0 0 0 5 (122349429750258) false = box36653_8_gram441_left := by decide +kernel

private def box36653_8_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram441_run0 0 0 0 5 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram441_right : Option (Grid 11) := box36653_8_gram441_rightRows.map Grid.ofRows
private theorem box36653_8_gram441_right_eq : splitChild? row36653Orientation.signs box36653_8_gram441_run0 0 0 0 5 (122349429750258) true = box36653_8_gram441_right := by decide +kernel

private def box36653_8_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram441_left.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_8_gram442_run0 : Option (Grid 11) := box36653_8_gram442_run0Rows.map Grid.ofRows
private theorem box36653_8_gram442_run0_eq : (box36653_8_gram441_left.bind (run row36653Orientation.signs 1 0x5320)) = box36653_8_gram442_run0 := by decide +kernel

private theorem box36653_8_gram442_run : box36653_8_gram441_left.bind (run row36653Orientation.signs 1 0x5320) = box36653_8_gram442_run0 :=
  box36653_8_gram442_run0_eq

private def box36653_8_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram442_run0 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram442_left : Option (Grid 11) := box36653_8_gram442_leftRows.map Grid.ofRows
private theorem box36653_8_gram442_left_eq : splitChild? row36653Orientation.signs box36653_8_gram442_run0 0 0 0 8 (172840822932959) false = box36653_8_gram442_left := by decide +kernel

private def box36653_8_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram442_run0 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram442_right : Option (Grid 11) := box36653_8_gram442_rightRows.map Grid.ofRows
private theorem box36653_8_gram442_right_eq : splitChild? row36653Orientation.signs box36653_8_gram442_run0 0 0 0 8 (172840822932959) true = box36653_8_gram442_right := by decide +kernel

private def box36653_8_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram442_left.bind (run row36653Orientation.signs 8 0x5430438553a4a3544051548043805410a38540834051548053804380))).map Grid.toRows)
private def box36653_8_gram443_run0 : Option (Grid 11) := box36653_8_gram443_run0Rows.map Grid.ofRows
private theorem box36653_8_gram443_run0_eq : (box36653_8_gram442_left.bind (run row36653Orientation.signs 8 0x5430438553a4a3544051548043805410a38540834051548053804380)) = box36653_8_gram443_run0 := by decide +kernel

private def box36653_8_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram443_run0.bind (run row36653Orientation.signs 6 0x5430438553a4a35440515480))).map Grid.toRows)
private def box36653_8_gram443_run8 : Option (Grid 11) := box36653_8_gram443_run8Rows.map Grid.ofRows
private theorem box36653_8_gram443_run8_eq : (box36653_8_gram443_run0.bind (run row36653Orientation.signs 6 0x5430438553a4a35440515480)) = box36653_8_gram443_run8 := by decide +kernel

private theorem box36653_8_gram443_run : box36653_8_gram442_left.bind (run row36653Orientation.signs 14 0x5430438553a4a3544051548043805410a38540834051548053804380) = box36653_8_gram443_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x5430438553a4a3544051548043805410a38540834051548053804380 box36653_8_gram443_run0_eq (box36653_8_gram443_run8_eq)

def box36653_8_gram443 : Tree 11 := .close 14 0x5430438553a4a3544051548043805410a38540834051548053804380
private theorem box36653_8_gram443_checked : box36653_8_gram443.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram442_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram443_run (by decide +kernel)

private def box36653_8_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram442_right.bind (run row36653Orientation.signs 8 0x8350853053a4a35454104385408343805410a385408353804380))).map Grid.toRows)
private def box36653_8_gram444_run0 : Option (Grid 11) := box36653_8_gram444_run0Rows.map Grid.ofRows
private theorem box36653_8_gram444_run0_eq : (box36653_8_gram442_right.bind (run row36653Orientation.signs 8 0x8350853053a4a35454104385408343805410a385408353804380)) = box36653_8_gram444_run0 := by decide +kernel

private def box36653_8_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram444_run0.bind (run row36653Orientation.signs 5 0x8350853053a4a3545410))).map Grid.toRows)
private def box36653_8_gram444_run8 : Option (Grid 11) := box36653_8_gram444_run8Rows.map Grid.ofRows
private theorem box36653_8_gram444_run8_eq : (box36653_8_gram444_run0.bind (run row36653Orientation.signs 5 0x8350853053a4a3545410)) = box36653_8_gram444_run8 := by decide +kernel

private theorem box36653_8_gram444_run : box36653_8_gram442_right.bind (run row36653Orientation.signs 13 0x8350853053a4a35454104385408343805410a385408353804380) = box36653_8_gram444_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x8350853053a4a35454104385408343805410a385408353804380 box36653_8_gram444_run0_eq (box36653_8_gram444_run8_eq)

def box36653_8_gram444 : Tree 11 := .close 13 0x8350853053a4a35454104385408343805410a385408353804380
private theorem box36653_8_gram444_checked : box36653_8_gram444.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram442_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram444_run (by decide +kernel)

def box36653_8_gram442 : Tree 11 := .split 1 0x5320 0 8 (172840822932959) box36653_8_gram443 box36653_8_gram444
private theorem box36653_8_gram442_checked : box36653_8_gram442.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram441_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram442_run box36653_8_gram442_left_eq box36653_8_gram442_right_eq box36653_8_gram443_checked box36653_8_gram444_checked

private def box36653_8_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram441_right.bind (run row36653Orientation.signs 8 0x53405410408365828152438061208210405121505320))).map Grid.toRows)
private def box36653_8_gram445_run0 : Option (Grid 11) := box36653_8_gram445_run0Rows.map Grid.ofRows
private theorem box36653_8_gram445_run0_eq : (box36653_8_gram441_right.bind (run row36653Orientation.signs 8 0x53405410408365828152438061208210405121505320)) = box36653_8_gram445_run0 := by decide +kernel

private def box36653_8_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram445_run0.bind (run row36653Orientation.signs 3 0x534054104083))).map Grid.toRows)
private def box36653_8_gram445_run8 : Option (Grid 11) := box36653_8_gram445_run8Rows.map Grid.ofRows
private theorem box36653_8_gram445_run8_eq : (box36653_8_gram445_run0.bind (run row36653Orientation.signs 3 0x534054104083)) = box36653_8_gram445_run8 := by decide +kernel

private theorem box36653_8_gram445_run : box36653_8_gram441_right.bind (run row36653Orientation.signs 11 0x53405410408365828152438061208210405121505320) = box36653_8_gram445_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x53405410408365828152438061208210405121505320 box36653_8_gram445_run0_eq (box36653_8_gram445_run8_eq)

private def box36653_8_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram445_run8 0 0 0 8 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram445_left : Option (Grid 11) := box36653_8_gram445_leftRows.map Grid.ofRows
private theorem box36653_8_gram445_left_eq : splitChild? row36653Orientation.signs box36653_8_gram445_run8 0 0 0 8 (172840822932959) false = box36653_8_gram445_left := by decide +kernel

private def box36653_8_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram445_run8 0 0 0 8 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram445_right : Option (Grid 11) := box36653_8_gram445_rightRows.map Grid.ofRows
private theorem box36653_8_gram445_right_eq : splitChild? row36653Orientation.signs box36653_8_gram445_run8 0 0 0 8 (172840822932959) true = box36653_8_gram445_right := by decide +kernel

private def box36653_8_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram445_left.bind (run row36653Orientation.signs 8 0x1084805481634063614360526531543131604385408553a4a354614360525410438540856584408365436431541043854085a3846184648340835380438031808150))).map Grid.toRows)
private def box36653_8_gram446_run0 : Option (Grid 11) := box36653_8_gram446_run0Rows.map Grid.ofRows
private theorem box36653_8_gram446_run0_eq : (box36653_8_gram445_left.bind (run row36653Orientation.signs 8 0x1084805481634063614360526531543131604385408553a4a354614360525410438540856584408365436431541043854085a3846184648340835380438031808150)) = box36653_8_gram446_run0 := by decide +kernel

private def box36653_8_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram446_run0.bind (run row36653Orientation.signs 8 0x1084805481634063614360526531543131604385408553a4a354614360525410438540856584408365436431541043854085))).map Grid.toRows)
private def box36653_8_gram446_run8 : Option (Grid 11) := box36653_8_gram446_run8Rows.map Grid.ofRows
private theorem box36653_8_gram446_run8_eq : (box36653_8_gram446_run0.bind (run row36653Orientation.signs 8 0x1084805481634063614360526531543131604385408553a4a354614360525410438540856584408365436431541043854085)) = box36653_8_gram446_run8 := by decide +kernel

private def box36653_8_gram446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram446_run8.bind (run row36653Orientation.signs 8 0x1084805481634063614360526531543131604385408553a4a3546143605254104385))).map Grid.toRows)
private def box36653_8_gram446_run16 : Option (Grid 11) := box36653_8_gram446_run16Rows.map Grid.ofRows
private theorem box36653_8_gram446_run16_eq : (box36653_8_gram446_run8.bind (run row36653Orientation.signs 8 0x1084805481634063614360526531543131604385408553a4a3546143605254104385)) = box36653_8_gram446_run16 := by decide +kernel

private def box36653_8_gram446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram446_run16.bind (run row36653Orientation.signs 8 0x108480548163406361436052653154313160))).map Grid.toRows)
private def box36653_8_gram446_run24 : Option (Grid 11) := box36653_8_gram446_run24Rows.map Grid.ofRows
private theorem box36653_8_gram446_run24_eq : (box36653_8_gram446_run16.bind (run row36653Orientation.signs 8 0x108480548163406361436052653154313160)) = box36653_8_gram446_run24 := by decide +kernel

private def box36653_8_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram446_run24.bind (run row36653Orientation.signs 1 0x1084))).map Grid.toRows)
private def box36653_8_gram446_run32 : Option (Grid 11) := box36653_8_gram446_run32Rows.map Grid.ofRows
private theorem box36653_8_gram446_run32_eq : (box36653_8_gram446_run24.bind (run row36653Orientation.signs 1 0x1084)) = box36653_8_gram446_run32 := by decide +kernel

private theorem box36653_8_gram446_run : box36653_8_gram445_left.bind (run row36653Orientation.signs 33 0x1084805481634063614360526531543131604385408553a4a354614360525410438540856584408365436431541043854085a3846184648340835380438031808150) = box36653_8_gram446_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x1084805481634063614360526531543131604385408553a4a354614360525410438540856584408365436431541043854085a3846184648340835380438031808150 box36653_8_gram446_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x1084805481634063614360526531543131604385408553a4a354614360525410438540856584408365436431541043854085 box36653_8_gram446_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x1084805481634063614360526531543131604385408553a4a3546143605254104385 box36653_8_gram446_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x108480548163406361436052653154313160 box36653_8_gram446_run24_eq (box36653_8_gram446_run32_eq))))

def box36653_8_gram446 : Tree 11 := .close 33 0x1084805481634063614360526531543131604385408553a4a354614360525410438540856584408365436431541043854085a3846184648340835380438031808150
private theorem box36653_8_gram446_checked : box36653_8_gram446.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram445_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram446_run (by decide +kernel)

private def box36653_8_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram445_right.bind (run row36653Orientation.signs 8 0x653263416531326031606120438553a4614360525431438553a46584a3546431538043803180534061205410a3846184648360834083815243808210))).map Grid.toRows)
private def box36653_8_gram447_run0 : Option (Grid 11) := box36653_8_gram447_run0Rows.map Grid.ofRows
private theorem box36653_8_gram447_run0_eq : (box36653_8_gram445_right.bind (run row36653Orientation.signs 8 0x653263416531326031606120438553a4614360525431438553a46584a3546431538043803180534061205410a3846184648360834083815243808210)) = box36653_8_gram447_run0 := by decide +kernel

private def box36653_8_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram447_run0.bind (run row36653Orientation.signs 8 0x653263416531326031606120438553a4614360525431438553a46584a3546431538043803180534061205410))).map Grid.toRows)
private def box36653_8_gram447_run8 : Option (Grid 11) := box36653_8_gram447_run8Rows.map Grid.ofRows
private theorem box36653_8_gram447_run8_eq : (box36653_8_gram447_run0.bind (run row36653Orientation.signs 8 0x653263416531326031606120438553a4614360525431438553a46584a3546431538043803180534061205410)) = box36653_8_gram447_run8 := by decide +kernel

private def box36653_8_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram447_run8.bind (run row36653Orientation.signs 8 0x653263416531326031606120438553a4614360525431438553a46584))).map Grid.toRows)
private def box36653_8_gram447_run16 : Option (Grid 11) := box36653_8_gram447_run16Rows.map Grid.ofRows
private theorem box36653_8_gram447_run16_eq : (box36653_8_gram447_run8.bind (run row36653Orientation.signs 8 0x653263416531326031606120438553a4614360525431438553a46584)) = box36653_8_gram447_run16 := by decide +kernel

private def box36653_8_gram447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram447_run16.bind (run row36653Orientation.signs 6 0x653263416531326031606120))).map Grid.toRows)
private def box36653_8_gram447_run24 : Option (Grid 11) := box36653_8_gram447_run24Rows.map Grid.ofRows
private theorem box36653_8_gram447_run24_eq : (box36653_8_gram447_run16.bind (run row36653Orientation.signs 6 0x653263416531326031606120)) = box36653_8_gram447_run24 := by decide +kernel

private theorem box36653_8_gram447_run : box36653_8_gram445_right.bind (run row36653Orientation.signs 30 0x653263416531326031606120438553a4614360525431438553a46584a3546431538043803180534061205410a3846184648360834083815243808210) = box36653_8_gram447_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x653263416531326031606120438553a4614360525431438553a46584a3546431538043803180534061205410a3846184648360834083815243808210 box36653_8_gram447_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x653263416531326031606120438553a4614360525431438553a46584a3546431538043803180534061205410 box36653_8_gram447_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x653263416531326031606120438553a4614360525431438553a46584 box36653_8_gram447_run16_eq (box36653_8_gram447_run24_eq)))

def box36653_8_gram447 : Tree 11 := .close 30 0x653263416531326031606120438553a4614360525431438553a46584a3546431538043803180534061205410a3846184648360834083815243808210
private theorem box36653_8_gram447_checked : box36653_8_gram447.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram445_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram447_run (by decide +kernel)

def box36653_8_gram445 : Tree 11 := .split 11 0x53405410408365828152438061208210405121505320 0 8 (172840822932959) box36653_8_gram446 box36653_8_gram447
private theorem box36653_8_gram445_checked : box36653_8_gram445.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram441_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram445_run box36653_8_gram445_left_eq box36653_8_gram445_right_eq box36653_8_gram446_checked box36653_8_gram447_checked

def box36653_8_gram441 : Tree 11 := .split 1 0x53a8 0 5 (122349429750258) box36653_8_gram442 box36653_8_gram445
private theorem box36653_8_gram441_checked : box36653_8_gram441.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram431_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram441_run box36653_8_gram441_left_eq box36653_8_gram441_right_eq box36653_8_gram442_checked box36653_8_gram445_checked

def box36653_8_gram431 : Tree 11 := .split 3 0x408360838130 5 8 (-46612339976207) box36653_8_gram432 box36653_8_gram441
private theorem box36653_8_gram431_checked : box36653_8_gram431.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram403_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram431_run box36653_8_gram431_left_eq box36653_8_gram431_right_eq box36653_8_gram432_checked box36653_8_gram441_checked

def box36653_8_gram403 : Tree 11 := .split 0 0x0 0 8 (147595126341609) box36653_8_gram404 box36653_8_gram431
theorem box36653_8_gram403_checked : box36653_8_gram403.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram402_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram403_run box36653_8_gram403_left_eq box36653_8_gram403_right_eq box36653_8_gram404_checked box36653_8_gram431_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
