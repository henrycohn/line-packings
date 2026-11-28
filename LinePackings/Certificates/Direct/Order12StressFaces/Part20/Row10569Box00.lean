module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10569 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10569_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10569Pattern row10569Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box10569_0_start : Option (Grid 12) := box10569_0_startRows.map Grid.ofRows
private theorem box10569_0_start_eq : (some (angleStart row10569Pattern row10569Cuts (203787883138514, 204157319045446))) = box10569_0_start := by decide +kernel

private def box10569_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_start.bind (run row10569Orientation.signs 12 0xb0a6a0412130321060a891a451a4a174a041a197ba85a083))).map Grid.toRows)
private def box10569_0_gram0_run0 : Option (Grid 12) := box10569_0_gram0_run0Rows.map Grid.ofRows
private theorem box10569_0_gram0_run0_eq : (box10569_0_start.bind (run row10569Orientation.signs 12 0xb0a6a0412130321060a891a451a4a174a041a197ba85a083)) = box10569_0_gram0_run0 := by decide +kernel

private theorem box10569_0_gram0_run : box10569_0_start.bind (run row10569Orientation.signs 12 0xb0a6a0412130321060a891a451a4a174a041a197ba85a083) = box10569_0_gram0_run0 :=
  box10569_0_gram0_run0_eq

private def box10569_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram0_run0 0 0 4 11 (-108883598559678) false).map Grid.toRows)
private def box10569_0_gram0_left : Option (Grid 12) := box10569_0_gram0_leftRows.map Grid.ofRows
private theorem box10569_0_gram0_left_eq : splitChild? row10569Orientation.signs box10569_0_gram0_run0 0 0 4 11 (-108883598559678) false = box10569_0_gram0_left := by decide +kernel

private def box10569_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram0_run0 0 0 4 11 (-108883598559678) true).map Grid.toRows)
private def box10569_0_gram0_right : Option (Grid 12) := box10569_0_gram0_rightRows.map Grid.ofRows
private theorem box10569_0_gram0_right_eq : splitChild? row10569Orientation.signs box10569_0_gram0_run0 0 0 4 11 (-108883598559678) true = box10569_0_gram0_right := by decide +kernel

private def box10569_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram0_left.bind (run row10569Orientation.signs 16 0x431040314380431040314380431090a440314380431040314380431040314380))).map Grid.toRows)
private def box10569_0_gram1_run0 : Option (Grid 12) := box10569_0_gram1_run0Rows.map Grid.ofRows
private theorem box10569_0_gram1_run0_eq : (box10569_0_gram0_left.bind (run row10569Orientation.signs 16 0x431040314380431040314380431090a440314380431040314380431040314380)) = box10569_0_gram1_run0 := by decide +kernel

private theorem box10569_0_gram1_run : box10569_0_gram0_left.bind (run row10569Orientation.signs 16 0x431040314380431040314380431090a440314380431040314380431040314380) = box10569_0_gram1_run0 :=
  box10569_0_gram1_run0_eq

private def box10569_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram1_run0 0 0 7 8 (78848912128280) false).map Grid.toRows)
private def box10569_0_gram1_left : Option (Grid 12) := box10569_0_gram1_leftRows.map Grid.ofRows
private theorem box10569_0_gram1_left_eq : splitChild? row10569Orientation.signs box10569_0_gram1_run0 0 0 7 8 (78848912128280) false = box10569_0_gram1_left := by decide +kernel

private def box10569_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram1_run0 0 0 7 8 (78848912128280) true).map Grid.toRows)
private def box10569_0_gram1_right : Option (Grid 12) := box10569_0_gram1_rightRows.map Grid.ofRows
private theorem box10569_0_gram1_right_eq : splitChild? row10569Orientation.signs box10569_0_gram1_run0 0 0 7 8 (78848912128280) true = box10569_0_gram1_right := by decide +kernel

private def box10569_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram1_left.bind (run row10569Orientation.signs 2 0x31848174))).map Grid.toRows)
private def box10569_0_gram2_run0 : Option (Grid 12) := box10569_0_gram2_run0Rows.map Grid.ofRows
private theorem box10569_0_gram2_run0_eq : (box10569_0_gram1_left.bind (run row10569Orientation.signs 2 0x31848174)) = box10569_0_gram2_run0 := by decide +kernel

private theorem box10569_0_gram2_run : box10569_0_gram1_left.bind (run row10569Orientation.signs 2 0x31848174) = box10569_0_gram2_run0 :=
  box10569_0_gram2_run0_eq

def box10569_0_gram2 : Tree 12 := .close 2 0x31848174
private theorem box10569_0_gram2_checked : box10569_0_gram2.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box10569_0_gram2_run (by decide +kernel)

private def box10569_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram1_right.bind (run row10569Orientation.signs 7 0x903193a7a38787a3a38787a3a387))).map Grid.toRows)
private def box10569_0_gram3_run0 : Option (Grid 12) := box10569_0_gram3_run0Rows.map Grid.ofRows
private theorem box10569_0_gram3_run0_eq : (box10569_0_gram1_right.bind (run row10569Orientation.signs 7 0x903193a7a38787a3a38787a3a387)) = box10569_0_gram3_run0 := by decide +kernel

private theorem box10569_0_gram3_run : box10569_0_gram1_right.bind (run row10569Orientation.signs 7 0x903193a7a38787a3a38787a3a387) = box10569_0_gram3_run0 :=
  box10569_0_gram3_run0_eq

private def box10569_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram3_run0 0 0 4 11 (-156520458802562) false).map Grid.toRows)
private def box10569_0_gram3_left : Option (Grid 12) := box10569_0_gram3_leftRows.map Grid.ofRows
private theorem box10569_0_gram3_left_eq : splitChild? row10569Orientation.signs box10569_0_gram3_run0 0 0 4 11 (-156520458802562) false = box10569_0_gram3_left := by decide +kernel

private def box10569_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram3_run0 0 0 4 11 (-156520458802562) true).map Grid.toRows)
private def box10569_0_gram3_right : Option (Grid 12) := box10569_0_gram3_rightRows.map Grid.ofRows
private theorem box10569_0_gram3_right_eq : splitChild? row10569Orientation.signs box10569_0_gram3_run0 0 0 4 11 (-156520458802562) true = box10569_0_gram3_right := by decide +kernel

private def box10569_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram3_left.bind (run row10569Orientation.signs 14 0x3091931090b6b9a490a4ba80b0a8b09660a8a08686baba94b984b084))).map Grid.toRows)
private def box10569_0_gram4_run0 : Option (Grid 12) := box10569_0_gram4_run0Rows.map Grid.ofRows
private theorem box10569_0_gram4_run0_eq : (box10569_0_gram3_left.bind (run row10569Orientation.signs 14 0x3091931090b6b9a490a4ba80b0a8b09660a8a08686baba94b984b084)) = box10569_0_gram4_run0 := by decide +kernel

private theorem box10569_0_gram4_run : box10569_0_gram3_left.bind (run row10569Orientation.signs 14 0x3091931090b6b9a490a4ba80b0a8b09660a8a08686baba94b984b084) = box10569_0_gram4_run0 :=
  box10569_0_gram4_run0_eq

def box10569_0_gram4 : Tree 12 := .close 14 0x3091931090b6b9a490a4ba80b0a8b09660a8a08686baba94b984b084
private theorem box10569_0_gram4_checked : box10569_0_gram4.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box10569_0_gram4_run (by decide +kernel)

private theorem box10569_0_gram5_run : box10569_0_gram3_right.bind (run row10569Orientation.signs 0 0x0) = box10569_0_gram3_right :=
  run_from_zero row10569Orientation.signs 0 box10569_0_gram3_right

private def box10569_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram3_right 0 0 7 8 (108083098531914) false).map Grid.toRows)
private def box10569_0_gram5_left : Option (Grid 12) := box10569_0_gram5_leftRows.map Grid.ofRows
private theorem box10569_0_gram5_left_eq : splitChild? row10569Orientation.signs box10569_0_gram3_right 0 0 7 8 (108083098531914) false = box10569_0_gram5_left := by decide +kernel

private def box10569_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram3_right 0 0 7 8 (108083098531914) true).map Grid.toRows)
private def box10569_0_gram5_right : Option (Grid 12) := box10569_0_gram5_rightRows.map Grid.ofRows
private theorem box10569_0_gram5_right_eq : splitChild? row10569Orientation.signs box10569_0_gram3_right 0 0 7 8 (108083098531914) true = box10569_0_gram5_right := by decide +kernel

private def box10569_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram5_left.bind (run row10569Orientation.signs 17 0xb0a6b09690a4ba94b984b08490849874a0818041403143a998a793a7a387a8748174))).map Grid.toRows)
private def box10569_0_gram6_run0 : Option (Grid 12) := box10569_0_gram6_run0Rows.map Grid.ofRows
private theorem box10569_0_gram6_run0_eq : (box10569_0_gram5_left.bind (run row10569Orientation.signs 17 0xb0a6b09690a4ba94b984b08490849874a0818041403143a998a793a7a387a8748174)) = box10569_0_gram6_run0 := by decide +kernel

private theorem box10569_0_gram6_run : box10569_0_gram5_left.bind (run row10569Orientation.signs 17 0xb0a6b09690a4ba94b984b08490849874a0818041403143a998a793a7a387a8748174) = box10569_0_gram6_run0 :=
  box10569_0_gram6_run0_eq

def box10569_0_gram6 : Tree 12 := .close 17 0xb0a6b09690a4ba94b984b08490849874a0818041403143a998a793a7a387a8748174
private theorem box10569_0_gram6_checked : box10569_0_gram6.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box10569_0_gram6_run (by decide +kernel)

private def box10569_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram5_right.bind (run row10569Orientation.signs 32 0xb09690a4b984b084987498a340b893a7a397b09690a4b984a041903140314310b9a893a860a898a793a74397a387b084a874a17487a37183403143a993a893a7a387a87498748174a873))).map Grid.toRows)
private def box10569_0_gram7_run0 : Option (Grid 12) := box10569_0_gram7_run0Rows.map Grid.ofRows
private theorem box10569_0_gram7_run0_eq : (box10569_0_gram5_right.bind (run row10569Orientation.signs 32 0xb09690a4b984b084987498a340b893a7a397b09690a4b984a041903140314310b9a893a860a898a793a74397a387b084a874a17487a37183403143a993a893a7a387a87498748174a873)) = box10569_0_gram7_run0 := by decide +kernel

private def box10569_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram7_run0.bind (run row10569Orientation.signs 5 0xb09690a4b984b0849874))).map Grid.toRows)
private def box10569_0_gram7_run32 : Option (Grid 12) := box10569_0_gram7_run32Rows.map Grid.ofRows
private theorem box10569_0_gram7_run32_eq : (box10569_0_gram7_run0.bind (run row10569Orientation.signs 5 0xb09690a4b984b0849874)) = box10569_0_gram7_run32 := by decide +kernel

private theorem box10569_0_gram7_run : box10569_0_gram5_right.bind (run row10569Orientation.signs 37 0xb09690a4b984b084987498a340b893a7a397b09690a4b984a041903140314310b9a893a860a898a793a74397a387b084a874a17487a37183403143a993a893a7a387a87498748174a873) = box10569_0_gram7_run32 :=
  run_from_eq row10569Orientation.signs 32 5 0xb09690a4b984b084987498a340b893a7a397b09690a4b984a041903140314310b9a893a860a898a793a74397a387b084a874a17487a37183403143a993a893a7a387a87498748174a873 box10569_0_gram7_run0_eq (box10569_0_gram7_run32_eq)

def box10569_0_gram7 : Tree 12 := .close 37 0xb09690a4b984b084987498a340b893a7a397b09690a4b984a041903140314310b9a893a860a898a793a74397a387b084a874a17487a37183403143a993a893a7a387a87498748174a873
private theorem box10569_0_gram7_checked : box10569_0_gram7.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box10569_0_gram7_run (by decide +kernel)

def box10569_0_gram5 : Tree 12 := .split 0 0x0 7 8 (108083098531914) box10569_0_gram6 box10569_0_gram7
private theorem box10569_0_gram5_checked : box10569_0_gram5.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box10569_0_gram5_run box10569_0_gram5_left_eq box10569_0_gram5_right_eq box10569_0_gram6_checked box10569_0_gram7_checked

def box10569_0_gram3 : Tree 12 := .split 7 0x903193a7a38787a3a38787a3a387 4 11 (-156520458802562) box10569_0_gram4 box10569_0_gram5
private theorem box10569_0_gram3_checked : box10569_0_gram3.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box10569_0_gram3_run box10569_0_gram3_left_eq box10569_0_gram3_right_eq box10569_0_gram4_checked box10569_0_gram5_checked

def box10569_0_gram1 : Tree 12 := .split 16 0x431040314380431040314380431090a440314380431040314380431040314380 7 8 (78848912128280) box10569_0_gram2 box10569_0_gram3
private theorem box10569_0_gram1_checked : box10569_0_gram1.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box10569_0_gram1_run box10569_0_gram1_left_eq box10569_0_gram1_right_eq box10569_0_gram2_checked box10569_0_gram3_checked

private def box10569_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram0_right.bind (run row10569Orientation.signs 15 0x431040314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10569_0_gram8_run0 : Option (Grid 12) := box10569_0_gram8_run0Rows.map Grid.ofRows
private theorem box10569_0_gram8_run0_eq : (box10569_0_gram0_right.bind (run row10569Orientation.signs 15 0x431040314380431040314380431040314380431040314380431040314380)) = box10569_0_gram8_run0 := by decide +kernel

private theorem box10569_0_gram8_run : box10569_0_gram0_right.bind (run row10569Orientation.signs 15 0x431040314380431040314380431040314380431040314380431040314380) = box10569_0_gram8_run0 :=
  box10569_0_gram8_run0_eq

private def box10569_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram8_run0 0 0 7 8 (78848912128280) false).map Grid.toRows)
private def box10569_0_gram8_left : Option (Grid 12) := box10569_0_gram8_leftRows.map Grid.ofRows
private theorem box10569_0_gram8_left_eq : splitChild? row10569Orientation.signs box10569_0_gram8_run0 0 0 7 8 (78848912128280) false = box10569_0_gram8_left := by decide +kernel

private def box10569_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram8_run0 0 0 7 8 (78848912128280) true).map Grid.toRows)
private def box10569_0_gram8_right : Option (Grid 12) := box10569_0_gram8_rightRows.map Grid.ofRows
private theorem box10569_0_gram8_right_eq : splitChild? row10569Orientation.signs box10569_0_gram8_run0 0 0 7 8 (78848912128280) true = box10569_0_gram8_right := by decide +kernel

private def box10569_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram8_left.bind (run row10569Orientation.signs 2 0x31848174))).map Grid.toRows)
private def box10569_0_gram9_run0 : Option (Grid 12) := box10569_0_gram9_run0Rows.map Grid.ofRows
private theorem box10569_0_gram9_run0_eq : (box10569_0_gram8_left.bind (run row10569Orientation.signs 2 0x31848174)) = box10569_0_gram9_run0 := by decide +kernel

private theorem box10569_0_gram9_run : box10569_0_gram8_left.bind (run row10569Orientation.signs 2 0x31848174) = box10569_0_gram9_run0 :=
  box10569_0_gram9_run0_eq

def box10569_0_gram9 : Tree 12 := .close 2 0x31848174
private theorem box10569_0_gram9_checked : box10569_0_gram9.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box10569_0_gram9_run (by decide +kernel)

private def box10569_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram8_right.bind (run row10569Orientation.signs 4 0x87a3a38787a39874))).map Grid.toRows)
private def box10569_0_gram10_run0 : Option (Grid 12) := box10569_0_gram10_run0Rows.map Grid.ofRows
private theorem box10569_0_gram10_run0_eq : (box10569_0_gram8_right.bind (run row10569Orientation.signs 4 0x87a3a38787a39874)) = box10569_0_gram10_run0 := by decide +kernel

private theorem box10569_0_gram10_run : box10569_0_gram8_right.bind (run row10569Orientation.signs 4 0x87a3a38787a39874) = box10569_0_gram10_run0 :=
  box10569_0_gram10_run0_eq

private def box10569_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram10_run0 0 0 4 11 (-61246738316794) false).map Grid.toRows)
private def box10569_0_gram10_left : Option (Grid 12) := box10569_0_gram10_leftRows.map Grid.ofRows
private theorem box10569_0_gram10_left_eq : splitChild? row10569Orientation.signs box10569_0_gram10_run0 0 0 4 11 (-61246738316794) false = box10569_0_gram10_left := by decide +kernel

private def box10569_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram10_run0 0 0 4 11 (-61246738316794) true).map Grid.toRows)
private def box10569_0_gram10_right : Option (Grid 12) := box10569_0_gram10_rightRows.map Grid.ofRows
private theorem box10569_0_gram10_right_eq : splitChild? row10569Orientation.signs box10569_0_gram10_run0 0 0 4 11 (-61246738316794) true = box10569_0_gram10_right := by decide +kernel

private theorem box10569_0_gram11_run : box10569_0_gram10_left.bind (run row10569Orientation.signs 0 0x0) = box10569_0_gram10_left :=
  run_from_zero row10569Orientation.signs 0 box10569_0_gram10_left

private def box10569_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram10_left 0 0 7 8 (108083098531914) false).map Grid.toRows)
private def box10569_0_gram11_left : Option (Grid 12) := box10569_0_gram11_leftRows.map Grid.ofRows
private theorem box10569_0_gram11_left_eq : splitChild? row10569Orientation.signs box10569_0_gram10_left 0 0 7 8 (108083098531914) false = box10569_0_gram11_left := by decide +kernel

private def box10569_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram10_left 0 0 7 8 (108083098531914) true).map Grid.toRows)
private def box10569_0_gram11_right : Option (Grid 12) := box10569_0_gram11_rightRows.map Grid.ofRows
private theorem box10569_0_gram11_right_eq : splitChild? row10569Orientation.signs box10569_0_gram10_left 0 0 7 8 (108083098531914) true = box10569_0_gram11_right := by decide +kernel

private def box10569_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram11_left.bind (run row10569Orientation.signs 4 0x3041438743818174))).map Grid.toRows)
private def box10569_0_gram12_run0 : Option (Grid 12) := box10569_0_gram12_run0Rows.map Grid.ofRows
private theorem box10569_0_gram12_run0_eq : (box10569_0_gram11_left.bind (run row10569Orientation.signs 4 0x3041438743818174)) = box10569_0_gram12_run0 := by decide +kernel

private theorem box10569_0_gram12_run : box10569_0_gram11_left.bind (run row10569Orientation.signs 4 0x3041438743818174) = box10569_0_gram12_run0 :=
  box10569_0_gram12_run0_eq

def box10569_0_gram12 : Tree 12 := .close 4 0x3041438743818174
private theorem box10569_0_gram12_checked : box10569_0_gram12.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box10569_0_gram12_run (by decide +kernel)

private def box10569_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram11_right.bind (run row10569Orientation.signs 27 0x304143a993a7a397937493414310403143104397403193a893a74397a38791a4a874a17487a3718393a893a7a387a87498748174a873))).map Grid.toRows)
private def box10569_0_gram13_run0 : Option (Grid 12) := box10569_0_gram13_run0Rows.map Grid.ofRows
private theorem box10569_0_gram13_run0_eq : (box10569_0_gram11_right.bind (run row10569Orientation.signs 27 0x304143a993a7a397937493414310403143104397403193a893a74397a38791a4a874a17487a3718393a893a7a387a87498748174a873)) = box10569_0_gram13_run0 := by decide +kernel

private theorem box10569_0_gram13_run : box10569_0_gram11_right.bind (run row10569Orientation.signs 27 0x304143a993a7a397937493414310403143104397403193a893a74397a38791a4a874a17487a3718393a893a7a387a87498748174a873) = box10569_0_gram13_run0 :=
  box10569_0_gram13_run0_eq

def box10569_0_gram13 : Tree 12 := .close 27 0x304143a993a7a397937493414310403143104397403193a893a74397a38791a4a874a17487a3718393a893a7a387a87498748174a873
private theorem box10569_0_gram13_checked : box10569_0_gram13.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box10569_0_gram13_run (by decide +kernel)

def box10569_0_gram11 : Tree 12 := .split 0 0x0 7 8 (108083098531914) box10569_0_gram12 box10569_0_gram13
private theorem box10569_0_gram11_checked : box10569_0_gram11.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box10569_0_gram11_run box10569_0_gram11_left_eq box10569_0_gram11_right_eq box10569_0_gram12_checked box10569_0_gram13_checked

private def box10569_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram10_right.bind (run row10569Orientation.signs 32 0x86ba85b9b974b741b2a6b1a5ba94b974b741b1a5ba94b974b741b1a5ba94b974b741b1a5ba94b974b741b1a5ba74b74185bab1a5ba85ba94b974b74185bab1a5ba85ba94b974b174b74185bab1a5ba74b741b1a598b4ba94b794b984b784b184))).map Grid.toRows)
private def box10569_0_gram14_run0 : Option (Grid 12) := box10569_0_gram14_run0Rows.map Grid.ofRows
private theorem box10569_0_gram14_run0_eq : (box10569_0_gram10_right.bind (run row10569Orientation.signs 32 0x86ba85b9b974b741b2a6b1a5ba94b974b741b1a5ba94b974b741b1a5ba94b974b741b1a5ba94b974b741b1a5ba74b74185bab1a5ba85ba94b974b74185bab1a5ba85ba94b974b174b74185bab1a5ba74b741b1a598b4ba94b794b984b784b184)) = box10569_0_gram14_run0 := by decide +kernel

private def box10569_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram14_run0.bind (run row10569Orientation.signs 16 0x86ba85b9b974b741b2a6b1a5ba94b974b741b1a5ba94b974b741b1a5ba94b974))).map Grid.toRows)
private def box10569_0_gram14_run32 : Option (Grid 12) := box10569_0_gram14_run32Rows.map Grid.ofRows
private theorem box10569_0_gram14_run32_eq : (box10569_0_gram14_run0.bind (run row10569Orientation.signs 16 0x86ba85b9b974b741b2a6b1a5ba94b974b741b1a5ba94b974b741b1a5ba94b974)) = box10569_0_gram14_run32 := by decide +kernel

private theorem box10569_0_gram14_run : box10569_0_gram10_right.bind (run row10569Orientation.signs 48 0x86ba85b9b974b741b2a6b1a5ba94b974b741b1a5ba94b974b741b1a5ba94b974b741b1a5ba94b974b741b1a5ba74b74185bab1a5ba85ba94b974b74185bab1a5ba85ba94b974b174b74185bab1a5ba74b741b1a598b4ba94b794b984b784b184) = box10569_0_gram14_run32 :=
  run_from_eq row10569Orientation.signs 32 16 0x86ba85b9b974b741b2a6b1a5ba94b974b741b1a5ba94b974b741b1a5ba94b974b741b1a5ba94b974b741b1a5ba74b74185bab1a5ba85ba94b974b74185bab1a5ba85ba94b974b174b74185bab1a5ba74b741b1a598b4ba94b794b984b784b184 box10569_0_gram14_run0_eq (box10569_0_gram14_run32_eq)

private def box10569_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram14_run32 0 0 7 8 (108083098531914) false).map Grid.toRows)
private def box10569_0_gram14_left : Option (Grid 12) := box10569_0_gram14_leftRows.map Grid.ofRows
private theorem box10569_0_gram14_left_eq : splitChild? row10569Orientation.signs box10569_0_gram14_run32 0 0 7 8 (108083098531914) false = box10569_0_gram14_left := by decide +kernel

private def box10569_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_0_gram14_run32 0 0 7 8 (108083098531914) true).map Grid.toRows)
private def box10569_0_gram14_right : Option (Grid 12) := box10569_0_gram14_rightRows.map Grid.ofRows
private theorem box10569_0_gram14_right_eq : splitChild? row10569Orientation.signs box10569_0_gram14_run32 0 0 7 8 (108083098531914) true = box10569_0_gram14_right := by decide +kernel

private def box10569_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram14_left.bind (run row10569Orientation.signs 12 0xa052a081a28050a882968295a87498748174a074708392b1))).map Grid.toRows)
private def box10569_0_gram15_run0 : Option (Grid 12) := box10569_0_gram15_run0Rows.map Grid.ofRows
private theorem box10569_0_gram15_run0_eq : (box10569_0_gram14_left.bind (run row10569Orientation.signs 12 0xa052a081a28050a882968295a87498748174a074708392b1)) = box10569_0_gram15_run0 := by decide +kernel

private theorem box10569_0_gram15_run : box10569_0_gram14_left.bind (run row10569Orientation.signs 12 0xa052a081a28050a882968295a87498748174a074708392b1) = box10569_0_gram15_run0 :=
  box10569_0_gram15_run0_eq

def box10569_0_gram15 : Tree 12 := .close 12 0xa052a081a28050a882968295a87498748174a074708392b1
private theorem box10569_0_gram15_checked : box10569_0_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box10569_0_gram15_run (by decide +kernel)

private def box10569_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_0_gram14_right.bind (run row10569Orientation.signs 12 0xa085a87487a3506285b965a860a8a387b984a8749874a873))).map Grid.toRows)
private def box10569_0_gram16_run0 : Option (Grid 12) := box10569_0_gram16_run0Rows.map Grid.ofRows
private theorem box10569_0_gram16_run0_eq : (box10569_0_gram14_right.bind (run row10569Orientation.signs 12 0xa085a87487a3506285b965a860a8a387b984a8749874a873)) = box10569_0_gram16_run0 := by decide +kernel

private theorem box10569_0_gram16_run : box10569_0_gram14_right.bind (run row10569Orientation.signs 12 0xa085a87487a3506285b965a860a8a387b984a8749874a873) = box10569_0_gram16_run0 :=
  box10569_0_gram16_run0_eq

def box10569_0_gram16 : Tree 12 := .close 12 0xa085a87487a3506285b965a860a8a387b984a8749874a873
private theorem box10569_0_gram16_checked : box10569_0_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box10569_0_gram16_run (by decide +kernel)

def box10569_0_gram14 : Tree 12 := .split 48 0x86ba85b9b974b741b2a6b1a5ba94b974b741b1a5ba94b974b741b1a5ba94b974b741b1a5ba94b974b741b1a5ba74b74185bab1a5ba85ba94b974b74185bab1a5ba85ba94b974b174b74185bab1a5ba74b741b1a598b4ba94b794b984b784b184 7 8 (108083098531914) box10569_0_gram15 box10569_0_gram16
private theorem box10569_0_gram14_checked : box10569_0_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box10569_0_gram14_run box10569_0_gram14_left_eq box10569_0_gram14_right_eq box10569_0_gram15_checked box10569_0_gram16_checked

def box10569_0_gram10 : Tree 12 := .split 4 0x87a3a38787a39874 4 11 (-61246738316794) box10569_0_gram11 box10569_0_gram14
private theorem box10569_0_gram10_checked : box10569_0_gram10.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box10569_0_gram10_run box10569_0_gram10_left_eq box10569_0_gram10_right_eq box10569_0_gram11_checked box10569_0_gram14_checked

def box10569_0_gram8 : Tree 12 := .split 15 0x431040314380431040314380431040314380431040314380431040314380 7 8 (78848912128280) box10569_0_gram9 box10569_0_gram10
private theorem box10569_0_gram8_checked : box10569_0_gram8.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_0_gram8_run box10569_0_gram8_left_eq box10569_0_gram8_right_eq box10569_0_gram9_checked box10569_0_gram10_checked

def box10569_0_gram0 : Tree 12 := .split 12 0xb0a6a0412130321060a891a451a4a174a041a197ba85a083 4 11 (-108883598559678) box10569_0_gram1 box10569_0_gram8
private theorem box10569_0_gram0_checked : box10569_0_gram0.checkToFrom row10569Orientation.signs (fun _ => false) box10569_0_start = true :=
  Tree.checkToFrom_split_eq box10569_0_gram0_run box10569_0_gram0_left_eq box10569_0_gram0_right_eq box10569_0_gram1_checked box10569_0_gram8_checked

def box10569_0 : CoherenceTree 12 := .box box10569_0_gram0

theorem box10569_0_checked : box10569_0.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10569Pattern) (s := row10569Orientation.signs) (cuts := row10569Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box10569_0_gram0)
    box10569_0_start_eq box10569_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
