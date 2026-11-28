module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box00.Bounds

/-! # Gram checks for row 12134 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_0_gram88_run : box12134_0_gram0_right.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram0_right :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram0_right

private def box12134_0_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram0_right 0 0 3 10 (-108883598559678) false).map Grid.toRows)
private def box12134_0_gram88_left : Option (Grid 12) := box12134_0_gram88_leftRows.map Grid.ofRows
private theorem box12134_0_gram88_left_eq : splitChild? row12134Orientation.signs box12134_0_gram0_right 0 0 3 10 (-108883598559678) false = box12134_0_gram88_left := by decide +kernel

private def box12134_0_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram0_right 0 0 3 10 (-108883598559678) true).map Grid.toRows)
private def box12134_0_gram88_right : Option (Grid 12) := box12134_0_gram88_rightRows.map Grid.ofRows
private theorem box12134_0_gram88_right_eq : splitChild? row12134Orientation.signs box12134_0_gram0_right 0 0 3 10 (-108883598559678) true = box12134_0_gram88_right := by decide +kernel

private def box12134_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram88_left.bind (run row12134Orientation.signs 1 0x43a7))).map Grid.toRows)
private def box12134_0_gram89_run0 : Option (Grid 12) := box12134_0_gram89_run0Rows.map Grid.ofRows
private theorem box12134_0_gram89_run0_eq : (box12134_0_gram88_left.bind (run row12134Orientation.signs 1 0x43a7)) = box12134_0_gram89_run0 := by decide +kernel

private theorem box12134_0_gram89_run : box12134_0_gram88_left.bind (run row12134Orientation.signs 1 0x43a7) = box12134_0_gram89_run0 :=
  box12134_0_gram89_run0_eq

private def box12134_0_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram89_run0 0 0 9 10 (108883598559678) false).map Grid.toRows)
private def box12134_0_gram89_left : Option (Grid 12) := box12134_0_gram89_leftRows.map Grid.ofRows
private theorem box12134_0_gram89_left_eq : splitChild? row12134Orientation.signs box12134_0_gram89_run0 0 0 9 10 (108883598559678) false = box12134_0_gram89_left := by decide +kernel

private def box12134_0_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram89_run0 0 0 9 10 (108883598559678) true).map Grid.toRows)
private def box12134_0_gram89_right : Option (Grid 12) := box12134_0_gram89_rightRows.map Grid.ofRows
private theorem box12134_0_gram89_right_eq : splitChild? row12134Orientation.signs box12134_0_gram89_run0 0 0 9 10 (108883598559678) true = box12134_0_gram89_right := by decide +kernel

private def box12134_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram89_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_0_gram90_run0 : Option (Grid 12) := box12134_0_gram90_run0Rows.map Grid.ofRows
private theorem box12134_0_gram90_run0_eq : (box12134_0_gram89_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_0_gram90_run0 := by decide +kernel

private theorem box12134_0_gram90_run : box12134_0_gram89_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_0_gram90_run0 :=
  box12134_0_gram90_run0_eq

private def box12134_0_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram90_run0 0 0 3 9 (156520458802562) false).map Grid.toRows)
private def box12134_0_gram90_left : Option (Grid 12) := box12134_0_gram90_leftRows.map Grid.ofRows
private theorem box12134_0_gram90_left_eq : splitChild? row12134Orientation.signs box12134_0_gram90_run0 0 0 3 9 (156520458802562) false = box12134_0_gram90_left := by decide +kernel

private def box12134_0_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram90_run0 0 0 3 9 (156520458802562) true).map Grid.toRows)
private def box12134_0_gram90_right : Option (Grid 12) := box12134_0_gram90_rightRows.map Grid.ofRows
private theorem box12134_0_gram90_right_eq : splitChild? row12134Orientation.signs box12134_0_gram90_run0 0 0 3 9 (156520458802562) true = box12134_0_gram90_right := by decide +kernel

private theorem box12134_0_gram91_run : box12134_0_gram90_left.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram90_left :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram90_left

private def box12134_0_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram90_left 0 0 3 10 (-156520458802562) false).map Grid.toRows)
private def box12134_0_gram91_left : Option (Grid 12) := box12134_0_gram91_leftRows.map Grid.ofRows
private theorem box12134_0_gram91_left_eq : splitChild? row12134Orientation.signs box12134_0_gram90_left 0 0 3 10 (-156520458802562) false = box12134_0_gram91_left := by decide +kernel

private def box12134_0_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram90_left 0 0 3 10 (-156520458802562) true).map Grid.toRows)
private def box12134_0_gram91_right : Option (Grid 12) := box12134_0_gram91_rightRows.map Grid.ofRows
private theorem box12134_0_gram91_right_eq : splitChild? row12134Orientation.signs box12134_0_gram90_left 0 0 3 10 (-156520458802562) true = box12134_0_gram91_right := by decide +kernel

private def box12134_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram91_left.bind (run row12134Orientation.signs 9 0x91749783918381738743849343a787a3a873))).map Grid.toRows)
private def box12134_0_gram92_run0 : Option (Grid 12) := box12134_0_gram92_run0Rows.map Grid.ofRows
private theorem box12134_0_gram92_run0_eq : (box12134_0_gram91_left.bind (run row12134Orientation.signs 9 0x91749783918381738743849343a787a3a873)) = box12134_0_gram92_run0 := by decide +kernel

private theorem box12134_0_gram92_run : box12134_0_gram91_left.bind (run row12134Orientation.signs 9 0x91749783918381738743849343a787a3a873) = box12134_0_gram92_run0 :=
  box12134_0_gram92_run0_eq

def box12134_0_gram92 : Tree 12 := .close 9 0x91749783918381738743849343a787a3a873
private theorem box12134_0_gram92_checked : box12134_0_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram91_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram92_run (by decide +kernel)

private def box12134_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram91_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_0_gram93_run0 : Option (Grid 12) := box12134_0_gram93_run0Rows.map Grid.ofRows
private theorem box12134_0_gram93_run0_eq : (box12134_0_gram91_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_0_gram93_run0 := by decide +kernel

private theorem box12134_0_gram93_run : box12134_0_gram91_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_0_gram93_run0 :=
  box12134_0_gram93_run0_eq

private def box12134_0_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram93_run0 0 0 9 10 (61246738316794) false).map Grid.toRows)
private def box12134_0_gram93_left : Option (Grid 12) := box12134_0_gram93_leftRows.map Grid.ofRows
private theorem box12134_0_gram93_left_eq : splitChild? row12134Orientation.signs box12134_0_gram93_run0 0 0 9 10 (61246738316794) false = box12134_0_gram93_left := by decide +kernel

private def box12134_0_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram93_run0 0 0 9 10 (61246738316794) true).map Grid.toRows)
private def box12134_0_gram93_right : Option (Grid 12) := box12134_0_gram93_rightRows.map Grid.ofRows
private theorem box12134_0_gram93_right_eq : splitChild? row12134Orientation.signs box12134_0_gram93_run0 0 0 9 10 (61246738316794) true = box12134_0_gram93_right := by decide +kernel

private def box12134_0_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram93_left.bind (run row12134Orientation.signs 5 0xb4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_0_gram94_run0 : Option (Grid 12) := box12134_0_gram94_run0Rows.map Grid.ofRows
private theorem box12134_0_gram94_run0_eq : (box12134_0_gram93_left.bind (run row12134Orientation.signs 5 0xb4a943a9a9b4b4a997a4)) = box12134_0_gram94_run0 := by decide +kernel

private theorem box12134_0_gram94_run : box12134_0_gram93_left.bind (run row12134Orientation.signs 5 0xb4a943a9a9b4b4a997a4) = box12134_0_gram94_run0 :=
  box12134_0_gram94_run0_eq

private def box12134_0_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram94_run0 0 0 3 9 (132702028681120) false).map Grid.toRows)
private def box12134_0_gram94_left : Option (Grid 12) := box12134_0_gram94_leftRows.map Grid.ofRows
private theorem box12134_0_gram94_left_eq : splitChild? row12134Orientation.signs box12134_0_gram94_run0 0 0 3 9 (132702028681120) false = box12134_0_gram94_left := by decide +kernel

private def box12134_0_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram94_run0 0 0 3 9 (132702028681120) true).map Grid.toRows)
private def box12134_0_gram94_right : Option (Grid 12) := box12134_0_gram94_rightRows.map Grid.ofRows
private theorem box12134_0_gram94_right_eq : splitChild? row12134Orientation.signs box12134_0_gram94_run0 0 0 3 9 (132702028681120) true = box12134_0_gram94_right := by decide +kernel

private def box12134_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram94_left.bind (run row12134Orientation.signs 8 0xa3b9b3a9b3a7a397a9b4b794b3949783))).map Grid.toRows)
private def box12134_0_gram95_run0 : Option (Grid 12) := box12134_0_gram95_run0Rows.map Grid.ofRows
private theorem box12134_0_gram95_run0_eq : (box12134_0_gram94_left.bind (run row12134Orientation.signs 8 0xa3b9b3a9b3a7a397a9b4b794b3949783)) = box12134_0_gram95_run0 := by decide +kernel

private theorem box12134_0_gram95_run : box12134_0_gram94_left.bind (run row12134Orientation.signs 8 0xa3b9b3a9b3a7a397a9b4b794b3949783) = box12134_0_gram95_run0 :=
  box12134_0_gram95_run0_eq

def box12134_0_gram95 : Tree 12 := .close 8 0xa3b9b3a9b3a7a397a9b4b794b3949783
private theorem box12134_0_gram95_checked : box12134_0_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram94_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram95_run (by decide +kernel)

private def box12134_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram94_right.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a9a9b484938193))).map Grid.toRows)
private def box12134_0_gram96_run0 : Option (Grid 12) := box12134_0_gram96_run0Rows.map Grid.ofRows
private theorem box12134_0_gram96_run0_eq : (box12134_0_gram94_right.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a9a9b484938193)) = box12134_0_gram96_run0 := by decide +kernel

private theorem box12134_0_gram96_run : box12134_0_gram94_right.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a9a9b484938193) = box12134_0_gram96_run0 :=
  box12134_0_gram96_run0_eq

def box12134_0_gram96 : Tree 12 := .close 9 0x3194917497a39783874143a9a9b484938193
private theorem box12134_0_gram96_checked : box12134_0_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram94_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram96_run (by decide +kernel)

def box12134_0_gram94 : Tree 12 := .split 5 0xb4a943a9a9b4b4a997a4 3 9 (132702028681120) box12134_0_gram95 box12134_0_gram96
private theorem box12134_0_gram94_checked : box12134_0_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram93_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram94_run box12134_0_gram94_left_eq box12134_0_gram94_right_eq box12134_0_gram95_checked box12134_0_gram96_checked

private def box12134_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram93_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_0_gram97_run0 : Option (Grid 12) := box12134_0_gram97_run0Rows.map Grid.ofRows
private theorem box12134_0_gram97_run0_eq : (box12134_0_gram93_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_0_gram97_run0 := by decide +kernel

private theorem box12134_0_gram97_run : box12134_0_gram93_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_0_gram97_run0 :=
  box12134_0_gram97_run0_eq

private def box12134_0_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram97_run0 0 0 3 9 (132702028681120) false).map Grid.toRows)
private def box12134_0_gram97_left : Option (Grid 12) := box12134_0_gram97_leftRows.map Grid.ofRows
private theorem box12134_0_gram97_left_eq : splitChild? row12134Orientation.signs box12134_0_gram97_run0 0 0 3 9 (132702028681120) false = box12134_0_gram97_left := by decide +kernel

private def box12134_0_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram97_run0 0 0 3 9 (132702028681120) true).map Grid.toRows)
private def box12134_0_gram97_right : Option (Grid 12) := box12134_0_gram97_rightRows.map Grid.ofRows
private theorem box12134_0_gram97_right_eq : splitChild? row12134Orientation.signs box12134_0_gram97_run0 0 0 3 9 (132702028681120) true = box12134_0_gram97_right := by decide +kernel

private def box12134_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram97_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_0_gram98_run0 : Option (Grid 12) := box12134_0_gram98_run0Rows.map Grid.ofRows
private theorem box12134_0_gram98_run0_eq : (box12134_0_gram97_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_0_gram98_run0 := by decide +kernel

private theorem box12134_0_gram98_run : box12134_0_gram97_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_0_gram98_run0 :=
  box12134_0_gram98_run0_eq

private def box12134_0_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram98_run0 0 0 3 10 (-132702028681120) false).map Grid.toRows)
private def box12134_0_gram98_left : Option (Grid 12) := box12134_0_gram98_leftRows.map Grid.ofRows
private theorem box12134_0_gram98_left_eq : splitChild? row12134Orientation.signs box12134_0_gram98_run0 0 0 3 10 (-132702028681120) false = box12134_0_gram98_left := by decide +kernel

private def box12134_0_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram98_run0 0 0 3 10 (-132702028681120) true).map Grid.toRows)
private def box12134_0_gram98_right : Option (Grid 12) := box12134_0_gram98_rightRows.map Grid.ofRows
private theorem box12134_0_gram98_right_eq : splitChild? row12134Orientation.signs box12134_0_gram98_run0 0 0 3 10 (-132702028681120) true = box12134_0_gram98_right := by decide +kernel

private def box12134_0_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram98_left.bind (run row12134Orientation.signs 6 0x917497839183817387a3a893))).map Grid.toRows)
private def box12134_0_gram99_run0 : Option (Grid 12) := box12134_0_gram99_run0Rows.map Grid.ofRows
private theorem box12134_0_gram99_run0_eq : (box12134_0_gram98_left.bind (run row12134Orientation.signs 6 0x917497839183817387a3a893)) = box12134_0_gram99_run0 := by decide +kernel

private theorem box12134_0_gram99_run : box12134_0_gram98_left.bind (run row12134Orientation.signs 6 0x917497839183817387a3a893) = box12134_0_gram99_run0 :=
  box12134_0_gram99_run0_eq

def box12134_0_gram99 : Tree 12 := .close 6 0x917497839183817387a3a893
private theorem box12134_0_gram99_checked : box12134_0_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram98_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram99_run (by decide +kernel)

private def box12134_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram98_right.bind (run row12134Orientation.signs 11 0x97839741874197bab794849397839183817387a3a893))).map Grid.toRows)
private def box12134_0_gram100_run0 : Option (Grid 12) := box12134_0_gram100_run0Rows.map Grid.ofRows
private theorem box12134_0_gram100_run0_eq : (box12134_0_gram98_right.bind (run row12134Orientation.signs 11 0x97839741874197bab794849397839183817387a3a893)) = box12134_0_gram100_run0 := by decide +kernel

private theorem box12134_0_gram100_run : box12134_0_gram98_right.bind (run row12134Orientation.signs 11 0x97839741874197bab794849397839183817387a3a893) = box12134_0_gram100_run0 :=
  box12134_0_gram100_run0_eq

def box12134_0_gram100 : Tree 12 := .close 11 0x97839741874197bab794849397839183817387a3a893
private theorem box12134_0_gram100_checked : box12134_0_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram98_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram100_run (by decide +kernel)

def box12134_0_gram98 : Tree 12 := .split 1 0x8193 3 10 (-132702028681120) box12134_0_gram99 box12134_0_gram100
private theorem box12134_0_gram98_checked : box12134_0_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram97_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram98_run box12134_0_gram98_left_eq box12134_0_gram98_right_eq box12134_0_gram99_checked box12134_0_gram100_checked

private def box12134_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram97_right.bind (run row12134Orientation.signs 8 0x70434310708484934031439884718193))).map Grid.toRows)
private def box12134_0_gram101_run0 : Option (Grid 12) := box12134_0_gram101_run0Rows.map Grid.ofRows
private theorem box12134_0_gram101_run0_eq : (box12134_0_gram97_right.bind (run row12134Orientation.signs 8 0x70434310708484934031439884718193)) = box12134_0_gram101_run0 := by decide +kernel

private theorem box12134_0_gram101_run : box12134_0_gram97_right.bind (run row12134Orientation.signs 8 0x70434310708484934031439884718193) = box12134_0_gram101_run0 :=
  box12134_0_gram101_run0_eq

def box12134_0_gram101 : Tree 12 := .close 8 0x70434310708484934031439884718193
private theorem box12134_0_gram101_checked : box12134_0_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram97_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram101_run (by decide +kernel)

def box12134_0_gram97 : Tree 12 := .split 1 0xb4a9 3 9 (132702028681120) box12134_0_gram98 box12134_0_gram101
private theorem box12134_0_gram97_checked : box12134_0_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram93_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram97_run box12134_0_gram97_left_eq box12134_0_gram97_right_eq box12134_0_gram98_checked box12134_0_gram101_checked

def box12134_0_gram93 : Tree 12 := .split 1 0x87a3 9 10 (61246738316794) box12134_0_gram94 box12134_0_gram97
private theorem box12134_0_gram93_checked : box12134_0_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram91_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram93_run box12134_0_gram93_left_eq box12134_0_gram93_right_eq box12134_0_gram94_checked box12134_0_gram97_checked

def box12134_0_gram91 : Tree 12 := .split 0 0x0 3 10 (-156520458802562) box12134_0_gram92 box12134_0_gram93
private theorem box12134_0_gram91_checked : box12134_0_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram90_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram91_run box12134_0_gram91_left_eq box12134_0_gram91_right_eq box12134_0_gram92_checked box12134_0_gram93_checked

private def box12134_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram90_right.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_0_gram102_run0 : Option (Grid 12) := box12134_0_gram102_run0Rows.map Grid.ofRows
private theorem box12134_0_gram102_run0_eq : (box12134_0_gram90_right.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_0_gram102_run0 := by decide +kernel

private theorem box12134_0_gram102_run : box12134_0_gram90_right.bind (run row12134Orientation.signs 2 0x81939183) = box12134_0_gram102_run0 :=
  box12134_0_gram102_run0_eq

private def box12134_0_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram102_run0 0 0 3 10 (-156520458802562) false).map Grid.toRows)
private def box12134_0_gram102_left : Option (Grid 12) := box12134_0_gram102_leftRows.map Grid.ofRows
private theorem box12134_0_gram102_left_eq : splitChild? row12134Orientation.signs box12134_0_gram102_run0 0 0 3 10 (-156520458802562) false = box12134_0_gram102_left := by decide +kernel

private def box12134_0_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram102_run0 0 0 3 10 (-156520458802562) true).map Grid.toRows)
private def box12134_0_gram102_right : Option (Grid 12) := box12134_0_gram102_rightRows.map Grid.ofRows
private theorem box12134_0_gram102_right_eq : splitChild? row12134Orientation.signs box12134_0_gram102_run0 0 0 3 10 (-156520458802562) true = box12134_0_gram102_right := by decide +kernel

private def box12134_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram102_left.bind (run row12134Orientation.signs 12 0x8197918781949174978391438471974143a787a391a3a873))).map Grid.toRows)
private def box12134_0_gram103_run0 : Option (Grid 12) := box12134_0_gram103_run0Rows.map Grid.ofRows
private theorem box12134_0_gram103_run0_eq : (box12134_0_gram102_left.bind (run row12134Orientation.signs 12 0x8197918781949174978391438471974143a787a391a3a873)) = box12134_0_gram103_run0 := by decide +kernel

private theorem box12134_0_gram103_run : box12134_0_gram102_left.bind (run row12134Orientation.signs 12 0x8197918781949174978391438471974143a787a391a3a873) = box12134_0_gram103_run0 :=
  box12134_0_gram103_run0_eq

def box12134_0_gram103 : Tree 12 := .close 12 0x8197918781949174978391438471974143a787a391a3a873
private theorem box12134_0_gram103_checked : box12134_0_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram102_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram103_run (by decide +kernel)

private def box12134_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram102_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_0_gram104_run0 : Option (Grid 12) := box12134_0_gram104_run0Rows.map Grid.ofRows
private theorem box12134_0_gram104_run0_eq : (box12134_0_gram102_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_0_gram104_run0 := by decide +kernel

private theorem box12134_0_gram104_run : box12134_0_gram102_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_0_gram104_run0 :=
  box12134_0_gram104_run0_eq

private def box12134_0_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram104_run0 0 0 9 10 (61246738316794) false).map Grid.toRows)
private def box12134_0_gram104_left : Option (Grid 12) := box12134_0_gram104_leftRows.map Grid.ofRows
private theorem box12134_0_gram104_left_eq : splitChild? row12134Orientation.signs box12134_0_gram104_run0 0 0 9 10 (61246738316794) false = box12134_0_gram104_left := by decide +kernel

private def box12134_0_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram104_run0 0 0 9 10 (61246738316794) true).map Grid.toRows)
private def box12134_0_gram104_right : Option (Grid 12) := box12134_0_gram104_rightRows.map Grid.ofRows
private theorem box12134_0_gram104_right_eq : splitChild? row12134Orientation.signs box12134_0_gram104_run0 0 0 9 10 (61246738316794) true = box12134_0_gram104_right := by decide +kernel

private def box12134_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram104_left.bind (run row12134Orientation.signs 3 0xb4a9a9b4b4a9))).map Grid.toRows)
private def box12134_0_gram105_run0 : Option (Grid 12) := box12134_0_gram105_run0Rows.map Grid.ofRows
private theorem box12134_0_gram105_run0_eq : (box12134_0_gram104_left.bind (run row12134Orientation.signs 3 0xb4a9a9b4b4a9)) = box12134_0_gram105_run0 := by decide +kernel

private theorem box12134_0_gram105_run : box12134_0_gram104_left.bind (run row12134Orientation.signs 3 0xb4a9a9b4b4a9) = box12134_0_gram105_run0 :=
  box12134_0_gram105_run0_eq

private def box12134_0_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram105_run0 0 0 3 9 (180338888924004) false).map Grid.toRows)
private def box12134_0_gram105_left : Option (Grid 12) := box12134_0_gram105_leftRows.map Grid.ofRows
private theorem box12134_0_gram105_left_eq : splitChild? row12134Orientation.signs box12134_0_gram105_run0 0 0 3 9 (180338888924004) false = box12134_0_gram105_left := by decide +kernel

private def box12134_0_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram105_run0 0 0 3 9 (180338888924004) true).map Grid.toRows)
private def box12134_0_gram105_right : Option (Grid 12) := box12134_0_gram105_rightRows.map Grid.ofRows
private theorem box12134_0_gram105_right_eq : splitChild? row12134Orientation.signs box12134_0_gram105_run0 0 0 3 9 (180338888924004) true = box12134_0_gram105_right := by decide +kernel

private def box12134_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram105_left.bind (run row12134Orientation.signs 6 0x43988493847143a9a9b48193))).map Grid.toRows)
private def box12134_0_gram106_run0 : Option (Grid 12) := box12134_0_gram106_run0Rows.map Grid.ofRows
private theorem box12134_0_gram106_run0_eq : (box12134_0_gram105_left.bind (run row12134Orientation.signs 6 0x43988493847143a9a9b48193)) = box12134_0_gram106_run0 := by decide +kernel

private theorem box12134_0_gram106_run : box12134_0_gram105_left.bind (run row12134Orientation.signs 6 0x43988493847143a9a9b48193) = box12134_0_gram106_run0 :=
  box12134_0_gram106_run0_eq

def box12134_0_gram106 : Tree 12 := .close 6 0x43988493847143a9a9b48193
private theorem box12134_0_gram106_checked : box12134_0_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram105_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram106_run (by decide +kernel)

private def box12134_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram105_right.bind (run row12134Orientation.signs 9 0x819781949174978384719741873181939183))).map Grid.toRows)
private def box12134_0_gram107_run0 : Option (Grid 12) := box12134_0_gram107_run0Rows.map Grid.ofRows
private theorem box12134_0_gram107_run0_eq : (box12134_0_gram105_right.bind (run row12134Orientation.signs 9 0x819781949174978384719741873181939183)) = box12134_0_gram107_run0 := by decide +kernel

private theorem box12134_0_gram107_run : box12134_0_gram105_right.bind (run row12134Orientation.signs 9 0x819781949174978384719741873181939183) = box12134_0_gram107_run0 :=
  box12134_0_gram107_run0_eq

def box12134_0_gram107 : Tree 12 := .close 9 0x819781949174978384719741873181939183
private theorem box12134_0_gram107_checked : box12134_0_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram105_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram107_run (by decide +kernel)

def box12134_0_gram105 : Tree 12 := .split 3 0xb4a9a9b4b4a9 3 9 (180338888924004) box12134_0_gram106 box12134_0_gram107
private theorem box12134_0_gram105_checked : box12134_0_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram104_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram105_run box12134_0_gram105_left_eq box12134_0_gram105_right_eq box12134_0_gram106_checked box12134_0_gram107_checked

private theorem box12134_0_gram108_run : box12134_0_gram104_right.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram104_right :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram104_right

private def box12134_0_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram104_right 0 0 3 9 (180338888924004) false).map Grid.toRows)
private def box12134_0_gram108_left : Option (Grid 12) := box12134_0_gram108_leftRows.map Grid.ofRows
private theorem box12134_0_gram108_left_eq : splitChild? row12134Orientation.signs box12134_0_gram104_right 0 0 3 9 (180338888924004) false = box12134_0_gram108_left := by decide +kernel

private def box12134_0_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram104_right 0 0 3 9 (180338888924004) true).map Grid.toRows)
private def box12134_0_gram108_right : Option (Grid 12) := box12134_0_gram108_rightRows.map Grid.ofRows
private theorem box12134_0_gram108_right_eq : splitChild? row12134Orientation.signs box12134_0_gram104_right 0 0 3 9 (180338888924004) true = box12134_0_gram108_right := by decide +kernel

private def box12134_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram108_left.bind (run row12134Orientation.signs 4 0x3041439884718193))).map Grid.toRows)
private def box12134_0_gram109_run0 : Option (Grid 12) := box12134_0_gram109_run0Rows.map Grid.ofRows
private theorem box12134_0_gram109_run0_eq : (box12134_0_gram108_left.bind (run row12134Orientation.signs 4 0x3041439884718193)) = box12134_0_gram109_run0 := by decide +kernel

private theorem box12134_0_gram109_run : box12134_0_gram108_left.bind (run row12134Orientation.signs 4 0x3041439884718193) = box12134_0_gram109_run0 :=
  box12134_0_gram109_run0_eq

def box12134_0_gram109 : Tree 12 := .close 4 0x3041439884718193
private theorem box12134_0_gram109_checked : box12134_0_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram108_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram109_run (by decide +kernel)

private def box12134_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram108_right.bind (run row12134Orientation.signs 9 0x819781949174978384719741873181939183))).map Grid.toRows)
private def box12134_0_gram110_run0 : Option (Grid 12) := box12134_0_gram110_run0Rows.map Grid.ofRows
private theorem box12134_0_gram110_run0_eq : (box12134_0_gram108_right.bind (run row12134Orientation.signs 9 0x819781949174978384719741873181939183)) = box12134_0_gram110_run0 := by decide +kernel

private theorem box12134_0_gram110_run : box12134_0_gram108_right.bind (run row12134Orientation.signs 9 0x819781949174978384719741873181939183) = box12134_0_gram110_run0 :=
  box12134_0_gram110_run0_eq

def box12134_0_gram110 : Tree 12 := .close 9 0x819781949174978384719741873181939183
private theorem box12134_0_gram110_checked : box12134_0_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram108_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram110_run (by decide +kernel)

def box12134_0_gram108 : Tree 12 := .split 0 0x0 3 9 (180338888924004) box12134_0_gram109 box12134_0_gram110
private theorem box12134_0_gram108_checked : box12134_0_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram104_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram108_run box12134_0_gram108_left_eq box12134_0_gram108_right_eq box12134_0_gram109_checked box12134_0_gram110_checked

def box12134_0_gram104 : Tree 12 := .split 1 0x87a3 9 10 (61246738316794) box12134_0_gram105 box12134_0_gram108
private theorem box12134_0_gram104_checked : box12134_0_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram102_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram104_run box12134_0_gram104_left_eq box12134_0_gram104_right_eq box12134_0_gram105_checked box12134_0_gram108_checked

def box12134_0_gram102 : Tree 12 := .split 2 0x81939183 3 10 (-156520458802562) box12134_0_gram103 box12134_0_gram104
private theorem box12134_0_gram102_checked : box12134_0_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram90_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram102_run box12134_0_gram102_left_eq box12134_0_gram102_right_eq box12134_0_gram103_checked box12134_0_gram104_checked

def box12134_0_gram90 : Tree 12 := .split 1 0x97a4 3 9 (156520458802562) box12134_0_gram91 box12134_0_gram102
private theorem box12134_0_gram90_checked : box12134_0_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram89_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram90_run box12134_0_gram90_left_eq box12134_0_gram90_right_eq box12134_0_gram91_checked box12134_0_gram102_checked

private def box12134_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram89_right.bind (run row12134Orientation.signs 2 0x91a4a894))).map Grid.toRows)
private def box12134_0_gram111_run0 : Option (Grid 12) := box12134_0_gram111_run0Rows.map Grid.ofRows
private theorem box12134_0_gram111_run0_eq : (box12134_0_gram89_right.bind (run row12134Orientation.signs 2 0x91a4a894)) = box12134_0_gram111_run0 := by decide +kernel

private theorem box12134_0_gram111_run : box12134_0_gram89_right.bind (run row12134Orientation.signs 2 0x91a4a894) = box12134_0_gram111_run0 :=
  box12134_0_gram111_run0_eq

private def box12134_0_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram111_run0 0 0 3 9 (156520458802562) false).map Grid.toRows)
private def box12134_0_gram111_left : Option (Grid 12) := box12134_0_gram111_leftRows.map Grid.ofRows
private theorem box12134_0_gram111_left_eq : splitChild? row12134Orientation.signs box12134_0_gram111_run0 0 0 3 9 (156520458802562) false = box12134_0_gram111_left := by decide +kernel

private def box12134_0_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram111_run0 0 0 3 9 (156520458802562) true).map Grid.toRows)
private def box12134_0_gram111_right : Option (Grid 12) := box12134_0_gram111_rightRows.map Grid.ofRows
private theorem box12134_0_gram111_right_eq : splitChild? row12134Orientation.signs box12134_0_gram111_run0 0 0 3 9 (156520458802562) true = box12134_0_gram111_right := by decide +kernel

private def box12134_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram111_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_0_gram112_run0 : Option (Grid 12) := box12134_0_gram112_run0Rows.map Grid.ofRows
private theorem box12134_0_gram112_run0_eq : (box12134_0_gram111_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_0_gram112_run0 := by decide +kernel

private theorem box12134_0_gram112_run : box12134_0_gram111_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_0_gram112_run0 :=
  box12134_0_gram112_run0_eq

private def box12134_0_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram112_run0 0 0 3 10 (-156520458802562) false).map Grid.toRows)
private def box12134_0_gram112_left : Option (Grid 12) := box12134_0_gram112_leftRows.map Grid.ofRows
private theorem box12134_0_gram112_left_eq : splitChild? row12134Orientation.signs box12134_0_gram112_run0 0 0 3 10 (-156520458802562) false = box12134_0_gram112_left := by decide +kernel

private def box12134_0_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram112_run0 0 0 3 10 (-156520458802562) true).map Grid.toRows)
private def box12134_0_gram112_right : Option (Grid 12) := box12134_0_gram112_rightRows.map Grid.ofRows
private theorem box12134_0_gram112_right_eq : splitChild? row12134Orientation.signs box12134_0_gram112_run0 0 0 3 10 (-156520458802562) true = box12134_0_gram112_right := by decide +kernel

private def box12134_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram112_left.bind (run row12134Orientation.signs 16 0x319891748174849397839743874384a174a143a1a871a19487a391a3a983a873))).map Grid.toRows)
private def box12134_0_gram113_run0 : Option (Grid 12) := box12134_0_gram113_run0Rows.map Grid.ofRows
private theorem box12134_0_gram113_run0_eq : (box12134_0_gram112_left.bind (run row12134Orientation.signs 16 0x319891748174849397839743874384a174a143a1a871a19487a391a3a983a873)) = box12134_0_gram113_run0 := by decide +kernel

private theorem box12134_0_gram113_run : box12134_0_gram112_left.bind (run row12134Orientation.signs 16 0x319891748174849397839743874384a174a143a1a871a19487a391a3a983a873) = box12134_0_gram113_run0 :=
  box12134_0_gram113_run0_eq

def box12134_0_gram113 : Tree 12 := .close 16 0x319891748174849397839743874384a174a143a1a871a19487a391a3a983a873
private theorem box12134_0_gram113_checked : box12134_0_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram112_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram113_run (by decide +kernel)

private def box12134_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram112_right.bind (run row12134Orientation.signs 32 0x8174817387a1a87184718741a890a19487a390a38493a093a98391838173a07343a17081a871a890a19487a390a3a98391838173a0737081a871a890a19487a390a391838173a0737081a8719031a890a19487a390a391838173a073a89090a37083a073708187a3a89090a3a093a073903191837083817387a3))).map Grid.toRows)
private def box12134_0_gram114_run0 : Option (Grid 12) := box12134_0_gram114_run0Rows.map Grid.ofRows
private theorem box12134_0_gram114_run0_eq : (box12134_0_gram112_right.bind (run row12134Orientation.signs 32 0x8174817387a1a87184718741a890a19487a390a38493a093a98391838173a07343a17081a871a890a19487a390a3a98391838173a0737081a871a890a19487a390a391838173a0737081a8719031a890a19487a390a391838173a073a89090a37083a073708187a3a89090a3a093a073903191837083817387a3)) = box12134_0_gram114_run0 := by decide +kernel

private def box12134_0_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram114_run0.bind (run row12134Orientation.signs 29 0x8174817387a1a87184718741a890a19487a390a38493a093a98391838173a07343a17081a871a890a19487a390a3a98391838173a0737081a871))).map Grid.toRows)
private def box12134_0_gram114_run32 : Option (Grid 12) := box12134_0_gram114_run32Rows.map Grid.ofRows
private theorem box12134_0_gram114_run32_eq : (box12134_0_gram114_run0.bind (run row12134Orientation.signs 29 0x8174817387a1a87184718741a890a19487a390a38493a093a98391838173a07343a17081a871a890a19487a390a3a98391838173a0737081a871)) = box12134_0_gram114_run32 := by decide +kernel

private theorem box12134_0_gram114_run : box12134_0_gram112_right.bind (run row12134Orientation.signs 61 0x8174817387a1a87184718741a890a19487a390a38493a093a98391838173a07343a17081a871a890a19487a390a3a98391838173a0737081a871a890a19487a390a391838173a0737081a8719031a890a19487a390a391838173a073a89090a37083a073708187a3a89090a3a093a073903191837083817387a3) = box12134_0_gram114_run32 :=
  run_from_eq row12134Orientation.signs 32 29 0x8174817387a1a87184718741a890a19487a390a38493a093a98391838173a07343a17081a871a890a19487a390a3a98391838173a0737081a871a890a19487a390a391838173a0737081a8719031a890a19487a390a391838173a073a89090a37083a073708187a3a89090a3a093a073903191837083817387a3 box12134_0_gram114_run0_eq (box12134_0_gram114_run32_eq)

def box12134_0_gram114 : Tree 12 := .close 61 0x8174817387a1a87184718741a890a19487a390a38493a093a98391838173a07343a17081a871a890a19487a390a3a98391838173a0737081a871a890a19487a390a391838173a0737081a8719031a890a19487a390a391838173a073a89090a37083a073708187a3a89090a3a093a073903191837083817387a3
private theorem box12134_0_gram114_checked : box12134_0_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram112_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram114_run (by decide +kernel)

def box12134_0_gram112 : Tree 12 := .split 1 0x8193 3 10 (-156520458802562) box12134_0_gram113 box12134_0_gram114
private theorem box12134_0_gram112_checked : box12134_0_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram111_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram112_run box12134_0_gram112_left_eq box12134_0_gram112_right_eq box12134_0_gram113_checked box12134_0_gram114_checked

private def box12134_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram111_right.bind (run row12134Orientation.signs 15 0x91749783918381738753539853a7873175a9819395839741973153a991a3))).map Grid.toRows)
private def box12134_0_gram115_run0 : Option (Grid 12) := box12134_0_gram115_run0Rows.map Grid.ofRows
private theorem box12134_0_gram115_run0_eq : (box12134_0_gram111_right.bind (run row12134Orientation.signs 15 0x91749783918381738753539853a7873175a9819395839741973153a991a3)) = box12134_0_gram115_run0 := by decide +kernel

private theorem box12134_0_gram115_run : box12134_0_gram111_right.bind (run row12134Orientation.signs 15 0x91749783918381738753539853a7873175a9819395839741973153a991a3) = box12134_0_gram115_run0 :=
  box12134_0_gram115_run0_eq

def box12134_0_gram115 : Tree 12 := .close 15 0x91749783918381738753539853a7873175a9819395839741973153a991a3
private theorem box12134_0_gram115_checked : box12134_0_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram111_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram115_run (by decide +kernel)

def box12134_0_gram111 : Tree 12 := .split 2 0x91a4a894 3 9 (156520458802562) box12134_0_gram112 box12134_0_gram115
private theorem box12134_0_gram111_checked : box12134_0_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram89_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram111_run box12134_0_gram111_left_eq box12134_0_gram111_right_eq box12134_0_gram112_checked box12134_0_gram115_checked

def box12134_0_gram89 : Tree 12 := .split 1 0x43a7 9 10 (108883598559678) box12134_0_gram90 box12134_0_gram111
private theorem box12134_0_gram89_checked : box12134_0_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram88_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram89_run box12134_0_gram89_left_eq box12134_0_gram89_right_eq box12134_0_gram90_checked box12134_0_gram111_checked

private theorem box12134_0_gram116_run : box12134_0_gram88_right.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram88_right :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram88_right

private def box12134_0_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram88_right 0 0 9 10 (108883598559678) false).map Grid.toRows)
private def box12134_0_gram116_left : Option (Grid 12) := box12134_0_gram116_leftRows.map Grid.ofRows
private theorem box12134_0_gram116_left_eq : splitChild? row12134Orientation.signs box12134_0_gram88_right 0 0 9 10 (108883598559678) false = box12134_0_gram116_left := by decide +kernel

private def box12134_0_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram88_right 0 0 9 10 (108883598559678) true).map Grid.toRows)
private def box12134_0_gram116_right : Option (Grid 12) := box12134_0_gram116_rightRows.map Grid.ofRows
private theorem box12134_0_gram116_right_eq : splitChild? row12134Orientation.signs box12134_0_gram88_right 0 0 9 10 (108883598559678) true = box12134_0_gram116_right := by decide +kernel

private def box12134_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram116_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_0_gram117_run0 : Option (Grid 12) := box12134_0_gram117_run0Rows.map Grid.ofRows
private theorem box12134_0_gram117_run0_eq : (box12134_0_gram116_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_0_gram117_run0 := by decide +kernel

private theorem box12134_0_gram117_run : box12134_0_gram116_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_0_gram117_run0 :=
  box12134_0_gram117_run0_eq

private def box12134_0_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram117_run0 0 0 3 9 (156520458802562) false).map Grid.toRows)
private def box12134_0_gram117_left : Option (Grid 12) := box12134_0_gram117_leftRows.map Grid.ofRows
private theorem box12134_0_gram117_left_eq : splitChild? row12134Orientation.signs box12134_0_gram117_run0 0 0 3 9 (156520458802562) false = box12134_0_gram117_left := by decide +kernel

private def box12134_0_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram117_run0 0 0 3 9 (156520458802562) true).map Grid.toRows)
private def box12134_0_gram117_right : Option (Grid 12) := box12134_0_gram117_rightRows.map Grid.ofRows
private theorem box12134_0_gram117_right_eq : splitChild? row12134Orientation.signs box12134_0_gram117_run0 0 0 3 9 (156520458802562) true = box12134_0_gram117_right := by decide +kernel

private theorem box12134_0_gram118_run : box12134_0_gram117_left.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram117_left :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram117_left

private def box12134_0_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram117_left 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box12134_0_gram118_left : Option (Grid 12) := box12134_0_gram118_leftRows.map Grid.ofRows
private theorem box12134_0_gram118_left_eq : splitChild? row12134Orientation.signs box12134_0_gram117_left 0 0 3 10 (-61246738316794) false = box12134_0_gram118_left := by decide +kernel

private def box12134_0_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram117_left 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box12134_0_gram118_right : Option (Grid 12) := box12134_0_gram118_rightRows.map Grid.ofRows
private theorem box12134_0_gram118_right_eq : splitChild? row12134Orientation.signs box12134_0_gram117_left 0 0 3 10 (-61246738316794) true = box12134_0_gram118_right := by decide +kernel

private def box12134_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram118_left.bind (run row12134Orientation.signs 1 0xa073))).map Grid.toRows)
private def box12134_0_gram119_run0 : Option (Grid 12) := box12134_0_gram119_run0Rows.map Grid.ofRows
private theorem box12134_0_gram119_run0_eq : (box12134_0_gram118_left.bind (run row12134Orientation.signs 1 0xa073)) = box12134_0_gram119_run0 := by decide +kernel

private theorem box12134_0_gram119_run : box12134_0_gram118_left.bind (run row12134Orientation.signs 1 0xa073) = box12134_0_gram119_run0 :=
  box12134_0_gram119_run0_eq

private def box12134_0_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram119_run0 0 0 9 10 (61246738316794) false).map Grid.toRows)
private def box12134_0_gram119_left : Option (Grid 12) := box12134_0_gram119_leftRows.map Grid.ofRows
private theorem box12134_0_gram119_left_eq : splitChild? row12134Orientation.signs box12134_0_gram119_run0 0 0 9 10 (61246738316794) false = box12134_0_gram119_left := by decide +kernel

private def box12134_0_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram119_run0 0 0 9 10 (61246738316794) true).map Grid.toRows)
private def box12134_0_gram119_right : Option (Grid 12) := box12134_0_gram119_rightRows.map Grid.ofRows
private theorem box12134_0_gram119_right_eq : splitChild? row12134Orientation.signs box12134_0_gram119_run0 0 0 9 10 (61246738316794) true = box12134_0_gram119_right := by decide +kernel

private def box12134_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram119_left.bind (run row12134Orientation.signs 32 0xb076b094709497a3978390739043704340318740431043bab3a9b3a7a397a9b490a4b794978340318740431084b9b8a9b4a943a9a9b4b0a4b394a0744031b4a943a9a9b4b4a9a9b4b4a997a4a893))).map Grid.toRows)
private def box12134_0_gram120_run0 : Option (Grid 12) := box12134_0_gram120_run0Rows.map Grid.ofRows
private theorem box12134_0_gram120_run0_eq : (box12134_0_gram119_left.bind (run row12134Orientation.signs 32 0xb076b094709497a3978390739043704340318740431043bab3a9b3a7a397a9b490a4b794978340318740431084b9b8a9b4a943a9a9b4b0a4b394a0744031b4a943a9a9b4b4a9a9b4b4a997a4a893)) = box12134_0_gram120_run0 := by decide +kernel

private def box12134_0_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram120_run0.bind (run row12134Orientation.signs 7 0xb076b094709497a3978390739043))).map Grid.toRows)
private def box12134_0_gram120_run32 : Option (Grid 12) := box12134_0_gram120_run32Rows.map Grid.ofRows
private theorem box12134_0_gram120_run32_eq : (box12134_0_gram120_run0.bind (run row12134Orientation.signs 7 0xb076b094709497a3978390739043)) = box12134_0_gram120_run32 := by decide +kernel

private theorem box12134_0_gram120_run : box12134_0_gram119_left.bind (run row12134Orientation.signs 39 0xb076b094709497a3978390739043704340318740431043bab3a9b3a7a397a9b490a4b794978340318740431084b9b8a9b4a943a9a9b4b0a4b394a0744031b4a943a9a9b4b4a9a9b4b4a997a4a893) = box12134_0_gram120_run32 :=
  run_from_eq row12134Orientation.signs 32 7 0xb076b094709497a3978390739043704340318740431043bab3a9b3a7a397a9b490a4b794978340318740431084b9b8a9b4a943a9a9b4b0a4b394a0744031b4a943a9a9b4b4a9a9b4b4a997a4a893 box12134_0_gram120_run0_eq (box12134_0_gram120_run32_eq)

def box12134_0_gram120 : Tree 12 := .close 39 0xb076b094709497a3978390739043704340318740431043bab3a9b3a7a397a9b490a4b794978340318740431084b9b8a9b4a943a9a9b4b0a4b394a0744031b4a943a9a9b4b4a9a9b4b4a997a4a893
private theorem box12134_0_gram120_checked : box12134_0_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram119_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram120_run (by decide +kernel)

private def box12134_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram119_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_0_gram121_run0 : Option (Grid 12) := box12134_0_gram121_run0Rows.map Grid.ofRows
private theorem box12134_0_gram121_run0_eq : (box12134_0_gram119_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_0_gram121_run0 := by decide +kernel

private theorem box12134_0_gram121_run : box12134_0_gram119_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_0_gram121_run0 :=
  box12134_0_gram121_run0_eq

private def box12134_0_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram121_run0 0 0 3 9 (132702028681120) false).map Grid.toRows)
private def box12134_0_gram121_left : Option (Grid 12) := box12134_0_gram121_leftRows.map Grid.ofRows
private theorem box12134_0_gram121_left_eq : splitChild? row12134Orientation.signs box12134_0_gram121_run0 0 0 3 9 (132702028681120) false = box12134_0_gram121_left := by decide +kernel

private def box12134_0_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram121_run0 0 0 3 9 (132702028681120) true).map Grid.toRows)
private def box12134_0_gram121_right : Option (Grid 12) := box12134_0_gram121_rightRows.map Grid.ofRows
private theorem box12134_0_gram121_right_eq : splitChild? row12134Orientation.signs box12134_0_gram121_run0 0 0 3 9 (132702028681120) true = box12134_0_gram121_right := by decide +kernel

private theorem box12134_0_gram122_run : box12134_0_gram121_left.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram121_left :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram121_left

private def box12134_0_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram121_left 0 0 3 10 (-85065168438236) false).map Grid.toRows)
private def box12134_0_gram122_left : Option (Grid 12) := box12134_0_gram122_leftRows.map Grid.ofRows
private theorem box12134_0_gram122_left_eq : splitChild? row12134Orientation.signs box12134_0_gram121_left 0 0 3 10 (-85065168438236) false = box12134_0_gram122_left := by decide +kernel

private def box12134_0_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram121_left 0 0 3 10 (-85065168438236) true).map Grid.toRows)
private def box12134_0_gram122_right : Option (Grid 12) := box12134_0_gram122_rightRows.map Grid.ofRows
private theorem box12134_0_gram122_right_eq : splitChild? row12134Orientation.signs box12134_0_gram121_left 0 0 3 10 (-85065168438236) true = box12134_0_gram122_right := by decide +kernel

private def box12134_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram122_left.bind (run row12134Orientation.signs 8 0x304143b9b3a7b79497a3978387a3a893))).map Grid.toRows)
private def box12134_0_gram123_run0 : Option (Grid 12) := box12134_0_gram123_run0Rows.map Grid.ofRows
private theorem box12134_0_gram123_run0_eq : (box12134_0_gram122_left.bind (run row12134Orientation.signs 8 0x304143b9b3a7b79497a3978387a3a893)) = box12134_0_gram123_run0 := by decide +kernel

private theorem box12134_0_gram123_run : box12134_0_gram122_left.bind (run row12134Orientation.signs 8 0x304143b9b3a7b79497a3978387a3a893) = box12134_0_gram123_run0 :=
  box12134_0_gram123_run0_eq

def box12134_0_gram123 : Tree 12 := .close 8 0x304143b9b3a7b79497a3978387a3a893
private theorem box12134_0_gram123_checked : box12134_0_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram122_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram123_run (by decide +kernel)

private def box12134_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram122_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b79497a3978387a3a893))).map Grid.toRows)
private def box12134_0_gram124_run0 : Option (Grid 12) := box12134_0_gram124_run0Rows.map Grid.ofRows
private theorem box12134_0_gram124_run0_eq : (box12134_0_gram122_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b79497a3978387a3a893)) = box12134_0_gram124_run0 := by decide +kernel

private theorem box12134_0_gram124_run : box12134_0_gram122_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b79497a3978387a3a893) = box12134_0_gram124_run0 :=
  box12134_0_gram124_run0_eq

def box12134_0_gram124 : Tree 12 := .close 8 0x304143b9b3a7b79497a3978387a3a893
private theorem box12134_0_gram124_checked : box12134_0_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram122_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram124_run (by decide +kernel)

def box12134_0_gram122 : Tree 12 := .split 0 0x0 3 10 (-85065168438236) box12134_0_gram123 box12134_0_gram124
private theorem box12134_0_gram122_checked : box12134_0_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram121_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram122_run box12134_0_gram122_left_eq box12134_0_gram122_right_eq box12134_0_gram123_checked box12134_0_gram124_checked

private def box12134_0_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram121_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_0_gram125_run0 : Option (Grid 12) := box12134_0_gram125_run0Rows.map Grid.ofRows
private theorem box12134_0_gram125_run0_eq : (box12134_0_gram121_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_0_gram125_run0 := by decide +kernel

private theorem box12134_0_gram125_run : box12134_0_gram121_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_0_gram125_run0 :=
  box12134_0_gram125_run0_eq

private def box12134_0_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram125_run0 0 0 3 10 (-85065168438236) false).map Grid.toRows)
private def box12134_0_gram125_left : Option (Grid 12) := box12134_0_gram125_leftRows.map Grid.ofRows
private theorem box12134_0_gram125_left_eq : splitChild? row12134Orientation.signs box12134_0_gram125_run0 0 0 3 10 (-85065168438236) false = box12134_0_gram125_left := by decide +kernel

private def box12134_0_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram125_run0 0 0 3 10 (-85065168438236) true).map Grid.toRows)
private def box12134_0_gram125_right : Option (Grid 12) := box12134_0_gram125_rightRows.map Grid.ofRows
private theorem box12134_0_gram125_right_eq : splitChild? row12134Orientation.signs box12134_0_gram125_run0 0 0 3 10 (-85065168438236) true = box12134_0_gram125_right := by decide +kernel

private def box12134_0_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram125_left.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_0_gram126_run0 : Option (Grid 12) := box12134_0_gram126_run0Rows.map Grid.ofRows
private theorem box12134_0_gram126_run0_eq : (box12134_0_gram125_left.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_0_gram126_run0 := by decide +kernel

private theorem box12134_0_gram126_run : box12134_0_gram125_left.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_0_gram126_run0 :=
  box12134_0_gram126_run0_eq

def box12134_0_gram126 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_0_gram126_checked : box12134_0_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram125_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram126_run (by decide +kernel)

private def box12134_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram125_right.bind (run row12134Orientation.signs 16 0x304143b94398b3a7b79497838791847181939731917497bab794978387a3a893))).map Grid.toRows)
private def box12134_0_gram127_run0 : Option (Grid 12) := box12134_0_gram127_run0Rows.map Grid.ofRows
private theorem box12134_0_gram127_run0_eq : (box12134_0_gram125_right.bind (run row12134Orientation.signs 16 0x304143b94398b3a7b79497838791847181939731917497bab794978387a3a893)) = box12134_0_gram127_run0 := by decide +kernel

private theorem box12134_0_gram127_run : box12134_0_gram125_right.bind (run row12134Orientation.signs 16 0x304143b94398b3a7b79497838791847181939731917497bab794978387a3a893) = box12134_0_gram127_run0 :=
  box12134_0_gram127_run0_eq

def box12134_0_gram127 : Tree 12 := .close 16 0x304143b94398b3a7b79497838791847181939731917497bab794978387a3a893
private theorem box12134_0_gram127_checked : box12134_0_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram125_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram127_run (by decide +kernel)

def box12134_0_gram125 : Tree 12 := .split 1 0x8193 3 10 (-85065168438236) box12134_0_gram126 box12134_0_gram127
private theorem box12134_0_gram125_checked : box12134_0_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram121_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram125_run box12134_0_gram125_left_eq box12134_0_gram125_right_eq box12134_0_gram126_checked box12134_0_gram127_checked

def box12134_0_gram121 : Tree 12 := .split 1 0xb4a9 3 9 (132702028681120) box12134_0_gram122 box12134_0_gram125
private theorem box12134_0_gram121_checked : box12134_0_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram119_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram121_run box12134_0_gram121_left_eq box12134_0_gram121_right_eq box12134_0_gram122_checked box12134_0_gram125_checked

def box12134_0_gram119 : Tree 12 := .split 1 0xa073 9 10 (61246738316794) box12134_0_gram120 box12134_0_gram121
private theorem box12134_0_gram119_checked : box12134_0_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram118_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram119_run box12134_0_gram119_left_eq box12134_0_gram119_right_eq box12134_0_gram120_checked box12134_0_gram121_checked

private def box12134_0_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram118_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_0_gram128_run0 : Option (Grid 12) := box12134_0_gram128_run0Rows.map Grid.ofRows
private theorem box12134_0_gram128_run0_eq : (box12134_0_gram118_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_0_gram128_run0 := by decide +kernel

private theorem box12134_0_gram128_run : box12134_0_gram118_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_0_gram128_run0 :=
  box12134_0_gram128_run0_eq

private def box12134_0_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram128_run0 0 0 9 10 (61246738316794) false).map Grid.toRows)
private def box12134_0_gram128_left : Option (Grid 12) := box12134_0_gram128_leftRows.map Grid.ofRows
private theorem box12134_0_gram128_left_eq : splitChild? row12134Orientation.signs box12134_0_gram128_run0 0 0 9 10 (61246738316794) false = box12134_0_gram128_left := by decide +kernel

private def box12134_0_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram128_run0 0 0 9 10 (61246738316794) true).map Grid.toRows)
private def box12134_0_gram128_right : Option (Grid 12) := box12134_0_gram128_rightRows.map Grid.ofRows
private theorem box12134_0_gram128_right_eq : splitChild? row12134Orientation.signs box12134_0_gram128_run0 0 0 9 10 (61246738316794) true = box12134_0_gram128_right := by decide +kernel

private def box12134_0_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram128_left.bind (run row12134Orientation.signs 12 0x304143a9a9b4b4a9a9b44391b4a9a9b491749783b4a997a4))).map Grid.toRows)
private def box12134_0_gram129_run0 : Option (Grid 12) := box12134_0_gram129_run0Rows.map Grid.ofRows
private theorem box12134_0_gram129_run0_eq : (box12134_0_gram128_left.bind (run row12134Orientation.signs 12 0x304143a9a9b4b4a9a9b44391b4a9a9b491749783b4a997a4)) = box12134_0_gram129_run0 := by decide +kernel

private theorem box12134_0_gram129_run : box12134_0_gram128_left.bind (run row12134Orientation.signs 12 0x304143a9a9b4b4a9a9b44391b4a9a9b491749783b4a997a4) = box12134_0_gram129_run0 :=
  box12134_0_gram129_run0_eq

def box12134_0_gram129 : Tree 12 := .close 12 0x304143a9a9b4b4a9a9b44391b4a9a9b491749783b4a997a4
private theorem box12134_0_gram129_checked : box12134_0_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram128_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram129_run (by decide +kernel)

private def box12134_0_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram128_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_0_gram130_run0 : Option (Grid 12) := box12134_0_gram130_run0Rows.map Grid.ofRows
private theorem box12134_0_gram130_run0_eq : (box12134_0_gram128_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_0_gram130_run0 := by decide +kernel

private theorem box12134_0_gram130_run : box12134_0_gram128_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_0_gram130_run0 :=
  box12134_0_gram130_run0_eq

private def box12134_0_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram130_run0 0 0 3 9 (132702028681120) false).map Grid.toRows)
private def box12134_0_gram130_left : Option (Grid 12) := box12134_0_gram130_leftRows.map Grid.ofRows
private theorem box12134_0_gram130_left_eq : splitChild? row12134Orientation.signs box12134_0_gram130_run0 0 0 3 9 (132702028681120) false = box12134_0_gram130_left := by decide +kernel

private def box12134_0_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram130_run0 0 0 3 9 (132702028681120) true).map Grid.toRows)
private def box12134_0_gram130_right : Option (Grid 12) := box12134_0_gram130_rightRows.map Grid.ofRows
private theorem box12134_0_gram130_right_eq : splitChild? row12134Orientation.signs box12134_0_gram130_run0 0 0 3 9 (132702028681120) true = box12134_0_gram130_right := by decide +kernel

private def box12134_0_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram130_left.bind (run row12134Orientation.signs 14 0x304143bab3a9b3a7b394a3944310403143a94391917497bab7949783))).map Grid.toRows)
private def box12134_0_gram131_run0 : Option (Grid 12) := box12134_0_gram131_run0Rows.map Grid.ofRows
private theorem box12134_0_gram131_run0_eq : (box12134_0_gram130_left.bind (run row12134Orientation.signs 14 0x304143bab3a9b3a7b394a3944310403143a94391917497bab7949783)) = box12134_0_gram131_run0 := by decide +kernel

private theorem box12134_0_gram131_run : box12134_0_gram130_left.bind (run row12134Orientation.signs 14 0x304143bab3a9b3a7b394a3944310403143a94391917497bab7949783) = box12134_0_gram131_run0 :=
  box12134_0_gram131_run0_eq

def box12134_0_gram131 : Tree 12 := .close 14 0x304143bab3a9b3a7b394a3944310403143a94391917497bab7949783
private theorem box12134_0_gram131_checked : box12134_0_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram130_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram131_run (by decide +kernel)

private def box12134_0_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram130_right.bind (run row12134Orientation.signs 21 0x304143bab3a7b794b394a394439143109174978387314031819343919174978397bab79487a3a8939783))).map Grid.toRows)
private def box12134_0_gram132_run0 : Option (Grid 12) := box12134_0_gram132_run0Rows.map Grid.ofRows
private theorem box12134_0_gram132_run0_eq : (box12134_0_gram130_right.bind (run row12134Orientation.signs 21 0x304143bab3a7b794b394a394439143109174978387314031819343919174978397bab79487a3a8939783)) = box12134_0_gram132_run0 := by decide +kernel

private theorem box12134_0_gram132_run : box12134_0_gram130_right.bind (run row12134Orientation.signs 21 0x304143bab3a7b794b394a394439143109174978387314031819343919174978397bab79487a3a8939783) = box12134_0_gram132_run0 :=
  box12134_0_gram132_run0_eq

def box12134_0_gram132 : Tree 12 := .close 21 0x304143bab3a7b794b394a394439143109174978387314031819343919174978397bab79487a3a8939783
private theorem box12134_0_gram132_checked : box12134_0_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram130_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram132_run (by decide +kernel)

def box12134_0_gram130 : Tree 12 := .split 1 0xb4a9 3 9 (132702028681120) box12134_0_gram131 box12134_0_gram132
private theorem box12134_0_gram130_checked : box12134_0_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram128_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram130_run box12134_0_gram130_left_eq box12134_0_gram130_right_eq box12134_0_gram131_checked box12134_0_gram132_checked

def box12134_0_gram128 : Tree 12 := .split 1 0x87a3 9 10 (61246738316794) box12134_0_gram129 box12134_0_gram130
private theorem box12134_0_gram128_checked : box12134_0_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram118_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram128_run box12134_0_gram128_left_eq box12134_0_gram128_right_eq box12134_0_gram129_checked box12134_0_gram130_checked

def box12134_0_gram118 : Tree 12 := .split 0 0x0 3 10 (-61246738316794) box12134_0_gram119 box12134_0_gram128
private theorem box12134_0_gram118_checked : box12134_0_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram117_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram118_run box12134_0_gram118_left_eq box12134_0_gram118_right_eq box12134_0_gram119_checked box12134_0_gram128_checked

private def box12134_0_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram117_right.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_0_gram133_run0 : Option (Grid 12) := box12134_0_gram133_run0Rows.map Grid.ofRows
private theorem box12134_0_gram133_run0_eq : (box12134_0_gram117_right.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_0_gram133_run0 := by decide +kernel

private theorem box12134_0_gram133_run : box12134_0_gram117_right.bind (run row12134Orientation.signs 2 0x81939183) = box12134_0_gram133_run0 :=
  box12134_0_gram133_run0_eq

private def box12134_0_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram133_run0 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box12134_0_gram133_left : Option (Grid 12) := box12134_0_gram133_leftRows.map Grid.ofRows
private theorem box12134_0_gram133_left_eq : splitChild? row12134Orientation.signs box12134_0_gram133_run0 0 0 3 10 (-61246738316794) false = box12134_0_gram133_left := by decide +kernel

private def box12134_0_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram133_run0 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box12134_0_gram133_right : Option (Grid 12) := box12134_0_gram133_rightRows.map Grid.ofRows
private theorem box12134_0_gram133_right_eq : splitChild? row12134Orientation.signs box12134_0_gram133_run0 0 0 3 10 (-61246738316794) true = box12134_0_gram133_right := by decide +kernel

private theorem box12134_0_gram134_run : box12134_0_gram133_left.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram133_left :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram133_left

private def box12134_0_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram133_left 0 0 9 10 (61246738316794) false).map Grid.toRows)
private def box12134_0_gram134_left : Option (Grid 12) := box12134_0_gram134_leftRows.map Grid.ofRows
private theorem box12134_0_gram134_left_eq : splitChild? row12134Orientation.signs box12134_0_gram133_left 0 0 9 10 (61246738316794) false = box12134_0_gram134_left := by decide +kernel

private def box12134_0_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram133_left 0 0 9 10 (61246738316794) true).map Grid.toRows)
private def box12134_0_gram134_right : Option (Grid 12) := box12134_0_gram134_rightRows.map Grid.ofRows
private theorem box12134_0_gram134_right_eq : splitChild? row12134Orientation.signs box12134_0_gram133_left 0 0 9 10 (61246738316794) true = box12134_0_gram134_right := by decide +kernel

private def box12134_0_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram134_left.bind (run row12134Orientation.signs 4 0xb4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_0_gram135_run0 : Option (Grid 12) := box12134_0_gram135_run0Rows.map Grid.ofRows
private theorem box12134_0_gram135_run0_eq : (box12134_0_gram134_left.bind (run row12134Orientation.signs 4 0xb4a9a9b4b4a997a4)) = box12134_0_gram135_run0 := by decide +kernel

private theorem box12134_0_gram135_run : box12134_0_gram134_left.bind (run row12134Orientation.signs 4 0xb4a9a9b4b4a997a4) = box12134_0_gram135_run0 :=
  box12134_0_gram135_run0_eq

private def box12134_0_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram135_run0 0 0 3 9 (180338888924004) false).map Grid.toRows)
private def box12134_0_gram135_left : Option (Grid 12) := box12134_0_gram135_leftRows.map Grid.ofRows
private theorem box12134_0_gram135_left_eq : splitChild? row12134Orientation.signs box12134_0_gram135_run0 0 0 3 9 (180338888924004) false = box12134_0_gram135_left := by decide +kernel

private def box12134_0_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram135_run0 0 0 3 9 (180338888924004) true).map Grid.toRows)
private def box12134_0_gram135_right : Option (Grid 12) := box12134_0_gram135_rightRows.map Grid.ofRows
private theorem box12134_0_gram135_right_eq : splitChild? row12134Orientation.signs box12134_0_gram135_run0 0 0 3 9 (180338888924004) true = box12134_0_gram135_right := by decide +kernel

private def box12134_0_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram135_left.bind (run row12134Orientation.signs 17 0x94314310917497a397838791403143a94398a9b49174978384718731b4a9a9b48193))).map Grid.toRows)
private def box12134_0_gram136_run0 : Option (Grid 12) := box12134_0_gram136_run0Rows.map Grid.ofRows
private theorem box12134_0_gram136_run0_eq : (box12134_0_gram135_left.bind (run row12134Orientation.signs 17 0x94314310917497a397838791403143a94398a9b49174978384718731b4a9a9b48193)) = box12134_0_gram136_run0 := by decide +kernel

private theorem box12134_0_gram136_run : box12134_0_gram135_left.bind (run row12134Orientation.signs 17 0x94314310917497a397838791403143a94398a9b49174978384718731b4a9a9b48193) = box12134_0_gram136_run0 :=
  box12134_0_gram136_run0_eq

def box12134_0_gram136 : Tree 12 := .close 17 0x94314310917497a397838791403143a94398a9b49174978384718731b4a9a9b48193
private theorem box12134_0_gram136_checked : box12134_0_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram135_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram136_run (by decide +kernel)

private def box12134_0_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram135_right.bind (run row12134Orientation.signs 9 0x91a7a197a194917497839741873181939183))).map Grid.toRows)
private def box12134_0_gram137_run0 : Option (Grid 12) := box12134_0_gram137_run0Rows.map Grid.ofRows
private theorem box12134_0_gram137_run0_eq : (box12134_0_gram135_right.bind (run row12134Orientation.signs 9 0x91a7a197a194917497839741873181939183)) = box12134_0_gram137_run0 := by decide +kernel

private theorem box12134_0_gram137_run : box12134_0_gram135_right.bind (run row12134Orientation.signs 9 0x91a7a197a194917497839741873181939183) = box12134_0_gram137_run0 :=
  box12134_0_gram137_run0_eq

def box12134_0_gram137 : Tree 12 := .close 9 0x91a7a197a194917497839741873181939183
private theorem box12134_0_gram137_checked : box12134_0_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram135_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram137_run (by decide +kernel)

def box12134_0_gram135 : Tree 12 := .split 4 0xb4a9a9b4b4a997a4 3 9 (180338888924004) box12134_0_gram136 box12134_0_gram137
private theorem box12134_0_gram135_checked : box12134_0_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram134_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram135_run box12134_0_gram135_left_eq box12134_0_gram135_right_eq box12134_0_gram136_checked box12134_0_gram137_checked

private theorem box12134_0_gram138_run : box12134_0_gram134_right.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram134_right :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram134_right

private def box12134_0_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram134_right 0 0 3 9 (180338888924004) false).map Grid.toRows)
private def box12134_0_gram138_left : Option (Grid 12) := box12134_0_gram138_leftRows.map Grid.ofRows
private theorem box12134_0_gram138_left_eq : splitChild? row12134Orientation.signs box12134_0_gram134_right 0 0 3 9 (180338888924004) false = box12134_0_gram138_left := by decide +kernel

private def box12134_0_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram134_right 0 0 3 9 (180338888924004) true).map Grid.toRows)
private def box12134_0_gram138_right : Option (Grid 12) := box12134_0_gram138_rightRows.map Grid.ofRows
private theorem box12134_0_gram138_right_eq : splitChild? row12134Orientation.signs box12134_0_gram134_right 0 0 3 9 (180338888924004) true = box12134_0_gram138_right := by decide +kernel

private def box12134_0_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram138_left.bind (run row12134Orientation.signs 24 0x907397437043439193419041403143109174978340318740431043988493403143104398849340314398847187318193))).map Grid.toRows)
private def box12134_0_gram139_run0 : Option (Grid 12) := box12134_0_gram139_run0Rows.map Grid.ofRows
private theorem box12134_0_gram139_run0_eq : (box12134_0_gram138_left.bind (run row12134Orientation.signs 24 0x907397437043439193419041403143109174978340318740431043988493403143104398849340314398847187318193)) = box12134_0_gram139_run0 := by decide +kernel

private theorem box12134_0_gram139_run : box12134_0_gram138_left.bind (run row12134Orientation.signs 24 0x907397437043439193419041403143109174978340318740431043988493403143104398849340314398847187318193) = box12134_0_gram139_run0 :=
  box12134_0_gram139_run0_eq

def box12134_0_gram139 : Tree 12 := .close 24 0x907397437043439193419041403143109174978340318740431043988493403143104398849340314398847187318193
private theorem box12134_0_gram139_checked : box12134_0_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram138_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram139_run (by decide +kernel)

private def box12134_0_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram138_right.bind (run row12134Orientation.signs 16 0xa91091a7a197a194a09397838791903191749783a07370819741873181939183))).map Grid.toRows)
private def box12134_0_gram140_run0 : Option (Grid 12) := box12134_0_gram140_run0Rows.map Grid.ofRows
private theorem box12134_0_gram140_run0_eq : (box12134_0_gram138_right.bind (run row12134Orientation.signs 16 0xa91091a7a197a194a09397838791903191749783a07370819741873181939183)) = box12134_0_gram140_run0 := by decide +kernel

private theorem box12134_0_gram140_run : box12134_0_gram138_right.bind (run row12134Orientation.signs 16 0xa91091a7a197a194a09397838791903191749783a07370819741873181939183) = box12134_0_gram140_run0 :=
  box12134_0_gram140_run0_eq

def box12134_0_gram140 : Tree 12 := .close 16 0xa91091a7a197a194a09397838791903191749783a07370819741873181939183
private theorem box12134_0_gram140_checked : box12134_0_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram138_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram140_run (by decide +kernel)

def box12134_0_gram138 : Tree 12 := .split 0 0x0 3 9 (180338888924004) box12134_0_gram139 box12134_0_gram140
private theorem box12134_0_gram138_checked : box12134_0_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram134_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram138_run box12134_0_gram138_left_eq box12134_0_gram138_right_eq box12134_0_gram139_checked box12134_0_gram140_checked

def box12134_0_gram134 : Tree 12 := .split 0 0x0 9 10 (61246738316794) box12134_0_gram135 box12134_0_gram138
private theorem box12134_0_gram134_checked : box12134_0_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram133_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram134_run box12134_0_gram134_left_eq box12134_0_gram134_right_eq box12134_0_gram135_checked box12134_0_gram138_checked

private def box12134_0_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram133_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_0_gram141_run0 : Option (Grid 12) := box12134_0_gram141_run0Rows.map Grid.ofRows
private theorem box12134_0_gram141_run0_eq : (box12134_0_gram133_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_0_gram141_run0 := by decide +kernel

private theorem box12134_0_gram141_run : box12134_0_gram133_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_0_gram141_run0 :=
  box12134_0_gram141_run0_eq

private def box12134_0_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram141_run0 0 0 9 10 (61246738316794) false).map Grid.toRows)
private def box12134_0_gram141_left : Option (Grid 12) := box12134_0_gram141_leftRows.map Grid.ofRows
private theorem box12134_0_gram141_left_eq : splitChild? row12134Orientation.signs box12134_0_gram141_run0 0 0 9 10 (61246738316794) false = box12134_0_gram141_left := by decide +kernel

private def box12134_0_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram141_run0 0 0 9 10 (61246738316794) true).map Grid.toRows)
private def box12134_0_gram141_right : Option (Grid 12) := box12134_0_gram141_rightRows.map Grid.ofRows
private theorem box12134_0_gram141_right_eq : splitChild? row12134Orientation.signs box12134_0_gram141_run0 0 0 9 10 (61246738316794) true = box12134_0_gram141_right := by decide +kernel

private def box12134_0_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram141_left.bind (run row12134Orientation.signs 18 0x304143a9a9b44391b4a9a9b4917497838791b4a9a9b4917497839741b4a997a487a3a893))).map Grid.toRows)
private def box12134_0_gram142_run0 : Option (Grid 12) := box12134_0_gram142_run0Rows.map Grid.ofRows
private theorem box12134_0_gram142_run0_eq : (box12134_0_gram141_left.bind (run row12134Orientation.signs 18 0x304143a9a9b44391b4a9a9b4917497838791b4a9a9b4917497839741b4a997a487a3a893)) = box12134_0_gram142_run0 := by decide +kernel

private theorem box12134_0_gram142_run : box12134_0_gram141_left.bind (run row12134Orientation.signs 18 0x304143a9a9b44391b4a9a9b4917497838791b4a9a9b4917497839741b4a997a487a3a893) = box12134_0_gram142_run0 :=
  box12134_0_gram142_run0_eq

def box12134_0_gram142 : Tree 12 := .close 18 0x304143a9a9b44391b4a9a9b4917497838791b4a9a9b4917497839741b4a997a487a3a893
private theorem box12134_0_gram142_checked : box12134_0_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram141_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram142_run (by decide +kernel)

private theorem box12134_0_gram143_run : box12134_0_gram141_right.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram141_right :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram141_right

private def box12134_0_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram141_right 0 0 3 9 (180338888924004) false).map Grid.toRows)
private def box12134_0_gram143_left : Option (Grid 12) := box12134_0_gram143_leftRows.map Grid.ofRows
private theorem box12134_0_gram143_left_eq : splitChild? row12134Orientation.signs box12134_0_gram141_right 0 0 3 9 (180338888924004) false = box12134_0_gram143_left := by decide +kernel

private def box12134_0_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram141_right 0 0 3 9 (180338888924004) true).map Grid.toRows)
private def box12134_0_gram143_right : Option (Grid 12) := box12134_0_gram143_rightRows.map Grid.ofRows
private theorem box12134_0_gram143_right_eq : splitChild? row12134Orientation.signs box12134_0_gram141_right 0 0 3 9 (180338888924004) true = box12134_0_gram143_right := by decide +kernel

private def box12134_0_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram143_left.bind (run row12134Orientation.signs 22 0x9073974370434391934190414031431091749783403187404310439870848493403143104031439884718193))).map Grid.toRows)
private def box12134_0_gram144_run0 : Option (Grid 12) := box12134_0_gram144_run0Rows.map Grid.ofRows
private theorem box12134_0_gram144_run0_eq : (box12134_0_gram143_left.bind (run row12134Orientation.signs 22 0x9073974370434391934190414031431091749783403187404310439870848493403143104031439884718193)) = box12134_0_gram144_run0 := by decide +kernel

private theorem box12134_0_gram144_run : box12134_0_gram143_left.bind (run row12134Orientation.signs 22 0x9073974370434391934190414031431091749783403187404310439870848493403143104031439884718193) = box12134_0_gram144_run0 :=
  box12134_0_gram144_run0_eq

def box12134_0_gram144 : Tree 12 := .close 22 0x9073974370434391934190414031431091749783403187404310439870848493403143104031439884718193
private theorem box12134_0_gram144_checked : box12134_0_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram143_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram144_run (by decide +kernel)

private def box12134_0_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram143_right.bind (run row12134Orientation.signs 21 0x9041903140314310439891a791749783879184918471974140314398a194917481939783918397419731))).map Grid.toRows)
private def box12134_0_gram145_run0 : Option (Grid 12) := box12134_0_gram145_run0Rows.map Grid.ofRows
private theorem box12134_0_gram145_run0_eq : (box12134_0_gram143_right.bind (run row12134Orientation.signs 21 0x9041903140314310439891a791749783879184918471974140314398a194917481939783918397419731)) = box12134_0_gram145_run0 := by decide +kernel

private theorem box12134_0_gram145_run : box12134_0_gram143_right.bind (run row12134Orientation.signs 21 0x9041903140314310439891a791749783879184918471974140314398a194917481939783918397419731) = box12134_0_gram145_run0 :=
  box12134_0_gram145_run0_eq

def box12134_0_gram145 : Tree 12 := .close 21 0x9041903140314310439891a791749783879184918471974140314398a194917481939783918397419731
private theorem box12134_0_gram145_checked : box12134_0_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram143_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram145_run (by decide +kernel)

def box12134_0_gram143 : Tree 12 := .split 0 0x0 3 9 (180338888924004) box12134_0_gram144 box12134_0_gram145
private theorem box12134_0_gram143_checked : box12134_0_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram141_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram143_run box12134_0_gram143_left_eq box12134_0_gram143_right_eq box12134_0_gram144_checked box12134_0_gram145_checked

def box12134_0_gram141 : Tree 12 := .split 1 0x87a3 9 10 (61246738316794) box12134_0_gram142 box12134_0_gram143
private theorem box12134_0_gram141_checked : box12134_0_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram133_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram141_run box12134_0_gram141_left_eq box12134_0_gram141_right_eq box12134_0_gram142_checked box12134_0_gram143_checked

def box12134_0_gram133 : Tree 12 := .split 2 0x81939183 3 10 (-61246738316794) box12134_0_gram134 box12134_0_gram141
private theorem box12134_0_gram133_checked : box12134_0_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram117_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram133_run box12134_0_gram133_left_eq box12134_0_gram133_right_eq box12134_0_gram134_checked box12134_0_gram141_checked

def box12134_0_gram117 : Tree 12 := .split 1 0x97a4 3 9 (156520458802562) box12134_0_gram118 box12134_0_gram133
private theorem box12134_0_gram117_checked : box12134_0_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram116_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram117_run box12134_0_gram117_left_eq box12134_0_gram117_right_eq box12134_0_gram118_checked box12134_0_gram133_checked

private def box12134_0_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram116_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_0_gram146_run0 : Option (Grid 12) := box12134_0_gram146_run0Rows.map Grid.ofRows
private theorem box12134_0_gram146_run0_eq : (box12134_0_gram116_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_0_gram146_run0 := by decide +kernel

private theorem box12134_0_gram146_run : box12134_0_gram116_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_0_gram146_run0 :=
  box12134_0_gram146_run0_eq

private def box12134_0_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram146_run0 0 0 3 9 (156520458802562) false).map Grid.toRows)
private def box12134_0_gram146_left : Option (Grid 12) := box12134_0_gram146_leftRows.map Grid.ofRows
private theorem box12134_0_gram146_left_eq : splitChild? row12134Orientation.signs box12134_0_gram146_run0 0 0 3 9 (156520458802562) false = box12134_0_gram146_left := by decide +kernel

private def box12134_0_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram146_run0 0 0 3 9 (156520458802562) true).map Grid.toRows)
private def box12134_0_gram146_right : Option (Grid 12) := box12134_0_gram146_rightRows.map Grid.ofRows
private theorem box12134_0_gram146_right_eq : splitChild? row12134Orientation.signs box12134_0_gram146_run0 0 0 3 9 (156520458802562) true = box12134_0_gram146_right := by decide +kernel

private def box12134_0_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram146_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
private def box12134_0_gram147_run0 : Option (Grid 12) := box12134_0_gram147_run0Rows.map Grid.ofRows
private theorem box12134_0_gram147_run0_eq : (box12134_0_gram146_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_0_gram147_run0 := by decide +kernel

private theorem box12134_0_gram147_run : box12134_0_gram146_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_0_gram147_run0 :=
  box12134_0_gram147_run0_eq

private def box12134_0_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram147_run0 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box12134_0_gram147_left : Option (Grid 12) := box12134_0_gram147_leftRows.map Grid.ofRows
private theorem box12134_0_gram147_left_eq : splitChild? row12134Orientation.signs box12134_0_gram147_run0 0 0 3 10 (-61246738316794) false = box12134_0_gram147_left := by decide +kernel

private def box12134_0_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram147_run0 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box12134_0_gram147_right : Option (Grid 12) := box12134_0_gram147_rightRows.map Grid.ofRows
private theorem box12134_0_gram147_right_eq : splitChild? row12134Orientation.signs box12134_0_gram147_run0 0 0 3 10 (-61246738316794) true = box12134_0_gram147_right := by decide +kernel

private def box12134_0_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram147_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_0_gram148_run0 : Option (Grid 12) := box12134_0_gram148_run0Rows.map Grid.ofRows
private theorem box12134_0_gram148_run0_eq : (box12134_0_gram147_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_0_gram148_run0 := by decide +kernel

private theorem box12134_0_gram148_run : box12134_0_gram147_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_0_gram148_run0 :=
  box12134_0_gram148_run0_eq

private def box12134_0_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram148_run0 0 0 9 10 (156520458802562) false).map Grid.toRows)
private def box12134_0_gram148_left : Option (Grid 12) := box12134_0_gram148_leftRows.map Grid.ofRows
private theorem box12134_0_gram148_left_eq : splitChild? row12134Orientation.signs box12134_0_gram148_run0 0 0 9 10 (156520458802562) false = box12134_0_gram148_left := by decide +kernel

private def box12134_0_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram148_run0 0 0 9 10 (156520458802562) true).map Grid.toRows)
private def box12134_0_gram148_right : Option (Grid 12) := box12134_0_gram148_rightRows.map Grid.ofRows
private theorem box12134_0_gram148_right_eq : splitChild? row12134Orientation.signs box12134_0_gram148_run0 0 0 9 10 (156520458802562) true = box12134_0_gram148_right := by decide +kernel

private def box12134_0_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram148_left.bind (run row12134Orientation.signs 2 0x43bab4a9))).map Grid.toRows)
private def box12134_0_gram149_run0 : Option (Grid 12) := box12134_0_gram149_run0Rows.map Grid.ofRows
private theorem box12134_0_gram149_run0_eq : (box12134_0_gram148_left.bind (run row12134Orientation.signs 2 0x43bab4a9)) = box12134_0_gram149_run0 := by decide +kernel

private theorem box12134_0_gram149_run : box12134_0_gram148_left.bind (run row12134Orientation.signs 2 0x43bab4a9) = box12134_0_gram149_run0 :=
  box12134_0_gram149_run0_eq

private def box12134_0_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram149_run0 0 0 3 9 (132702028681120) false).map Grid.toRows)
private def box12134_0_gram149_left : Option (Grid 12) := box12134_0_gram149_leftRows.map Grid.ofRows
private theorem box12134_0_gram149_left_eq : splitChild? row12134Orientation.signs box12134_0_gram149_run0 0 0 3 9 (132702028681120) false = box12134_0_gram149_left := by decide +kernel

private def box12134_0_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram149_run0 0 0 3 9 (132702028681120) true).map Grid.toRows)
private def box12134_0_gram149_right : Option (Grid 12) := box12134_0_gram149_rightRows.map Grid.ofRows
private theorem box12134_0_gram149_right_eq : splitChild? row12134Orientation.signs box12134_0_gram149_run0 0 0 3 9 (132702028681120) true = box12134_0_gram149_right := by decide +kernel

private def box12134_0_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram149_left.bind (run row12134Orientation.signs 2 0xb3988193))).map Grid.toRows)
private def box12134_0_gram150_run0 : Option (Grid 12) := box12134_0_gram150_run0Rows.map Grid.ofRows
private theorem box12134_0_gram150_run0_eq : (box12134_0_gram149_left.bind (run row12134Orientation.signs 2 0xb3988193)) = box12134_0_gram150_run0 := by decide +kernel

private theorem box12134_0_gram150_run : box12134_0_gram149_left.bind (run row12134Orientation.signs 2 0xb3988193) = box12134_0_gram150_run0 :=
  box12134_0_gram150_run0_eq

private def box12134_0_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram150_run0 0 0 3 10 (-85065168438236) false).map Grid.toRows)
private def box12134_0_gram150_left : Option (Grid 12) := box12134_0_gram150_leftRows.map Grid.ofRows
private theorem box12134_0_gram150_left_eq : splitChild? row12134Orientation.signs box12134_0_gram150_run0 0 0 3 10 (-85065168438236) false = box12134_0_gram150_left := by decide +kernel

private def box12134_0_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram150_run0 0 0 3 10 (-85065168438236) true).map Grid.toRows)
private def box12134_0_gram150_right : Option (Grid 12) := box12134_0_gram150_rightRows.map Grid.ofRows
private theorem box12134_0_gram150_right_eq : splitChild? row12134Orientation.signs box12134_0_gram150_run0 0 0 3 10 (-85065168438236) true = box12134_0_gram150_right := by decide +kernel

private def box12134_0_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram150_left.bind (run row12134Orientation.signs 9 0x81948174849391838173847143ba87a3a893))).map Grid.toRows)
private def box12134_0_gram151_run0 : Option (Grid 12) := box12134_0_gram151_run0Rows.map Grid.ofRows
private theorem box12134_0_gram151_run0_eq : (box12134_0_gram150_left.bind (run row12134Orientation.signs 9 0x81948174849391838173847143ba87a3a893)) = box12134_0_gram151_run0 := by decide +kernel

private theorem box12134_0_gram151_run : box12134_0_gram150_left.bind (run row12134Orientation.signs 9 0x81948174849391838173847143ba87a3a893) = box12134_0_gram151_run0 :=
  box12134_0_gram151_run0_eq

def box12134_0_gram151 : Tree 12 := .close 9 0x81948174849391838173847143ba87a3a893
private theorem box12134_0_gram151_checked : box12134_0_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram150_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram151_run (by decide +kernel)

private def box12134_0_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram150_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_0_gram152_run0 : Option (Grid 12) := box12134_0_gram152_run0Rows.map Grid.ofRows
private theorem box12134_0_gram152_run0_eq : (box12134_0_gram150_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_0_gram152_run0 := by decide +kernel

private theorem box12134_0_gram152_run : box12134_0_gram150_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_0_gram152_run0 :=
  box12134_0_gram152_run0_eq

def box12134_0_gram152 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_0_gram152_checked : box12134_0_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram150_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram152_run (by decide +kernel)

def box12134_0_gram150 : Tree 12 := .split 2 0xb3988193 3 10 (-85065168438236) box12134_0_gram151 box12134_0_gram152
private theorem box12134_0_gram150_checked : box12134_0_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram149_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram150_run box12134_0_gram150_left_eq box12134_0_gram150_right_eq box12134_0_gram151_checked box12134_0_gram152_checked

private def box12134_0_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram149_right.bind (run row12134Orientation.signs 14 0xa93090a44031439890a3a093a07370818471903187a3a89381939183))).map Grid.toRows)
private def box12134_0_gram153_run0 : Option (Grid 12) := box12134_0_gram153_run0Rows.map Grid.ofRows
private theorem box12134_0_gram153_run0_eq : (box12134_0_gram149_right.bind (run row12134Orientation.signs 14 0xa93090a44031439890a3a093a07370818471903187a3a89381939183)) = box12134_0_gram153_run0 := by decide +kernel

private theorem box12134_0_gram153_run : box12134_0_gram149_right.bind (run row12134Orientation.signs 14 0xa93090a44031439890a3a093a07370818471903187a3a89381939183) = box12134_0_gram153_run0 :=
  box12134_0_gram153_run0_eq

def box12134_0_gram153 : Tree 12 := .close 14 0xa93090a44031439890a3a093a07370818471903187a3a89381939183
private theorem box12134_0_gram153_checked : box12134_0_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram149_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram153_run (by decide +kernel)

def box12134_0_gram149 : Tree 12 := .split 2 0x43bab4a9 3 9 (132702028681120) box12134_0_gram150 box12134_0_gram153
private theorem box12134_0_gram149_checked : box12134_0_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram148_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram149_run box12134_0_gram149_left_eq box12134_0_gram149_right_eq box12134_0_gram150_checked box12134_0_gram153_checked

private def box12134_0_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram148_right.bind (run row12134Orientation.signs 19 0x817387a1a8718731a895a194917487a3819391838173973197ba95baa8b991a4a19487a3a893))).map Grid.toRows)
private def box12134_0_gram154_run0 : Option (Grid 12) := box12134_0_gram154_run0Rows.map Grid.ofRows
private theorem box12134_0_gram154_run0_eq : (box12134_0_gram148_right.bind (run row12134Orientation.signs 19 0x817387a1a8718731a895a194917487a3819391838173973197ba95baa8b991a4a19487a3a893)) = box12134_0_gram154_run0 := by decide +kernel

private theorem box12134_0_gram154_run : box12134_0_gram148_right.bind (run row12134Orientation.signs 19 0x817387a1a8718731a895a194917487a3819391838173973197ba95baa8b991a4a19487a3a893) = box12134_0_gram154_run0 :=
  box12134_0_gram154_run0_eq

def box12134_0_gram154 : Tree 12 := .close 19 0x817387a1a8718731a895a194917487a3819391838173973197ba95baa8b991a4a19487a3a893
private theorem box12134_0_gram154_checked : box12134_0_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram148_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram154_run (by decide +kernel)

def box12134_0_gram148 : Tree 12 := .split 1 0xb3a7 9 10 (156520458802562) box12134_0_gram149 box12134_0_gram154
private theorem box12134_0_gram148_checked : box12134_0_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram147_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram148_run box12134_0_gram148_left_eq box12134_0_gram148_right_eq box12134_0_gram149_checked box12134_0_gram154_checked

private def box12134_0_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram147_right.bind (run row12134Orientation.signs 2 0x87a3a073))).map Grid.toRows)
private def box12134_0_gram155_run0 : Option (Grid 12) := box12134_0_gram155_run0Rows.map Grid.ofRows
private theorem box12134_0_gram155_run0_eq : (box12134_0_gram147_right.bind (run row12134Orientation.signs 2 0x87a3a073)) = box12134_0_gram155_run0 := by decide +kernel

private theorem box12134_0_gram155_run : box12134_0_gram147_right.bind (run row12134Orientation.signs 2 0x87a3a073) = box12134_0_gram155_run0 :=
  box12134_0_gram155_run0_eq

private def box12134_0_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram155_run0 0 0 9 10 (156520458802562) false).map Grid.toRows)
private def box12134_0_gram155_left : Option (Grid 12) := box12134_0_gram155_leftRows.map Grid.ofRows
private theorem box12134_0_gram155_left_eq : splitChild? row12134Orientation.signs box12134_0_gram155_run0 0 0 9 10 (156520458802562) false = box12134_0_gram155_left := by decide +kernel

private def box12134_0_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram155_run0 0 0 9 10 (156520458802562) true).map Grid.toRows)
private def box12134_0_gram155_right : Option (Grid 12) := box12134_0_gram155_rightRows.map Grid.ofRows
private theorem box12134_0_gram155_right_eq : splitChild? row12134Orientation.signs box12134_0_gram155_run0 0 0 9 10 (156520458802562) true = box12134_0_gram155_right := by decide +kernel

private theorem box12134_0_gram156_run : box12134_0_gram155_left.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram155_left :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram155_left

private def box12134_0_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram155_left 0 0 3 9 (132702028681120) false).map Grid.toRows)
private def box12134_0_gram156_left : Option (Grid 12) := box12134_0_gram156_leftRows.map Grid.ofRows
private theorem box12134_0_gram156_left_eq : splitChild? row12134Orientation.signs box12134_0_gram155_left 0 0 3 9 (132702028681120) false = box12134_0_gram156_left := by decide +kernel

private def box12134_0_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram155_left 0 0 3 9 (132702028681120) true).map Grid.toRows)
private def box12134_0_gram156_right : Option (Grid 12) := box12134_0_gram156_rightRows.map Grid.ofRows
private theorem box12134_0_gram156_right_eq : splitChild? row12134Orientation.signs box12134_0_gram155_left 0 0 3 9 (132702028681120) true = box12134_0_gram156_right := by decide +kernel

private def box12134_0_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram156_left.bind (run row12134Orientation.signs 7 0xa9434310a39440314310403143a9))).map Grid.toRows)
private def box12134_0_gram157_run0 : Option (Grid 12) := box12134_0_gram157_run0Rows.map Grid.ofRows
private theorem box12134_0_gram157_run0_eq : (box12134_0_gram156_left.bind (run row12134Orientation.signs 7 0xa9434310a39440314310403143a9)) = box12134_0_gram157_run0 := by decide +kernel

private theorem box12134_0_gram157_run : box12134_0_gram156_left.bind (run row12134Orientation.signs 7 0xa9434310a39440314310403143a9) = box12134_0_gram157_run0 :=
  box12134_0_gram157_run0_eq

def box12134_0_gram157 : Tree 12 := .close 7 0xa9434310a39440314310403143a9
private theorem box12134_0_gram157_checked : box12134_0_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram156_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram157_run (by decide +kernel)

private def box12134_0_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram156_right.bind (run row12134Orientation.signs 5 0x40314398847181939183))).map Grid.toRows)
private def box12134_0_gram158_run0 : Option (Grid 12) := box12134_0_gram158_run0Rows.map Grid.ofRows
private theorem box12134_0_gram158_run0_eq : (box12134_0_gram156_right.bind (run row12134Orientation.signs 5 0x40314398847181939183)) = box12134_0_gram158_run0 := by decide +kernel

private theorem box12134_0_gram158_run : box12134_0_gram156_right.bind (run row12134Orientation.signs 5 0x40314398847181939183) = box12134_0_gram158_run0 :=
  box12134_0_gram158_run0_eq

private def box12134_0_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram158_run0 0 0 3 10 (-37428308195352) false).map Grid.toRows)
private def box12134_0_gram158_left : Option (Grid 12) := box12134_0_gram158_leftRows.map Grid.ofRows
private theorem box12134_0_gram158_left_eq : splitChild? row12134Orientation.signs box12134_0_gram158_run0 0 0 3 10 (-37428308195352) false = box12134_0_gram158_left := by decide +kernel

private def box12134_0_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram158_run0 0 0 3 10 (-37428308195352) true).map Grid.toRows)
private def box12134_0_gram158_right : Option (Grid 12) := box12134_0_gram158_rightRows.map Grid.ofRows
private theorem box12134_0_gram158_right_eq : splitChild? row12134Orientation.signs box12134_0_gram158_run0 0 0 3 10 (-37428308195352) true = box12134_0_gram158_right := by decide +kernel

private def box12134_0_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram158_left.bind (run row12134Orientation.signs 15 0xa09490a3a0737081904140314310439881938471917497a387a3a8939783))).map Grid.toRows)
private def box12134_0_gram159_run0 : Option (Grid 12) := box12134_0_gram159_run0Rows.map Grid.ofRows
private theorem box12134_0_gram159_run0_eq : (box12134_0_gram158_left.bind (run row12134Orientation.signs 15 0xa09490a3a0737081904140314310439881938471917497a387a3a8939783)) = box12134_0_gram159_run0 := by decide +kernel

private theorem box12134_0_gram159_run : box12134_0_gram158_left.bind (run row12134Orientation.signs 15 0xa09490a3a0737081904140314310439881938471917497a387a3a8939783) = box12134_0_gram159_run0 :=
  box12134_0_gram159_run0_eq

def box12134_0_gram159 : Tree 12 := .close 15 0xa09490a3a0737081904140314310439881938471917497a387a3a8939783
private theorem box12134_0_gram159_checked : box12134_0_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram158_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram159_run (by decide +kernel)

private def box12134_0_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram158_right.bind (run row12134Orientation.signs 3 0x304143a943a7))).map Grid.toRows)
private def box12134_0_gram160_run0 : Option (Grid 12) := box12134_0_gram160_run0Rows.map Grid.ofRows
private theorem box12134_0_gram160_run0_eq : (box12134_0_gram158_right.bind (run row12134Orientation.signs 3 0x304143a943a7)) = box12134_0_gram160_run0 := by decide +kernel

private theorem box12134_0_gram160_run : box12134_0_gram158_right.bind (run row12134Orientation.signs 3 0x304143a943a7) = box12134_0_gram160_run0 :=
  box12134_0_gram160_run0_eq

def box12134_0_gram160 : Tree 12 := .close 3 0x304143a943a7
private theorem box12134_0_gram160_checked : box12134_0_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram158_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram160_run (by decide +kernel)

def box12134_0_gram158 : Tree 12 := .split 5 0x40314398847181939183 3 10 (-37428308195352) box12134_0_gram159 box12134_0_gram160
private theorem box12134_0_gram158_checked : box12134_0_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram156_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram158_run box12134_0_gram158_left_eq box12134_0_gram158_right_eq box12134_0_gram159_checked box12134_0_gram160_checked

def box12134_0_gram156 : Tree 12 := .split 0 0x0 3 9 (132702028681120) box12134_0_gram157 box12134_0_gram158
private theorem box12134_0_gram156_checked : box12134_0_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram155_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram156_run box12134_0_gram156_left_eq box12134_0_gram156_right_eq box12134_0_gram157_checked box12134_0_gram158_checked

private def box12134_0_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram155_right.bind (run row12134Orientation.signs 24 0x4031431040314310403143104031431040314310403143918471917481939731a8959174973195bab4a997a491a4a194))).map Grid.toRows)
private def box12134_0_gram161_run0 : Option (Grid 12) := box12134_0_gram161_run0Rows.map Grid.ofRows
private theorem box12134_0_gram161_run0_eq : (box12134_0_gram155_right.bind (run row12134Orientation.signs 24 0x4031431040314310403143104031431040314310403143918471917481939731a8959174973195bab4a997a491a4a194)) = box12134_0_gram161_run0 := by decide +kernel

private theorem box12134_0_gram161_run : box12134_0_gram155_right.bind (run row12134Orientation.signs 24 0x4031431040314310403143104031431040314310403143918471917481939731a8959174973195bab4a997a491a4a194) = box12134_0_gram161_run0 :=
  box12134_0_gram161_run0_eq

private def box12134_0_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram161_run0 0 0 3 9 (132702028681120) false).map Grid.toRows)
private def box12134_0_gram161_left : Option (Grid 12) := box12134_0_gram161_leftRows.map Grid.ofRows
private theorem box12134_0_gram161_left_eq : splitChild? row12134Orientation.signs box12134_0_gram161_run0 0 0 3 9 (132702028681120) false = box12134_0_gram161_left := by decide +kernel

private def box12134_0_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram161_run0 0 0 3 9 (132702028681120) true).map Grid.toRows)
private def box12134_0_gram161_right : Option (Grid 12) := box12134_0_gram161_rightRows.map Grid.ofRows
private theorem box12134_0_gram161_right_eq : splitChild? row12134Orientation.signs box12134_0_gram161_run0 0 0 3 9 (132702028681120) true = box12134_0_gram161_right := by decide +kernel

private def box12134_0_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram161_left.bind (run row12134Orientation.signs 32 0xa94090baa0b9b0a990a4a094b0849041903140314310b895917497834391a0818741973140314310b0a491748493819397834391a081408187419731a1949174a89384938193a093978390314310))).map Grid.toRows)
private def box12134_0_gram162_run0 : Option (Grid 12) := box12134_0_gram162_run0Rows.map Grid.ofRows
private theorem box12134_0_gram162_run0_eq : (box12134_0_gram161_left.bind (run row12134Orientation.signs 32 0xa94090baa0b9b0a990a4a094b0849041903140314310b895917497834391a0818741973140314310b0a491748493819397834391a081408187419731a1949174a89384938193a093978390314310)) = box12134_0_gram162_run0 := by decide +kernel

private def box12134_0_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram162_run0.bind (run row12134Orientation.signs 7 0xa94090baa0b9b0a990a4a094b084))).map Grid.toRows)
private def box12134_0_gram162_run32 : Option (Grid 12) := box12134_0_gram162_run32Rows.map Grid.ofRows
private theorem box12134_0_gram162_run32_eq : (box12134_0_gram162_run0.bind (run row12134Orientation.signs 7 0xa94090baa0b9b0a990a4a094b084)) = box12134_0_gram162_run32 := by decide +kernel

private theorem box12134_0_gram162_run : box12134_0_gram161_left.bind (run row12134Orientation.signs 39 0xa94090baa0b9b0a990a4a094b0849041903140314310b895917497834391a0818741973140314310b0a491748493819397834391a081408187419731a1949174a89384938193a093978390314310) = box12134_0_gram162_run32 :=
  run_from_eq row12134Orientation.signs 32 7 0xa94090baa0b9b0a990a4a094b0849041903140314310b895917497834391a0818741973140314310b0a491748493819397834391a081408187419731a1949174a89384938193a093978390314310 box12134_0_gram162_run0_eq (box12134_0_gram162_run32_eq)

def box12134_0_gram162 : Tree 12 := .close 39 0xa94090baa0b9b0a990a4a094b0849041903140314310b895917497834391a0818741973140314310b0a491748493819397834391a081408187419731a1949174a89384938193a093978390314310
private theorem box12134_0_gram162_checked : box12134_0_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram161_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram162_run (by decide +kernel)

private def box12134_0_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram161_right.bind (run row12134Orientation.signs 27 0xa0b9b0a9b09590a4a094b084a07390314031a32043104398b0a491749783a0817081408184718741a19484938193a093918343919031))).map Grid.toRows)
private def box12134_0_gram163_run0 : Option (Grid 12) := box12134_0_gram163_run0Rows.map Grid.ofRows
private theorem box12134_0_gram163_run0_eq : (box12134_0_gram161_right.bind (run row12134Orientation.signs 27 0xa0b9b0a9b09590a4a094b084a07390314031a32043104398b0a491749783a0817081408184718741a19484938193a093918343919031)) = box12134_0_gram163_run0 := by decide +kernel

private theorem box12134_0_gram163_run : box12134_0_gram161_right.bind (run row12134Orientation.signs 27 0xa0b9b0a9b09590a4a094b084a07390314031a32043104398b0a491749783a0817081408184718741a19484938193a093918343919031) = box12134_0_gram163_run0 :=
  box12134_0_gram163_run0_eq

def box12134_0_gram163 : Tree 12 := .close 27 0xa0b9b0a9b09590a4a094b084a07390314031a32043104398b0a491749783a0817081408184718741a19484938193a093918343919031
private theorem box12134_0_gram163_checked : box12134_0_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram161_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram163_run (by decide +kernel)

def box12134_0_gram161 : Tree 12 := .split 24 0x4031431040314310403143104031431040314310403143918471917481939731a8959174973195bab4a997a491a4a194 3 9 (132702028681120) box12134_0_gram162 box12134_0_gram163
private theorem box12134_0_gram161_checked : box12134_0_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram155_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram161_run box12134_0_gram161_left_eq box12134_0_gram161_right_eq box12134_0_gram162_checked box12134_0_gram163_checked

def box12134_0_gram155 : Tree 12 := .split 2 0x87a3a073 9 10 (156520458802562) box12134_0_gram156 box12134_0_gram161
private theorem box12134_0_gram155_checked : box12134_0_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram147_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram155_run box12134_0_gram155_left_eq box12134_0_gram155_right_eq box12134_0_gram156_checked box12134_0_gram161_checked

def box12134_0_gram147 : Tree 12 := .split 1 0xb398 3 10 (-61246738316794) box12134_0_gram148 box12134_0_gram155
private theorem box12134_0_gram147_checked : box12134_0_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram146_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram147_run box12134_0_gram147_left_eq box12134_0_gram147_right_eq box12134_0_gram148_checked box12134_0_gram155_checked

private def box12134_0_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram146_right.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_0_gram164_run0 : Option (Grid 12) := box12134_0_gram164_run0Rows.map Grid.ofRows
private theorem box12134_0_gram164_run0_eq : (box12134_0_gram146_right.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_0_gram164_run0 := by decide +kernel

private theorem box12134_0_gram164_run : box12134_0_gram146_right.bind (run row12134Orientation.signs 2 0x81939183) = box12134_0_gram164_run0 :=
  box12134_0_gram164_run0_eq

private def box12134_0_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram164_run0 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box12134_0_gram164_left : Option (Grid 12) := box12134_0_gram164_leftRows.map Grid.ofRows
private theorem box12134_0_gram164_left_eq : splitChild? row12134Orientation.signs box12134_0_gram164_run0 0 0 3 10 (-61246738316794) false = box12134_0_gram164_left := by decide +kernel

private def box12134_0_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram164_run0 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box12134_0_gram164_right : Option (Grid 12) := box12134_0_gram164_rightRows.map Grid.ofRows
private theorem box12134_0_gram164_right_eq : splitChild? row12134Orientation.signs box12134_0_gram164_run0 0 0 3 10 (-61246738316794) true = box12134_0_gram164_right := by decide +kernel

private def box12134_0_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram164_left.bind (run row12134Orientation.signs 2 0xa0737081))).map Grid.toRows)
private def box12134_0_gram165_run0 : Option (Grid 12) := box12134_0_gram165_run0Rows.map Grid.ofRows
private theorem box12134_0_gram165_run0_eq : (box12134_0_gram164_left.bind (run row12134Orientation.signs 2 0xa0737081)) = box12134_0_gram165_run0 := by decide +kernel

private theorem box12134_0_gram165_run : box12134_0_gram164_left.bind (run row12134Orientation.signs 2 0xa0737081) = box12134_0_gram165_run0 :=
  box12134_0_gram165_run0_eq

private def box12134_0_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram165_run0 0 0 9 10 (154613756304986) false).map Grid.toRows)
private def box12134_0_gram165_left : Option (Grid 12) := box12134_0_gram165_leftRows.map Grid.ofRows
private theorem box12134_0_gram165_left_eq : splitChild? row12134Orientation.signs box12134_0_gram165_run0 0 0 9 10 (154613756304986) false = box12134_0_gram165_left := by decide +kernel

private def box12134_0_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram165_run0 0 0 9 10 (154613756304986) true).map Grid.toRows)
private def box12134_0_gram165_right : Option (Grid 12) := box12134_0_gram165_rightRows.map Grid.ofRows
private theorem box12134_0_gram165_right_eq : splitChild? row12134Orientation.signs box12134_0_gram165_run0 0 0 9 10 (154613756304986) true = box12134_0_gram165_right := by decide +kernel

private theorem box12134_0_gram166_run : box12134_0_gram165_left.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram165_left :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram165_left

private def box12134_0_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram165_left 0 0 3 9 (180338888924004) false).map Grid.toRows)
private def box12134_0_gram166_left : Option (Grid 12) := box12134_0_gram166_leftRows.map Grid.ofRows
private theorem box12134_0_gram166_left_eq : splitChild? row12134Orientation.signs box12134_0_gram165_left 0 0 3 9 (180338888924004) false = box12134_0_gram166_left := by decide +kernel

private def box12134_0_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram165_left 0 0 3 9 (180338888924004) true).map Grid.toRows)
private def box12134_0_gram166_right : Option (Grid 12) := box12134_0_gram166_rightRows.map Grid.ofRows
private theorem box12134_0_gram166_right_eq : splitChild? row12134Orientation.signs box12134_0_gram165_left 0 0 3 9 (180338888924004) true = box12134_0_gram166_right := by decide +kernel

private def box12134_0_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram166_left.bind (run row12134Orientation.signs 6 0x30414398847187a3a8938193))).map Grid.toRows)
private def box12134_0_gram167_run0 : Option (Grid 12) := box12134_0_gram167_run0Rows.map Grid.ofRows
private theorem box12134_0_gram167_run0_eq : (box12134_0_gram166_left.bind (run row12134Orientation.signs 6 0x30414398847187a3a8938193)) = box12134_0_gram167_run0 := by decide +kernel

private theorem box12134_0_gram167_run : box12134_0_gram166_left.bind (run row12134Orientation.signs 6 0x30414398847187a3a8938193) = box12134_0_gram167_run0 :=
  box12134_0_gram167_run0_eq

def box12134_0_gram167 : Tree 12 := .close 6 0x30414398847187a3a8938193
private theorem box12134_0_gram167_checked : box12134_0_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram166_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram167_run (by decide +kernel)

private def box12134_0_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram166_right.bind (run row12134Orientation.signs 12 0xa87387a1a8718731a810a19487a3a8938193a09391839031))).map Grid.toRows)
private def box12134_0_gram168_run0 : Option (Grid 12) := box12134_0_gram168_run0Rows.map Grid.ofRows
private theorem box12134_0_gram168_run0_eq : (box12134_0_gram166_right.bind (run row12134Orientation.signs 12 0xa87387a1a8718731a810a19487a3a8938193a09391839031)) = box12134_0_gram168_run0 := by decide +kernel

private theorem box12134_0_gram168_run : box12134_0_gram166_right.bind (run row12134Orientation.signs 12 0xa87387a1a8718731a810a19487a3a8938193a09391839031) = box12134_0_gram168_run0 :=
  box12134_0_gram168_run0_eq

def box12134_0_gram168 : Tree 12 := .close 12 0xa87387a1a8718731a810a19487a3a8938193a09391839031
private theorem box12134_0_gram168_checked : box12134_0_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram166_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram168_run (by decide +kernel)

def box12134_0_gram166 : Tree 12 := .split 0 0x0 3 9 (180338888924004) box12134_0_gram167 box12134_0_gram168
private theorem box12134_0_gram166_checked : box12134_0_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram165_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram166_run box12134_0_gram166_left_eq box12134_0_gram166_right_eq box12134_0_gram167_checked box12134_0_gram168_checked

private def box12134_0_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram165_right.bind (run row12134Orientation.signs 10 0xa983a87387a187919741973197a491a4a894a194))).map Grid.toRows)
private def box12134_0_gram169_run0 : Option (Grid 12) := box12134_0_gram169_run0Rows.map Grid.ofRows
private theorem box12134_0_gram169_run0_eq : (box12134_0_gram165_right.bind (run row12134Orientation.signs 10 0xa983a87387a187919741973197a491a4a894a194)) = box12134_0_gram169_run0 := by decide +kernel

private theorem box12134_0_gram169_run : box12134_0_gram165_right.bind (run row12134Orientation.signs 10 0xa983a87387a187919741973197a491a4a894a194) = box12134_0_gram169_run0 :=
  box12134_0_gram169_run0_eq

def box12134_0_gram169 : Tree 12 := .close 10 0xa983a87387a187919741973197a491a4a894a194
private theorem box12134_0_gram169_checked : box12134_0_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram165_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram169_run (by decide +kernel)

def box12134_0_gram165 : Tree 12 := .split 2 0xa0737081 9 10 (154613756304986) box12134_0_gram166 box12134_0_gram169
private theorem box12134_0_gram165_checked : box12134_0_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram164_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram165_run box12134_0_gram165_left_eq box12134_0_gram165_right_eq box12134_0_gram166_checked box12134_0_gram169_checked

private def box12134_0_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram164_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_0_gram170_run0 : Option (Grid 12) := box12134_0_gram170_run0Rows.map Grid.ofRows
private theorem box12134_0_gram170_run0_eq : (box12134_0_gram164_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_0_gram170_run0 := by decide +kernel

private theorem box12134_0_gram170_run : box12134_0_gram164_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_0_gram170_run0 :=
  box12134_0_gram170_run0_eq

private def box12134_0_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram170_run0 0 0 9 10 (156520458802562) false).map Grid.toRows)
private def box12134_0_gram170_left : Option (Grid 12) := box12134_0_gram170_leftRows.map Grid.ofRows
private theorem box12134_0_gram170_left_eq : splitChild? row12134Orientation.signs box12134_0_gram170_run0 0 0 9 10 (156520458802562) false = box12134_0_gram170_left := by decide +kernel

private def box12134_0_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram170_run0 0 0 9 10 (156520458802562) true).map Grid.toRows)
private def box12134_0_gram170_right : Option (Grid 12) := box12134_0_gram170_rightRows.map Grid.ofRows
private theorem box12134_0_gram170_right_eq : splitChild? row12134Orientation.signs box12134_0_gram170_run0 0 0 9 10 (156520458802562) true = box12134_0_gram170_right := by decide +kernel

private theorem box12134_0_gram171_run : box12134_0_gram170_left.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram170_left :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram170_left

private def box12134_0_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram170_left 0 0 3 9 (180338888924004) false).map Grid.toRows)
private def box12134_0_gram171_left : Option (Grid 12) := box12134_0_gram171_leftRows.map Grid.ofRows
private theorem box12134_0_gram171_left_eq : splitChild? row12134Orientation.signs box12134_0_gram170_left 0 0 3 9 (180338888924004) false = box12134_0_gram171_left := by decide +kernel

private def box12134_0_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram170_left 0 0 3 9 (180338888924004) true).map Grid.toRows)
private def box12134_0_gram171_right : Option (Grid 12) := box12134_0_gram171_rightRows.map Grid.ofRows
private theorem box12134_0_gram171_right_eq : splitChild? row12134Orientation.signs box12134_0_gram170_left 0 0 3 9 (180338888924004) true = box12134_0_gram171_right := by decide +kernel

private def box12134_0_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram171_left.bind (run row12134Orientation.signs 8 0x30414391917497838791974191749783))).map Grid.toRows)
private def box12134_0_gram172_run0 : Option (Grid 12) := box12134_0_gram172_run0Rows.map Grid.ofRows
private theorem box12134_0_gram172_run0_eq : (box12134_0_gram171_left.bind (run row12134Orientation.signs 8 0x30414391917497838791974191749783)) = box12134_0_gram172_run0 := by decide +kernel

private theorem box12134_0_gram172_run : box12134_0_gram171_left.bind (run row12134Orientation.signs 8 0x30414391917497838791974191749783) = box12134_0_gram172_run0 :=
  box12134_0_gram172_run0_eq

def box12134_0_gram172 : Tree 12 := .close 8 0x30414391917497838791974191749783
private theorem box12134_0_gram172_checked : box12134_0_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram171_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram172_run (by decide +kernel)

private def box12134_0_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram171_right.bind (run row12134Orientation.signs 8 0x30414398849184719174819397839183))).map Grid.toRows)
private def box12134_0_gram173_run0 : Option (Grid 12) := box12134_0_gram173_run0Rows.map Grid.ofRows
private theorem box12134_0_gram173_run0_eq : (box12134_0_gram171_right.bind (run row12134Orientation.signs 8 0x30414398849184719174819397839183)) = box12134_0_gram173_run0 := by decide +kernel

private theorem box12134_0_gram173_run : box12134_0_gram171_right.bind (run row12134Orientation.signs 8 0x30414398849184719174819397839183) = box12134_0_gram173_run0 :=
  box12134_0_gram173_run0_eq

def box12134_0_gram173 : Tree 12 := .close 8 0x30414398849184719174819397839183
private theorem box12134_0_gram173_checked : box12134_0_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram171_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram173_run (by decide +kernel)

def box12134_0_gram171 : Tree 12 := .split 0 0x0 3 9 (180338888924004) box12134_0_gram172 box12134_0_gram173
private theorem box12134_0_gram171_checked : box12134_0_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram170_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram171_run box12134_0_gram171_left_eq box12134_0_gram171_right_eq box12134_0_gram172_checked box12134_0_gram173_checked

private def box12134_0_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram170_right.bind (run row12134Orientation.signs 32 0xa0b9b0a9b07690a5b0956095a085b76570a350a39083b0a1a0819081a871a041403175a9b1a9b194a194917481a3978387a18791439197419731903195baa8b9b4a997a491a4a194))).map Grid.toRows)
private def box12134_0_gram174_run0 : Option (Grid 12) := box12134_0_gram174_run0Rows.map Grid.ofRows
private theorem box12134_0_gram174_run0_eq : (box12134_0_gram170_right.bind (run row12134Orientation.signs 32 0xa0b9b0a9b07690a5b0956095a085b76570a350a39083b0a1a0819081a871a041403175a9b1a9b194a194917481a3978387a18791439197419731903195baa8b9b4a997a491a4a194)) = box12134_0_gram174_run0 := by decide +kernel

private def box12134_0_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram174_run0.bind (run row12134Orientation.signs 4 0xa0b9b0a9b07690a5))).map Grid.toRows)
private def box12134_0_gram174_run32 : Option (Grid 12) := box12134_0_gram174_run32Rows.map Grid.ofRows
private theorem box12134_0_gram174_run32_eq : (box12134_0_gram174_run0.bind (run row12134Orientation.signs 4 0xa0b9b0a9b07690a5)) = box12134_0_gram174_run32 := by decide +kernel

private theorem box12134_0_gram174_run : box12134_0_gram170_right.bind (run row12134Orientation.signs 36 0xa0b9b0a9b07690a5b0956095a085b76570a350a39083b0a1a0819081a871a041403175a9b1a9b194a194917481a3978387a18791439197419731903195baa8b9b4a997a491a4a194) = box12134_0_gram174_run32 :=
  run_from_eq row12134Orientation.signs 32 4 0xa0b9b0a9b07690a5b0956095a085b76570a350a39083b0a1a0819081a871a041403175a9b1a9b194a194917481a3978387a18791439197419731903195baa8b9b4a997a491a4a194 box12134_0_gram174_run0_eq (box12134_0_gram174_run32_eq)

def box12134_0_gram174 : Tree 12 := .close 36 0xa0b9b0a9b07690a5b0956095a085b76570a350a39083b0a1a0819081a871a041403175a9b1a9b194a194917481a3978387a18791439197419731903195baa8b9b4a997a491a4a194
private theorem box12134_0_gram174_checked : box12134_0_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram170_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram174_run (by decide +kernel)

def box12134_0_gram170 : Tree 12 := .split 1 0x87a3 9 10 (156520458802562) box12134_0_gram171 box12134_0_gram174
private theorem box12134_0_gram170_checked : box12134_0_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram164_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram170_run box12134_0_gram170_left_eq box12134_0_gram170_right_eq box12134_0_gram171_checked box12134_0_gram174_checked

def box12134_0_gram164 : Tree 12 := .split 2 0x81939183 3 10 (-61246738316794) box12134_0_gram165 box12134_0_gram170
private theorem box12134_0_gram164_checked : box12134_0_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram146_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram164_run box12134_0_gram164_left_eq box12134_0_gram164_right_eq box12134_0_gram165_checked box12134_0_gram170_checked

def box12134_0_gram146 : Tree 12 := .split 1 0x91a4 3 9 (156520458802562) box12134_0_gram147 box12134_0_gram164
private theorem box12134_0_gram146_checked : box12134_0_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram116_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram146_run box12134_0_gram146_left_eq box12134_0_gram146_right_eq box12134_0_gram147_checked box12134_0_gram164_checked

def box12134_0_gram116 : Tree 12 := .split 0 0x0 9 10 (108883598559678) box12134_0_gram117 box12134_0_gram146
private theorem box12134_0_gram116_checked : box12134_0_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram88_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram116_run box12134_0_gram116_left_eq box12134_0_gram116_right_eq box12134_0_gram117_checked box12134_0_gram146_checked

def box12134_0_gram88 : Tree 12 := .split 0 0x0 3 10 (-108883598559678) box12134_0_gram89 box12134_0_gram116
theorem box12134_0_gram88_checked : box12134_0_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram88_run box12134_0_gram88_left_eq box12134_0_gram88_right_eq box12134_0_gram89_checked box12134_0_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
