module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

/-! # Gram checks for row 36653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_6_gram2_run : box36653_6_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram1_left

private def box36653_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram1_left 0 0 5 8 (-95469058943212) false).map Grid.toRows)
private def box36653_6_gram2_left : Option (Grid 11) := box36653_6_gram2_leftRows.map Grid.ofRows
private theorem box36653_6_gram2_left_eq : splitChild? row36653Orientation.signs box36653_6_gram1_left 0 0 5 8 (-95469058943212) false = box36653_6_gram2_left := by decide +kernel

private def box36653_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram1_left 0 0 5 8 (-95469058943212) true).map Grid.toRows)
private def box36653_6_gram2_right : Option (Grid 11) := box36653_6_gram2_rightRows.map Grid.ofRows
private theorem box36653_6_gram2_right_eq : splitChild? row36653Orientation.signs box36653_6_gram1_left 0 0 5 8 (-95469058943212) true = box36653_6_gram2_right := by decide +kernel

private theorem box36653_6_gram3_run : box36653_6_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram2_left

private def box36653_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram2_left 0 0 0 5 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram3_left : Option (Grid 11) := box36653_6_gram3_leftRows.map Grid.ofRows
private theorem box36653_6_gram3_left_eq : splitChild? row36653Orientation.signs box36653_6_gram2_left 0 0 0 5 (44590193718657) false = box36653_6_gram3_left := by decide +kernel

private def box36653_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram2_left 0 0 0 5 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram3_right : Option (Grid 11) := box36653_6_gram3_rightRows.map Grid.ofRows
private theorem box36653_6_gram3_right_eq : splitChild? row36653Orientation.signs box36653_6_gram2_left 0 0 0 5 (44590193718657) true = box36653_6_gram3_right := by decide +kernel

private def box36653_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram3_left.bind (run row36653Orientation.signs 3 0xa05150212150))).map Grid.toRows)
private def box36653_6_gram4_run0 : Option (Grid 11) := box36653_6_gram4_run0Rows.map Grid.ofRows
private theorem box36653_6_gram4_run0_eq : (box36653_6_gram3_left.bind (run row36653Orientation.signs 3 0xa05150212150)) = box36653_6_gram4_run0 := by decide +kernel

private theorem box36653_6_gram4_run : box36653_6_gram3_left.bind (run row36653Orientation.signs 3 0xa05150212150) = box36653_6_gram4_run0 :=
  box36653_6_gram4_run0_eq

private def box36653_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram4_run0 0 0 0 8 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram4_left : Option (Grid 11) := box36653_6_gram4_leftRows.map Grid.ofRows
private theorem box36653_6_gram4_left_eq : splitChild? row36653Orientation.signs box36653_6_gram4_run0 0 0 0 8 (44590193718657) false = box36653_6_gram4_left := by decide +kernel

private def box36653_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram4_run0 0 0 0 8 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram4_right : Option (Grid 11) := box36653_6_gram4_rightRows.map Grid.ofRows
private theorem box36653_6_gram4_right_eq : splitChild? row36653Orientation.signs box36653_6_gram4_run0 0 0 0 8 (44590193718657) true = box36653_6_gram4_right := by decide +kernel

private def box36653_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram4_left.bind (run row36653Orientation.signs 4 0x805185a080a5a083))).map Grid.toRows)
private def box36653_6_gram5_run0 : Option (Grid 11) := box36653_6_gram5_run0Rows.map Grid.ofRows
private theorem box36653_6_gram5_run0_eq : (box36653_6_gram4_left.bind (run row36653Orientation.signs 4 0x805185a080a5a083)) = box36653_6_gram5_run0 := by decide +kernel

private theorem box36653_6_gram5_run : box36653_6_gram4_left.bind (run row36653Orientation.signs 4 0x805185a080a5a083) = box36653_6_gram5_run0 :=
  box36653_6_gram5_run0_eq

def box36653_6_gram5 : Tree 11 := .close 4 0x805185a080a5a083
private theorem box36653_6_gram5_checked : box36653_6_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram5_run (by decide +kernel)

private def box36653_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram4_right.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_6_gram6_run0 : Option (Grid 11) := box36653_6_gram6_run0Rows.map Grid.ofRows
private theorem box36653_6_gram6_run0_eq : (box36653_6_gram4_right.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_6_gram6_run0 := by decide +kernel

private theorem box36653_6_gram6_run : box36653_6_gram4_right.bind (run row36653Orientation.signs 2 0x82108150) = box36653_6_gram6_run0 :=
  box36653_6_gram6_run0_eq

private def box36653_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram6_run0 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram6_left : Option (Grid 11) := box36653_6_gram6_leftRows.map Grid.ofRows
private theorem box36653_6_gram6_left_eq : splitChild? row36653Orientation.signs box36653_6_gram6_run0 0 0 5 8 (-146347924167766) false = box36653_6_gram6_left := by decide +kernel

private def box36653_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram6_run0 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram6_right : Option (Grid 11) := box36653_6_gram6_rightRows.map Grid.ofRows
private theorem box36653_6_gram6_right_eq : splitChild? row36653Orientation.signs box36653_6_gram6_run0 0 0 5 8 (-146347924167766) true = box36653_6_gram6_right := by decide +kernel

private def box36653_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a083a052a285))).map Grid.toRows)
private def box36653_6_gram7_run0 : Option (Grid 11) := box36653_6_gram7_run0Rows.map Grid.ofRows
private theorem box36653_6_gram7_run0_eq : (box36653_6_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a083a052a285)) = box36653_6_gram7_run0 := by decide +kernel

private theorem box36653_6_gram7_run : box36653_6_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a083a052a285) = box36653_6_gram7_run0 :=
  box36653_6_gram7_run0_eq

def box36653_6_gram7 : Tree 11 := .close 4 0x80a5a083a052a285
private theorem box36653_6_gram7_checked : box36653_6_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram7_run (by decide +kernel)

private def box36653_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a083a052a285))).map Grid.toRows)
private def box36653_6_gram8_run0 : Option (Grid 11) := box36653_6_gram8_run0Rows.map Grid.ofRows
private theorem box36653_6_gram8_run0_eq : (box36653_6_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a083a052a285)) = box36653_6_gram8_run0 := by decide +kernel

private theorem box36653_6_gram8_run : box36653_6_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a083a052a285) = box36653_6_gram8_run0 :=
  box36653_6_gram8_run0_eq

def box36653_6_gram8 : Tree 11 := .close 4 0x80a5a083a052a285
private theorem box36653_6_gram8_checked : box36653_6_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram8_run (by decide +kernel)

def box36653_6_gram6 : Tree 11 := .split 2 0x82108150 5 8 (-146347924167766) box36653_6_gram7 box36653_6_gram8
private theorem box36653_6_gram6_checked : box36653_6_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram6_run box36653_6_gram6_left_eq box36653_6_gram6_right_eq box36653_6_gram7_checked box36653_6_gram8_checked

def box36653_6_gram4 : Tree 11 := .split 3 0xa05150212150 0 8 (44590193718657) box36653_6_gram5 box36653_6_gram6
private theorem box36653_6_gram4_checked : box36653_6_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram4_run box36653_6_gram4_left_eq box36653_6_gram4_right_eq box36653_6_gram5_checked box36653_6_gram6_checked

private def box36653_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram3_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_6_gram9_run0 : Option (Grid 11) := box36653_6_gram9_run0Rows.map Grid.ofRows
private theorem box36653_6_gram9_run0_eq : (box36653_6_gram3_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_6_gram9_run0 := by decide +kernel

private theorem box36653_6_gram9_run : box36653_6_gram3_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_6_gram9_run0 :=
  box36653_6_gram9_run0_eq

private def box36653_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram9_run0 0 0 0 8 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram9_left : Option (Grid 11) := box36653_6_gram9_leftRows.map Grid.ofRows
private theorem box36653_6_gram9_left_eq : splitChild? row36653Orientation.signs box36653_6_gram9_run0 0 0 0 8 (44590193718657) false = box36653_6_gram9_left := by decide +kernel

private def box36653_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram9_run0 0 0 0 8 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram9_right : Option (Grid 11) := box36653_6_gram9_rightRows.map Grid.ofRows
private theorem box36653_6_gram9_right_eq : splitChild? row36653Orientation.signs box36653_6_gram9_run0 0 0 0 8 (44590193718657) true = box36653_6_gram9_right := by decide +kernel

private def box36653_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram9_left.bind (run row36653Orientation.signs 4 0x82303210a0833180))).map Grid.toRows)
private def box36653_6_gram10_run0 : Option (Grid 11) := box36653_6_gram10_run0Rows.map Grid.ofRows
private theorem box36653_6_gram10_run0_eq : (box36653_6_gram9_left.bind (run row36653Orientation.signs 4 0x82303210a0833180)) = box36653_6_gram10_run0 := by decide +kernel

private theorem box36653_6_gram10_run : box36653_6_gram9_left.bind (run row36653Orientation.signs 4 0x82303210a0833180) = box36653_6_gram10_run0 :=
  box36653_6_gram10_run0_eq

private def box36653_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram10_run0 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram10_left : Option (Grid 11) := box36653_6_gram10_leftRows.map Grid.ofRows
private theorem box36653_6_gram10_left_eq : splitChild? row36653Orientation.signs box36653_6_gram10_run0 0 0 5 8 (-146347924167766) false = box36653_6_gram10_left := by decide +kernel

private def box36653_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram10_run0 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram10_right : Option (Grid 11) := box36653_6_gram10_rightRows.map Grid.ofRows
private theorem box36653_6_gram10_right_eq : splitChild? row36653Orientation.signs box36653_6_gram10_run0 0 0 5 8 (-146347924167766) true = box36653_6_gram10_right := by decide +kernel

private def box36653_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram10_left.bind (run row36653Orientation.signs 7 0x80a5a08585a050a8a085a052a285))).map Grid.toRows)
private def box36653_6_gram11_run0 : Option (Grid 11) := box36653_6_gram11_run0Rows.map Grid.ofRows
private theorem box36653_6_gram11_run0_eq : (box36653_6_gram10_left.bind (run row36653Orientation.signs 7 0x80a5a08585a050a8a085a052a285)) = box36653_6_gram11_run0 := by decide +kernel

private theorem box36653_6_gram11_run : box36653_6_gram10_left.bind (run row36653Orientation.signs 7 0x80a5a08585a050a8a085a052a285) = box36653_6_gram11_run0 :=
  box36653_6_gram11_run0_eq

def box36653_6_gram11 : Tree 11 := .close 7 0x80a5a08585a050a8a085a052a285
private theorem box36653_6_gram11_checked : box36653_6_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram11_run (by decide +kernel)

private def box36653_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_6_gram12_run0 : Option (Grid 11) := box36653_6_gram12_run0Rows.map Grid.ofRows
private theorem box36653_6_gram12_run0_eq : (box36653_6_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_6_gram12_run0 := by decide +kernel

private theorem box36653_6_gram12_run : box36653_6_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_6_gram12_run0 :=
  box36653_6_gram12_run0_eq

private def box36653_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram12_run0 0 0 0 5 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram12_left : Option (Grid 11) := box36653_6_gram12_leftRows.map Grid.ofRows
private theorem box36653_6_gram12_left_eq : splitChild? row36653Orientation.signs box36653_6_gram12_run0 0 0 0 5 (70029626330934) false = box36653_6_gram12_left := by decide +kernel

private def box36653_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram12_run0 0 0 0 5 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram12_right : Option (Grid 11) := box36653_6_gram12_rightRows.map Grid.ofRows
private theorem box36653_6_gram12_right_eq : splitChild? row36653Orientation.signs box36653_6_gram12_run0 0 0 0 5 (70029626330934) true = box36653_6_gram12_right := by decide +kernel

private def box36653_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram12_left.bind (run row36653Orientation.signs 8 0x3150532053a850a8a38680a5a6856582a05285a08250))).map Grid.toRows)
private def box36653_6_gram13_run0 : Option (Grid 11) := box36653_6_gram13_run0Rows.map Grid.ofRows
private theorem box36653_6_gram13_run0_eq : (box36653_6_gram12_left.bind (run row36653Orientation.signs 8 0x3150532053a850a8a38680a5a6856582a05285a08250)) = box36653_6_gram13_run0 := by decide +kernel

private def box36653_6_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram13_run0.bind (run row36653Orientation.signs 3 0x3150532053a8))).map Grid.toRows)
private def box36653_6_gram13_run8 : Option (Grid 11) := box36653_6_gram13_run8Rows.map Grid.ofRows
private theorem box36653_6_gram13_run8_eq : (box36653_6_gram13_run0.bind (run row36653Orientation.signs 3 0x3150532053a8)) = box36653_6_gram13_run8 := by decide +kernel

private theorem box36653_6_gram13_run : box36653_6_gram12_left.bind (run row36653Orientation.signs 11 0x3150532053a850a8a38680a5a6856582a05285a08250) = box36653_6_gram13_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x3150532053a850a8a38680a5a6856582a05285a08250 box36653_6_gram13_run0_eq (box36653_6_gram13_run8_eq)

def box36653_6_gram13 : Tree 11 := .close 11 0x3150532053a850a8a38680a5a6856582a05285a08250
private theorem box36653_6_gram13_checked : box36653_6_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram13_run (by decide +kernel)

private def box36653_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram12_right.bind (run row36653Orientation.signs 8 0x531053a6a68531526532325053a885a0a3805320a085))).map Grid.toRows)
private def box36653_6_gram14_run0 : Option (Grid 11) := box36653_6_gram14_run0Rows.map Grid.ofRows
private theorem box36653_6_gram14_run0_eq : (box36653_6_gram12_right.bind (run row36653Orientation.signs 8 0x531053a6a68531526532325053a885a0a3805320a085)) = box36653_6_gram14_run0 := by decide +kernel

private def box36653_6_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram14_run0.bind (run row36653Orientation.signs 3 0x531053a6a685))).map Grid.toRows)
private def box36653_6_gram14_run8 : Option (Grid 11) := box36653_6_gram14_run8Rows.map Grid.ofRows
private theorem box36653_6_gram14_run8_eq : (box36653_6_gram14_run0.bind (run row36653Orientation.signs 3 0x531053a6a685)) = box36653_6_gram14_run8 := by decide +kernel

private theorem box36653_6_gram14_run : box36653_6_gram12_right.bind (run row36653Orientation.signs 11 0x531053a6a68531526532325053a885a0a3805320a085) = box36653_6_gram14_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x531053a6a68531526532325053a885a0a3805320a085 box36653_6_gram14_run0_eq (box36653_6_gram14_run8_eq)

def box36653_6_gram14 : Tree 11 := .close 11 0x531053a6a68531526532325053a885a0a3805320a085
private theorem box36653_6_gram14_checked : box36653_6_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram14_run (by decide +kernel)

def box36653_6_gram12 : Tree 11 := .split 2 0xa052a285 0 5 (70029626330934) box36653_6_gram13 box36653_6_gram14
private theorem box36653_6_gram12_checked : box36653_6_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram12_run box36653_6_gram12_left_eq box36653_6_gram12_right_eq box36653_6_gram13_checked box36653_6_gram14_checked

def box36653_6_gram10 : Tree 11 := .split 4 0x82303210a0833180 5 8 (-146347924167766) box36653_6_gram11 box36653_6_gram12
private theorem box36653_6_gram10_checked : box36653_6_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram10_run box36653_6_gram10_left_eq box36653_6_gram10_right_eq box36653_6_gram11_checked box36653_6_gram12_checked

private def box36653_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram9_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_6_gram15_run0 : Option (Grid 11) := box36653_6_gram15_run0Rows.map Grid.ofRows
private theorem box36653_6_gram15_run0_eq : (box36653_6_gram9_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_6_gram15_run0 := by decide +kernel

private theorem box36653_6_gram15_run : box36653_6_gram9_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_6_gram15_run0 :=
  box36653_6_gram15_run0_eq

private def box36653_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram15_run0 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram15_left : Option (Grid 11) := box36653_6_gram15_leftRows.map Grid.ofRows
private theorem box36653_6_gram15_left_eq : splitChild? row36653Orientation.signs box36653_6_gram15_run0 0 0 5 8 (-146347924167766) false = box36653_6_gram15_left := by decide +kernel

private def box36653_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram15_run0 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram15_right : Option (Grid 11) := box36653_6_gram15_rightRows.map Grid.ofRows
private theorem box36653_6_gram15_right_eq : splitChild? row36653Orientation.signs box36653_6_gram15_run0 0 0 5 8 (-146347924167766) true = box36653_6_gram15_right := by decide +kernel

private def box36653_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram15_left.bind (run row36653Orientation.signs 4 0xa285821054a88150))).map Grid.toRows)
private def box36653_6_gram16_run0 : Option (Grid 11) := box36653_6_gram16_run0Rows.map Grid.ofRows
private theorem box36653_6_gram16_run0_eq : (box36653_6_gram15_left.bind (run row36653Orientation.signs 4 0xa285821054a88150)) = box36653_6_gram16_run0 := by decide +kernel

private theorem box36653_6_gram16_run : box36653_6_gram15_left.bind (run row36653Orientation.signs 4 0xa285821054a88150) = box36653_6_gram16_run0 :=
  box36653_6_gram16_run0_eq

private def box36653_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram16_run0 0 0 0 5 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram16_left : Option (Grid 11) := box36653_6_gram16_leftRows.map Grid.ofRows
private theorem box36653_6_gram16_left_eq : splitChild? row36653Orientation.signs box36653_6_gram16_run0 0 0 0 5 (70029626330934) false = box36653_6_gram16_left := by decide +kernel

private def box36653_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram16_run0 0 0 0 5 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram16_right : Option (Grid 11) := box36653_6_gram16_rightRows.map Grid.ofRows
private theorem box36653_6_gram16_right_eq : splitChild? row36653Orientation.signs box36653_6_gram16_run0 0 0 0 5 (70029626330934) true = box36653_6_gram16_right := by decide +kernel

private def box36653_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram16_left.bind (run row36653Orientation.signs 3 0x80a5a054a052))).map Grid.toRows)
private def box36653_6_gram17_run0 : Option (Grid 11) := box36653_6_gram17_run0Rows.map Grid.ofRows
private theorem box36653_6_gram17_run0_eq : (box36653_6_gram16_left.bind (run row36653Orientation.signs 3 0x80a5a054a052)) = box36653_6_gram17_run0 := by decide +kernel

private theorem box36653_6_gram17_run : box36653_6_gram16_left.bind (run row36653Orientation.signs 3 0x80a5a054a052) = box36653_6_gram17_run0 :=
  box36653_6_gram17_run0_eq

def box36653_6_gram17 : Tree 11 := .close 3 0x80a5a054a052
private theorem box36653_6_gram17_checked : box36653_6_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram17_run (by decide +kernel)

private def box36653_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram16_right.bind (run row36653Orientation.signs 8 0x65a880a5a085a08380a5a085a08380a5a054a052a28582102150))).map Grid.toRows)
private def box36653_6_gram18_run0 : Option (Grid 11) := box36653_6_gram18_run0Rows.map Grid.ofRows
private theorem box36653_6_gram18_run0_eq : (box36653_6_gram16_right.bind (run row36653Orientation.signs 8 0x65a880a5a085a08380a5a085a08380a5a054a052a28582102150)) = box36653_6_gram18_run0 := by decide +kernel

private def box36653_6_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram18_run0.bind (run row36653Orientation.signs 5 0x65a880a5a085a08380a5))).map Grid.toRows)
private def box36653_6_gram18_run8 : Option (Grid 11) := box36653_6_gram18_run8Rows.map Grid.ofRows
private theorem box36653_6_gram18_run8_eq : (box36653_6_gram18_run0.bind (run row36653Orientation.signs 5 0x65a880a5a085a08380a5)) = box36653_6_gram18_run8 := by decide +kernel

private theorem box36653_6_gram18_run : box36653_6_gram16_right.bind (run row36653Orientation.signs 13 0x65a880a5a085a08380a5a085a08380a5a054a052a28582102150) = box36653_6_gram18_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x65a880a5a085a08380a5a085a08380a5a054a052a28582102150 box36653_6_gram18_run0_eq (box36653_6_gram18_run8_eq)

private def box36653_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram18_run8 0 0 5 8 (-172038540508384) false).map Grid.toRows)
private def box36653_6_gram18_left : Option (Grid 11) := box36653_6_gram18_leftRows.map Grid.ofRows
private theorem box36653_6_gram18_left_eq : splitChild? row36653Orientation.signs box36653_6_gram18_run8 0 0 5 8 (-172038540508384) false = box36653_6_gram18_left := by decide +kernel

private def box36653_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram18_run8 0 0 5 8 (-172038540508384) true).map Grid.toRows)
private def box36653_6_gram18_right : Option (Grid 11) := box36653_6_gram18_rightRows.map Grid.ofRows
private theorem box36653_6_gram18_right_eq : splitChild? row36653Orientation.signs box36653_6_gram18_run8 0 0 5 8 (-172038540508384) true = box36653_6_gram18_right := by decide +kernel

private def box36653_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram18_left.bind (run row36653Orientation.signs 8 0xa08550a4a063a3626052a6803260a25065a854a850a880a5a685a285a085a0836052))).map Grid.toRows)
private def box36653_6_gram19_run0 : Option (Grid 11) := box36653_6_gram19_run0Rows.map Grid.ofRows
private theorem box36653_6_gram19_run0_eq : (box36653_6_gram18_left.bind (run row36653Orientation.signs 8 0xa08550a4a063a3626052a6803260a25065a854a850a880a5a685a285a085a0836052)) = box36653_6_gram19_run0 := by decide +kernel

private def box36653_6_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram19_run0.bind (run row36653Orientation.signs 8 0xa08550a4a063a3626052a6803260a25065a8))).map Grid.toRows)
private def box36653_6_gram19_run8 : Option (Grid 11) := box36653_6_gram19_run8Rows.map Grid.ofRows
private theorem box36653_6_gram19_run8_eq : (box36653_6_gram19_run0.bind (run row36653Orientation.signs 8 0xa08550a4a063a3626052a6803260a25065a8)) = box36653_6_gram19_run8 := by decide +kernel

private def box36653_6_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram19_run8.bind (run row36653Orientation.signs 1 0xa085))).map Grid.toRows)
private def box36653_6_gram19_run16 : Option (Grid 11) := box36653_6_gram19_run16Rows.map Grid.ofRows
private theorem box36653_6_gram19_run16_eq : (box36653_6_gram19_run8.bind (run row36653Orientation.signs 1 0xa085)) = box36653_6_gram19_run16 := by decide +kernel

private theorem box36653_6_gram19_run : box36653_6_gram18_left.bind (run row36653Orientation.signs 17 0xa08550a4a063a3626052a6803260a25065a854a850a880a5a685a285a085a0836052) = box36653_6_gram19_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa08550a4a063a3626052a6803260a25065a854a850a880a5a685a285a085a0836052 box36653_6_gram19_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa08550a4a063a3626052a6803260a25065a8 box36653_6_gram19_run8_eq (box36653_6_gram19_run16_eq))

def box36653_6_gram19 : Tree 11 := .close 17 0xa08550a4a063a3626052a6803260a25065a854a850a880a5a685a285a085a0836052
private theorem box36653_6_gram19_checked : box36653_6_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram19_run (by decide +kernel)

private def box36653_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram18_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_6_gram20_run0 : Option (Grid 11) := box36653_6_gram20_run0Rows.map Grid.ofRows
private theorem box36653_6_gram20_run0_eq : (box36653_6_gram18_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_6_gram20_run0 := by decide +kernel

private theorem box36653_6_gram20_run : box36653_6_gram18_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_6_gram20_run0 :=
  box36653_6_gram20_run0_eq

def box36653_6_gram20 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_6_gram20_checked : box36653_6_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram20_run (by decide +kernel)

def box36653_6_gram18 : Tree 11 := .split 13 0x65a880a5a085a08380a5a085a08380a5a054a052a28582102150 5 8 (-172038540508384) box36653_6_gram19 box36653_6_gram20
private theorem box36653_6_gram18_checked : box36653_6_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram18_run box36653_6_gram18_left_eq box36653_6_gram18_right_eq box36653_6_gram19_checked box36653_6_gram20_checked

def box36653_6_gram16 : Tree 11 := .split 4 0xa285821054a88150 0 5 (70029626330934) box36653_6_gram17 box36653_6_gram18
private theorem box36653_6_gram16_checked : box36653_6_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram16_run box36653_6_gram16_left_eq box36653_6_gram16_right_eq box36653_6_gram17_checked box36653_6_gram18_checked

private def box36653_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram15_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_6_gram21_run0 : Option (Grid 11) := box36653_6_gram21_run0Rows.map Grid.ofRows
private theorem box36653_6_gram21_run0_eq : (box36653_6_gram15_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_6_gram21_run0 := by decide +kernel

private theorem box36653_6_gram21_run : box36653_6_gram15_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_6_gram21_run0 :=
  box36653_6_gram21_run0_eq

private def box36653_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram21_run0 0 0 0 5 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram21_left : Option (Grid 11) := box36653_6_gram21_leftRows.map Grid.ofRows
private theorem box36653_6_gram21_left_eq : splitChild? row36653Orientation.signs box36653_6_gram21_run0 0 0 0 5 (70029626330934) false = box36653_6_gram21_left := by decide +kernel

private def box36653_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram21_run0 0 0 0 5 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram21_right : Option (Grid 11) := box36653_6_gram21_rightRows.map Grid.ofRows
private theorem box36653_6_gram21_right_eq : splitChild? row36653Orientation.signs box36653_6_gram21_run0 0 0 0 5 (70029626330934) true = box36653_6_gram21_right := by decide +kernel

private def box36653_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram21_left.bind (run row36653Orientation.signs 8 0xa08585a0a052a285821080a5a083815080a5a052))).map Grid.toRows)
private def box36653_6_gram22_run0 : Option (Grid 11) := box36653_6_gram22_run0Rows.map Grid.ofRows
private theorem box36653_6_gram22_run0_eq : (box36653_6_gram21_left.bind (run row36653Orientation.signs 8 0xa08585a0a052a285821080a5a083815080a5a052)) = box36653_6_gram22_run0 := by decide +kernel

private def box36653_6_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram22_run0.bind (run row36653Orientation.signs 2 0xa08585a0))).map Grid.toRows)
private def box36653_6_gram22_run8 : Option (Grid 11) := box36653_6_gram22_run8Rows.map Grid.ofRows
private theorem box36653_6_gram22_run8_eq : (box36653_6_gram22_run0.bind (run row36653Orientation.signs 2 0xa08585a0)) = box36653_6_gram22_run8 := by decide +kernel

private theorem box36653_6_gram22_run : box36653_6_gram21_left.bind (run row36653Orientation.signs 10 0xa08585a0a052a285821080a5a083815080a5a052) = box36653_6_gram22_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa08585a0a052a285821080a5a083815080a5a052 box36653_6_gram22_run0_eq (box36653_6_gram22_run8_eq)

def box36653_6_gram22 : Tree 11 := .close 10 0xa08585a0a052a285821080a5a083815080a5a052
private theorem box36653_6_gram22_checked : box36653_6_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram22_run (by decide +kernel)

private def box36653_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram21_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram23_run0 : Option (Grid 11) := box36653_6_gram23_run0Rows.map Grid.ofRows
private theorem box36653_6_gram23_run0_eq : (box36653_6_gram21_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram23_run0 := by decide +kernel

private theorem box36653_6_gram23_run : box36653_6_gram21_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram23_run0 :=
  box36653_6_gram23_run0_eq

private def box36653_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram23_run0 0 0 0 8 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram23_left : Option (Grid 11) := box36653_6_gram23_leftRows.map Grid.ofRows
private theorem box36653_6_gram23_left_eq : splitChild? row36653Orientation.signs box36653_6_gram23_run0 0 0 0 8 (70029626330934) false = box36653_6_gram23_left := by decide +kernel

private def box36653_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram23_run0 0 0 0 8 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram23_right : Option (Grid 11) := box36653_6_gram23_rightRows.map Grid.ofRows
private theorem box36653_6_gram23_right_eq : splitChild? row36653Orientation.signs box36653_6_gram23_run0 0 0 0 8 (70029626330934) true = box36653_6_gram23_right := by decide +kernel

private def box36653_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram23_left.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150))).map Grid.toRows)
private def box36653_6_gram24_run0 : Option (Grid 11) := box36653_6_gram24_run0Rows.map Grid.ofRows
private theorem box36653_6_gram24_run0_eq : (box36653_6_gram23_left.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150)) = box36653_6_gram24_run0 := by decide +kernel

private theorem box36653_6_gram24_run : box36653_6_gram23_left.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150) = box36653_6_gram24_run0 :=
  box36653_6_gram24_run0_eq

def box36653_6_gram24 : Tree 11 := .close 6 0x80a5a085a052a28582108150
private theorem box36653_6_gram24_checked : box36653_6_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram24_run (by decide +kernel)

private def box36653_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram23_right.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_6_gram25_run0 : Option (Grid 11) := box36653_6_gram25_run0Rows.map Grid.ofRows
private theorem box36653_6_gram25_run0_eq : (box36653_6_gram23_right.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_6_gram25_run0 := by decide +kernel

private theorem box36653_6_gram25_run : box36653_6_gram23_right.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_6_gram25_run0 :=
  box36653_6_gram25_run0_eq

private def box36653_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram25_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram25_left : Option (Grid 11) := box36653_6_gram25_leftRows.map Grid.ofRows
private theorem box36653_6_gram25_left_eq : splitChild? row36653Orientation.signs box36653_6_gram25_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram25_left := by decide +kernel

private def box36653_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram25_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram25_right : Option (Grid 11) := box36653_6_gram25_rightRows.map Grid.ofRows
private theorem box36653_6_gram25_right_eq : splitChild? row36653Orientation.signs box36653_6_gram25_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram25_right := by decide +kernel

private def box36653_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram25_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_6_gram26_run0 : Option (Grid 11) := box36653_6_gram26_run0Rows.map Grid.ofRows
private theorem box36653_6_gram26_run0_eq : (box36653_6_gram25_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_6_gram26_run0 := by decide +kernel

private theorem box36653_6_gram26_run : box36653_6_gram25_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_6_gram26_run0 :=
  box36653_6_gram26_run0_eq

def box36653_6_gram26 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_6_gram26_checked : box36653_6_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram26_run (by decide +kernel)

private def box36653_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram25_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_6_gram27_run0 : Option (Grid 11) := box36653_6_gram27_run0Rows.map Grid.ofRows
private theorem box36653_6_gram27_run0_eq : (box36653_6_gram25_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_6_gram27_run0 := by decide +kernel

private theorem box36653_6_gram27_run : box36653_6_gram25_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_6_gram27_run0 :=
  box36653_6_gram27_run0_eq

def box36653_6_gram27 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_6_gram27_checked : box36653_6_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram27_run (by decide +kernel)

def box36653_6_gram25 : Tree 11 := .split 3 0xa052a2858210 5 8 (-120908491555489) box36653_6_gram26 box36653_6_gram27
private theorem box36653_6_gram25_checked : box36653_6_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram25_run box36653_6_gram25_left_eq box36653_6_gram25_right_eq box36653_6_gram26_checked box36653_6_gram27_checked

def box36653_6_gram23 : Tree 11 := .split 1 0x2150 0 8 (70029626330934) box36653_6_gram24 box36653_6_gram25
private theorem box36653_6_gram23_checked : box36653_6_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram23_run box36653_6_gram23_left_eq box36653_6_gram23_right_eq box36653_6_gram24_checked box36653_6_gram25_checked

def box36653_6_gram21 : Tree 11 := .split 1 0xa285 0 5 (70029626330934) box36653_6_gram22 box36653_6_gram23
private theorem box36653_6_gram21_checked : box36653_6_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram21_run box36653_6_gram21_left_eq box36653_6_gram21_right_eq box36653_6_gram22_checked box36653_6_gram23_checked

def box36653_6_gram15 : Tree 11 := .split 1 0xa083 5 8 (-146347924167766) box36653_6_gram16 box36653_6_gram21
private theorem box36653_6_gram15_checked : box36653_6_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram15_run box36653_6_gram15_left_eq box36653_6_gram15_right_eq box36653_6_gram16_checked box36653_6_gram21_checked

def box36653_6_gram9 : Tree 11 := .split 2 0x31202150 0 8 (44590193718657) box36653_6_gram10 box36653_6_gram15
private theorem box36653_6_gram9_checked : box36653_6_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram9_run box36653_6_gram9_left_eq box36653_6_gram9_right_eq box36653_6_gram10_checked box36653_6_gram15_checked

def box36653_6_gram3 : Tree 11 := .split 0 0x0 0 5 (44590193718657) box36653_6_gram4 box36653_6_gram9
private theorem box36653_6_gram3_checked : box36653_6_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram3_run box36653_6_gram3_left_eq box36653_6_gram3_right_eq box36653_6_gram4_checked box36653_6_gram9_checked

private theorem box36653_6_gram28_run : box36653_6_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram2_right

private def box36653_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram2_right 0 0 5 8 (-44590193718658) false).map Grid.toRows)
private def box36653_6_gram28_left : Option (Grid 11) := box36653_6_gram28_leftRows.map Grid.ofRows
private theorem box36653_6_gram28_left_eq : splitChild? row36653Orientation.signs box36653_6_gram2_right 0 0 5 8 (-44590193718658) false = box36653_6_gram28_left := by decide +kernel

private def box36653_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram2_right 0 0 5 8 (-44590193718658) true).map Grid.toRows)
private def box36653_6_gram28_right : Option (Grid 11) := box36653_6_gram28_rightRows.map Grid.ofRows
private theorem box36653_6_gram28_right_eq : splitChild? row36653Orientation.signs box36653_6_gram2_right 0 0 5 8 (-44590193718658) true = box36653_6_gram28_right := by decide +kernel

private def box36653_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram28_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_6_gram29_run0 : Option (Grid 11) := box36653_6_gram29_run0Rows.map Grid.ofRows
private theorem box36653_6_gram29_run0_eq : (box36653_6_gram28_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_6_gram29_run0 := by decide +kernel

private theorem box36653_6_gram29_run : box36653_6_gram28_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_6_gram29_run0 :=
  box36653_6_gram29_run0_eq

private def box36653_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram29_run0 0 0 0 5 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram29_left : Option (Grid 11) := box36653_6_gram29_leftRows.map Grid.ofRows
private theorem box36653_6_gram29_left_eq : splitChild? row36653Orientation.signs box36653_6_gram29_run0 0 0 0 5 (44590193718657) false = box36653_6_gram29_left := by decide +kernel

private def box36653_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram29_run0 0 0 0 5 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram29_right : Option (Grid 11) := box36653_6_gram29_rightRows.map Grid.ofRows
private theorem box36653_6_gram29_right_eq : splitChild? row36653Orientation.signs box36653_6_gram29_run0 0 0 0 5 (44590193718657) true = box36653_6_gram29_right := by decide +kernel

private def box36653_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram29_left.bind (run row36653Orientation.signs 8 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a052603253603260635065205320a285605360325021326082502150652060535320608580535021326021506520532060858053502121505320))).map Grid.toRows)
private def box36653_6_gram30_run0 : Option (Grid 11) := box36653_6_gram30_run0Rows.map Grid.ofRows
private theorem box36653_6_gram30_run0_eq : (box36653_6_gram29_left.bind (run row36653Orientation.signs 8 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a052603253603260635065205320a285605360325021326082502150652060535320608580535021326021506520532060858053502121505320)) = box36653_6_gram30_run0 := by decide +kernel

private def box36653_6_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram30_run0.bind (run row36653Orientation.signs 8 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a052603253603260635065205320a2856053603250213260825021506520605353206085805350213260))).map Grid.toRows)
private def box36653_6_gram30_run8 : Option (Grid 11) := box36653_6_gram30_run8Rows.map Grid.ofRows
private theorem box36653_6_gram30_run8_eq : (box36653_6_gram30_run0.bind (run row36653Orientation.signs 8 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a052603253603260635065205320a2856053603250213260825021506520605353206085805350213260)) = box36653_6_gram30_run8 := by decide +kernel

private def box36653_6_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram30_run8.bind (run row36653Orientation.signs 8 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a052603253603260635065205320a28560536032502132608250))).map Grid.toRows)
private def box36653_6_gram30_run16 : Option (Grid 11) := box36653_6_gram30_run16Rows.map Grid.ofRows
private theorem box36653_6_gram30_run16_eq : (box36653_6_gram30_run8.bind (run row36653Orientation.signs 8 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a052603253603260635065205320a28560536032502132608250)) = box36653_6_gram30_run16 := by decide +kernel

private def box36653_6_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram30_run16.bind (run row36653Orientation.signs 8 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a0526032536032606350))).map Grid.toRows)
private def box36653_6_gram30_run24 : Option (Grid 11) := box36653_6_gram30_run24Rows.map Grid.ofRows
private theorem box36653_6_gram30_run24_eq : (box36653_6_gram30_run16.bind (run row36653Orientation.signs 8 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a0526032536032606350)) = box36653_6_gram30_run24 := by decide +kernel

private def box36653_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram30_run24.bind (run row36653Orientation.signs 8 0xa085a06580656583a0836032a361536163506530652061203120a6856085))).map Grid.toRows)
private def box36653_6_gram30_run32 : Option (Grid 11) := box36653_6_gram30_run32Rows.map Grid.ofRows
private theorem box36653_6_gram30_run32_eq : (box36653_6_gram30_run24.bind (run row36653Orientation.signs 8 0xa085a06580656583a0836032a361536163506530652061203120a6856085)) = box36653_6_gram30_run32 := by decide +kernel

private def box36653_6_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram30_run32.bind (run row36653Orientation.signs 7 0xa085a06580656583a0836032a361))).map Grid.toRows)
private def box36653_6_gram30_run40 : Option (Grid 11) := box36653_6_gram30_run40Rows.map Grid.ofRows
private theorem box36653_6_gram30_run40_eq : (box36653_6_gram30_run32.bind (run row36653Orientation.signs 7 0xa085a06580656583a0836032a361)) = box36653_6_gram30_run40 := by decide +kernel

private theorem box36653_6_gram30_run : box36653_6_gram29_left.bind (run row36653Orientation.signs 47 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a052603253603260635065205320a285605360325021326082502150652060535320608580535021326021506520532060858053502121505320) = box36653_6_gram30_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a052603253603260635065205320a285605360325021326082502150652060535320608580535021326021506520532060858053502121505320 box36653_6_gram30_run0_eq (run_from_eq row36653Orientation.signs 8 31 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a052603253603260635065205320a2856053603250213260825021506520605353206085805350213260 box36653_6_gram30_run8_eq (run_from_eq row36653Orientation.signs 8 23 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a052603253603260635065205320a28560536032502132608250 box36653_6_gram30_run16_eq (run_from_eq row36653Orientation.signs 8 15 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a0526032536032606350 box36653_6_gram30_run24_eq (run_from_eq row36653Orientation.signs 8 7 0xa085a06580656583a0836032a361536163506530652061203120a6856085 box36653_6_gram30_run32_eq (box36653_6_gram30_run40_eq)))))

def box36653_6_gram30 : Tree 11 := .close 47 0xa085a06580656583a0836032a361536163506530652061203120a685608580658053a152a052603253603260635065205320a285605360325021326082502150652060535320608580535021326021506520532060858053502121505320
private theorem box36653_6_gram30_checked : box36653_6_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram30_run (by decide +kernel)

private def box36653_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram29_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_6_gram31_run0 : Option (Grid 11) := box36653_6_gram31_run0Rows.map Grid.ofRows
private theorem box36653_6_gram31_run0_eq : (box36653_6_gram29_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_6_gram31_run0 := by decide +kernel

private theorem box36653_6_gram31_run : box36653_6_gram29_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_6_gram31_run0 :=
  box36653_6_gram31_run0_eq

private def box36653_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram31_run0 0 0 0 8 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram31_left : Option (Grid 11) := box36653_6_gram31_leftRows.map Grid.ofRows
private theorem box36653_6_gram31_left_eq : splitChild? row36653Orientation.signs box36653_6_gram31_run0 0 0 0 8 (44590193718657) false = box36653_6_gram31_left := by decide +kernel

private def box36653_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram31_run0 0 0 0 8 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram31_right : Option (Grid 11) := box36653_6_gram31_rightRows.map Grid.ofRows
private theorem box36653_6_gram31_right_eq : splitChild? row36653Orientation.signs box36653_6_gram31_run0 0 0 0 8 (44590193718657) true = box36653_6_gram31_right := by decide +kernel

private def box36653_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram31_left.bind (run row36653Orientation.signs 8 0x5031315053203210316550636530612053a8a3656580a6856085653260325310321031808150))).map Grid.toRows)
private def box36653_6_gram32_run0 : Option (Grid 11) := box36653_6_gram32_run0Rows.map Grid.ofRows
private theorem box36653_6_gram32_run0_eq : (box36653_6_gram31_left.bind (run row36653Orientation.signs 8 0x5031315053203210316550636530612053a8a3656580a6856085653260325310321031808150)) = box36653_6_gram32_run0 := by decide +kernel

private def box36653_6_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram32_run0.bind (run row36653Orientation.signs 8 0x5031315053203210316550636530612053a8a3656580))).map Grid.toRows)
private def box36653_6_gram32_run8 : Option (Grid 11) := box36653_6_gram32_run8Rows.map Grid.ofRows
private theorem box36653_6_gram32_run8_eq : (box36653_6_gram32_run0.bind (run row36653Orientation.signs 8 0x5031315053203210316550636530612053a8a3656580)) = box36653_6_gram32_run8 := by decide +kernel

private def box36653_6_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram32_run8.bind (run row36653Orientation.signs 3 0x503131505320))).map Grid.toRows)
private def box36653_6_gram32_run16 : Option (Grid 11) := box36653_6_gram32_run16Rows.map Grid.ofRows
private theorem box36653_6_gram32_run16_eq : (box36653_6_gram32_run8.bind (run row36653Orientation.signs 3 0x503131505320)) = box36653_6_gram32_run16 := by decide +kernel

private theorem box36653_6_gram32_run : box36653_6_gram31_left.bind (run row36653Orientation.signs 19 0x5031315053203210316550636530612053a8a3656580a6856085653260325310321031808150) = box36653_6_gram32_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x5031315053203210316550636530612053a8a3656580a6856085653260325310321031808150 box36653_6_gram32_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x5031315053203210316550636530612053a8a3656580 box36653_6_gram32_run8_eq (box36653_6_gram32_run16_eq))

def box36653_6_gram32 : Tree 11 := .close 19 0x5031315053203210316550636530612053a8a3656580a6856085653260325310321031808150
private theorem box36653_6_gram32_checked : box36653_6_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram32_run (by decide +kernel)

private theorem box36653_6_gram33_run : box36653_6_gram31_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram31_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram31_right

private def box36653_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram31_right 0 0 0 5 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram33_left : Option (Grid 11) := box36653_6_gram33_leftRows.map Grid.ofRows
private theorem box36653_6_gram33_left_eq : splitChild? row36653Orientation.signs box36653_6_gram31_right 0 0 0 5 (70029626330934) false = box36653_6_gram33_left := by decide +kernel

private def box36653_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram31_right 0 0 0 5 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram33_right : Option (Grid 11) := box36653_6_gram33_rightRows.map Grid.ofRows
private theorem box36653_6_gram33_right_eq : splitChild? row36653Orientation.signs box36653_6_gram31_right 0 0 0 5 (70029626330934) true = box36653_6_gram33_right := by decide +kernel

private def box36653_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram33_left.bind (run row36653Orientation.signs 8 0x853053a8a385853053805320321031808150))).map Grid.toRows)
private def box36653_6_gram34_run0 : Option (Grid 11) := box36653_6_gram34_run0Rows.map Grid.ofRows
private theorem box36653_6_gram34_run0_eq : (box36653_6_gram33_left.bind (run row36653Orientation.signs 8 0x853053a8a385853053805320321031808150)) = box36653_6_gram34_run0 := by decide +kernel

private def box36653_6_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram34_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_6_gram34_run8 : Option (Grid 11) := box36653_6_gram34_run8Rows.map Grid.ofRows
private theorem box36653_6_gram34_run8_eq : (box36653_6_gram34_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_6_gram34_run8 := by decide +kernel

private theorem box36653_6_gram34_run : box36653_6_gram33_left.bind (run row36653Orientation.signs 9 0x853053a8a385853053805320321031808150) = box36653_6_gram34_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a8a385853053805320321031808150 box36653_6_gram34_run0_eq (box36653_6_gram34_run8_eq)

def box36653_6_gram34 : Tree 11 := .close 9 0x853053a8a385853053805320321031808150
private theorem box36653_6_gram34_checked : box36653_6_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram34_run (by decide +kernel)

private def box36653_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram33_right.bind (run row36653Orientation.signs 5 0x53203210318081502150))).map Grid.toRows)
private def box36653_6_gram35_run0 : Option (Grid 11) := box36653_6_gram35_run0Rows.map Grid.ofRows
private theorem box36653_6_gram35_run0_eq : (box36653_6_gram33_right.bind (run row36653Orientation.signs 5 0x53203210318081502150)) = box36653_6_gram35_run0 := by decide +kernel

private theorem box36653_6_gram35_run : box36653_6_gram33_right.bind (run row36653Orientation.signs 5 0x53203210318081502150) = box36653_6_gram35_run0 :=
  box36653_6_gram35_run0_eq

private def box36653_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram35_run0 0 0 0 8 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram35_left : Option (Grid 11) := box36653_6_gram35_leftRows.map Grid.ofRows
private theorem box36653_6_gram35_left_eq : splitChild? row36653Orientation.signs box36653_6_gram35_run0 0 0 0 8 (70029626330934) false = box36653_6_gram35_left := by decide +kernel

private def box36653_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram35_run0 0 0 0 8 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram35_right : Option (Grid 11) := box36653_6_gram35_rightRows.map Grid.ofRows
private theorem box36653_6_gram35_right_eq : splitChild? row36653Orientation.signs box36653_6_gram35_run0 0 0 0 8 (70029626330934) true = box36653_6_gram35_right := by decide +kernel

private def box36653_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram35_left.bind (run row36653Orientation.signs 8 0xa380a34080a5a085a083a052a34242514051548043803210a2854081318082508150))).map Grid.toRows)
private def box36653_6_gram36_run0 : Option (Grid 11) := box36653_6_gram36_run0Rows.map Grid.ofRows
private theorem box36653_6_gram36_run0_eq : (box36653_6_gram35_left.bind (run row36653Orientation.signs 8 0xa380a34080a5a085a083a052a34242514051548043803210a2854081318082508150)) = box36653_6_gram36_run0 := by decide +kernel

private def box36653_6_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram36_run0.bind (run row36653Orientation.signs 8 0xa380a34080a5a085a083a052a34242514051))).map Grid.toRows)
private def box36653_6_gram36_run8 : Option (Grid 11) := box36653_6_gram36_run8Rows.map Grid.ofRows
private theorem box36653_6_gram36_run8_eq : (box36653_6_gram36_run0.bind (run row36653Orientation.signs 8 0xa380a34080a5a085a083a052a34242514051)) = box36653_6_gram36_run8 := by decide +kernel

private def box36653_6_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram36_run8.bind (run row36653Orientation.signs 1 0xa380))).map Grid.toRows)
private def box36653_6_gram36_run16 : Option (Grid 11) := box36653_6_gram36_run16Rows.map Grid.ofRows
private theorem box36653_6_gram36_run16_eq : (box36653_6_gram36_run8.bind (run row36653Orientation.signs 1 0xa380)) = box36653_6_gram36_run16 := by decide +kernel

private theorem box36653_6_gram36_run : box36653_6_gram35_left.bind (run row36653Orientation.signs 17 0xa380a34080a5a085a083a052a34242514051548043803210a2854081318082508150) = box36653_6_gram36_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa380a34080a5a085a083a052a34242514051548043803210a2854081318082508150 box36653_6_gram36_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa380a34080a5a085a083a052a34242514051 box36653_6_gram36_run8_eq (box36653_6_gram36_run16_eq))

def box36653_6_gram36 : Tree 11 := .close 17 0xa380a34080a5a085a083a052a34242514051548043803210a2854081318082508150
private theorem box36653_6_gram36_checked : box36653_6_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram36_run (by decide +kernel)

private def box36653_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram35_right.bind (run row36653Orientation.signs 8 0xa085a083a052a3424251548043808530321053a8a385a285408153803180825081508210))).map Grid.toRows)
private def box36653_6_gram37_run0 : Option (Grid 11) := box36653_6_gram37_run0Rows.map Grid.ofRows
private theorem box36653_6_gram37_run0_eq : (box36653_6_gram35_right.bind (run row36653Orientation.signs 8 0xa085a083a052a3424251548043808530321053a8a385a285408153803180825081508210)) = box36653_6_gram37_run0 := by decide +kernel

private def box36653_6_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram37_run0.bind (run row36653Orientation.signs 8 0xa085a083a052a3424251548043808530321053a8))).map Grid.toRows)
private def box36653_6_gram37_run8 : Option (Grid 11) := box36653_6_gram37_run8Rows.map Grid.ofRows
private theorem box36653_6_gram37_run8_eq : (box36653_6_gram37_run0.bind (run row36653Orientation.signs 8 0xa085a083a052a3424251548043808530321053a8)) = box36653_6_gram37_run8 := by decide +kernel

private def box36653_6_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram37_run8.bind (run row36653Orientation.signs 2 0xa085a083))).map Grid.toRows)
private def box36653_6_gram37_run16 : Option (Grid 11) := box36653_6_gram37_run16Rows.map Grid.ofRows
private theorem box36653_6_gram37_run16_eq : (box36653_6_gram37_run8.bind (run row36653Orientation.signs 2 0xa085a083)) = box36653_6_gram37_run16 := by decide +kernel

private theorem box36653_6_gram37_run : box36653_6_gram35_right.bind (run row36653Orientation.signs 18 0xa085a083a052a3424251548043808530321053a8a385a285408153803180825081508210) = box36653_6_gram37_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa085a083a052a3424251548043808530321053a8a385a285408153803180825081508210 box36653_6_gram37_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa085a083a052a3424251548043808530321053a8 box36653_6_gram37_run8_eq (box36653_6_gram37_run16_eq))

def box36653_6_gram37 : Tree 11 := .close 18 0xa085a083a052a3424251548043808530321053a8a385a285408153803180825081508210
private theorem box36653_6_gram37_checked : box36653_6_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram37_run (by decide +kernel)

def box36653_6_gram35 : Tree 11 := .split 5 0x53203210318081502150 0 8 (70029626330934) box36653_6_gram36 box36653_6_gram37
private theorem box36653_6_gram35_checked : box36653_6_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram35_run box36653_6_gram35_left_eq box36653_6_gram35_right_eq box36653_6_gram36_checked box36653_6_gram37_checked

def box36653_6_gram33 : Tree 11 := .split 0 0x0 0 5 (70029626330934) box36653_6_gram34 box36653_6_gram35
private theorem box36653_6_gram33_checked : box36653_6_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram33_run box36653_6_gram33_left_eq box36653_6_gram33_right_eq box36653_6_gram34_checked box36653_6_gram35_checked

def box36653_6_gram31 : Tree 11 := .split 2 0x31202150 0 8 (44590193718657) box36653_6_gram32 box36653_6_gram33
private theorem box36653_6_gram31_checked : box36653_6_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram31_run box36653_6_gram31_left_eq box36653_6_gram31_right_eq box36653_6_gram32_checked box36653_6_gram33_checked

def box36653_6_gram29 : Tree 11 := .split 1 0x53a8 0 5 (44590193718657) box36653_6_gram30 box36653_6_gram31
private theorem box36653_6_gram29_checked : box36653_6_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram29_run box36653_6_gram29_left_eq box36653_6_gram29_right_eq box36653_6_gram30_checked box36653_6_gram31_checked

private def box36653_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram28_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_6_gram38_run0 : Option (Grid 11) := box36653_6_gram38_run0Rows.map Grid.ofRows
private theorem box36653_6_gram38_run0_eq : (box36653_6_gram28_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_6_gram38_run0 := by decide +kernel

private theorem box36653_6_gram38_run : box36653_6_gram28_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_6_gram38_run0 :=
  box36653_6_gram38_run0_eq

private def box36653_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram38_run0 0 0 0 5 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram38_left : Option (Grid 11) := box36653_6_gram38_leftRows.map Grid.ofRows
private theorem box36653_6_gram38_left_eq : splitChild? row36653Orientation.signs box36653_6_gram38_run0 0 0 0 5 (44590193718657) false = box36653_6_gram38_left := by decide +kernel

private def box36653_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram38_run0 0 0 0 5 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram38_right : Option (Grid 11) := box36653_6_gram38_rightRows.map Grid.ofRows
private theorem box36653_6_gram38_right_eq : splitChild? row36653Orientation.signs box36653_6_gram38_run0 0 0 0 5 (44590193718657) true = box36653_6_gram38_right := by decide +kernel

private def box36653_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram38_left.bind (run row36653Orientation.signs 8 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a25150212150652053103210a28560536582a15250213180825081502150652053203120a2856085658250218250215050212150))).map Grid.toRows)
private def box36653_6_gram39_run0 : Option (Grid 11) := box36653_6_gram39_run0Rows.map Grid.ofRows
private theorem box36653_6_gram39_run0_eq : (box36653_6_gram38_left.bind (run row36653Orientation.signs 8 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a25150212150652053103210a28560536582a15250213180825081502150652053203120a2856085658250218250215050212150)) = box36653_6_gram39_run0 := by decide +kernel

private def box36653_6_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram39_run0.bind (run row36653Orientation.signs 8 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a25150212150652053103210a28560536582a15250213180825081502150652053203120))).map Grid.toRows)
private def box36653_6_gram39_run8 : Option (Grid 11) := box36653_6_gram39_run8Rows.map Grid.ofRows
private theorem box36653_6_gram39_run8_eq : (box36653_6_gram39_run0.bind (run row36653Orientation.signs 8 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a25150212150652053103210a28560536582a15250213180825081502150652053203120)) = box36653_6_gram39_run8 := by decide +kernel

private def box36653_6_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram39_run8.bind (run row36653Orientation.signs 8 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a25150212150652053103210a28560536582a152))).map Grid.toRows)
private def box36653_6_gram39_run16 : Option (Grid 11) := box36653_6_gram39_run16Rows.map Grid.ofRows
private theorem box36653_6_gram39_run16_eq : (box36653_6_gram39_run8.bind (run row36653Orientation.signs 8 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a25150212150652053103210a28560536582a152)) = box36653_6_gram39_run16 := by decide +kernel

private def box36653_6_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram39_run16.bind (run row36653Orientation.signs 8 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a2515021))).map Grid.toRows)
private def box36653_6_gram39_run24 : Option (Grid 11) := box36653_6_gram39_run24Rows.map Grid.ofRows
private theorem box36653_6_gram39_run24_eq : (box36653_6_gram39_run16.bind (run row36653Orientation.signs 8 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a2515021)) = box36653_6_gram39_run24 := by decide +kernel

private def box36653_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram39_run24.bind (run row36653Orientation.signs 8 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032))).map Grid.toRows)
private def box36653_6_gram39_run32 : Option (Grid 11) := box36653_6_gram39_run32Rows.map Grid.ofRows
private theorem box36653_6_gram39_run32_eq : (box36653_6_gram39_run24.bind (run row36653Orientation.signs 8 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032)) = box36653_6_gram39_run32 := by decide +kernel

private def box36653_6_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram39_run32.bind (run row36653Orientation.signs 8 0x10a2a152a052a251a250a150a210a083a152a361))).map Grid.toRows)
private def box36653_6_gram39_run40 : Option (Grid 11) := box36653_6_gram39_run40Rows.map Grid.ofRows
private theorem box36653_6_gram39_run40_eq : (box36653_6_gram39_run32.bind (run row36653Orientation.signs 8 0x10a2a152a052a251a250a150a210a083a152a361)) = box36653_6_gram39_run40 := by decide +kernel

private def box36653_6_gram39_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram39_run40.bind (run row36653Orientation.signs 2 0x10a2a152))).map Grid.toRows)
private def box36653_6_gram39_run48 : Option (Grid 11) := box36653_6_gram39_run48Rows.map Grid.ofRows
private theorem box36653_6_gram39_run48_eq : (box36653_6_gram39_run40.bind (run row36653Orientation.signs 2 0x10a2a152)) = box36653_6_gram39_run48 := by decide +kernel

private theorem box36653_6_gram39_run : box36653_6_gram38_left.bind (run row36653Orientation.signs 50 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a25150212150652053103210a28560536582a15250213180825081502150652053203120a2856085658250218250215050212150) = box36653_6_gram39_run48 :=
  run_from_eq row36653Orientation.signs 8 42 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a25150212150652053103210a28560536582a15250213180825081502150652053203120a2856085658250218250215050212150 box36653_6_gram39_run0_eq (run_from_eq row36653Orientation.signs 8 34 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a25150212150652053103210a28560536582a15250213180825081502150652053203120 box36653_6_gram39_run8_eq (run_from_eq row36653Orientation.signs 8 26 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a25150212150652053103210a28560536582a152 box36653_6_gram39_run16_eq (run_from_eq row36653Orientation.signs 8 18 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a2515021 box36653_6_gram39_run24_eq (run_from_eq row36653Orientation.signs 8 10 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032 box36653_6_gram39_run32_eq (run_from_eq row36653Orientation.signs 8 2 0x10a2a152a052a251a250a150a210a083a152a361 box36653_6_gram39_run40_eq (box36653_6_gram39_run48_eq))))))

def box36653_6_gram39 : Tree 11 := .close 50 0x10a2a152a052a251a250a150a210a083a152a361a251a0516120312080656053a1526032a251326065206053a1526032a25150212150652053103210a28560536582a15250213180825081502150652053203120a2856085658250218250215050212150
private theorem box36653_6_gram39_checked : box36653_6_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram39_run (by decide +kernel)

private def box36653_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram38_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_6_gram40_run0 : Option (Grid 11) := box36653_6_gram40_run0Rows.map Grid.ofRows
private theorem box36653_6_gram40_run0_eq : (box36653_6_gram38_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_6_gram40_run0 := by decide +kernel

private theorem box36653_6_gram40_run : box36653_6_gram38_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_6_gram40_run0 :=
  box36653_6_gram40_run0_eq

private def box36653_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram40_run0 0 0 0 8 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram40_left : Option (Grid 11) := box36653_6_gram40_leftRows.map Grid.ofRows
private theorem box36653_6_gram40_left_eq : splitChild? row36653Orientation.signs box36653_6_gram40_run0 0 0 0 8 (44590193718657) false = box36653_6_gram40_left := by decide +kernel

private def box36653_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram40_run0 0 0 0 8 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram40_right : Option (Grid 11) := box36653_6_gram40_rightRows.map Grid.ofRows
private theorem box36653_6_gram40_right_eq : splitChild? row36653Orientation.signs box36653_6_gram40_run0 0 0 0 8 (44590193718657) true = box36653_6_gram40_right := by decide +kernel

private def box36653_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram40_left.bind (run row36653Orientation.signs 8 0x80656584506454a164514051658054806120508621a5a28560858065a1546532603240515480823032104081318081508130))).map Grid.toRows)
private def box36653_6_gram41_run0 : Option (Grid 11) := box36653_6_gram41_run0Rows.map Grid.ofRows
private theorem box36653_6_gram41_run0_eq : (box36653_6_gram40_left.bind (run row36653Orientation.signs 8 0x80656584506454a164514051658054806120508621a5a28560858065a1546532603240515480823032104081318081508130)) = box36653_6_gram41_run0 := by decide +kernel

private def box36653_6_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram41_run0.bind (run row36653Orientation.signs 8 0x80656584506454a164514051658054806120508621a5a28560858065a15465326032))).map Grid.toRows)
private def box36653_6_gram41_run8 : Option (Grid 11) := box36653_6_gram41_run8Rows.map Grid.ofRows
private theorem box36653_6_gram41_run8_eq : (box36653_6_gram41_run0.bind (run row36653Orientation.signs 8 0x80656584506454a164514051658054806120508621a5a28560858065a15465326032)) = box36653_6_gram41_run8 := by decide +kernel

private def box36653_6_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram41_run8.bind (run row36653Orientation.signs 8 0x80656584506454a164514051658054806120))).map Grid.toRows)
private def box36653_6_gram41_run16 : Option (Grid 11) := box36653_6_gram41_run16Rows.map Grid.ofRows
private theorem box36653_6_gram41_run16_eq : (box36653_6_gram41_run8.bind (run row36653Orientation.signs 8 0x80656584506454a164514051658054806120)) = box36653_6_gram41_run16 := by decide +kernel

private def box36653_6_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram41_run16.bind (run row36653Orientation.signs 1 0x8065))).map Grid.toRows)
private def box36653_6_gram41_run24 : Option (Grid 11) := box36653_6_gram41_run24Rows.map Grid.ofRows
private theorem box36653_6_gram41_run24_eq : (box36653_6_gram41_run16.bind (run row36653Orientation.signs 1 0x8065)) = box36653_6_gram41_run24 := by decide +kernel

private theorem box36653_6_gram41_run : box36653_6_gram40_left.bind (run row36653Orientation.signs 25 0x80656584506454a164514051658054806120508621a5a28560858065a1546532603240515480823032104081318081508130) = box36653_6_gram41_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x80656584506454a164514051658054806120508621a5a28560858065a1546532603240515480823032104081318081508130 box36653_6_gram41_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x80656584506454a164514051658054806120508621a5a28560858065a15465326032 box36653_6_gram41_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x80656584506454a164514051658054806120 box36653_6_gram41_run16_eq (box36653_6_gram41_run24_eq)))

def box36653_6_gram41 : Tree 11 := .close 25 0x80656584506454a164514051658054806120508621a5a28560858065a1546532603240515480823032104081318081508130
private theorem box36653_6_gram41_checked : box36653_6_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram41_run (by decide +kernel)

private def box36653_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram40_right.bind (run row36653Orientation.signs 8 0xa45154a0a45040a550a4a08354a1a450a340a054a08354a1405154804380a385a154a0524051548053805310a2854051548031808150))).map Grid.toRows)
private def box36653_6_gram42_run0 : Option (Grid 11) := box36653_6_gram42_run0Rows.map Grid.ofRows
private theorem box36653_6_gram42_run0_eq : (box36653_6_gram40_right.bind (run row36653Orientation.signs 8 0xa45154a0a45040a550a4a08354a1a450a340a054a08354a1405154804380a385a154a0524051548053805310a2854051548031808150)) = box36653_6_gram42_run0 := by decide +kernel

private def box36653_6_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram42_run0.bind (run row36653Orientation.signs 8 0xa45154a0a45040a550a4a08354a1a450a340a054a08354a1405154804380a385a154a0524051))).map Grid.toRows)
private def box36653_6_gram42_run8 : Option (Grid 11) := box36653_6_gram42_run8Rows.map Grid.ofRows
private theorem box36653_6_gram42_run8_eq : (box36653_6_gram42_run0.bind (run row36653Orientation.signs 8 0xa45154a0a45040a550a4a08354a1a450a340a054a08354a1405154804380a385a154a0524051)) = box36653_6_gram42_run8 := by decide +kernel

private def box36653_6_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram42_run8.bind (run row36653Orientation.signs 8 0xa45154a0a45040a550a4a08354a1a450a340a054a083))).map Grid.toRows)
private def box36653_6_gram42_run16 : Option (Grid 11) := box36653_6_gram42_run16Rows.map Grid.ofRows
private theorem box36653_6_gram42_run16_eq : (box36653_6_gram42_run8.bind (run row36653Orientation.signs 8 0xa45154a0a45040a550a4a08354a1a450a340a054a083)) = box36653_6_gram42_run16 := by decide +kernel

private def box36653_6_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram42_run16.bind (run row36653Orientation.signs 3 0xa45154a0a450))).map Grid.toRows)
private def box36653_6_gram42_run24 : Option (Grid 11) := box36653_6_gram42_run24Rows.map Grid.ofRows
private theorem box36653_6_gram42_run24_eq : (box36653_6_gram42_run16.bind (run row36653Orientation.signs 3 0xa45154a0a450)) = box36653_6_gram42_run24 := by decide +kernel

private theorem box36653_6_gram42_run : box36653_6_gram40_right.bind (run row36653Orientation.signs 27 0xa45154a0a45040a550a4a08354a1a450a340a054a08354a1405154804380a385a154a0524051548053805310a2854051548031808150) = box36653_6_gram42_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0xa45154a0a45040a550a4a08354a1a450a340a054a08354a1405154804380a385a154a0524051548053805310a2854051548031808150 box36653_6_gram42_run0_eq (run_from_eq row36653Orientation.signs 8 11 0xa45154a0a45040a550a4a08354a1a450a340a054a08354a1405154804380a385a154a0524051 box36653_6_gram42_run8_eq (run_from_eq row36653Orientation.signs 8 3 0xa45154a0a45040a550a4a08354a1a450a340a054a083 box36653_6_gram42_run16_eq (box36653_6_gram42_run24_eq)))

def box36653_6_gram42 : Tree 11 := .close 27 0xa45154a0a45040a550a4a08354a1a450a340a054a08354a1405154804380a385a154a0524051548053805310a2854051548031808150
private theorem box36653_6_gram42_checked : box36653_6_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram42_run (by decide +kernel)

def box36653_6_gram40 : Tree 11 := .split 2 0x31202150 0 8 (44590193718657) box36653_6_gram41 box36653_6_gram42
private theorem box36653_6_gram40_checked : box36653_6_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram40_run box36653_6_gram40_left_eq box36653_6_gram40_right_eq box36653_6_gram41_checked box36653_6_gram42_checked

def box36653_6_gram38 : Tree 11 := .split 1 0x53a8 0 5 (44590193718657) box36653_6_gram39 box36653_6_gram40
private theorem box36653_6_gram38_checked : box36653_6_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram38_run box36653_6_gram38_left_eq box36653_6_gram38_right_eq box36653_6_gram39_checked box36653_6_gram40_checked

def box36653_6_gram28 : Tree 11 := .split 0 0x0 5 8 (-44590193718658) box36653_6_gram29 box36653_6_gram38
private theorem box36653_6_gram28_checked : box36653_6_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram28_run box36653_6_gram28_left_eq box36653_6_gram28_right_eq box36653_6_gram29_checked box36653_6_gram38_checked

def box36653_6_gram2 : Tree 11 := .split 0 0x0 5 8 (-95469058943212) box36653_6_gram3 box36653_6_gram28
theorem box36653_6_gram2_checked : box36653_6_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram2_run box36653_6_gram2_left_eq box36653_6_gram2_right_eq box36653_6_gram3_checked box36653_6_gram28_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
