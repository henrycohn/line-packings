module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

/-! # Gram checks for row 36653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_7_gram2_run : box36653_7_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram1_left

private def box36653_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram1_left 0 0 5 8 (-96285739566505) false).map Grid.toRows)
private def box36653_7_gram2_left : Option (Grid 11) := box36653_7_gram2_leftRows.map Grid.ofRows
private theorem box36653_7_gram2_left_eq : splitChild? row36653Orientation.signs box36653_7_gram1_left 0 0 5 8 (-96285739566505) false = box36653_7_gram2_left := by decide +kernel

private def box36653_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram1_left 0 0 5 8 (-96285739566505) true).map Grid.toRows)
private def box36653_7_gram2_right : Option (Grid 11) := box36653_7_gram2_rightRows.map Grid.ofRows
private theorem box36653_7_gram2_right_eq : splitChild? row36653Orientation.signs box36653_7_gram1_left 0 0 5 8 (-96285739566505) true = box36653_7_gram2_right := by decide +kernel

private theorem box36653_7_gram3_run : box36653_7_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram2_left

private def box36653_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram2_left 0 0 0 5 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram3_left : Option (Grid 11) := box36653_7_gram3_leftRows.map Grid.ofRows
private theorem box36653_7_gram3_left_eq : splitChild? row36653Orientation.signs box36653_7_gram2_left 0 0 0 5 (45600282120599) false = box36653_7_gram3_left := by decide +kernel

private def box36653_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram2_left 0 0 0 5 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram3_right : Option (Grid 11) := box36653_7_gram3_rightRows.map Grid.ofRows
private theorem box36653_7_gram3_right_eq : splitChild? row36653Orientation.signs box36653_7_gram2_left 0 0 0 5 (45600282120599) true = box36653_7_gram3_right := by decide +kernel

private def box36653_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram3_left.bind (run row36653Orientation.signs 5 0x50212150a05150212150))).map Grid.toRows)
private def box36653_7_gram4_run0 : Option (Grid 11) := box36653_7_gram4_run0Rows.map Grid.ofRows
private theorem box36653_7_gram4_run0_eq : (box36653_7_gram3_left.bind (run row36653Orientation.signs 5 0x50212150a05150212150)) = box36653_7_gram4_run0 := by decide +kernel

private theorem box36653_7_gram4_run : box36653_7_gram3_left.bind (run row36653Orientation.signs 5 0x50212150a05150212150) = box36653_7_gram4_run0 :=
  box36653_7_gram4_run0_eq

private def box36653_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram4_run0 0 0 0 8 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram4_left : Option (Grid 11) := box36653_7_gram4_leftRows.map Grid.ofRows
private theorem box36653_7_gram4_left_eq : splitChild? row36653Orientation.signs box36653_7_gram4_run0 0 0 0 8 (45600282120599) false = box36653_7_gram4_left := by decide +kernel

private def box36653_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram4_run0 0 0 0 8 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram4_right : Option (Grid 11) := box36653_7_gram4_rightRows.map Grid.ofRows
private theorem box36653_7_gram4_right_eq : splitChild? row36653Orientation.signs box36653_7_gram4_run0 0 0 0 8 (45600282120599) true = box36653_7_gram4_right := by decide +kernel

private def box36653_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram4_left.bind (run row36653Orientation.signs 4 0x805185a080a5a083))).map Grid.toRows)
private def box36653_7_gram5_run0 : Option (Grid 11) := box36653_7_gram5_run0Rows.map Grid.ofRows
private theorem box36653_7_gram5_run0_eq : (box36653_7_gram4_left.bind (run row36653Orientation.signs 4 0x805185a080a5a083)) = box36653_7_gram5_run0 := by decide +kernel

private theorem box36653_7_gram5_run : box36653_7_gram4_left.bind (run row36653Orientation.signs 4 0x805185a080a5a083) = box36653_7_gram5_run0 :=
  box36653_7_gram5_run0_eq

def box36653_7_gram5 : Tree 11 := .close 4 0x805185a080a5a083
private theorem box36653_7_gram5_checked : box36653_7_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram5_run (by decide +kernel)

private def box36653_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram4_right.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_7_gram6_run0 : Option (Grid 11) := box36653_7_gram6_run0Rows.map Grid.ofRows
private theorem box36653_7_gram6_run0_eq : (box36653_7_gram4_right.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_7_gram6_run0 := by decide +kernel

private theorem box36653_7_gram6_run : box36653_7_gram4_right.bind (run row36653Orientation.signs 2 0x82108150) = box36653_7_gram6_run0 :=
  box36653_7_gram6_run0_eq

private def box36653_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram6_run0 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram6_left : Option (Grid 11) := box36653_7_gram6_leftRows.map Grid.ofRows
private theorem box36653_7_gram6_left_eq : splitChild? row36653Orientation.signs box36653_7_gram6_run0 0 0 5 8 (-146971197012410) false = box36653_7_gram6_left := by decide +kernel

private def box36653_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram6_run0 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram6_right : Option (Grid 11) := box36653_7_gram6_rightRows.map Grid.ofRows
private theorem box36653_7_gram6_right_eq : splitChild? row36653Orientation.signs box36653_7_gram6_run0 0 0 5 8 (-146971197012410) true = box36653_7_gram6_right := by decide +kernel

private def box36653_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a083a052a285))).map Grid.toRows)
private def box36653_7_gram7_run0 : Option (Grid 11) := box36653_7_gram7_run0Rows.map Grid.ofRows
private theorem box36653_7_gram7_run0_eq : (box36653_7_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a083a052a285)) = box36653_7_gram7_run0 := by decide +kernel

private theorem box36653_7_gram7_run : box36653_7_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a083a052a285) = box36653_7_gram7_run0 :=
  box36653_7_gram7_run0_eq

def box36653_7_gram7 : Tree 11 := .close 4 0x80a5a083a052a285
private theorem box36653_7_gram7_checked : box36653_7_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram7_run (by decide +kernel)

private def box36653_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a083a052a285))).map Grid.toRows)
private def box36653_7_gram8_run0 : Option (Grid 11) := box36653_7_gram8_run0Rows.map Grid.ofRows
private theorem box36653_7_gram8_run0_eq : (box36653_7_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a083a052a285)) = box36653_7_gram8_run0 := by decide +kernel

private theorem box36653_7_gram8_run : box36653_7_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a083a052a285) = box36653_7_gram8_run0 :=
  box36653_7_gram8_run0_eq

def box36653_7_gram8 : Tree 11 := .close 4 0x80a5a083a052a285
private theorem box36653_7_gram8_checked : box36653_7_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram8_run (by decide +kernel)

def box36653_7_gram6 : Tree 11 := .split 2 0x82108150 5 8 (-146971197012410) box36653_7_gram7 box36653_7_gram8
private theorem box36653_7_gram6_checked : box36653_7_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram6_run box36653_7_gram6_left_eq box36653_7_gram6_right_eq box36653_7_gram7_checked box36653_7_gram8_checked

def box36653_7_gram4 : Tree 11 := .split 5 0x50212150a05150212150 0 8 (45600282120599) box36653_7_gram5 box36653_7_gram6
private theorem box36653_7_gram4_checked : box36653_7_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram4_run box36653_7_gram4_left_eq box36653_7_gram4_right_eq box36653_7_gram5_checked box36653_7_gram6_checked

private theorem box36653_7_gram9_run : box36653_7_gram3_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram3_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram3_right

private def box36653_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram3_right 0 0 0 8 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram9_left : Option (Grid 11) := box36653_7_gram9_leftRows.map Grid.ofRows
private theorem box36653_7_gram9_left_eq : splitChild? row36653Orientation.signs box36653_7_gram3_right 0 0 0 8 (45600282120599) false = box36653_7_gram9_left := by decide +kernel

private def box36653_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram3_right 0 0 0 8 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram9_right : Option (Grid 11) := box36653_7_gram9_rightRows.map Grid.ofRows
private theorem box36653_7_gram9_right_eq : splitChild? row36653Orientation.signs box36653_7_gram3_right 0 0 0 8 (45600282120599) true = box36653_7_gram9_right := by decide +kernel

private def box36653_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram9_left.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_7_gram10_run0 : Option (Grid 11) := box36653_7_gram10_run0Rows.map Grid.ofRows
private theorem box36653_7_gram10_run0_eq : (box36653_7_gram9_left.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_7_gram10_run0 := by decide +kernel

private theorem box36653_7_gram10_run : box36653_7_gram9_left.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_7_gram10_run0 :=
  box36653_7_gram10_run0_eq

private def box36653_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram10_run0 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram10_left : Option (Grid 11) := box36653_7_gram10_leftRows.map Grid.ofRows
private theorem box36653_7_gram10_left_eq : splitChild? row36653Orientation.signs box36653_7_gram10_run0 0 0 5 8 (-146971197012410) false = box36653_7_gram10_left := by decide +kernel

private def box36653_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram10_run0 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram10_right : Option (Grid 11) := box36653_7_gram10_rightRows.map Grid.ofRows
private theorem box36653_7_gram10_right_eq : splitChild? row36653Orientation.signs box36653_7_gram10_run0 0 0 5 8 (-146971197012410) true = box36653_7_gram10_right := by decide +kernel

private def box36653_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram10_left.bind (run row36653Orientation.signs 8 0xa85050a880a5a08585a0a085a052a28582108150))).map Grid.toRows)
private def box36653_7_gram11_run0 : Option (Grid 11) := box36653_7_gram11_run0Rows.map Grid.ofRows
private theorem box36653_7_gram11_run0_eq : (box36653_7_gram10_left.bind (run row36653Orientation.signs 8 0xa85050a880a5a08585a0a085a052a28582108150)) = box36653_7_gram11_run0 := by decide +kernel

private def box36653_7_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram11_run0.bind (run row36653Orientation.signs 2 0xa85050a8))).map Grid.toRows)
private def box36653_7_gram11_run8 : Option (Grid 11) := box36653_7_gram11_run8Rows.map Grid.ofRows
private theorem box36653_7_gram11_run8_eq : (box36653_7_gram11_run0.bind (run row36653Orientation.signs 2 0xa85050a8)) = box36653_7_gram11_run8 := by decide +kernel

private theorem box36653_7_gram11_run : box36653_7_gram10_left.bind (run row36653Orientation.signs 10 0xa85050a880a5a08585a0a085a052a28582108150) = box36653_7_gram11_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa85050a880a5a08585a0a085a052a28582108150 box36653_7_gram11_run0_eq (box36653_7_gram11_run8_eq)

def box36653_7_gram11 : Tree 11 := .close 10 0xa85050a880a5a08585a0a085a052a28582108150
private theorem box36653_7_gram11_checked : box36653_7_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram11_run (by decide +kernel)

private def box36653_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_7_gram12_run0 : Option (Grid 11) := box36653_7_gram12_run0Rows.map Grid.ofRows
private theorem box36653_7_gram12_run0_eq : (box36653_7_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_7_gram12_run0 := by decide +kernel

private theorem box36653_7_gram12_run : box36653_7_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_7_gram12_run0 :=
  box36653_7_gram12_run0_eq

private def box36653_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram12_run0 0 0 0 5 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram12_left : Option (Grid 11) := box36653_7_gram12_leftRows.map Grid.ofRows
private theorem box36653_7_gram12_left_eq : splitChild? row36653Orientation.signs box36653_7_gram12_run0 0 0 0 5 (70943010843551) false = box36653_7_gram12_left := by decide +kernel

private def box36653_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram12_run0 0 0 0 5 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram12_right : Option (Grid 11) := box36653_7_gram12_rightRows.map Grid.ofRows
private theorem box36653_7_gram12_right_eq : splitChild? row36653Orientation.signs box36653_7_gram12_run0 0 0 0 5 (70943010843551) true = box36653_7_gram12_right := by decide +kernel

private def box36653_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram12_left.bind (run row36653Orientation.signs 8 0x31803150312053a850a8a38680a5a685a085658285a082502150))).map Grid.toRows)
private def box36653_7_gram13_run0 : Option (Grid 11) := box36653_7_gram13_run0Rows.map Grid.ofRows
private theorem box36653_7_gram13_run0_eq : (box36653_7_gram12_left.bind (run row36653Orientation.signs 8 0x31803150312053a850a8a38680a5a685a085658285a082502150)) = box36653_7_gram13_run0 := by decide +kernel

private def box36653_7_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram13_run0.bind (run row36653Orientation.signs 5 0x31803150312053a850a8))).map Grid.toRows)
private def box36653_7_gram13_run8 : Option (Grid 11) := box36653_7_gram13_run8Rows.map Grid.ofRows
private theorem box36653_7_gram13_run8_eq : (box36653_7_gram13_run0.bind (run row36653Orientation.signs 5 0x31803150312053a850a8)) = box36653_7_gram13_run8 := by decide +kernel

private theorem box36653_7_gram13_run : box36653_7_gram12_left.bind (run row36653Orientation.signs 13 0x31803150312053a850a8a38680a5a685a085658285a082502150) = box36653_7_gram13_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x31803150312053a850a8a38680a5a685a085658285a082502150 box36653_7_gram13_run0_eq (box36653_7_gram13_run8_eq)

def box36653_7_gram13 : Tree 11 := .close 13 0x31803150312053a850a8a38680a5a685a085658285a082502150
private theorem box36653_7_gram13_checked : box36653_7_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram13_run (by decide +kernel)

private def box36653_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram12_right.bind (run row36653Orientation.signs 8 0x531053a6a68531526532325053a885a0a380532031203210a08531802150))).map Grid.toRows)
private def box36653_7_gram14_run0 : Option (Grid 11) := box36653_7_gram14_run0Rows.map Grid.ofRows
private theorem box36653_7_gram14_run0_eq : (box36653_7_gram12_right.bind (run row36653Orientation.signs 8 0x531053a6a68531526532325053a885a0a380532031203210a08531802150)) = box36653_7_gram14_run0 := by decide +kernel

private def box36653_7_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram14_run0.bind (run row36653Orientation.signs 7 0x531053a6a68531526532325053a8))).map Grid.toRows)
private def box36653_7_gram14_run8 : Option (Grid 11) := box36653_7_gram14_run8Rows.map Grid.ofRows
private theorem box36653_7_gram14_run8_eq : (box36653_7_gram14_run0.bind (run row36653Orientation.signs 7 0x531053a6a68531526532325053a8)) = box36653_7_gram14_run8 := by decide +kernel

private theorem box36653_7_gram14_run : box36653_7_gram12_right.bind (run row36653Orientation.signs 15 0x531053a6a68531526532325053a885a0a380532031203210a08531802150) = box36653_7_gram14_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x531053a6a68531526532325053a885a0a380532031203210a08531802150 box36653_7_gram14_run0_eq (box36653_7_gram14_run8_eq)

def box36653_7_gram14 : Tree 11 := .close 15 0x531053a6a68531526532325053a885a0a380532031203210a08531802150
private theorem box36653_7_gram14_checked : box36653_7_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram14_run (by decide +kernel)

def box36653_7_gram12 : Tree 11 := .split 2 0xa052a285 0 5 (70943010843551) box36653_7_gram13 box36653_7_gram14
private theorem box36653_7_gram12_checked : box36653_7_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram12_run box36653_7_gram12_left_eq box36653_7_gram12_right_eq box36653_7_gram13_checked box36653_7_gram14_checked

def box36653_7_gram10 : Tree 11 := .split 3 0x8210a0838150 5 8 (-146971197012410) box36653_7_gram11 box36653_7_gram12
private theorem box36653_7_gram10_checked : box36653_7_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram10_run box36653_7_gram10_left_eq box36653_7_gram10_right_eq box36653_7_gram11_checked box36653_7_gram12_checked

private def box36653_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram9_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_7_gram15_run0 : Option (Grid 11) := box36653_7_gram15_run0Rows.map Grid.ofRows
private theorem box36653_7_gram15_run0_eq : (box36653_7_gram9_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_7_gram15_run0 := by decide +kernel

private theorem box36653_7_gram15_run : box36653_7_gram9_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_7_gram15_run0 :=
  box36653_7_gram15_run0_eq

private def box36653_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram15_run0 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram15_left : Option (Grid 11) := box36653_7_gram15_leftRows.map Grid.ofRows
private theorem box36653_7_gram15_left_eq : splitChild? row36653Orientation.signs box36653_7_gram15_run0 0 0 5 8 (-146971197012410) false = box36653_7_gram15_left := by decide +kernel

private def box36653_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram15_run0 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram15_right : Option (Grid 11) := box36653_7_gram15_rightRows.map Grid.ofRows
private theorem box36653_7_gram15_right_eq : splitChild? row36653Orientation.signs box36653_7_gram15_run0 0 0 5 8 (-146971197012410) true = box36653_7_gram15_right := by decide +kernel

private def box36653_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram15_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150))).map Grid.toRows)
private def box36653_7_gram16_run0 : Option (Grid 11) := box36653_7_gram16_run0Rows.map Grid.ofRows
private theorem box36653_7_gram16_run0_eq : (box36653_7_gram15_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150)) = box36653_7_gram16_run0 := by decide +kernel

private theorem box36653_7_gram16_run : box36653_7_gram15_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150) = box36653_7_gram16_run0 :=
  box36653_7_gram16_run0_eq

private def box36653_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram16_run0 0 0 0 5 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram16_left : Option (Grid 11) := box36653_7_gram16_leftRows.map Grid.ofRows
private theorem box36653_7_gram16_left_eq : splitChild? row36653Orientation.signs box36653_7_gram16_run0 0 0 0 5 (70943010843551) false = box36653_7_gram16_left := by decide +kernel

private def box36653_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram16_run0 0 0 0 5 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram16_right : Option (Grid 11) := box36653_7_gram16_rightRows.map Grid.ofRows
private theorem box36653_7_gram16_right_eq : splitChild? row36653Orientation.signs box36653_7_gram16_run0 0 0 0 5 (70943010843551) true = box36653_7_gram16_right := by decide +kernel

private def box36653_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram16_left.bind (run row36653Orientation.signs 6 0x80a5a054541040a5a0524051))).map Grid.toRows)
private def box36653_7_gram17_run0 : Option (Grid 11) := box36653_7_gram17_run0Rows.map Grid.ofRows
private theorem box36653_7_gram17_run0_eq : (box36653_7_gram16_left.bind (run row36653Orientation.signs 6 0x80a5a054541040a5a0524051)) = box36653_7_gram17_run0 := by decide +kernel

private theorem box36653_7_gram17_run : box36653_7_gram16_left.bind (run row36653Orientation.signs 6 0x80a5a054541040a5a0524051) = box36653_7_gram17_run0 :=
  box36653_7_gram17_run0_eq

def box36653_7_gram17 : Tree 11 := .close 6 0x80a5a054541040a5a0524051
private theorem box36653_7_gram17_checked : box36653_7_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram17_run (by decide +kernel)

private def box36653_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram16_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150))).map Grid.toRows)
private def box36653_7_gram18_run0 : Option (Grid 11) := box36653_7_gram18_run0Rows.map Grid.ofRows
private theorem box36653_7_gram18_run0_eq : (box36653_7_gram16_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150)) = box36653_7_gram18_run0 := by decide +kernel

private theorem box36653_7_gram18_run : box36653_7_gram16_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150) = box36653_7_gram18_run0 :=
  box36653_7_gram18_run0_eq

private def box36653_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram18_run0 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram18_left : Option (Grid 11) := box36653_7_gram18_leftRows.map Grid.ofRows
private theorem box36653_7_gram18_left_eq : splitChild? row36653Orientation.signs box36653_7_gram18_run0 0 0 0 8 (70943010843551) false = box36653_7_gram18_left := by decide +kernel

private def box36653_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram18_run0 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram18_right : Option (Grid 11) := box36653_7_gram18_rightRows.map Grid.ofRows
private theorem box36653_7_gram18_right_eq : splitChild? row36653Orientation.signs box36653_7_gram18_run0 0 0 0 8 (70943010843551) true = box36653_7_gram18_right := by decide +kernel

private def box36653_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram18_left.bind (run row36653Orientation.signs 6 0xa085a063605285a065a0a680))).map Grid.toRows)
private def box36653_7_gram19_run0 : Option (Grid 11) := box36653_7_gram19_run0Rows.map Grid.ofRows
private theorem box36653_7_gram19_run0_eq : (box36653_7_gram18_left.bind (run row36653Orientation.signs 6 0xa085a063605285a065a0a680)) = box36653_7_gram19_run0 := by decide +kernel

private theorem box36653_7_gram19_run : box36653_7_gram18_left.bind (run row36653Orientation.signs 6 0xa085a063605285a065a0a680) = box36653_7_gram19_run0 :=
  box36653_7_gram19_run0_eq

def box36653_7_gram19 : Tree 11 := .close 6 0xa085a063605285a065a0a680
private theorem box36653_7_gram19_checked : box36653_7_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram19_run (by decide +kernel)

private def box36653_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram18_right.bind (run row36653Orientation.signs 8 0xa083a360a680a6828210a285a08581508210))).map Grid.toRows)
private def box36653_7_gram20_run0 : Option (Grid 11) := box36653_7_gram20_run0Rows.map Grid.ofRows
private theorem box36653_7_gram20_run0_eq : (box36653_7_gram18_right.bind (run row36653Orientation.signs 8 0xa083a360a680a6828210a285a08581508210)) = box36653_7_gram20_run0 := by decide +kernel

private def box36653_7_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram20_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_7_gram20_run8 : Option (Grid 11) := box36653_7_gram20_run8Rows.map Grid.ofRows
private theorem box36653_7_gram20_run8_eq : (box36653_7_gram20_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_7_gram20_run8 := by decide +kernel

private theorem box36653_7_gram20_run : box36653_7_gram18_right.bind (run row36653Orientation.signs 9 0xa083a360a680a6828210a285a08581508210) = box36653_7_gram20_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a360a680a6828210a285a08581508210 box36653_7_gram20_run0_eq (box36653_7_gram20_run8_eq)

def box36653_7_gram20 : Tree 11 := .close 9 0xa083a360a680a6828210a285a08581508210
private theorem box36653_7_gram20_checked : box36653_7_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram20_run (by decide +kernel)

def box36653_7_gram18 : Tree 11 := .split 6 0xa054a052a285821060522150 0 8 (70943010843551) box36653_7_gram19 box36653_7_gram20
private theorem box36653_7_gram18_checked : box36653_7_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram18_run box36653_7_gram18_left_eq box36653_7_gram18_right_eq box36653_7_gram19_checked box36653_7_gram20_checked

def box36653_7_gram16 : Tree 11 := .split 6 0xa685a285821065a854a88150 0 5 (70943010843551) box36653_7_gram17 box36653_7_gram18
private theorem box36653_7_gram16_checked : box36653_7_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram16_run box36653_7_gram16_left_eq box36653_7_gram16_right_eq box36653_7_gram17_checked box36653_7_gram18_checked

private def box36653_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram15_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_7_gram21_run0 : Option (Grid 11) := box36653_7_gram21_run0Rows.map Grid.ofRows
private theorem box36653_7_gram21_run0_eq : (box36653_7_gram15_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_7_gram21_run0 := by decide +kernel

private theorem box36653_7_gram21_run : box36653_7_gram15_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_7_gram21_run0 :=
  box36653_7_gram21_run0_eq

private def box36653_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram21_run0 0 0 0 5 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram21_left : Option (Grid 11) := box36653_7_gram21_leftRows.map Grid.ofRows
private theorem box36653_7_gram21_left_eq : splitChild? row36653Orientation.signs box36653_7_gram21_run0 0 0 0 5 (70943010843551) false = box36653_7_gram21_left := by decide +kernel

private def box36653_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram21_run0 0 0 0 5 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram21_right : Option (Grid 11) := box36653_7_gram21_rightRows.map Grid.ofRows
private theorem box36653_7_gram21_right_eq : splitChild? row36653Orientation.signs box36653_7_gram21_run0 0 0 0 5 (70943010843551) true = box36653_7_gram21_right := by decide +kernel

private def box36653_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram21_left.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a052821080a5a285a0838150821080a5a083a052a285821080a5a05281502150))).map Grid.toRows)
private def box36653_7_gram22_run0 : Option (Grid 11) := box36653_7_gram22_run0Rows.map Grid.ofRows
private theorem box36653_7_gram22_run0_eq : (box36653_7_gram21_left.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a052821080a5a285a0838150821080a5a083a052a285821080a5a05281502150)) = box36653_7_gram22_run0 := by decide +kernel

private def box36653_7_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram22_run0.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a052821080a5a285a0838150821080a5))).map Grid.toRows)
private def box36653_7_gram22_run8 : Option (Grid 11) := box36653_7_gram22_run8Rows.map Grid.ofRows
private theorem box36653_7_gram22_run8_eq : (box36653_7_gram22_run0.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a052821080a5a285a0838150821080a5)) = box36653_7_gram22_run8 := by decide +kernel

private def box36653_7_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram22_run8.bind (run row36653Orientation.signs 6 0xa08585a0a083a05280a5a285))).map Grid.toRows)
private def box36653_7_gram22_run16 : Option (Grid 11) := box36653_7_gram22_run16Rows.map Grid.ofRows
private theorem box36653_7_gram22_run16_eq : (box36653_7_gram22_run8.bind (run row36653Orientation.signs 6 0xa08585a0a083a05280a5a285)) = box36653_7_gram22_run16 := by decide +kernel

private theorem box36653_7_gram22_run : box36653_7_gram21_left.bind (run row36653Orientation.signs 22 0xa08585a0a083a05280a5a285a052821080a5a285a0838150821080a5a083a052a285821080a5a05281502150) = box36653_7_gram22_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa08585a0a083a05280a5a285a052821080a5a285a0838150821080a5a083a052a285821080a5a05281502150 box36653_7_gram22_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa08585a0a083a05280a5a285a052821080a5a285a0838150821080a5 box36653_7_gram22_run8_eq (box36653_7_gram22_run16_eq))

def box36653_7_gram22 : Tree 11 := .close 22 0xa08585a0a083a05280a5a285a052821080a5a285a0838150821080a5a083a052a285821080a5a05281502150
private theorem box36653_7_gram22_checked : box36653_7_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram22_run (by decide +kernel)

private def box36653_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram21_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram23_run0 : Option (Grid 11) := box36653_7_gram23_run0Rows.map Grid.ofRows
private theorem box36653_7_gram23_run0_eq : (box36653_7_gram21_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram23_run0 := by decide +kernel

private theorem box36653_7_gram23_run : box36653_7_gram21_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram23_run0 :=
  box36653_7_gram23_run0_eq

private def box36653_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram23_run0 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram23_left : Option (Grid 11) := box36653_7_gram23_leftRows.map Grid.ofRows
private theorem box36653_7_gram23_left_eq : splitChild? row36653Orientation.signs box36653_7_gram23_run0 0 0 0 8 (70943010843551) false = box36653_7_gram23_left := by decide +kernel

private def box36653_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram23_run0 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram23_right : Option (Grid 11) := box36653_7_gram23_rightRows.map Grid.ofRows
private theorem box36653_7_gram23_right_eq : splitChild? row36653Orientation.signs box36653_7_gram23_run0 0 0 0 8 (70943010843551) true = box36653_7_gram23_right := by decide +kernel

private def box36653_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram23_left.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150))).map Grid.toRows)
private def box36653_7_gram24_run0 : Option (Grid 11) := box36653_7_gram24_run0Rows.map Grid.ofRows
private theorem box36653_7_gram24_run0_eq : (box36653_7_gram23_left.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150)) = box36653_7_gram24_run0 := by decide +kernel

private theorem box36653_7_gram24_run : box36653_7_gram23_left.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150) = box36653_7_gram24_run0 :=
  box36653_7_gram24_run0_eq

def box36653_7_gram24 : Tree 11 := .close 6 0x80a5a085a052a28582108150
private theorem box36653_7_gram24_checked : box36653_7_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram24_run (by decide +kernel)

private def box36653_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram23_right.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_7_gram25_run0 : Option (Grid 11) := box36653_7_gram25_run0Rows.map Grid.ofRows
private theorem box36653_7_gram25_run0_eq : (box36653_7_gram23_right.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_7_gram25_run0 := by decide +kernel

private theorem box36653_7_gram25_run : box36653_7_gram23_right.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_7_gram25_run0 :=
  box36653_7_gram25_run0_eq

private def box36653_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram25_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram25_left : Option (Grid 11) := box36653_7_gram25_leftRows.map Grid.ofRows
private theorem box36653_7_gram25_left_eq : splitChild? row36653Orientation.signs box36653_7_gram25_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram25_left := by decide +kernel

private def box36653_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram25_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram25_right : Option (Grid 11) := box36653_7_gram25_rightRows.map Grid.ofRows
private theorem box36653_7_gram25_right_eq : splitChild? row36653Orientation.signs box36653_7_gram25_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram25_right := by decide +kernel

private def box36653_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram25_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_7_gram26_run0 : Option (Grid 11) := box36653_7_gram26_run0Rows.map Grid.ofRows
private theorem box36653_7_gram26_run0_eq : (box36653_7_gram25_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_7_gram26_run0 := by decide +kernel

private theorem box36653_7_gram26_run : box36653_7_gram25_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_7_gram26_run0 :=
  box36653_7_gram26_run0_eq

def box36653_7_gram26 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_7_gram26_checked : box36653_7_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram26_run (by decide +kernel)

private def box36653_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram25_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_7_gram27_run0 : Option (Grid 11) := box36653_7_gram27_run0Rows.map Grid.ofRows
private theorem box36653_7_gram27_run0_eq : (box36653_7_gram25_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_7_gram27_run0 := by decide +kernel

private theorem box36653_7_gram27_run : box36653_7_gram25_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_7_gram27_run0 :=
  box36653_7_gram27_run0_eq

def box36653_7_gram27 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_7_gram27_checked : box36653_7_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram27_run (by decide +kernel)

def box36653_7_gram25 : Tree 11 := .split 3 0xa052a2858210 5 8 (-121628468289458) box36653_7_gram26 box36653_7_gram27
private theorem box36653_7_gram25_checked : box36653_7_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram25_run box36653_7_gram25_left_eq box36653_7_gram25_right_eq box36653_7_gram26_checked box36653_7_gram27_checked

def box36653_7_gram23 : Tree 11 := .split 1 0x2150 0 8 (70943010843551) box36653_7_gram24 box36653_7_gram25
private theorem box36653_7_gram23_checked : box36653_7_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram23_run box36653_7_gram23_left_eq box36653_7_gram23_right_eq box36653_7_gram24_checked box36653_7_gram25_checked

def box36653_7_gram21 : Tree 11 := .split 1 0xa285 0 5 (70943010843551) box36653_7_gram22 box36653_7_gram23
private theorem box36653_7_gram21_checked : box36653_7_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram21_run box36653_7_gram21_left_eq box36653_7_gram21_right_eq box36653_7_gram22_checked box36653_7_gram23_checked

def box36653_7_gram15 : Tree 11 := .split 1 0xa083 5 8 (-146971197012410) box36653_7_gram16 box36653_7_gram21
private theorem box36653_7_gram15_checked : box36653_7_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram15_run box36653_7_gram15_left_eq box36653_7_gram15_right_eq box36653_7_gram16_checked box36653_7_gram21_checked

def box36653_7_gram9 : Tree 11 := .split 0 0x0 0 8 (45600282120599) box36653_7_gram10 box36653_7_gram15
private theorem box36653_7_gram9_checked : box36653_7_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram9_run box36653_7_gram9_left_eq box36653_7_gram9_right_eq box36653_7_gram10_checked box36653_7_gram15_checked

def box36653_7_gram3 : Tree 11 := .split 0 0x0 0 5 (45600282120599) box36653_7_gram4 box36653_7_gram9
private theorem box36653_7_gram3_checked : box36653_7_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram3_run box36653_7_gram3_left_eq box36653_7_gram3_right_eq box36653_7_gram4_checked box36653_7_gram9_checked

private theorem box36653_7_gram28_run : box36653_7_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram2_right

private def box36653_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram2_right 0 0 5 8 (-45600282120600) false).map Grid.toRows)
private def box36653_7_gram28_left : Option (Grid 11) := box36653_7_gram28_leftRows.map Grid.ofRows
private theorem box36653_7_gram28_left_eq : splitChild? row36653Orientation.signs box36653_7_gram2_right 0 0 5 8 (-45600282120600) false = box36653_7_gram28_left := by decide +kernel

private def box36653_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram2_right 0 0 5 8 (-45600282120600) true).map Grid.toRows)
private def box36653_7_gram28_right : Option (Grid 11) := box36653_7_gram28_rightRows.map Grid.ofRows
private theorem box36653_7_gram28_right_eq : splitChild? row36653Orientation.signs box36653_7_gram2_right 0 0 5 8 (-45600282120600) true = box36653_7_gram28_right := by decide +kernel

private def box36653_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram28_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_7_gram29_run0 : Option (Grid 11) := box36653_7_gram29_run0Rows.map Grid.ofRows
private theorem box36653_7_gram29_run0_eq : (box36653_7_gram28_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_7_gram29_run0 := by decide +kernel

private theorem box36653_7_gram29_run : box36653_7_gram28_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_7_gram29_run0 :=
  box36653_7_gram29_run0_eq

private def box36653_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram29_run0 0 0 0 5 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram29_left : Option (Grid 11) := box36653_7_gram29_leftRows.map Grid.ofRows
private theorem box36653_7_gram29_left_eq : splitChild? row36653Orientation.signs box36653_7_gram29_run0 0 0 0 5 (45600282120599) false = box36653_7_gram29_left := by decide +kernel

private def box36653_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram29_run0 0 0 0 5 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram29_right : Option (Grid 11) := box36653_7_gram29_rightRows.map Grid.ofRows
private theorem box36653_7_gram29_right_eq : splitChild? row36653Orientation.signs box36653_7_gram29_run0 0 0 0 5 (45600282120599) true = box36653_7_gram29_right := by decide +kernel

private def box36653_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram29_left.bind (run row36653Orientation.signs 8 0xa285805332608250532060858053502132602150652053206085805360325021326021506520532060858053502132602150652053206032))).map Grid.toRows)
private def box36653_7_gram30_run0 : Option (Grid 11) := box36653_7_gram30_run0Rows.map Grid.ofRows
private theorem box36653_7_gram30_run0_eq : (box36653_7_gram29_left.bind (run row36653Orientation.signs 8 0xa285805332608250532060858053502132602150652053206085805360325021326021506520532060858053502132602150652053206032)) = box36653_7_gram30_run0 := by decide +kernel

private def box36653_7_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram30_run0.bind (run row36653Orientation.signs 8 0xa2858053326082505320608580535021326021506520532060858053603250213260215065205320))).map Grid.toRows)
private def box36653_7_gram30_run8 : Option (Grid 11) := box36653_7_gram30_run8Rows.map Grid.ofRows
private theorem box36653_7_gram30_run8_eq : (box36653_7_gram30_run0.bind (run row36653Orientation.signs 8 0xa2858053326082505320608580535021326021506520532060858053603250213260215065205320)) = box36653_7_gram30_run8 := by decide +kernel

private def box36653_7_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram30_run8.bind (run row36653Orientation.signs 8 0xa28580533260825053206085805350213260215065205320))).map Grid.toRows)
private def box36653_7_gram30_run16 : Option (Grid 11) := box36653_7_gram30_run16Rows.map Grid.ofRows
private theorem box36653_7_gram30_run16_eq : (box36653_7_gram30_run8.bind (run row36653Orientation.signs 8 0xa28580533260825053206085805350213260215065205320)) = box36653_7_gram30_run16 := by decide +kernel

private def box36653_7_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram30_run16.bind (run row36653Orientation.signs 4 0xa285805332608250))).map Grid.toRows)
private def box36653_7_gram30_run24 : Option (Grid 11) := box36653_7_gram30_run24Rows.map Grid.ofRows
private theorem box36653_7_gram30_run24_eq : (box36653_7_gram30_run16.bind (run row36653Orientation.signs 4 0xa285805332608250)) = box36653_7_gram30_run24 := by decide +kernel

private theorem box36653_7_gram30_run : box36653_7_gram29_left.bind (run row36653Orientation.signs 28 0xa285805332608250532060858053502132602150652053206085805360325021326021506520532060858053502132602150652053206032) = box36653_7_gram30_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0xa285805332608250532060858053502132602150652053206085805360325021326021506520532060858053502132602150652053206032 box36653_7_gram30_run0_eq (run_from_eq row36653Orientation.signs 8 12 0xa2858053326082505320608580535021326021506520532060858053603250213260215065205320 box36653_7_gram30_run8_eq (run_from_eq row36653Orientation.signs 8 4 0xa28580533260825053206085805350213260215065205320 box36653_7_gram30_run16_eq (box36653_7_gram30_run24_eq)))

private def box36653_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram30_run24 0 0 0 8 (38297681037014) false).map Grid.toRows)
private def box36653_7_gram30_left : Option (Grid 11) := box36653_7_gram30_leftRows.map Grid.ofRows
private theorem box36653_7_gram30_left_eq : splitChild? row36653Orientation.signs box36653_7_gram30_run24 0 0 0 8 (38297681037014) false = box36653_7_gram30_left := by decide +kernel

private def box36653_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram30_run24 0 0 0 8 (38297681037014) true).map Grid.toRows)
private def box36653_7_gram30_right : Option (Grid 11) := box36653_7_gram30_rightRows.map Grid.ofRows
private theorem box36653_7_gram30_right_eq : splitChild? row36653Orientation.signs box36653_7_gram30_run24 0 0 0 8 (38297681037014) true = box36653_7_gram30_right := by decide +kernel

private def box36653_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram30_left.bind (run row36653Orientation.signs 8 0x6580652080a56085a0836582a0528250))).map Grid.toRows)
private def box36653_7_gram31_run0 : Option (Grid 11) := box36653_7_gram31_run0Rows.map Grid.ofRows
private theorem box36653_7_gram31_run0_eq : (box36653_7_gram30_left.bind (run row36653Orientation.signs 8 0x6580652080a56085a0836582a0528250)) = box36653_7_gram31_run0 := by decide +kernel

private theorem box36653_7_gram31_run : box36653_7_gram30_left.bind (run row36653Orientation.signs 8 0x6580652080a56085a0836582a0528250) = box36653_7_gram31_run0 :=
  box36653_7_gram31_run0_eq

def box36653_7_gram31 : Tree 11 := .close 8 0x6580652080a56085a0836582a0528250
private theorem box36653_7_gram31_checked : box36653_7_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram31_run (by decide +kernel)

private def box36653_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram30_right.bind (run row36653Orientation.signs 6 0x80a5a0838053a05253805320))).map Grid.toRows)
private def box36653_7_gram32_run0 : Option (Grid 11) := box36653_7_gram32_run0Rows.map Grid.ofRows
private theorem box36653_7_gram32_run0_eq : (box36653_7_gram30_right.bind (run row36653Orientation.signs 6 0x80a5a0838053a05253805320)) = box36653_7_gram32_run0 := by decide +kernel

private theorem box36653_7_gram32_run : box36653_7_gram30_right.bind (run row36653Orientation.signs 6 0x80a5a0838053a05253805320) = box36653_7_gram32_run0 :=
  box36653_7_gram32_run0_eq

def box36653_7_gram32 : Tree 11 := .close 6 0x80a5a0838053a05253805320
private theorem box36653_7_gram32_checked : box36653_7_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram32_run (by decide +kernel)

def box36653_7_gram30 : Tree 11 := .split 28 0xa285805332608250532060858053502132602150652053206085805360325021326021506520532060858053502132602150652053206032 0 8 (38297681037014) box36653_7_gram31 box36653_7_gram32
private theorem box36653_7_gram30_checked : box36653_7_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram30_run box36653_7_gram30_left_eq box36653_7_gram30_right_eq box36653_7_gram31_checked box36653_7_gram32_checked

private def box36653_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram29_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_7_gram33_run0 : Option (Grid 11) := box36653_7_gram33_run0Rows.map Grid.ofRows
private theorem box36653_7_gram33_run0_eq : (box36653_7_gram29_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_7_gram33_run0 := by decide +kernel

private theorem box36653_7_gram33_run : box36653_7_gram29_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_7_gram33_run0 :=
  box36653_7_gram33_run0_eq

private def box36653_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram33_run0 0 0 0 8 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram33_left : Option (Grid 11) := box36653_7_gram33_leftRows.map Grid.ofRows
private theorem box36653_7_gram33_left_eq : splitChild? row36653Orientation.signs box36653_7_gram33_run0 0 0 0 8 (45600282120599) false = box36653_7_gram33_left := by decide +kernel

private def box36653_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram33_run0 0 0 0 8 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram33_right : Option (Grid 11) := box36653_7_gram33_rightRows.map Grid.ofRows
private theorem box36653_7_gram33_right_eq : splitChild? row36653Orientation.signs box36653_7_gram33_run0 0 0 0 8 (45600282120599) true = box36653_7_gram33_right := by decide +kernel

private def box36653_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram33_left.bind (run row36653Orientation.signs 8 0x50a885a6a086a685a0858065a083a653805360536532603263505320321053a8a3653165a065612053a8a386a6856085658065206085a052653260325320321031808150))).map Grid.toRows)
private def box36653_7_gram34_run0 : Option (Grid 11) := box36653_7_gram34_run0Rows.map Grid.ofRows
private theorem box36653_7_gram34_run0_eq : (box36653_7_gram33_left.bind (run row36653Orientation.signs 8 0x50a885a6a086a685a0858065a083a653805360536532603263505320321053a8a3653165a065612053a8a386a6856085658065206085a052653260325320321031808150)) = box36653_7_gram34_run0 := by decide +kernel

private def box36653_7_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram34_run0.bind (run row36653Orientation.signs 8 0x50a885a6a086a685a0858065a083a653805360536532603263505320321053a8a3653165a065612053a8a386a685608565806520))).map Grid.toRows)
private def box36653_7_gram34_run8 : Option (Grid 11) := box36653_7_gram34_run8Rows.map Grid.ofRows
private theorem box36653_7_gram34_run8_eq : (box36653_7_gram34_run0.bind (run row36653Orientation.signs 8 0x50a885a6a086a685a0858065a083a653805360536532603263505320321053a8a3653165a065612053a8a386a685608565806520)) = box36653_7_gram34_run8 := by decide +kernel

private def box36653_7_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram34_run8.bind (run row36653Orientation.signs 8 0x50a885a6a086a685a0858065a083a653805360536532603263505320321053a8a3653165))).map Grid.toRows)
private def box36653_7_gram34_run16 : Option (Grid 11) := box36653_7_gram34_run16Rows.map Grid.ofRows
private theorem box36653_7_gram34_run16_eq : (box36653_7_gram34_run8.bind (run row36653Orientation.signs 8 0x50a885a6a086a685a0858065a083a653805360536532603263505320321053a8a3653165)) = box36653_7_gram34_run16 := by decide +kernel

private def box36653_7_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram34_run16.bind (run row36653Orientation.signs 8 0x50a885a6a086a685a0858065a083a65380536053))).map Grid.toRows)
private def box36653_7_gram34_run24 : Option (Grid 11) := box36653_7_gram34_run24Rows.map Grid.ofRows
private theorem box36653_7_gram34_run24_eq : (box36653_7_gram34_run16.bind (run row36653Orientation.signs 8 0x50a885a6a086a685a0858065a083a65380536053)) = box36653_7_gram34_run24 := by decide +kernel

private def box36653_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram34_run24.bind (run row36653Orientation.signs 2 0x50a885a6))).map Grid.toRows)
private def box36653_7_gram34_run32 : Option (Grid 11) := box36653_7_gram34_run32Rows.map Grid.ofRows
private theorem box36653_7_gram34_run32_eq : (box36653_7_gram34_run24.bind (run row36653Orientation.signs 2 0x50a885a6)) = box36653_7_gram34_run32 := by decide +kernel

private theorem box36653_7_gram34_run : box36653_7_gram33_left.bind (run row36653Orientation.signs 34 0x50a885a6a086a685a0858065a083a653805360536532603263505320321053a8a3653165a065612053a8a386a6856085658065206085a052653260325320321031808150) = box36653_7_gram34_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x50a885a6a086a685a0858065a083a653805360536532603263505320321053a8a3653165a065612053a8a386a6856085658065206085a052653260325320321031808150 box36653_7_gram34_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x50a885a6a086a685a0858065a083a653805360536532603263505320321053a8a3653165a065612053a8a386a685608565806520 box36653_7_gram34_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x50a885a6a086a685a0858065a083a653805360536532603263505320321053a8a3653165 box36653_7_gram34_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x50a885a6a086a685a0858065a083a65380536053 box36653_7_gram34_run24_eq (box36653_7_gram34_run32_eq))))

def box36653_7_gram34 : Tree 11 := .close 34 0x50a885a6a086a685a0858065a083a653805360536532603263505320321053a8a3653165a065612053a8a386a6856085658065206085a052653260325320321031808150
private theorem box36653_7_gram34_checked : box36653_7_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram34_run (by decide +kernel)

private theorem box36653_7_gram35_run : box36653_7_gram33_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram33_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram33_right

private def box36653_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram33_right 0 0 0 5 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram35_left : Option (Grid 11) := box36653_7_gram35_leftRows.map Grid.ofRows
private theorem box36653_7_gram35_left_eq : splitChild? row36653Orientation.signs box36653_7_gram33_right 0 0 0 5 (70943010843551) false = box36653_7_gram35_left := by decide +kernel

private def box36653_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram33_right 0 0 0 5 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram35_right : Option (Grid 11) := box36653_7_gram35_rightRows.map Grid.ofRows
private theorem box36653_7_gram35_right_eq : splitChild? row36653Orientation.signs box36653_7_gram33_right 0 0 0 5 (70943010843551) true = box36653_7_gram35_right := by decide +kernel

private def box36653_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram35_left.bind (run row36653Orientation.signs 8 0x853053a8a385538085308053538053203210318081502150))).map Grid.toRows)
private def box36653_7_gram36_run0 : Option (Grid 11) := box36653_7_gram36_run0Rows.map Grid.ofRows
private theorem box36653_7_gram36_run0_eq : (box36653_7_gram35_left.bind (run row36653Orientation.signs 8 0x853053a8a385538085308053538053203210318081502150)) = box36653_7_gram36_run0 := by decide +kernel

private def box36653_7_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram36_run0.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_7_gram36_run8 : Option (Grid 11) := box36653_7_gram36_run8Rows.map Grid.ofRows
private theorem box36653_7_gram36_run8_eq : (box36653_7_gram36_run0.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_7_gram36_run8 := by decide +kernel

private theorem box36653_7_gram36_run : box36653_7_gram35_left.bind (run row36653Orientation.signs 12 0x853053a8a385538085308053538053203210318081502150) = box36653_7_gram36_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x853053a8a385538085308053538053203210318081502150 box36653_7_gram36_run0_eq (box36653_7_gram36_run8_eq)

def box36653_7_gram36 : Tree 11 := .close 12 0x853053a8a385538085308053538053203210318081502150
private theorem box36653_7_gram36_checked : box36653_7_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram36_run (by decide +kernel)

private def box36653_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram35_right.bind (run row36653Orientation.signs 4 0x5320321031808150))).map Grid.toRows)
private def box36653_7_gram37_run0 : Option (Grid 11) := box36653_7_gram37_run0Rows.map Grid.ofRows
private theorem box36653_7_gram37_run0_eq : (box36653_7_gram35_right.bind (run row36653Orientation.signs 4 0x5320321031808150)) = box36653_7_gram37_run0 := by decide +kernel

private theorem box36653_7_gram37_run : box36653_7_gram35_right.bind (run row36653Orientation.signs 4 0x5320321031808150) = box36653_7_gram37_run0 :=
  box36653_7_gram37_run0_eq

private def box36653_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram37_run0 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram37_left : Option (Grid 11) := box36653_7_gram37_leftRows.map Grid.ofRows
private theorem box36653_7_gram37_left_eq : splitChild? row36653Orientation.signs box36653_7_gram37_run0 0 0 0 8 (70943010843551) false = box36653_7_gram37_left := by decide +kernel

private def box36653_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram37_run0 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram37_right : Option (Grid 11) := box36653_7_gram37_rightRows.map Grid.ofRows
private theorem box36653_7_gram37_right_eq : splitChild? row36653Orientation.signs box36653_7_gram37_run0 0 0 0 8 (70943010843551) true = box36653_7_gram37_right := by decide +kernel

private def box36653_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram37_left.bind (run row36653Orientation.signs 8 0xa083a340a085a052405154804380a285a083408182508150))).map Grid.toRows)
private def box36653_7_gram38_run0 : Option (Grid 11) := box36653_7_gram38_run0Rows.map Grid.ofRows
private theorem box36653_7_gram38_run0_eq : (box36653_7_gram37_left.bind (run row36653Orientation.signs 8 0xa083a340a085a052405154804380a285a083408182508150)) = box36653_7_gram38_run0 := by decide +kernel

private def box36653_7_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram38_run0.bind (run row36653Orientation.signs 4 0xa083a340a085a052))).map Grid.toRows)
private def box36653_7_gram38_run8 : Option (Grid 11) := box36653_7_gram38_run8Rows.map Grid.ofRows
private theorem box36653_7_gram38_run8_eq : (box36653_7_gram38_run0.bind (run row36653Orientation.signs 4 0xa083a340a085a052)) = box36653_7_gram38_run8 := by decide +kernel

private theorem box36653_7_gram38_run : box36653_7_gram37_left.bind (run row36653Orientation.signs 12 0xa083a340a085a052405154804380a285a083408182508150) = box36653_7_gram38_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa083a340a085a052405154804380a285a083408182508150 box36653_7_gram38_run0_eq (box36653_7_gram38_run8_eq)

def box36653_7_gram38 : Tree 11 := .close 12 0xa083a340a085a052405154804380a285a083408182508150
private theorem box36653_7_gram38_checked : box36653_7_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram38_run (by decide +kernel)

private def box36653_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram37_right.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a052853053a8a385a285538082508210))).map Grid.toRows)
private def box36653_7_gram39_run0 : Option (Grid 11) := box36653_7_gram39_run0Rows.map Grid.ofRows
private theorem box36653_7_gram39_run0_eq : (box36653_7_gram37_right.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a052853053a8a385a285538082508210)) = box36653_7_gram39_run0 := by decide +kernel

private def box36653_7_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram39_run0.bind (run row36653Orientation.signs 4 0x80a5a085a0835083))).map Grid.toRows)
private def box36653_7_gram39_run8 : Option (Grid 11) := box36653_7_gram39_run8Rows.map Grid.ofRows
private theorem box36653_7_gram39_run8_eq : (box36653_7_gram39_run0.bind (run row36653Orientation.signs 4 0x80a5a085a0835083)) = box36653_7_gram39_run8 := by decide +kernel

private theorem box36653_7_gram39_run : box36653_7_gram37_right.bind (run row36653Orientation.signs 12 0x80a5a085a0835083a052853053a8a385a285538082508210) = box36653_7_gram39_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a085a0835083a052853053a8a385a285538082508210 box36653_7_gram39_run0_eq (box36653_7_gram39_run8_eq)

def box36653_7_gram39 : Tree 11 := .close 12 0x80a5a085a0835083a052853053a8a385a285538082508210
private theorem box36653_7_gram39_checked : box36653_7_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram39_run (by decide +kernel)

def box36653_7_gram37 : Tree 11 := .split 4 0x5320321031808150 0 8 (70943010843551) box36653_7_gram38 box36653_7_gram39
private theorem box36653_7_gram37_checked : box36653_7_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram37_run box36653_7_gram37_left_eq box36653_7_gram37_right_eq box36653_7_gram38_checked box36653_7_gram39_checked

def box36653_7_gram35 : Tree 11 := .split 0 0x0 0 5 (70943010843551) box36653_7_gram36 box36653_7_gram37
private theorem box36653_7_gram35_checked : box36653_7_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram35_run box36653_7_gram35_left_eq box36653_7_gram35_right_eq box36653_7_gram36_checked box36653_7_gram37_checked

def box36653_7_gram33 : Tree 11 := .split 2 0x31202150 0 8 (45600282120599) box36653_7_gram34 box36653_7_gram35
private theorem box36653_7_gram33_checked : box36653_7_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram33_run box36653_7_gram33_left_eq box36653_7_gram33_right_eq box36653_7_gram34_checked box36653_7_gram35_checked

def box36653_7_gram29 : Tree 11 := .split 1 0x53a8 0 5 (45600282120599) box36653_7_gram30 box36653_7_gram33
private theorem box36653_7_gram29_checked : box36653_7_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram29_run box36653_7_gram29_left_eq box36653_7_gram29_right_eq box36653_7_gram30_checked box36653_7_gram33_checked

private def box36653_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram28_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_7_gram40_run0 : Option (Grid 11) := box36653_7_gram40_run0Rows.map Grid.ofRows
private theorem box36653_7_gram40_run0_eq : (box36653_7_gram28_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_7_gram40_run0 := by decide +kernel

private theorem box36653_7_gram40_run : box36653_7_gram28_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_7_gram40_run0 :=
  box36653_7_gram40_run0_eq

private def box36653_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram40_run0 0 0 0 5 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram40_left : Option (Grid 11) := box36653_7_gram40_leftRows.map Grid.ofRows
private theorem box36653_7_gram40_left_eq : splitChild? row36653Orientation.signs box36653_7_gram40_run0 0 0 0 5 (45600282120599) false = box36653_7_gram40_left := by decide +kernel

private def box36653_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram40_run0 0 0 0 5 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram40_right : Option (Grid 11) := box36653_7_gram40_rightRows.map Grid.ofRows
private theorem box36653_7_gram40_right_eq : splitChild? row36653Orientation.signs box36653_7_gram40_run0 0 0 0 5 (45600282120599) true = box36653_7_gram40_right := by decide +kernel

private def box36653_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram40_left.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520a28560536582a1526032a251502182502150652053203210a28560856582a152a2515021825021503120a15250212150))).map Grid.toRows)
private def box36653_7_gram41_run0 : Option (Grid 11) := box36653_7_gram41_run0Rows.map Grid.ofRows
private theorem box36653_7_gram41_run0_eq : (box36653_7_gram40_left.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520a28560536582a1526032a251502182502150652053203210a28560856582a152a2515021825021503120a15250212150)) = box36653_7_gram41_run0 := by decide +kernel

private def box36653_7_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram41_run0.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520a28560536582a1526032a251502182502150652053203210a28560856582a152))).map Grid.toRows)
private def box36653_7_gram41_run8 : Option (Grid 11) := box36653_7_gram41_run8Rows.map Grid.ofRows
private theorem box36653_7_gram41_run8_eq : (box36653_7_gram41_run0.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520a28560536582a1526032a251502182502150652053203210a28560856582a152)) = box36653_7_gram41_run8 := by decide +kernel

private def box36653_7_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram41_run8.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520a28560536582a1526032a25150218250))).map Grid.toRows)
private def box36653_7_gram41_run16 : Option (Grid 11) := box36653_7_gram41_run16Rows.map Grid.ofRows
private theorem box36653_7_gram41_run16_eq : (box36653_7_gram41_run8.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520a28560536582a1526032a25150218250)) = box36653_7_gram41_run16 := by decide +kernel

private def box36653_7_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram41_run16.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520))).map Grid.toRows)
private def box36653_7_gram41_run24 : Option (Grid 11) := box36653_7_gram41_run24Rows.map Grid.ofRows
private theorem box36653_7_gram41_run24_eq : (box36653_7_gram41_run16.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520)) = box36653_7_gram41_run24 := by decide +kernel

private def box36653_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram41_run24.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053))).map Grid.toRows)
private def box36653_7_gram41_run32 : Option (Grid 11) := box36653_7_gram41_run32Rows.map Grid.ofRows
private theorem box36653_7_gram41_run32_eq : (box36653_7_gram41_run24.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053)) = box36653_7_gram41_run32 := by decide +kernel

private def box36653_7_gram41_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram41_run32.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a152))).map Grid.toRows)
private def box36653_7_gram41_run40 : Option (Grid 11) := box36653_7_gram41_run40Rows.map Grid.ofRows
private theorem box36653_7_gram41_run40_eq : (box36653_7_gram41_run32.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a152)) = box36653_7_gram41_run40 := by decide +kernel

private def box36653_7_gram41_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram41_run40.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a051))).map Grid.toRows)
private def box36653_7_gram41_run48 : Option (Grid 11) := box36653_7_gram41_run48Rows.map Grid.ofRows
private theorem box36653_7_gram41_run48_eq : (box36653_7_gram41_run40.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a051)) = box36653_7_gram41_run48 := by decide +kernel

private def box36653_7_gram41_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram41_run48.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065))).map Grid.toRows)
private def box36653_7_gram41_run56 : Option (Grid 11) := box36653_7_gram41_run56Rows.map Grid.ofRows
private theorem box36653_7_gram41_run56_eq : (box36653_7_gram41_run48.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065)) = box36653_7_gram41_run56 := by decide +kernel

private def box36653_7_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram41_run56.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a083))).map Grid.toRows)
private def box36653_7_gram41_run64 : Option (Grid 11) := box36653_7_gram41_run64Rows.map Grid.ofRows
private theorem box36653_7_gram41_run64_eq : (box36653_7_gram41_run56.bind (run row36653Orientation.signs 8 0x5041403154a043a031a03180a450a3504350a15081505410a083)) = box36653_7_gram41_run64 := by decide +kernel

private def box36653_7_gram41_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram41_run64.bind (run row36653Orientation.signs 5 0x5041403154a043a031a0))).map Grid.toRows)
private def box36653_7_gram41_run72 : Option (Grid 11) := box36653_7_gram41_run72Rows.map Grid.ofRows
private theorem box36653_7_gram41_run72_eq : (box36653_7_gram41_run64.bind (run row36653Orientation.signs 5 0x5041403154a043a031a0)) = box36653_7_gram41_run72 := by decide +kernel

private theorem box36653_7_gram41_run : box36653_7_gram40_left.bind (run row36653Orientation.signs 77 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520a28560536582a1526032a251502182502150652053203210a28560856582a152a2515021825021503120a15250212150) = box36653_7_gram41_run72 :=
  run_from_eq row36653Orientation.signs 8 69 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520a28560536582a1526032a251502182502150652053203210a28560856582a152a2515021825021503120a15250212150 box36653_7_gram41_run0_eq (run_from_eq row36653Orientation.signs 8 61 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520a28560536582a1526032a251502182502150652053203210a28560856582a152 box36653_7_gram41_run8_eq (run_from_eq row36653Orientation.signs 8 53 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520a28560536582a1526032a25150218250 box36653_7_gram41_run16_eq (run_from_eq row36653Orientation.signs 8 45 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520 box36653_7_gram41_run24_eq (run_from_eq row36653Orientation.signs 8 37 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053 box36653_7_gram41_run32_eq (run_from_eq row36653Orientation.signs 8 29 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a152 box36653_7_gram41_run40_eq (run_from_eq row36653Orientation.signs 8 21 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a051 box36653_7_gram41_run48_eq (run_from_eq row36653Orientation.signs 8 13 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065 box36653_7_gram41_run56_eq (run_from_eq row36653Orientation.signs 8 5 0x5041403154a043a031a03180a450a3504350a15081505410a083 box36653_7_gram41_run64_eq (box36653_7_gram41_run72_eq)))))))))

def box36653_7_gram41 : Tree 11 := .close 77 0x5041403154a043a031a03180a450a3504350a15081505410a08354a140a1a361a0514051a15061208065a0836053a152603254a1a361a251a0515360326065206120312080656053a1526032a2515360326065205320a2856053a1526032a25150213260825021506520a28560536582a1526032a251502182502150652053203210a28560856582a152a2515021825021503120a15250212150
private theorem box36653_7_gram41_checked : box36653_7_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram41_run (by decide +kernel)

private theorem box36653_7_gram42_run : box36653_7_gram40_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram40_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram40_right

private def box36653_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram40_right 0 0 0 8 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram42_left : Option (Grid 11) := box36653_7_gram42_leftRows.map Grid.ofRows
private theorem box36653_7_gram42_left_eq : splitChild? row36653Orientation.signs box36653_7_gram40_right 0 0 0 8 (45600282120599) false = box36653_7_gram42_left := by decide +kernel

private def box36653_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram40_right 0 0 0 8 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram42_right : Option (Grid 11) := box36653_7_gram42_rightRows.map Grid.ofRows
private theorem box36653_7_gram42_right_eq : splitChild? row36653Orientation.signs box36653_7_gram40_right 0 0 0 8 (45600282120599) true = box36653_7_gram42_right := by decide +kernel

private def box36653_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram42_left.bind (run row36653Orientation.signs 8 0x408660854085806554a16451658054808560652061206085a154653260324051548053103210408131808150))).map Grid.toRows)
private def box36653_7_gram43_run0 : Option (Grid 11) := box36653_7_gram43_run0Rows.map Grid.ofRows
private theorem box36653_7_gram43_run0_eq : (box36653_7_gram42_left.bind (run row36653Orientation.signs 8 0x408660854085806554a16451658054808560652061206085a154653260324051548053103210408131808150)) = box36653_7_gram43_run0 := by decide +kernel

private def box36653_7_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram43_run0.bind (run row36653Orientation.signs 8 0x408660854085806554a16451658054808560652061206085a1546532))).map Grid.toRows)
private def box36653_7_gram43_run8 : Option (Grid 11) := box36653_7_gram43_run8Rows.map Grid.ofRows
private theorem box36653_7_gram43_run8_eq : (box36653_7_gram43_run0.bind (run row36653Orientation.signs 8 0x408660854085806554a16451658054808560652061206085a1546532)) = box36653_7_gram43_run8 := by decide +kernel

private def box36653_7_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram43_run8.bind (run row36653Orientation.signs 6 0x408660854085806554a16451))).map Grid.toRows)
private def box36653_7_gram43_run16 : Option (Grid 11) := box36653_7_gram43_run16Rows.map Grid.ofRows
private theorem box36653_7_gram43_run16_eq : (box36653_7_gram43_run8.bind (run row36653Orientation.signs 6 0x408660854085806554a16451)) = box36653_7_gram43_run16 := by decide +kernel

private theorem box36653_7_gram43_run : box36653_7_gram42_left.bind (run row36653Orientation.signs 22 0x408660854085806554a16451658054808560652061206085a154653260324051548053103210408131808150) = box36653_7_gram43_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x408660854085806554a16451658054808560652061206085a154653260324051548053103210408131808150 box36653_7_gram43_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x408660854085806554a16451658054808560652061206085a1546532 box36653_7_gram43_run8_eq (box36653_7_gram43_run16_eq))

def box36653_7_gram43 : Tree 11 := .close 22 0x408660854085806554a16451658054808560652061206085a154653260324051548053103210408131808150
private theorem box36653_7_gram43_checked : box36653_7_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram43_run (by decide +kernel)

private def box36653_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram42_right.bind (run row36653Orientation.signs 8 0xa05454a1a451405154a0a450a08354a1a340a154a054a083405154804380a0524051548040515480))).map Grid.toRows)
private def box36653_7_gram44_run0 : Option (Grid 11) := box36653_7_gram44_run0Rows.map Grid.ofRows
private theorem box36653_7_gram44_run0_eq : (box36653_7_gram42_right.bind (run row36653Orientation.signs 8 0xa05454a1a451405154a0a450a08354a1a340a154a054a083405154804380a0524051548040515480)) = box36653_7_gram44_run0 := by decide +kernel

private def box36653_7_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram44_run0.bind (run row36653Orientation.signs 8 0xa05454a1a451405154a0a450a08354a1a340a154a054a083))).map Grid.toRows)
private def box36653_7_gram44_run8 : Option (Grid 11) := box36653_7_gram44_run8Rows.map Grid.ofRows
private theorem box36653_7_gram44_run8_eq : (box36653_7_gram44_run0.bind (run row36653Orientation.signs 8 0xa05454a1a451405154a0a450a08354a1a340a154a054a083)) = box36653_7_gram44_run8 := by decide +kernel

private def box36653_7_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram44_run8.bind (run row36653Orientation.signs 4 0xa05454a1a4514051))).map Grid.toRows)
private def box36653_7_gram44_run16 : Option (Grid 11) := box36653_7_gram44_run16Rows.map Grid.ofRows
private theorem box36653_7_gram44_run16_eq : (box36653_7_gram44_run8.bind (run row36653Orientation.signs 4 0xa05454a1a4514051)) = box36653_7_gram44_run16 := by decide +kernel

private theorem box36653_7_gram44_run : box36653_7_gram42_right.bind (run row36653Orientation.signs 20 0xa05454a1a451405154a0a450a08354a1a340a154a054a083405154804380a0524051548040515480) = box36653_7_gram44_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0xa05454a1a451405154a0a450a08354a1a340a154a054a083405154804380a0524051548040515480 box36653_7_gram44_run0_eq (run_from_eq row36653Orientation.signs 8 4 0xa05454a1a451405154a0a450a08354a1a340a154a054a083 box36653_7_gram44_run8_eq (box36653_7_gram44_run16_eq))

def box36653_7_gram44 : Tree 11 := .close 20 0xa05454a1a451405154a0a450a08354a1a340a154a054a083405154804380a0524051548040515480
private theorem box36653_7_gram44_checked : box36653_7_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram44_run (by decide +kernel)

def box36653_7_gram42 : Tree 11 := .split 0 0x0 0 8 (45600282120599) box36653_7_gram43 box36653_7_gram44
private theorem box36653_7_gram42_checked : box36653_7_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram42_run box36653_7_gram42_left_eq box36653_7_gram42_right_eq box36653_7_gram43_checked box36653_7_gram44_checked

def box36653_7_gram40 : Tree 11 := .split 2 0x53a8a285 0 5 (45600282120599) box36653_7_gram41 box36653_7_gram42
private theorem box36653_7_gram40_checked : box36653_7_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram40_run box36653_7_gram40_left_eq box36653_7_gram40_right_eq box36653_7_gram41_checked box36653_7_gram42_checked

def box36653_7_gram28 : Tree 11 := .split 0 0x0 5 8 (-45600282120600) box36653_7_gram29 box36653_7_gram40
private theorem box36653_7_gram28_checked : box36653_7_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram28_run box36653_7_gram28_left_eq box36653_7_gram28_right_eq box36653_7_gram29_checked box36653_7_gram40_checked

def box36653_7_gram2 : Tree 11 := .split 0 0x0 5 8 (-96285739566505) box36653_7_gram3 box36653_7_gram28
theorem box36653_7_gram2_checked : box36653_7_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram2_run box36653_7_gram2_left_eq box36653_7_gram2_right_eq box36653_7_gram3_checked box36653_7_gram28_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
