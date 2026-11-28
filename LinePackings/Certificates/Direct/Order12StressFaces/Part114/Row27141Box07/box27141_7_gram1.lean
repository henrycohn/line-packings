module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box07.Bounds

/-! # Gram checks for row 27141 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram0_left.bind (run row27141Orientation.signs 2 0xa1656351))).map Grid.toRows)
private def box27141_7_gram1_run0 : Option (Grid 12) := box27141_7_gram1_run0Rows.map Grid.ofRows
private theorem box27141_7_gram1_run0_eq : (box27141_7_gram0_left.bind (run row27141Orientation.signs 2 0xa1656351)) = box27141_7_gram1_run0 := by decide +kernel

private theorem box27141_7_gram1_run : box27141_7_gram0_left.bind (run row27141Orientation.signs 2 0xa1656351) = box27141_7_gram1_run0 :=
  box27141_7_gram1_run0_eq

private def box27141_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram1_run0 0 0 4 6 (-79000368170364) false).map Grid.toRows)
private def box27141_7_gram1_left : Option (Grid 12) := box27141_7_gram1_leftRows.map Grid.ofRows
private theorem box27141_7_gram1_left_eq : splitChild? row27141Orientation.signs box27141_7_gram1_run0 0 0 4 6 (-79000368170364) false = box27141_7_gram1_left := by decide +kernel

private def box27141_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram1_run0 0 0 4 6 (-79000368170364) true).map Grid.toRows)
private def box27141_7_gram1_right : Option (Grid 12) := box27141_7_gram1_rightRows.map Grid.ofRows
private theorem box27141_7_gram1_right_eq : splitChild? row27141Orientation.signs box27141_7_gram1_run0 0 0 4 6 (-79000368170364) true = box27141_7_gram1_right := by decide +kernel

private def box27141_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram1_left.bind (run row27141Orientation.signs 5 0x64a993a463a4a694a964))).map Grid.toRows)
private def box27141_7_gram2_run0 : Option (Grid 12) := box27141_7_gram2_run0Rows.map Grid.ofRows
private theorem box27141_7_gram2_run0_eq : (box27141_7_gram1_left.bind (run row27141Orientation.signs 5 0x64a993a463a4a694a964)) = box27141_7_gram2_run0 := by decide +kernel

private theorem box27141_7_gram2_run : box27141_7_gram1_left.bind (run row27141Orientation.signs 5 0x64a993a463a4a694a964) = box27141_7_gram2_run0 :=
  box27141_7_gram2_run0_eq

private def box27141_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram2_run0 0 0 1 6 (70838004121503) false).map Grid.toRows)
private def box27141_7_gram2_left : Option (Grid 12) := box27141_7_gram2_leftRows.map Grid.ofRows
private theorem box27141_7_gram2_left_eq : splitChild? row27141Orientation.signs box27141_7_gram2_run0 0 0 1 6 (70838004121503) false = box27141_7_gram2_left := by decide +kernel

private def box27141_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram2_run0 0 0 1 6 (70838004121503) true).map Grid.toRows)
private def box27141_7_gram2_right : Option (Grid 12) := box27141_7_gram2_rightRows.map Grid.ofRows
private theorem box27141_7_gram2_right_eq : splitChild? row27141Orientation.signs box27141_7_gram2_run0 0 0 1 6 (70838004121503) true = box27141_7_gram2_right := by decide +kernel

private def box27141_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_7_gram3_run0 : Option (Grid 12) := box27141_7_gram3_run0Rows.map Grid.ofRows
private theorem box27141_7_gram3_run0_eq : (box27141_7_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_7_gram3_run0 := by decide +kernel

private theorem box27141_7_gram3_run : box27141_7_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_7_gram3_run0 :=
  box27141_7_gram3_run0_eq

def box27141_7_gram3 : Tree 12 := .close 2 0xa694a961
private theorem box27141_7_gram3_checked : box27141_7_gram3.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram3_run (by decide +kernel)

private def box27141_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram2_right.bind (run row27141Orientation.signs 1 0x60a4))).map Grid.toRows)
private def box27141_7_gram4_run0 : Option (Grid 12) := box27141_7_gram4_run0Rows.map Grid.ofRows
private theorem box27141_7_gram4_run0_eq : (box27141_7_gram2_right.bind (run row27141Orientation.signs 1 0x60a4)) = box27141_7_gram4_run0 := by decide +kernel

private theorem box27141_7_gram4_run : box27141_7_gram2_right.bind (run row27141Orientation.signs 1 0x60a4) = box27141_7_gram4_run0 :=
  box27141_7_gram4_run0_eq

private def box27141_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram4_run0 0 0 4 6 (-106141509348113) false).map Grid.toRows)
private def box27141_7_gram4_left : Option (Grid 12) := box27141_7_gram4_leftRows.map Grid.ofRows
private theorem box27141_7_gram4_left_eq : splitChild? row27141Orientation.signs box27141_7_gram4_run0 0 0 4 6 (-106141509348113) false = box27141_7_gram4_left := by decide +kernel

private def box27141_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram4_run0 0 0 4 6 (-106141509348113) true).map Grid.toRows)
private def box27141_7_gram4_right : Option (Grid 12) := box27141_7_gram4_rightRows.map Grid.ofRows
private theorem box27141_7_gram4_right_eq : splitChild? row27141Orientation.signs box27141_7_gram4_run0 0 0 4 6 (-106141509348113) true = box27141_7_gram4_right := by decide +kernel

private def box27141_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram4_left.bind (run row27141Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27141_7_gram5_run0 : Option (Grid 12) := box27141_7_gram5_run0Rows.map Grid.ofRows
private theorem box27141_7_gram5_run0_eq : (box27141_7_gram4_left.bind (run row27141Orientation.signs 1 0xa694)) = box27141_7_gram5_run0 := by decide +kernel

private theorem box27141_7_gram5_run : box27141_7_gram4_left.bind (run row27141Orientation.signs 1 0xa694) = box27141_7_gram5_run0 :=
  box27141_7_gram5_run0_eq

def box27141_7_gram5 : Tree 12 := .close 1 0xa694
private theorem box27141_7_gram5_checked : box27141_7_gram5.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram5_run (by decide +kernel)

private def box27141_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram4_right.bind (run row27141Orientation.signs 15 0x869484308091609490646094a1639843904363949364849393a46394a964))).map Grid.toRows)
private def box27141_7_gram6_run0 : Option (Grid 12) := box27141_7_gram6_run0Rows.map Grid.ofRows
private theorem box27141_7_gram6_run0_eq : (box27141_7_gram4_right.bind (run row27141Orientation.signs 15 0x869484308091609490646094a1639843904363949364849393a46394a964)) = box27141_7_gram6_run0 := by decide +kernel

private theorem box27141_7_gram6_run : box27141_7_gram4_right.bind (run row27141Orientation.signs 15 0x869484308091609490646094a1639843904363949364849393a46394a964) = box27141_7_gram6_run0 :=
  box27141_7_gram6_run0_eq

private def box27141_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram6_run0 0 0 1 6 (93488898500248) false).map Grid.toRows)
private def box27141_7_gram6_left : Option (Grid 12) := box27141_7_gram6_leftRows.map Grid.ofRows
private theorem box27141_7_gram6_left_eq : splitChild? row27141Orientation.signs box27141_7_gram6_run0 0 0 1 6 (93488898500248) false = box27141_7_gram6_left := by decide +kernel

private def box27141_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram6_run0 0 0 1 6 (93488898500248) true).map Grid.toRows)
private def box27141_7_gram6_right : Option (Grid 12) := box27141_7_gram6_rightRows.map Grid.ofRows
private theorem box27141_7_gram6_right_eq : splitChild? row27141Orientation.signs box27141_7_gram6_run0 0 0 1 6 (93488898500248) true = box27141_7_gram6_right := by decide +kernel

private def box27141_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram6_left.bind (run row27141Orientation.signs 3 0xa964a691a961))).map Grid.toRows)
private def box27141_7_gram7_run0 : Option (Grid 12) := box27141_7_gram7_run0Rows.map Grid.ofRows
private theorem box27141_7_gram7_run0_eq : (box27141_7_gram6_left.bind (run row27141Orientation.signs 3 0xa964a691a961)) = box27141_7_gram7_run0 := by decide +kernel

private theorem box27141_7_gram7_run : box27141_7_gram6_left.bind (run row27141Orientation.signs 3 0xa964a691a961) = box27141_7_gram7_run0 :=
  box27141_7_gram7_run0_eq

def box27141_7_gram7 : Tree 12 := .close 3 0xa964a691a961
private theorem box27141_7_gram7_checked : box27141_7_gram7.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram7_run (by decide +kernel)

private def box27141_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram6_right.bind (run row27141Orientation.signs 14 0x6094906460a2a287a062a8618261a28786948463a861826186312160))).map Grid.toRows)
private def box27141_7_gram8_run0 : Option (Grid 12) := box27141_7_gram8_run0Rows.map Grid.ofRows
private theorem box27141_7_gram8_run0_eq : (box27141_7_gram6_right.bind (run row27141Orientation.signs 14 0x6094906460a2a287a062a8618261a28786948463a861826186312160)) = box27141_7_gram8_run0 := by decide +kernel

private theorem box27141_7_gram8_run : box27141_7_gram6_right.bind (run row27141Orientation.signs 14 0x6094906460a2a287a062a8618261a28786948463a861826186312160) = box27141_7_gram8_run0 :=
  box27141_7_gram8_run0_eq

def box27141_7_gram8 : Tree 12 := .close 14 0x6094906460a2a287a062a8618261a28786948463a861826186312160
private theorem box27141_7_gram8_checked : box27141_7_gram8.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27141_7_gram8_run (by decide +kernel)

def box27141_7_gram6 : Tree 12 := .split 15 0x869484308091609490646094a1639843904363949364849393a46394a964 1 6 (93488898500248) box27141_7_gram7 box27141_7_gram8
private theorem box27141_7_gram6_checked : box27141_7_gram6.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram6_run box27141_7_gram6_left_eq box27141_7_gram6_right_eq box27141_7_gram7_checked box27141_7_gram8_checked

def box27141_7_gram4 : Tree 12 := .split 1 0x60a4 4 6 (-106141509348113) box27141_7_gram5 box27141_7_gram6
private theorem box27141_7_gram4_checked : box27141_7_gram4.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram4_run box27141_7_gram4_left_eq box27141_7_gram4_right_eq box27141_7_gram5_checked box27141_7_gram6_checked

def box27141_7_gram2 : Tree 12 := .split 5 0x64a993a463a4a694a964 1 6 (70838004121503) box27141_7_gram3 box27141_7_gram4
private theorem box27141_7_gram2_checked : box27141_7_gram2.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27141_7_gram2_run box27141_7_gram2_left_eq box27141_7_gram2_right_eq box27141_7_gram3_checked box27141_7_gram4_checked

private theorem box27141_7_gram9_run : box27141_7_gram1_right.bind (run row27141Orientation.signs 0 0x0) = box27141_7_gram1_right :=
  run_from_zero row27141Orientation.signs 0 box27141_7_gram1_right

private def box27141_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram1_right 0 0 1 6 (70838004121503) false).map Grid.toRows)
private def box27141_7_gram9_left : Option (Grid 12) := box27141_7_gram9_leftRows.map Grid.ofRows
private theorem box27141_7_gram9_left_eq : splitChild? row27141Orientation.signs box27141_7_gram1_right 0 0 1 6 (70838004121503) false = box27141_7_gram9_left := by decide +kernel

private def box27141_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram1_right 0 0 1 6 (70838004121503) true).map Grid.toRows)
private def box27141_7_gram9_right : Option (Grid 12) := box27141_7_gram9_rightRows.map Grid.ofRows
private theorem box27141_7_gram9_right_eq : splitChild? row27141Orientation.signs box27141_7_gram1_right 0 0 1 6 (70838004121503) true = box27141_7_gram9_right := by decide +kernel

private def box27141_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram9_left.bind (run row27141Orientation.signs 6 0xb1a5b165a165a164b691ba61))).map Grid.toRows)
private def box27141_7_gram10_run0 : Option (Grid 12) := box27141_7_gram10_run0Rows.map Grid.ofRows
private theorem box27141_7_gram10_run0_eq : (box27141_7_gram9_left.bind (run row27141Orientation.signs 6 0xb1a5b165a165a164b691ba61)) = box27141_7_gram10_run0 := by decide +kernel

private theorem box27141_7_gram10_run : box27141_7_gram9_left.bind (run row27141Orientation.signs 6 0xb1a5b165a165a164b691ba61) = box27141_7_gram10_run0 :=
  box27141_7_gram10_run0_eq

def box27141_7_gram10 : Tree 12 := .close 6 0xb1a5b165a165a164b691ba61
private theorem box27141_7_gram10_checked : box27141_7_gram10.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram10_run (by decide +kernel)

private theorem box27141_7_gram11_run : box27141_7_gram9_right.bind (run row27141Orientation.signs 0 0x0) = box27141_7_gram9_right :=
  run_from_zero row27141Orientation.signs 0 box27141_7_gram9_right

private def box27141_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram9_right 0 0 4 6 (-50073484821572) false).map Grid.toRows)
private def box27141_7_gram11_left : Option (Grid 12) := box27141_7_gram11_leftRows.map Grid.ofRows
private theorem box27141_7_gram11_left_eq : splitChild? row27141Orientation.signs box27141_7_gram9_right 0 0 4 6 (-50073484821572) false = box27141_7_gram11_left := by decide +kernel

private def box27141_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram9_right 0 0 4 6 (-50073484821572) true).map Grid.toRows)
private def box27141_7_gram11_right : Option (Grid 12) := box27141_7_gram11_rightRows.map Grid.ofRows
private theorem box27141_7_gram11_right_eq : splitChild? row27141Orientation.signs box27141_7_gram9_right 0 0 4 6 (-50073484821572) true = box27141_7_gram11_right := by decide +kernel

private def box27141_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram11_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964))).map Grid.toRows)
private def box27141_7_gram12_run0 : Option (Grid 12) := box27141_7_gram12_run0Rows.map Grid.ofRows
private theorem box27141_7_gram12_run0_eq : (box27141_7_gram11_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964)) = box27141_7_gram12_run0 := by decide +kernel

private theorem box27141_7_gram12_run : box27141_7_gram11_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964) = box27141_7_gram12_run0 :=
  box27141_7_gram12_run0_eq

private def box27141_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram12_run0 0 0 1 6 (93488898500248) false).map Grid.toRows)
private def box27141_7_gram12_left : Option (Grid 12) := box27141_7_gram12_leftRows.map Grid.ofRows
private theorem box27141_7_gram12_left_eq : splitChild? row27141Orientation.signs box27141_7_gram12_run0 0 0 1 6 (93488898500248) false = box27141_7_gram12_left := by decide +kernel

private def box27141_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram12_run0 0 0 1 6 (93488898500248) true).map Grid.toRows)
private def box27141_7_gram12_right : Option (Grid 12) := box27141_7_gram12_rightRows.map Grid.ofRows
private theorem box27141_7_gram12_right_eq : splitChild? row27141Orientation.signs box27141_7_gram12_run0 0 0 1 6 (93488898500248) true = box27141_7_gram12_right := by decide +kernel

private def box27141_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram12_left.bind (run row27141Orientation.signs 1 0x6341))).map Grid.toRows)
private def box27141_7_gram13_run0 : Option (Grid 12) := box27141_7_gram13_run0Rows.map Grid.ofRows
private theorem box27141_7_gram13_run0_eq : (box27141_7_gram12_left.bind (run row27141Orientation.signs 1 0x6341)) = box27141_7_gram13_run0 := by decide +kernel

private theorem box27141_7_gram13_run : box27141_7_gram12_left.bind (run row27141Orientation.signs 1 0x6341) = box27141_7_gram13_run0 :=
  box27141_7_gram13_run0_eq

def box27141_7_gram13 : Tree 12 := .close 1 0x6341
private theorem box27141_7_gram13_checked : box27141_7_gram13.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram13_run (by decide +kernel)

private theorem box27141_7_gram14_run : box27141_7_gram12_right.bind (run row27141Orientation.signs 0 0x0) = box27141_7_gram12_right :=
  run_from_zero row27141Orientation.signs 0 box27141_7_gram12_right

private def box27141_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram12_right 0 0 4 6 (-64536926495968) false).map Grid.toRows)
private def box27141_7_gram14_left : Option (Grid 12) := box27141_7_gram14_leftRows.map Grid.ofRows
private theorem box27141_7_gram14_left_eq : splitChild? row27141Orientation.signs box27141_7_gram12_right 0 0 4 6 (-64536926495968) false = box27141_7_gram14_left := by decide +kernel

private def box27141_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram12_right 0 0 4 6 (-64536926495968) true).map Grid.toRows)
private def box27141_7_gram14_right : Option (Grid 12) := box27141_7_gram14_rightRows.map Grid.ofRows
private theorem box27141_7_gram14_right_eq : splitChild? row27141Orientation.signs box27141_7_gram12_right 0 0 4 6 (-64536926495968) true = box27141_7_gram14_right := by decide +kernel

private def box27141_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram14_left.bind (run row27141Orientation.signs 32 0xb8648463b6918691b681b481986186416431b49086408430b165b065869480949064b6548463546386536143604353615061634184a963a490a486946394a964))).map Grid.toRows)
private def box27141_7_gram15_run0 : Option (Grid 12) := box27141_7_gram15_run0Rows.map Grid.ofRows
private theorem box27141_7_gram15_run0_eq : (box27141_7_gram14_left.bind (run row27141Orientation.signs 32 0xb8648463b6918691b681b481986186416431b49086408430b165b065869480949064b6548463546386536143604353615061634184a963a490a486946394a964)) = box27141_7_gram15_run0 := by decide +kernel

private theorem box27141_7_gram15_run : box27141_7_gram14_left.bind (run row27141Orientation.signs 32 0xb8648463b6918691b681b481986186416431b49086408430b165b065869480949064b6548463546386536143604353615061634184a963a490a486946394a964) = box27141_7_gram15_run0 :=
  box27141_7_gram15_run0_eq

def box27141_7_gram15 : Tree 12 := .close 32 0xb8648463b6918691b681b481986186416431b49086408430b165b065869480949064b6548463546386536143604353615061634184a963a490a486946394a964
private theorem box27141_7_gram15_checked : box27141_7_gram15.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box27141_7_gram15_run (by decide +kernel)

private def box27141_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram14_right.bind (run row27141Orientation.signs 6 0xa094a964a064906460436041))).map Grid.toRows)
private def box27141_7_gram16_run0 : Option (Grid 12) := box27141_7_gram16_run0Rows.map Grid.ofRows
private theorem box27141_7_gram16_run0_eq : (box27141_7_gram14_right.bind (run row27141Orientation.signs 6 0xa094a964a064906460436041)) = box27141_7_gram16_run0 := by decide +kernel

private theorem box27141_7_gram16_run : box27141_7_gram14_right.bind (run row27141Orientation.signs 6 0xa094a964a064906460436041) = box27141_7_gram16_run0 :=
  box27141_7_gram16_run0_eq

def box27141_7_gram16 : Tree 12 := .close 6 0xa094a964a064906460436041
private theorem box27141_7_gram16_checked : box27141_7_gram16.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27141_7_gram16_run (by decide +kernel)

def box27141_7_gram14 : Tree 12 := .split 0 0x0 4 6 (-64536926495968) box27141_7_gram15 box27141_7_gram16
private theorem box27141_7_gram14_checked : box27141_7_gram14.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram14_run box27141_7_gram14_left_eq box27141_7_gram14_right_eq box27141_7_gram15_checked box27141_7_gram16_checked

def box27141_7_gram12 : Tree 12 := .split 4 0x639493a463a4a964 1 6 (93488898500248) box27141_7_gram13 box27141_7_gram14
private theorem box27141_7_gram12_checked : box27141_7_gram12.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box27141_7_gram12_run box27141_7_gram12_left_eq box27141_7_gram12_right_eq box27141_7_gram13_checked box27141_7_gram14_checked

private def box27141_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_gram11_right.bind (run row27141Orientation.signs 20 0xb460b640b41060b4b064b0a3b08380616041863186b9b3a56043b6a1b4a163a1ba61ba41a041a164))).map Grid.toRows)
private def box27141_7_gram17_run0 : Option (Grid 12) := box27141_7_gram17_run0Rows.map Grid.ofRows
private theorem box27141_7_gram17_run0_eq : (box27141_7_gram11_right.bind (run row27141Orientation.signs 20 0xb460b640b41060b4b064b0a3b08380616041863186b9b3a56043b6a1b4a163a1ba61ba41a041a164)) = box27141_7_gram17_run0 := by decide +kernel

private theorem box27141_7_gram17_run : box27141_7_gram11_right.bind (run row27141Orientation.signs 20 0xb460b640b41060b4b064b0a3b08380616041863186b9b3a56043b6a1b4a163a1ba61ba41a041a164) = box27141_7_gram17_run0 :=
  box27141_7_gram17_run0_eq

def box27141_7_gram17 : Tree 12 := .close 20 0xb460b640b41060b4b064b0a3b08380616041863186b9b3a56043b6a1b4a163a1ba61ba41a041a164
private theorem box27141_7_gram17_checked : box27141_7_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box27141_7_gram17_run (by decide +kernel)

def box27141_7_gram11 : Tree 12 := .split 0 0x0 4 6 (-50073484821572) box27141_7_gram12 box27141_7_gram17
private theorem box27141_7_gram11_checked : box27141_7_gram11.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram11_run box27141_7_gram11_left_eq box27141_7_gram11_right_eq box27141_7_gram12_checked box27141_7_gram17_checked

def box27141_7_gram9 : Tree 12 := .split 0 0x0 1 6 (70838004121503) box27141_7_gram10 box27141_7_gram11
private theorem box27141_7_gram9_checked : box27141_7_gram9.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_7_gram9_run box27141_7_gram9_left_eq box27141_7_gram9_right_eq box27141_7_gram10_checked box27141_7_gram11_checked

def box27141_7_gram1 : Tree 12 := .split 2 0xa1656351 4 6 (-79000368170364) box27141_7_gram2 box27141_7_gram9
theorem box27141_7_gram1_checked : box27141_7_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_7_gram1_run box27141_7_gram1_left_eq box27141_7_gram1_right_eq box27141_7_gram2_checked box27141_7_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
