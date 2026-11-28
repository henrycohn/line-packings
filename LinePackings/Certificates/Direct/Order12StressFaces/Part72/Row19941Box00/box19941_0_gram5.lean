module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.Bounds

/-! # Gram checks for row 19941 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram4_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_0_gram5_run0 : Option (Grid 12) := box19941_0_gram5_run0Rows.map Grid.ofRows
private theorem box19941_0_gram5_run0_eq : (box19941_0_gram4_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_0_gram5_run0 := by decide +kernel

private theorem box19941_0_gram5_run : box19941_0_gram4_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_0_gram5_run0 :=
  box19941_0_gram5_run0_eq

private def box19941_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram5_run0 0 0 4 11 (61200558828427) false).map Grid.toRows)
private def box19941_0_gram5_left : Option (Grid 12) := box19941_0_gram5_leftRows.map Grid.ofRows
private theorem box19941_0_gram5_left_eq : splitChild? row19941Orientation.signs box19941_0_gram5_run0 0 0 4 11 (61200558828427) false = box19941_0_gram5_left := by decide +kernel

private def box19941_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram5_run0 0 0 4 11 (61200558828427) true).map Grid.toRows)
private def box19941_0_gram5_right : Option (Grid 12) := box19941_0_gram5_rightRows.map Grid.ofRows
private theorem box19941_0_gram5_right_eq : splitChild? row19941Orientation.signs box19941_0_gram5_run0 0 0 4 11 (61200558828427) true = box19941_0_gram5_right := by decide +kernel

private def box19941_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_0_gram6_run0 : Option (Grid 12) := box19941_0_gram6_run0Rows.map Grid.ofRows
private theorem box19941_0_gram6_run0_eq : (box19941_0_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_0_gram6_run0 := by decide +kernel

private theorem box19941_0_gram6_run : box19941_0_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_0_gram6_run0 :=
  box19941_0_gram6_run0_eq

private def box19941_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram6_run0 0 0 1 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram6_left : Option (Grid 12) := box19941_0_gram6_leftRows.map Grid.ofRows
private theorem box19941_0_gram6_left_eq : splitChild? row19941Orientation.signs box19941_0_gram6_run0 0 0 1 11 (37405218451168) false = box19941_0_gram6_left := by decide +kernel

private def box19941_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram6_run0 0 0 1 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram6_right : Option (Grid 12) := box19941_0_gram6_rightRows.map Grid.ofRows
private theorem box19941_0_gram6_right_eq : splitChild? row19941Orientation.signs box19941_0_gram6_run0 0 0 1 11 (37405218451168) true = box19941_0_gram6_right := by decide +kernel

private def box19941_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram6_left.bind (run row19941Orientation.signs 6 0x705175bab652a5b1b251b731))).map Grid.toRows)
private def box19941_0_gram7_run0 : Option (Grid 12) := box19941_0_gram7_run0Rows.map Grid.ofRows
private theorem box19941_0_gram7_run0_eq : (box19941_0_gram6_left.bind (run row19941Orientation.signs 6 0x705175bab652a5b1b251b731)) = box19941_0_gram7_run0 := by decide +kernel

private theorem box19941_0_gram7_run : box19941_0_gram6_left.bind (run row19941Orientation.signs 6 0x705175bab652a5b1b251b731) = box19941_0_gram7_run0 :=
  box19941_0_gram7_run0_eq

private def box19941_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram7_run0 0 0 3 11 (-180177260714722) false).map Grid.toRows)
private def box19941_0_gram7_left : Option (Grid 12) := box19941_0_gram7_leftRows.map Grid.ofRows
private theorem box19941_0_gram7_left_eq : splitChild? row19941Orientation.signs box19941_0_gram7_run0 0 0 3 11 (-180177260714722) false = box19941_0_gram7_left := by decide +kernel

private def box19941_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram7_run0 0 0 3 11 (-180177260714722) true).map Grid.toRows)
private def box19941_0_gram7_right : Option (Grid 12) := box19941_0_gram7_rightRows.map Grid.ofRows
private theorem box19941_0_gram7_right_eq : splitChild? row19941Orientation.signs box19941_0_gram7_run0 0 0 3 11 (-180177260714722) true = box19941_0_gram7_right := by decide +kernel

private def box19941_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram7_left.bind (run row19941Orientation.signs 12 0x10535362632150212130321061b4215364b153b1b671b731))).map Grid.toRows)
private def box19941_0_gram8_run0 : Option (Grid 12) := box19941_0_gram8_run0Rows.map Grid.ofRows
private theorem box19941_0_gram8_run0_eq : (box19941_0_gram7_left.bind (run row19941Orientation.signs 12 0x10535362632150212130321061b4215364b153b1b671b731)) = box19941_0_gram8_run0 := by decide +kernel

private theorem box19941_0_gram8_run : box19941_0_gram7_left.bind (run row19941Orientation.signs 12 0x10535362632150212130321061b4215364b153b1b671b731) = box19941_0_gram8_run0 :=
  box19941_0_gram8_run0_eq

def box19941_0_gram8 : Tree 12 := .close 12 0x10535362632150212130321061b4215364b153b1b671b731
private theorem box19941_0_gram8_checked : box19941_0_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram8_run (by decide +kernel)

private def box19941_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram7_right.bind (run row19941Orientation.signs 3 0x8173b07387b3))).map Grid.toRows)
private def box19941_0_gram9_run0 : Option (Grid 12) := box19941_0_gram9_run0Rows.map Grid.ofRows
private theorem box19941_0_gram9_run0_eq : (box19941_0_gram7_right.bind (run row19941Orientation.signs 3 0x8173b07387b3)) = box19941_0_gram9_run0 := by decide +kernel

private theorem box19941_0_gram9_run : box19941_0_gram7_right.bind (run row19941Orientation.signs 3 0x8173b07387b3) = box19941_0_gram9_run0 :=
  box19941_0_gram9_run0_eq

private def box19941_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram9_run0 0 0 4 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram9_left : Option (Grid 12) := box19941_0_gram9_leftRows.map Grid.ofRows
private theorem box19941_0_gram9_left_eq : splitChild? row19941Orientation.signs box19941_0_gram9_run0 0 0 4 11 (37405218451168) false = box19941_0_gram9_left := by decide +kernel

private def box19941_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram9_run0 0 0 4 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram9_right : Option (Grid 12) := box19941_0_gram9_rightRows.map Grid.ofRows
private theorem box19941_0_gram9_right_eq : splitChild? row19941Orientation.signs box19941_0_gram9_run0 0 0 4 11 (37405218451168) true = box19941_0_gram9_right := by decide +kernel

private def box19941_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram9_left.bind (run row19941Orientation.signs 1 0x40b1))).map Grid.toRows)
private def box19941_0_gram10_run0 : Option (Grid 12) := box19941_0_gram10_run0Rows.map Grid.ofRows
private theorem box19941_0_gram10_run0_eq : (box19941_0_gram9_left.bind (run row19941Orientation.signs 1 0x40b1)) = box19941_0_gram10_run0 := by decide +kernel

private theorem box19941_0_gram10_run : box19941_0_gram9_left.bind (run row19941Orientation.signs 1 0x40b1) = box19941_0_gram10_run0 :=
  box19941_0_gram10_run0_eq

private def box19941_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram10_run0 0 0 3 11 (-168279590526093) false).map Grid.toRows)
private def box19941_0_gram10_left : Option (Grid 12) := box19941_0_gram10_leftRows.map Grid.ofRows
private theorem box19941_0_gram10_left_eq : splitChild? row19941Orientation.signs box19941_0_gram10_run0 0 0 3 11 (-168279590526093) false = box19941_0_gram10_left := by decide +kernel

private def box19941_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram10_run0 0 0 3 11 (-168279590526093) true).map Grid.toRows)
private def box19941_0_gram10_right : Option (Grid 12) := box19941_0_gram10_rightRows.map Grid.ofRows
private theorem box19941_0_gram10_right_eq : splitChild? row19941Orientation.signs box19941_0_gram10_run0 0 0 3 11 (-168279590526093) true = box19941_0_gram10_right := by decide +kernel

private def box19941_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram10_left.bind (run row19941Orientation.signs 19 0x8496869464b1b671867184b0612061b460b487b381b3b073215364b153b170b1b671b731b031))).map Grid.toRows)
private def box19941_0_gram11_run0 : Option (Grid 12) := box19941_0_gram11_run0Rows.map Grid.ofRows
private theorem box19941_0_gram11_run0_eq : (box19941_0_gram10_left.bind (run row19941Orientation.signs 19 0x8496869464b1b671867184b0612061b460b487b381b3b073215364b153b170b1b671b731b031)) = box19941_0_gram11_run0 := by decide +kernel

private theorem box19941_0_gram11_run : box19941_0_gram10_left.bind (run row19941Orientation.signs 19 0x8496869464b1b671867184b0612061b460b487b381b3b073215364b153b170b1b671b731b031) = box19941_0_gram11_run0 :=
  box19941_0_gram11_run0_eq

def box19941_0_gram11 : Tree 12 := .close 19 0x8496869464b1b671867184b0612061b460b487b381b3b073215364b153b170b1b671b731b031
private theorem box19941_0_gram11_checked : box19941_0_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram11_run (by decide +kernel)

private theorem box19941_0_gram12_run : box19941_0_gram10_right.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram10_right :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram10_right

private def box19941_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram10_right 0 0 1 11 (25507548262539) false).map Grid.toRows)
private def box19941_0_gram12_left : Option (Grid 12) := box19941_0_gram12_leftRows.map Grid.ofRows
private theorem box19941_0_gram12_left_eq : splitChild? row19941Orientation.signs box19941_0_gram10_right 0 0 1 11 (25507548262539) false = box19941_0_gram12_left := by decide +kernel

private def box19941_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram10_right 0 0 1 11 (25507548262539) true).map Grid.toRows)
private def box19941_0_gram12_right : Option (Grid 12) := box19941_0_gram12_rightRows.map Grid.ofRows
private theorem box19941_0_gram12_right_eq : splitChild? row19941Orientation.signs box19941_0_gram10_right 0 0 1 11 (25507548262539) true = box19941_0_gram12_right := by decide +kernel

private def box19941_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram12_left.bind (run row19941Orientation.signs 11 0x64988496869486b084b064b0b65240b1b671b251b031))).map Grid.toRows)
private def box19941_0_gram13_run0 : Option (Grid 12) := box19941_0_gram13_run0Rows.map Grid.ofRows
private theorem box19941_0_gram13_run0_eq : (box19941_0_gram12_left.bind (run row19941Orientation.signs 11 0x64988496869486b084b064b0b65240b1b671b251b031)) = box19941_0_gram13_run0 := by decide +kernel

private theorem box19941_0_gram13_run : box19941_0_gram12_left.bind (run row19941Orientation.signs 11 0x64988496869486b084b064b0b65240b1b671b251b031) = box19941_0_gram13_run0 :=
  box19941_0_gram13_run0_eq

def box19941_0_gram13 : Tree 12 := .close 11 0x64988496869486b084b064b0b65240b1b671b251b031
private theorem box19941_0_gram13_checked : box19941_0_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram13_run (by decide +kernel)

private def box19941_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram12_right.bind (run row19941Orientation.signs 20 0x64988496869464b1867184b0612061b460b487b381b3b073215364b153b170b140b1b671b731b031))).map Grid.toRows)
private def box19941_0_gram14_run0 : Option (Grid 12) := box19941_0_gram14_run0Rows.map Grid.ofRows
private theorem box19941_0_gram14_run0_eq : (box19941_0_gram12_right.bind (run row19941Orientation.signs 20 0x64988496869464b1867184b0612061b460b487b381b3b073215364b153b170b140b1b671b731b031)) = box19941_0_gram14_run0 := by decide +kernel

private theorem box19941_0_gram14_run : box19941_0_gram12_right.bind (run row19941Orientation.signs 20 0x64988496869464b1867184b0612061b460b487b381b3b073215364b153b170b140b1b671b731b031) = box19941_0_gram14_run0 :=
  box19941_0_gram14_run0_eq

def box19941_0_gram14 : Tree 12 := .close 20 0x64988496869464b1867184b0612061b460b487b381b3b073215364b153b170b140b1b671b731b031
private theorem box19941_0_gram14_checked : box19941_0_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram14_run (by decide +kernel)

def box19941_0_gram12 : Tree 12 := .split 0 0x0 1 11 (25507548262539) box19941_0_gram13 box19941_0_gram14
private theorem box19941_0_gram12_checked : box19941_0_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram12_run box19941_0_gram12_left_eq box19941_0_gram12_right_eq box19941_0_gram13_checked box19941_0_gram14_checked

def box19941_0_gram10 : Tree 12 := .split 1 0x40b1 3 11 (-168279590526093) box19941_0_gram11 box19941_0_gram12
private theorem box19941_0_gram10_checked : box19941_0_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram10_run box19941_0_gram10_left_eq box19941_0_gram10_right_eq box19941_0_gram11_checked box19941_0_gram12_checked

private def box19941_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram9_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1))).map Grid.toRows)
private def box19941_0_gram15_run0 : Option (Grid 12) := box19941_0_gram15_run0Rows.map Grid.ofRows
private theorem box19941_0_gram15_run0_eq : (box19941_0_gram9_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1)) = box19941_0_gram15_run0 := by decide +kernel

private theorem box19941_0_gram15_run : box19941_0_gram9_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1) = box19941_0_gram15_run0 :=
  box19941_0_gram15_run0_eq

def box19941_0_gram15 : Tree 12 := .close 4 0x71baa1b4b7a474b1
private theorem box19941_0_gram15_checked : box19941_0_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram15_run (by decide +kernel)

def box19941_0_gram9 : Tree 12 := .split 3 0x8173b07387b3 4 11 (37405218451168) box19941_0_gram10 box19941_0_gram15
private theorem box19941_0_gram9_checked : box19941_0_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram9_run box19941_0_gram9_left_eq box19941_0_gram9_right_eq box19941_0_gram10_checked box19941_0_gram15_checked

def box19941_0_gram7 : Tree 12 := .split 6 0x705175bab652a5b1b251b731 3 11 (-180177260714722) box19941_0_gram8 box19941_0_gram9
private theorem box19941_0_gram7_checked : box19941_0_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram7_run box19941_0_gram7_left_eq box19941_0_gram7_right_eq box19941_0_gram8_checked box19941_0_gram9_checked

private def box19941_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram6_right.bind (run row19941Orientation.signs 29 0xb67161b4b6714371612061b460b471838173b07370b17081b67161b487b381b3b07364b17081b34187b381b3b65274b143b1b671b251b731b031))).map Grid.toRows)
private def box19941_0_gram16_run0 : Option (Grid 12) := box19941_0_gram16_run0Rows.map Grid.ofRows
private theorem box19941_0_gram16_run0_eq : (box19941_0_gram6_right.bind (run row19941Orientation.signs 29 0xb67161b4b6714371612061b460b471838173b07370b17081b67161b487b381b3b07364b17081b34187b381b3b65274b143b1b671b251b731b031)) = box19941_0_gram16_run0 := by decide +kernel

private theorem box19941_0_gram16_run : box19941_0_gram6_right.bind (run row19941Orientation.signs 29 0xb67161b4b6714371612061b460b471838173b07370b17081b67161b487b381b3b07364b17081b34187b381b3b65274b143b1b671b251b731b031) = box19941_0_gram16_run0 :=
  box19941_0_gram16_run0_eq

private def box19941_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram16_run0 0 0 4 11 (37405218451168) false).map Grid.toRows)
private def box19941_0_gram16_left : Option (Grid 12) := box19941_0_gram16_leftRows.map Grid.ofRows
private theorem box19941_0_gram16_left_eq : splitChild? row19941Orientation.signs box19941_0_gram16_run0 0 0 4 11 (37405218451168) false = box19941_0_gram16_left := by decide +kernel

private def box19941_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram16_run0 0 0 4 11 (37405218451168) true).map Grid.toRows)
private def box19941_0_gram16_right : Option (Grid 12) := box19941_0_gram16_rightRows.map Grid.ofRows
private theorem box19941_0_gram16_right_eq : splitChild? row19941Orientation.signs box19941_0_gram16_run0 0 0 4 11 (37405218451168) true = box19941_0_gram16_right := by decide +kernel

private def box19941_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram16_left.bind (run row19941Orientation.signs 27 0x8496869464b1b671867184b061206498849661b460b48694718364b140b1b671867184b0612061b460b487b381b3b07364b140b1b341))).map Grid.toRows)
private def box19941_0_gram17_run0 : Option (Grid 12) := box19941_0_gram17_run0Rows.map Grid.ofRows
private theorem box19941_0_gram17_run0_eq : (box19941_0_gram16_left.bind (run row19941Orientation.signs 27 0x8496869464b1b671867184b061206498849661b460b48694718364b140b1b671867184b0612061b460b487b381b3b07364b140b1b341)) = box19941_0_gram17_run0 := by decide +kernel

private theorem box19941_0_gram17_run : box19941_0_gram16_left.bind (run row19941Orientation.signs 27 0x8496869464b1b671867184b061206498849661b460b48694718364b140b1b671867184b0612061b460b487b381b3b07364b140b1b341) = box19941_0_gram17_run0 :=
  box19941_0_gram17_run0_eq

def box19941_0_gram17 : Tree 12 := .close 27 0x8496869464b1b671867184b061206498849661b460b48694718364b140b1b671867184b0612061b460b487b381b3b07364b140b1b341
private theorem box19941_0_gram17_checked : box19941_0_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram17_run (by decide +kernel)

private def box19941_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram16_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_0_gram18_run0 : Option (Grid 12) := box19941_0_gram18_run0Rows.map Grid.ofRows
private theorem box19941_0_gram18_run0_eq : (box19941_0_gram16_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_0_gram18_run0 := by decide +kernel

private theorem box19941_0_gram18_run : box19941_0_gram16_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_0_gram18_run0 :=
  box19941_0_gram18_run0_eq

def box19941_0_gram18 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_0_gram18_checked : box19941_0_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram18_run (by decide +kernel)

def box19941_0_gram16 : Tree 12 := .split 29 0xb67161b4b6714371612061b460b471838173b07370b17081b67161b487b381b3b07364b17081b34187b381b3b65274b143b1b671b251b731b031 4 11 (37405218451168) box19941_0_gram17 box19941_0_gram18
private theorem box19941_0_gram16_checked : box19941_0_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram16_run box19941_0_gram16_left_eq box19941_0_gram16_right_eq box19941_0_gram17_checked box19941_0_gram18_checked

def box19941_0_gram6 : Tree 12 := .split 1 0xa1b4 1 11 (37405218451168) box19941_0_gram7 box19941_0_gram16
private theorem box19941_0_gram6_checked : box19941_0_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram6_run box19941_0_gram6_left_eq box19941_0_gram6_right_eq box19941_0_gram7_checked box19941_0_gram16_checked

private def box19941_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram5_right.bind (run row19941Orientation.signs 5 0xb47174ba71bab1a7a1b4))).map Grid.toRows)
private def box19941_0_gram19_run0 : Option (Grid 12) := box19941_0_gram19_run0Rows.map Grid.ofRows
private theorem box19941_0_gram19_run0_eq : (box19941_0_gram5_right.bind (run row19941Orientation.signs 5 0xb47174ba71bab1a7a1b4)) = box19941_0_gram19_run0 := by decide +kernel

private theorem box19941_0_gram19_run : box19941_0_gram5_right.bind (run row19941Orientation.signs 5 0xb47174ba71bab1a7a1b4) = box19941_0_gram19_run0 :=
  box19941_0_gram19_run0_eq

def box19941_0_gram19 : Tree 12 := .close 5 0xb47174ba71bab1a7a1b4
private theorem box19941_0_gram19_checked : box19941_0_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram19_run (by decide +kernel)

def box19941_0_gram5 : Tree 12 := .split 1 0xb731 4 11 (61200558828427) box19941_0_gram6 box19941_0_gram19
theorem box19941_0_gram5_checked : box19941_0_gram5.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram5_run box19941_0_gram5_left_eq box19941_0_gram5_right_eq box19941_0_gram6_checked box19941_0_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
