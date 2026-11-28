module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.Bounds

/-! # Gram checks for row 19941 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_1_gram4_run : box19941_1_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram3_left

private def box19941_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram3_left 0 0 3 11 (-156654255211450) false).map Grid.toRows)
private def box19941_1_gram4_left : Option (Grid 12) := box19941_1_gram4_leftRows.map Grid.ofRows
private theorem box19941_1_gram4_left_eq : splitChild? row19941Orientation.signs box19941_1_gram3_left 0 0 3 11 (-156654255211450) false = box19941_1_gram4_left := by decide +kernel

private def box19941_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram3_left 0 0 3 11 (-156654255211450) true).map Grid.toRows)
private def box19941_1_gram4_right : Option (Grid 12) := box19941_1_gram4_rightRows.map Grid.ofRows
private theorem box19941_1_gram4_right_eq : splitChild? row19941Orientation.signs box19941_1_gram3_left 0 0 3 11 (-156654255211450) true = box19941_1_gram4_right := by decide +kernel

private def box19941_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram4_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_1_gram5_run0 : Option (Grid 12) := box19941_1_gram5_run0Rows.map Grid.ofRows
private theorem box19941_1_gram5_run0_eq : (box19941_1_gram4_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_1_gram5_run0 := by decide +kernel

private theorem box19941_1_gram5_run : box19941_1_gram4_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_1_gram5_run0 :=
  box19941_1_gram5_run0_eq

private def box19941_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram5_run0 0 0 4 11 (61648127543458) false).map Grid.toRows)
private def box19941_1_gram5_left : Option (Grid 12) := box19941_1_gram5_leftRows.map Grid.ofRows
private theorem box19941_1_gram5_left_eq : splitChild? row19941Orientation.signs box19941_1_gram5_run0 0 0 4 11 (61648127543458) false = box19941_1_gram5_left := by decide +kernel

private def box19941_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram5_run0 0 0 4 11 (61648127543458) true).map Grid.toRows)
private def box19941_1_gram5_right : Option (Grid 12) := box19941_1_gram5_rightRows.map Grid.ofRows
private theorem box19941_1_gram5_right_eq : splitChild? row19941Orientation.signs box19941_1_gram5_run0 0 0 4 11 (61648127543458) true = box19941_1_gram5_right := by decide +kernel

private def box19941_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_1_gram6_run0 : Option (Grid 12) := box19941_1_gram6_run0Rows.map Grid.ofRows
private theorem box19941_1_gram6_run0_eq : (box19941_1_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_1_gram6_run0 := by decide +kernel

private theorem box19941_1_gram6_run : box19941_1_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_1_gram6_run0 :=
  box19941_1_gram6_run0_eq

private def box19941_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram6_run0 0 0 1 11 (37896595626460) false).map Grid.toRows)
private def box19941_1_gram6_left : Option (Grid 12) := box19941_1_gram6_leftRows.map Grid.ofRows
private theorem box19941_1_gram6_left_eq : splitChild? row19941Orientation.signs box19941_1_gram6_run0 0 0 1 11 (37896595626460) false = box19941_1_gram6_left := by decide +kernel

private def box19941_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram6_run0 0 0 1 11 (37896595626460) true).map Grid.toRows)
private def box19941_1_gram6_right : Option (Grid 12) := box19941_1_gram6_rightRows.map Grid.ofRows
private theorem box19941_1_gram6_right_eq : splitChild? row19941Orientation.signs box19941_1_gram6_run0 0 0 1 11 (37896595626460) true = box19941_1_gram6_right := by decide +kernel

private def box19941_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram6_left.bind (run row19941Orientation.signs 8 0x705175bab652b052a5b1b251b731b031))).map Grid.toRows)
private def box19941_1_gram7_run0 : Option (Grid 12) := box19941_1_gram7_run0Rows.map Grid.ofRows
private theorem box19941_1_gram7_run0_eq : (box19941_1_gram6_left.bind (run row19941Orientation.signs 8 0x705175bab652b052a5b1b251b731b031)) = box19941_1_gram7_run0 := by decide +kernel

private theorem box19941_1_gram7_run : box19941_1_gram6_left.bind (run row19941Orientation.signs 8 0x705175bab652b052a5b1b251b731b031) = box19941_1_gram7_run0 :=
  box19941_1_gram7_run0_eq

private def box19941_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram7_run0 0 0 3 11 (-180405787128448) false).map Grid.toRows)
private def box19941_1_gram7_left : Option (Grid 12) := box19941_1_gram7_leftRows.map Grid.ofRows
private theorem box19941_1_gram7_left_eq : splitChild? row19941Orientation.signs box19941_1_gram7_run0 0 0 3 11 (-180405787128448) false = box19941_1_gram7_left := by decide +kernel

private def box19941_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram7_run0 0 0 3 11 (-180405787128448) true).map Grid.toRows)
private def box19941_1_gram7_right : Option (Grid 12) := box19941_1_gram7_rightRows.map Grid.ofRows
private theorem box19941_1_gram7_right_eq : splitChild? row19941Orientation.signs box19941_1_gram7_run0 0 0 3 11 (-180405787128448) true = box19941_1_gram7_right := by decide +kernel

private def box19941_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram7_left.bind (run row19941Orientation.signs 15 0x6152653263b1b67121306120321061b460b4215364b153b140b1b671b731))).map Grid.toRows)
private def box19941_1_gram8_run0 : Option (Grid 12) := box19941_1_gram8_run0Rows.map Grid.ofRows
private theorem box19941_1_gram8_run0_eq : (box19941_1_gram7_left.bind (run row19941Orientation.signs 15 0x6152653263b1b67121306120321061b460b4215364b153b140b1b671b731)) = box19941_1_gram8_run0 := by decide +kernel

private theorem box19941_1_gram8_run : box19941_1_gram7_left.bind (run row19941Orientation.signs 15 0x6152653263b1b67121306120321061b460b4215364b153b140b1b671b731) = box19941_1_gram8_run0 :=
  box19941_1_gram8_run0_eq

def box19941_1_gram8 : Tree 12 := .close 15 0x6152653263b1b67121306120321061b460b4215364b153b140b1b671b731
private theorem box19941_1_gram8_checked : box19941_1_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram8_run (by decide +kernel)

private def box19941_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram7_right.bind (run row19941Orientation.signs 5 0x8173b07370b187b3b073))).map Grid.toRows)
private def box19941_1_gram9_run0 : Option (Grid 12) := box19941_1_gram9_run0Rows.map Grid.ofRows
private theorem box19941_1_gram9_run0_eq : (box19941_1_gram7_right.bind (run row19941Orientation.signs 5 0x8173b07370b187b3b073)) = box19941_1_gram9_run0 := by decide +kernel

private theorem box19941_1_gram9_run : box19941_1_gram7_right.bind (run row19941Orientation.signs 5 0x8173b07370b187b3b073) = box19941_1_gram9_run0 :=
  box19941_1_gram9_run0_eq

private def box19941_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram9_run0 0 0 4 11 (37896595626460) false).map Grid.toRows)
private def box19941_1_gram9_left : Option (Grid 12) := box19941_1_gram9_leftRows.map Grid.ofRows
private theorem box19941_1_gram9_left_eq : splitChild? row19941Orientation.signs box19941_1_gram9_run0 0 0 4 11 (37896595626460) false = box19941_1_gram9_left := by decide +kernel

private def box19941_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram9_run0 0 0 4 11 (37896595626460) true).map Grid.toRows)
private def box19941_1_gram9_right : Option (Grid 12) := box19941_1_gram9_rightRows.map Grid.ofRows
private theorem box19941_1_gram9_right_eq : splitChild? row19941Orientation.signs box19941_1_gram9_run0 0 0 4 11 (37896595626460) true = box19941_1_gram9_right := by decide +kernel

private def box19941_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram9_left.bind (run row19941Orientation.signs 4 0x612060b4b67140b1))).map Grid.toRows)
private def box19941_1_gram10_run0 : Option (Grid 12) := box19941_1_gram10_run0Rows.map Grid.ofRows
private theorem box19941_1_gram10_run0_eq : (box19941_1_gram9_left.bind (run row19941Orientation.signs 4 0x612060b4b67140b1)) = box19941_1_gram10_run0 := by decide +kernel

private theorem box19941_1_gram10_run : box19941_1_gram9_left.bind (run row19941Orientation.signs 4 0x612060b4b67140b1) = box19941_1_gram10_run0 :=
  box19941_1_gram10_run0_eq

private def box19941_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram10_run0 0 0 1 11 (26020829667961) false).map Grid.toRows)
private def box19941_1_gram10_left : Option (Grid 12) := box19941_1_gram10_leftRows.map Grid.ofRows
private theorem box19941_1_gram10_left_eq : splitChild? row19941Orientation.signs box19941_1_gram10_run0 0 0 1 11 (26020829667961) false = box19941_1_gram10_left := by decide +kernel

private def box19941_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram10_run0 0 0 1 11 (26020829667961) true).map Grid.toRows)
private def box19941_1_gram10_right : Option (Grid 12) := box19941_1_gram10_rightRows.map Grid.ofRows
private theorem box19941_1_gram10_right_eq : splitChild? row19941Orientation.signs box19941_1_gram10_run0 0 0 1 11 (26020829667961) true = box19941_1_gram10_right := by decide +kernel

private def box19941_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram10_left.bind (run row19941Orientation.signs 32 0xb1646152653263b1b6402130321064988496869464b1b67186b084b061b4b65261526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_1_gram11_run0 : Option (Grid 12) := box19941_1_gram11_run0Rows.map Grid.ofRows
private theorem box19941_1_gram11_run0_eq : (box19941_1_gram10_left.bind (run row19941Orientation.signs 32 0xb1646152653263b1b6402130321064988496869464b1b67186b084b061b4b65261526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b031)) = box19941_1_gram11_run0 := by decide +kernel

private def box19941_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram11_run0.bind (run row19941Orientation.signs 7 0xb1646152653263b1b64021303210))).map Grid.toRows)
private def box19941_1_gram11_run32 : Option (Grid 12) := box19941_1_gram11_run32Rows.map Grid.ofRows
private theorem box19941_1_gram11_run32_eq : (box19941_1_gram11_run0.bind (run row19941Orientation.signs 7 0xb1646152653263b1b64021303210)) = box19941_1_gram11_run32 := by decide +kernel

private theorem box19941_1_gram11_run : box19941_1_gram10_left.bind (run row19941Orientation.signs 39 0xb1646152653263b1b6402130321064988496869464b1b67186b084b061b4b65261526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b031) = box19941_1_gram11_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0xb1646152653263b1b6402130321064988496869464b1b67186b084b061b4b65261526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b031 box19941_1_gram11_run0_eq (box19941_1_gram11_run32_eq)

def box19941_1_gram11 : Tree 12 := .close 39 0xb1646152653263b1b6402130321064988496869464b1b67186b084b061b4b65261526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b031
private theorem box19941_1_gram11_checked : box19941_1_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram11_run (by decide +kernel)

private def box19941_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram10_right.bind (run row19941Orientation.signs 32 0x8094906260529231903150212130321093b860b49184b9642153b65264b140b1b671b25184b021306120321061b460b481b3b073215364b153b170b140b1b671b731b031))).map Grid.toRows)
private def box19941_1_gram12_run0 : Option (Grid 12) := box19941_1_gram12_run0Rows.map Grid.ofRows
private theorem box19941_1_gram12_run0_eq : (box19941_1_gram10_right.bind (run row19941Orientation.signs 32 0x8094906260529231903150212130321093b860b49184b9642153b65264b140b1b671b25184b021306120321061b460b481b3b073215364b153b170b140b1b671b731b031)) = box19941_1_gram12_run0 := by decide +kernel

private def box19941_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram12_run0.bind (run row19941Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box19941_1_gram12_run32 : Option (Grid 12) := box19941_1_gram12_run32Rows.map Grid.ofRows
private theorem box19941_1_gram12_run32_eq : (box19941_1_gram12_run0.bind (run row19941Orientation.signs 2 0x80949062)) = box19941_1_gram12_run32 := by decide +kernel

private theorem box19941_1_gram12_run : box19941_1_gram10_right.bind (run row19941Orientation.signs 34 0x8094906260529231903150212130321093b860b49184b9642153b65264b140b1b671b25184b021306120321061b460b481b3b073215364b153b170b140b1b671b731b031) = box19941_1_gram12_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x8094906260529231903150212130321093b860b49184b9642153b65264b140b1b671b25184b021306120321061b460b481b3b073215364b153b170b140b1b671b731b031 box19941_1_gram12_run0_eq (box19941_1_gram12_run32_eq)

def box19941_1_gram12 : Tree 12 := .close 34 0x8094906260529231903150212130321093b860b49184b9642153b65264b140b1b671b25184b021306120321061b460b481b3b073215364b153b170b140b1b671b731b031
private theorem box19941_1_gram12_checked : box19941_1_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram12_run (by decide +kernel)

def box19941_1_gram10 : Tree 12 := .split 4 0x612060b4b67140b1 1 11 (26020829667961) box19941_1_gram11 box19941_1_gram12
private theorem box19941_1_gram10_checked : box19941_1_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram10_run box19941_1_gram10_left_eq box19941_1_gram10_right_eq box19941_1_gram11_checked box19941_1_gram12_checked

private def box19941_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram9_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1))).map Grid.toRows)
private def box19941_1_gram13_run0 : Option (Grid 12) := box19941_1_gram13_run0Rows.map Grid.ofRows
private theorem box19941_1_gram13_run0_eq : (box19941_1_gram9_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1)) = box19941_1_gram13_run0 := by decide +kernel

private theorem box19941_1_gram13_run : box19941_1_gram9_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1) = box19941_1_gram13_run0 :=
  box19941_1_gram13_run0_eq

def box19941_1_gram13 : Tree 12 := .close 4 0x71baa1b4b7a474b1
private theorem box19941_1_gram13_checked : box19941_1_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram13_run (by decide +kernel)

def box19941_1_gram9 : Tree 12 := .split 5 0x8173b07370b187b3b073 4 11 (37896595626460) box19941_1_gram10 box19941_1_gram13
private theorem box19941_1_gram9_checked : box19941_1_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram9_run box19941_1_gram9_left_eq box19941_1_gram9_right_eq box19941_1_gram10_checked box19941_1_gram13_checked

def box19941_1_gram7 : Tree 12 := .split 8 0x705175bab652b052a5b1b251b731b031 3 11 (-180405787128448) box19941_1_gram8 box19941_1_gram9
private theorem box19941_1_gram7_checked : box19941_1_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram7_run box19941_1_gram7_left_eq box19941_1_gram7_right_eq box19941_1_gram8_checked box19941_1_gram9_checked

private def box19941_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram6_right.bind (run row19941Orientation.signs 30 0xb67161b464b1b67161b4b6714371612061b460b471838173b07364b17081b67161b487b381b3817364b1b34187b3b65274b143b1b671b251b731b031))).map Grid.toRows)
private def box19941_1_gram14_run0 : Option (Grid 12) := box19941_1_gram14_run0Rows.map Grid.ofRows
private theorem box19941_1_gram14_run0_eq : (box19941_1_gram6_right.bind (run row19941Orientation.signs 30 0xb67161b464b1b67161b4b6714371612061b460b471838173b07364b17081b67161b487b381b3817364b1b34187b3b65274b143b1b671b251b731b031)) = box19941_1_gram14_run0 := by decide +kernel

private theorem box19941_1_gram14_run : box19941_1_gram6_right.bind (run row19941Orientation.signs 30 0xb67161b464b1b67161b4b6714371612061b460b471838173b07364b17081b67161b487b381b3817364b1b34187b3b65274b143b1b671b251b731b031) = box19941_1_gram14_run0 :=
  box19941_1_gram14_run0_eq

private def box19941_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram14_run0 0 0 4 11 (37896595626460) false).map Grid.toRows)
private def box19941_1_gram14_left : Option (Grid 12) := box19941_1_gram14_leftRows.map Grid.ofRows
private theorem box19941_1_gram14_left_eq : splitChild? row19941Orientation.signs box19941_1_gram14_run0 0 0 4 11 (37896595626460) false = box19941_1_gram14_left := by decide +kernel

private def box19941_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram14_run0 0 0 4 11 (37896595626460) true).map Grid.toRows)
private def box19941_1_gram14_right : Option (Grid 12) := box19941_1_gram14_rightRows.map Grid.ofRows
private theorem box19941_1_gram14_right_eq : splitChild? row19941Orientation.signs box19941_1_gram14_run0 0 0 4 11 (37896595626460) true = box19941_1_gram14_right := by decide +kernel

private def box19941_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram14_left.bind (run row19941Orientation.signs 29 0x8496869464b1b671867184b061206498849661b460b4869471838173605264b150b140b1b671867184b0612061b460b487b381b3b07340b1b341))).map Grid.toRows)
private def box19941_1_gram15_run0 : Option (Grid 12) := box19941_1_gram15_run0Rows.map Grid.ofRows
private theorem box19941_1_gram15_run0_eq : (box19941_1_gram14_left.bind (run row19941Orientation.signs 29 0x8496869464b1b671867184b061206498849661b460b4869471838173605264b150b140b1b671867184b0612061b460b487b381b3b07340b1b341)) = box19941_1_gram15_run0 := by decide +kernel

private theorem box19941_1_gram15_run : box19941_1_gram14_left.bind (run row19941Orientation.signs 29 0x8496869464b1b671867184b061206498849661b460b4869471838173605264b150b140b1b671867184b0612061b460b487b381b3b07340b1b341) = box19941_1_gram15_run0 :=
  box19941_1_gram15_run0_eq

def box19941_1_gram15 : Tree 12 := .close 29 0x8496869464b1b671867184b061206498849661b460b4869471838173605264b150b140b1b671867184b0612061b460b487b381b3b07340b1b341
private theorem box19941_1_gram15_checked : box19941_1_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram15_run (by decide +kernel)

private def box19941_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram14_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_1_gram16_run0 : Option (Grid 12) := box19941_1_gram16_run0Rows.map Grid.ofRows
private theorem box19941_1_gram16_run0_eq : (box19941_1_gram14_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_1_gram16_run0 := by decide +kernel

private theorem box19941_1_gram16_run : box19941_1_gram14_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_1_gram16_run0 :=
  box19941_1_gram16_run0_eq

def box19941_1_gram16 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_1_gram16_checked : box19941_1_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram16_run (by decide +kernel)

def box19941_1_gram14 : Tree 12 := .split 30 0xb67161b464b1b67161b4b6714371612061b460b471838173b07364b17081b67161b487b381b3817364b1b34187b3b65274b143b1b671b251b731b031 4 11 (37896595626460) box19941_1_gram15 box19941_1_gram16
private theorem box19941_1_gram14_checked : box19941_1_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram14_run box19941_1_gram14_left_eq box19941_1_gram14_right_eq box19941_1_gram15_checked box19941_1_gram16_checked

def box19941_1_gram6 : Tree 12 := .split 1 0xa1b4 1 11 (37896595626460) box19941_1_gram7 box19941_1_gram14
private theorem box19941_1_gram6_checked : box19941_1_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram6_run box19941_1_gram6_left_eq box19941_1_gram6_right_eq box19941_1_gram7_checked box19941_1_gram14_checked

private def box19941_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram5_right.bind (run row19941Orientation.signs 5 0xb47174ba71bab1a7a1b4))).map Grid.toRows)
private def box19941_1_gram17_run0 : Option (Grid 12) := box19941_1_gram17_run0Rows.map Grid.ofRows
private theorem box19941_1_gram17_run0_eq : (box19941_1_gram5_right.bind (run row19941Orientation.signs 5 0xb47174ba71bab1a7a1b4)) = box19941_1_gram17_run0 := by decide +kernel

private theorem box19941_1_gram17_run : box19941_1_gram5_right.bind (run row19941Orientation.signs 5 0xb47174ba71bab1a7a1b4) = box19941_1_gram17_run0 :=
  box19941_1_gram17_run0_eq

def box19941_1_gram17 : Tree 12 := .close 5 0xb47174ba71bab1a7a1b4
private theorem box19941_1_gram17_checked : box19941_1_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram17_run (by decide +kernel)

def box19941_1_gram5 : Tree 12 := .split 1 0xb731 4 11 (61648127543458) box19941_1_gram6 box19941_1_gram17
private theorem box19941_1_gram5_checked : box19941_1_gram5.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram5_run box19941_1_gram5_left_eq box19941_1_gram5_right_eq box19941_1_gram6_checked box19941_1_gram17_checked

private theorem box19941_1_gram18_run : box19941_1_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram4_right

private def box19941_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram4_right 0 0 4 11 (61648127543458) false).map Grid.toRows)
private def box19941_1_gram18_left : Option (Grid 12) := box19941_1_gram18_leftRows.map Grid.ofRows
private theorem box19941_1_gram18_left_eq : splitChild? row19941Orientation.signs box19941_1_gram4_right 0 0 4 11 (61648127543458) false = box19941_1_gram18_left := by decide +kernel

private def box19941_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram4_right 0 0 4 11 (61648127543458) true).map Grid.toRows)
private def box19941_1_gram18_right : Option (Grid 12) := box19941_1_gram18_rightRows.map Grid.ofRows
private theorem box19941_1_gram18_right_eq : splitChild? row19941Orientation.signs box19941_1_gram4_right 0 0 4 11 (61648127543458) true = box19941_1_gram18_right := by decide +kernel

private theorem box19941_1_gram19_run : box19941_1_gram18_left.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram18_left :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram18_left

private def box19941_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram18_left 0 0 1 11 (37896595626460) false).map Grid.toRows)
private def box19941_1_gram19_left : Option (Grid 12) := box19941_1_gram19_leftRows.map Grid.ofRows
private theorem box19941_1_gram19_left_eq : splitChild? row19941Orientation.signs box19941_1_gram18_left 0 0 1 11 (37896595626460) false = box19941_1_gram19_left := by decide +kernel

private def box19941_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram18_left 0 0 1 11 (37896595626460) true).map Grid.toRows)
private def box19941_1_gram19_right : Option (Grid 12) := box19941_1_gram19_rightRows.map Grid.ofRows
private theorem box19941_1_gram19_right_eq : splitChild? row19941Orientation.signs box19941_1_gram18_left 0 0 1 11 (37896595626460) true = box19941_1_gram19_right := by decide +kernel

private def box19941_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram19_left.bind (run row19941Orientation.signs 5 0x4371b652b05274b1b251))).map Grid.toRows)
private def box19941_1_gram20_run0 : Option (Grid 12) := box19941_1_gram20_run0Rows.map Grid.ofRows
private theorem box19941_1_gram20_run0_eq : (box19941_1_gram19_left.bind (run row19941Orientation.signs 5 0x4371b652b05274b1b251)) = box19941_1_gram20_run0 := by decide +kernel

private theorem box19941_1_gram20_run : box19941_1_gram19_left.bind (run row19941Orientation.signs 5 0x4371b652b05274b1b251) = box19941_1_gram20_run0 :=
  box19941_1_gram20_run0_eq

private def box19941_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram20_run0 0 0 3 11 (-132902723294452) false).map Grid.toRows)
private def box19941_1_gram20_left : Option (Grid 12) := box19941_1_gram20_leftRows.map Grid.ofRows
private theorem box19941_1_gram20_left_eq : splitChild? row19941Orientation.signs box19941_1_gram20_run0 0 0 3 11 (-132902723294452) false = box19941_1_gram20_left := by decide +kernel

private def box19941_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram20_run0 0 0 3 11 (-132902723294452) true).map Grid.toRows)
private def box19941_1_gram20_right : Option (Grid 12) := box19941_1_gram20_rightRows.map Grid.ofRows
private theorem box19941_1_gram20_right_eq : splitChild? row19941Orientation.signs box19941_1_gram20_run0 0 0 3 11 (-132902723294452) true = box19941_1_gram20_right := by decide +kernel

private def box19941_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram20_left.bind (run row19941Orientation.signs 9 0x85b181b040b1b031b073708393b887b3b731))).map Grid.toRows)
private def box19941_1_gram21_run0 : Option (Grid 12) := box19941_1_gram21_run0Rows.map Grid.ofRows
private theorem box19941_1_gram21_run0_eq : (box19941_1_gram20_left.bind (run row19941Orientation.signs 9 0x85b181b040b1b031b073708393b887b3b731)) = box19941_1_gram21_run0 := by decide +kernel

private theorem box19941_1_gram21_run : box19941_1_gram20_left.bind (run row19941Orientation.signs 9 0x85b181b040b1b031b073708393b887b3b731) = box19941_1_gram21_run0 :=
  box19941_1_gram21_run0_eq

private def box19941_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram21_run0 0 0 4 11 (37896595626460) false).map Grid.toRows)
private def box19941_1_gram21_left : Option (Grid 12) := box19941_1_gram21_leftRows.map Grid.ofRows
private theorem box19941_1_gram21_left_eq : splitChild? row19941Orientation.signs box19941_1_gram21_run0 0 0 4 11 (37896595626460) false = box19941_1_gram21_left := by decide +kernel

private def box19941_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram21_run0 0 0 4 11 (37896595626460) true).map Grid.toRows)
private def box19941_1_gram21_right : Option (Grid 12) := box19941_1_gram21_rightRows.map Grid.ofRows
private theorem box19941_1_gram21_right_eq : splitChild? row19941Orientation.signs box19941_1_gram21_run0 0 0 4 11 (37896595626460) true = box19941_1_gram21_right := by decide +kernel

private theorem box19941_1_gram22_run : box19941_1_gram21_left.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram21_left :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram21_left

private def box19941_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram21_left 0 0 1 11 (26020829667961) false).map Grid.toRows)
private def box19941_1_gram22_left : Option (Grid 12) := box19941_1_gram22_leftRows.map Grid.ofRows
private theorem box19941_1_gram22_left_eq : splitChild? row19941Orientation.signs box19941_1_gram21_left 0 0 1 11 (26020829667961) false = box19941_1_gram22_left := by decide +kernel

private def box19941_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram21_left 0 0 1 11 (26020829667961) true).map Grid.toRows)
private def box19941_1_gram22_right : Option (Grid 12) := box19941_1_gram22_rightRows.map Grid.ofRows
private theorem box19941_1_gram22_right_eq : splitChild? row19941Orientation.signs box19941_1_gram21_left 0 0 1 11 (26020829667961) true = box19941_1_gram22_right := by decide +kernel

private def box19941_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram22_left.bind (run row19941Orientation.signs 25 0x9340431093b840988094b94390626032324093b842969083b943924384b064b093b84253b94354b143b142b140b1b671b031))).map Grid.toRows)
private def box19941_1_gram23_run0 : Option (Grid 12) := box19941_1_gram23_run0Rows.map Grid.ofRows
private theorem box19941_1_gram23_run0_eq : (box19941_1_gram22_left.bind (run row19941Orientation.signs 25 0x9340431093b840988094b94390626032324093b842969083b943924384b064b093b84253b94354b143b142b140b1b671b031)) = box19941_1_gram23_run0 := by decide +kernel

private theorem box19941_1_gram23_run : box19941_1_gram22_left.bind (run row19941Orientation.signs 25 0x9340431093b840988094b94390626032324093b842969083b943924384b064b093b84253b94354b143b142b140b1b671b031) = box19941_1_gram23_run0 :=
  box19941_1_gram23_run0_eq

def box19941_1_gram23 : Tree 12 := .close 25 0x9340431093b840988094b94390626032324093b842969083b943924384b064b093b84253b94354b143b142b140b1b671b031
private theorem box19941_1_gram23_checked : box19941_1_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram23_run (by decide +kernel)

private def box19941_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram22_right.bind (run row19941Orientation.signs 17 0x869486b064b0b680b6408694605250b184b064b050b454b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_1_gram24_run0 : Option (Grid 12) := box19941_1_gram24_run0Rows.map Grid.ofRows
private theorem box19941_1_gram24_run0_eq : (box19941_1_gram22_right.bind (run row19941Orientation.signs 17 0x869486b064b0b680b6408694605250b184b064b050b454b140b1b671b051b731b031)) = box19941_1_gram24_run0 := by decide +kernel

private theorem box19941_1_gram24_run : box19941_1_gram22_right.bind (run row19941Orientation.signs 17 0x869486b064b0b680b6408694605250b184b064b050b454b140b1b671b051b731b031) = box19941_1_gram24_run0 :=
  box19941_1_gram24_run0_eq

def box19941_1_gram24 : Tree 12 := .close 17 0x869486b064b0b680b6408694605250b184b064b050b454b140b1b671b051b731b031
private theorem box19941_1_gram24_checked : box19941_1_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram24_run (by decide +kernel)

def box19941_1_gram22 : Tree 12 := .split 0 0x0 1 11 (26020829667961) box19941_1_gram23 box19941_1_gram24
private theorem box19941_1_gram22_checked : box19941_1_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram22_run box19941_1_gram22_left_eq box19941_1_gram22_right_eq box19941_1_gram23_checked box19941_1_gram24_checked

private def box19941_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram21_right.bind (run row19941Orientation.signs 32 0xb743436274b163b142b1b761b6416498849642768675647586946453725361536152653285b763756532637587b343b184b075ba43b7b073a5b174b170b1b7a174baa1b4b7a474b154b1))).map Grid.toRows)
private def box19941_1_gram25_run0 : Option (Grid 12) := box19941_1_gram25_run0Rows.map Grid.ofRows
private theorem box19941_1_gram25_run0_eq : (box19941_1_gram21_right.bind (run row19941Orientation.signs 32 0xb743436274b163b142b1b761b6416498849642768675647586946453725361536152653285b763756532637587b343b184b075ba43b7b073a5b174b170b1b7a174baa1b4b7a474b154b1)) = box19941_1_gram25_run0 := by decide +kernel

private def box19941_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram25_run0.bind (run row19941Orientation.signs 5 0xb743436274b163b142b1))).map Grid.toRows)
private def box19941_1_gram25_run32 : Option (Grid 12) := box19941_1_gram25_run32Rows.map Grid.ofRows
private theorem box19941_1_gram25_run32_eq : (box19941_1_gram25_run0.bind (run row19941Orientation.signs 5 0xb743436274b163b142b1)) = box19941_1_gram25_run32 := by decide +kernel

private theorem box19941_1_gram25_run : box19941_1_gram21_right.bind (run row19941Orientation.signs 37 0xb743436274b163b142b1b761b6416498849642768675647586946453725361536152653285b763756532637587b343b184b075ba43b7b073a5b174b170b1b7a174baa1b4b7a474b154b1) = box19941_1_gram25_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xb743436274b163b142b1b761b6416498849642768675647586946453725361536152653285b763756532637587b343b184b075ba43b7b073a5b174b170b1b7a174baa1b4b7a474b154b1 box19941_1_gram25_run0_eq (box19941_1_gram25_run32_eq)

def box19941_1_gram25 : Tree 12 := .close 37 0xb743436274b163b142b1b761b6416498849642768675647586946453725361536152653285b763756532637587b343b184b075ba43b7b073a5b174b170b1b7a174baa1b4b7a474b154b1
private theorem box19941_1_gram25_checked : box19941_1_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram25_run (by decide +kernel)

def box19941_1_gram21 : Tree 12 := .split 9 0x85b181b040b1b031b073708393b887b3b731 4 11 (37896595626460) box19941_1_gram22 box19941_1_gram25
private theorem box19941_1_gram21_checked : box19941_1_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram21_run box19941_1_gram21_left_eq box19941_1_gram21_right_eq box19941_1_gram22_checked box19941_1_gram25_checked

private def box19941_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram20_right.bind (run row19941Orientation.signs 2 0x81b0b031))).map Grid.toRows)
private def box19941_1_gram26_run0 : Option (Grid 12) := box19941_1_gram26_run0Rows.map Grid.ofRows
private theorem box19941_1_gram26_run0_eq : (box19941_1_gram20_right.bind (run row19941Orientation.signs 2 0x81b0b031)) = box19941_1_gram26_run0 := by decide +kernel

private theorem box19941_1_gram26_run : box19941_1_gram20_right.bind (run row19941Orientation.signs 2 0x81b0b031) = box19941_1_gram26_run0 :=
  box19941_1_gram26_run0_eq

private def box19941_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram26_run0 0 0 4 11 (37896595626460) false).map Grid.toRows)
private def box19941_1_gram26_left : Option (Grid 12) := box19941_1_gram26_leftRows.map Grid.ofRows
private theorem box19941_1_gram26_left_eq : splitChild? row19941Orientation.signs box19941_1_gram26_run0 0 0 4 11 (37896595626460) false = box19941_1_gram26_left := by decide +kernel

private def box19941_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram26_run0 0 0 4 11 (37896595626460) true).map Grid.toRows)
private def box19941_1_gram26_right : Option (Grid 12) := box19941_1_gram26_rightRows.map Grid.ofRows
private theorem box19941_1_gram26_right_eq : splitChild? row19941Orientation.signs box19941_1_gram26_run0 0 0 4 11 (37896595626460) true = box19941_1_gram26_right := by decide +kernel

private theorem box19941_1_gram27_run : box19941_1_gram26_left.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram26_left :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram26_left

private def box19941_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram26_left 0 0 1 11 (26020829667961) false).map Grid.toRows)
private def box19941_1_gram27_left : Option (Grid 12) := box19941_1_gram27_leftRows.map Grid.ofRows
private theorem box19941_1_gram27_left_eq : splitChild? row19941Orientation.signs box19941_1_gram26_left 0 0 1 11 (26020829667961) false = box19941_1_gram27_left := by decide +kernel

private def box19941_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram26_left 0 0 1 11 (26020829667961) true).map Grid.toRows)
private def box19941_1_gram27_right : Option (Grid 12) := box19941_1_gram27_rightRows.map Grid.ofRows
private theorem box19941_1_gram27_right_eq : splitChild? row19941Orientation.signs box19941_1_gram26_left 0 0 1 11 (26020829667961) true = box19941_1_gram27_right := by decide +kernel

private def box19941_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram27_left.bind (run row19941Orientation.signs 21 0x9043906260529032603240b15021321093b8b9439243b05242b021b093b8b94343b142b140b1b031b210))).map Grid.toRows)
private def box19941_1_gram28_run0 : Option (Grid 12) := box19941_1_gram28_run0Rows.map Grid.ofRows
private theorem box19941_1_gram28_run0_eq : (box19941_1_gram27_left.bind (run row19941Orientation.signs 21 0x9043906260529032603240b15021321093b8b9439243b05242b021b093b8b94343b142b140b1b031b210)) = box19941_1_gram28_run0 := by decide +kernel

private theorem box19941_1_gram28_run : box19941_1_gram27_left.bind (run row19941Orientation.signs 21 0x9043906260529032603240b15021321093b8b9439243b05242b021b093b8b94343b142b140b1b031b210) = box19941_1_gram28_run0 :=
  box19941_1_gram28_run0_eq

def box19941_1_gram28 : Tree 12 := .close 21 0x9043906260529032603240b15021321093b8b9439243b05242b021b093b8b94343b142b140b1b031b210
private theorem box19941_1_gram28_checked : box19941_1_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram28_run (by decide +kernel)

private def box19941_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram27_right.bind (run row19941Orientation.signs 5 0xb43043b554b143b1b051))).map Grid.toRows)
private def box19941_1_gram29_run0 : Option (Grid 12) := box19941_1_gram29_run0Rows.map Grid.ofRows
private theorem box19941_1_gram29_run0_eq : (box19941_1_gram27_right.bind (run row19941Orientation.signs 5 0xb43043b554b143b1b051)) = box19941_1_gram29_run0 := by decide +kernel

private theorem box19941_1_gram29_run : box19941_1_gram27_right.bind (run row19941Orientation.signs 5 0xb43043b554b143b1b051) = box19941_1_gram29_run0 :=
  box19941_1_gram29_run0_eq

def box19941_1_gram29 : Tree 12 := .close 5 0xb43043b554b143b1b051
private theorem box19941_1_gram29_checked : box19941_1_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram29_run (by decide +kernel)

def box19941_1_gram27 : Tree 12 := .split 0 0x0 1 11 (26020829667961) box19941_1_gram28 box19941_1_gram29
private theorem box19941_1_gram27_checked : box19941_1_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram27_run box19941_1_gram27_left_eq box19941_1_gram27_right_eq box19941_1_gram28_checked box19941_1_gram29_checked

private theorem box19941_1_gram30_run : box19941_1_gram26_right.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram26_right :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram26_right

private def box19941_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram26_right 0 0 1 11 (26020829667961) false).map Grid.toRows)
private def box19941_1_gram30_left : Option (Grid 12) := box19941_1_gram30_leftRows.map Grid.ofRows
private theorem box19941_1_gram30_left_eq : splitChild? row19941Orientation.signs box19941_1_gram26_right 0 0 1 11 (26020829667961) false = box19941_1_gram30_left := by decide +kernel

private def box19941_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram26_right 0 0 1 11 (26020829667961) true).map Grid.toRows)
private def box19941_1_gram30_right : Option (Grid 12) := box19941_1_gram30_rightRows.map Grid.ofRows
private theorem box19941_1_gram30_right_eq : splitChild? row19941Orientation.signs box19941_1_gram26_right 0 0 1 11 (26020829667961) true = box19941_1_gram30_right := by decide +kernel

private def box19941_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram30_left.bind (run row19941Orientation.signs 29 0x64306320649884966385608586945362865260526532823184b021b0643063203210b052605285b140b1502121b081b3b253b05243b1b031b210))).map Grid.toRows)
private def box19941_1_gram31_run0 : Option (Grid 12) := box19941_1_gram31_run0Rows.map Grid.ofRows
private theorem box19941_1_gram31_run0_eq : (box19941_1_gram30_left.bind (run row19941Orientation.signs 29 0x64306320649884966385608586945362865260526532823184b021b0643063203210b052605285b140b1502121b081b3b253b05243b1b031b210)) = box19941_1_gram31_run0 := by decide +kernel

private theorem box19941_1_gram31_run : box19941_1_gram30_left.bind (run row19941Orientation.signs 29 0x64306320649884966385608586945362865260526532823184b021b0643063203210b052605285b140b1502121b081b3b253b05243b1b031b210) = box19941_1_gram31_run0 :=
  box19941_1_gram31_run0_eq

def box19941_1_gram31 : Tree 12 := .close 29 0x64306320649884966385608586945362865260526532823184b021b0643063203210b052605285b140b1502121b081b3b253b05243b1b031b210
private theorem box19941_1_gram31_checked : box19941_1_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram31_run (by decide +kernel)

private def box19941_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram30_right.bind (run row19941Orientation.signs 6 0xb43043b5b45354b143b1b051))).map Grid.toRows)
private def box19941_1_gram32_run0 : Option (Grid 12) := box19941_1_gram32_run0Rows.map Grid.ofRows
private theorem box19941_1_gram32_run0_eq : (box19941_1_gram30_right.bind (run row19941Orientation.signs 6 0xb43043b5b45354b143b1b051)) = box19941_1_gram32_run0 := by decide +kernel

private theorem box19941_1_gram32_run : box19941_1_gram30_right.bind (run row19941Orientation.signs 6 0xb43043b5b45354b143b1b051) = box19941_1_gram32_run0 :=
  box19941_1_gram32_run0_eq

def box19941_1_gram32 : Tree 12 := .close 6 0xb43043b5b45354b143b1b051
private theorem box19941_1_gram32_checked : box19941_1_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram32_run (by decide +kernel)

def box19941_1_gram30 : Tree 12 := .split 0 0x0 1 11 (26020829667961) box19941_1_gram31 box19941_1_gram32
private theorem box19941_1_gram30_checked : box19941_1_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram30_run box19941_1_gram30_left_eq box19941_1_gram30_right_eq box19941_1_gram31_checked box19941_1_gram32_checked

def box19941_1_gram26 : Tree 12 := .split 2 0x81b0b031 4 11 (37896595626460) box19941_1_gram27 box19941_1_gram30
private theorem box19941_1_gram26_checked : box19941_1_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram26_run box19941_1_gram26_left_eq box19941_1_gram26_right_eq box19941_1_gram27_checked box19941_1_gram30_checked

def box19941_1_gram20 : Tree 12 := .split 5 0x4371b652b05274b1b251 3 11 (-132902723294452) box19941_1_gram21 box19941_1_gram26
private theorem box19941_1_gram20_checked : box19941_1_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram20_run box19941_1_gram20_left_eq box19941_1_gram20_right_eq box19941_1_gram21_checked box19941_1_gram26_checked

private def box19941_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram19_right.bind (run row19941Orientation.signs 7 0x4351b65254b1b671b251b051b731))).map Grid.toRows)
private def box19941_1_gram33_run0 : Option (Grid 12) := box19941_1_gram33_run0Rows.map Grid.ofRows
private theorem box19941_1_gram33_run0_eq : (box19941_1_gram19_right.bind (run row19941Orientation.signs 7 0x4351b65254b1b671b251b051b731)) = box19941_1_gram33_run0 := by decide +kernel

private theorem box19941_1_gram33_run : box19941_1_gram19_right.bind (run row19941Orientation.signs 7 0x4351b65254b1b671b251b051b731) = box19941_1_gram33_run0 :=
  box19941_1_gram33_run0_eq

private def box19941_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram33_run0 0 0 3 11 (-132902723294452) false).map Grid.toRows)
private def box19941_1_gram33_left : Option (Grid 12) := box19941_1_gram33_leftRows.map Grid.ofRows
private theorem box19941_1_gram33_left_eq : splitChild? row19941Orientation.signs box19941_1_gram33_run0 0 0 3 11 (-132902723294452) false = box19941_1_gram33_left := by decide +kernel

private def box19941_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram33_run0 0 0 3 11 (-132902723294452) true).map Grid.toRows)
private def box19941_1_gram33_right : Option (Grid 12) := box19941_1_gram33_rightRows.map Grid.ofRows
private theorem box19941_1_gram33_right_eq : splitChild? row19941Orientation.signs box19941_1_gram33_run0 0 0 3 11 (-132902723294452) true = box19941_1_gram33_right := by decide +kernel

private def box19941_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram33_left.bind (run row19941Orientation.signs 3 0x817387b3b731))).map Grid.toRows)
private def box19941_1_gram34_run0 : Option (Grid 12) := box19941_1_gram34_run0Rows.map Grid.ofRows
private theorem box19941_1_gram34_run0_eq : (box19941_1_gram33_left.bind (run row19941Orientation.signs 3 0x817387b3b731)) = box19941_1_gram34_run0 := by decide +kernel

private theorem box19941_1_gram34_run : box19941_1_gram33_left.bind (run row19941Orientation.signs 3 0x817387b3b731) = box19941_1_gram34_run0 :=
  box19941_1_gram34_run0_eq

private def box19941_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram34_run0 0 0 4 11 (37896595626460) false).map Grid.toRows)
private def box19941_1_gram34_left : Option (Grid 12) := box19941_1_gram34_leftRows.map Grid.ofRows
private theorem box19941_1_gram34_left_eq : splitChild? row19941Orientation.signs box19941_1_gram34_run0 0 0 4 11 (37896595626460) false = box19941_1_gram34_left := by decide +kernel

private def box19941_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram34_run0 0 0 4 11 (37896595626460) true).map Grid.toRows)
private def box19941_1_gram34_right : Option (Grid 12) := box19941_1_gram34_rightRows.map Grid.ofRows
private theorem box19941_1_gram34_right_eq : splitChild? row19941Orientation.signs box19941_1_gram34_run0 0 0 4 11 (37896595626460) true = box19941_1_gram34_right := by decide +kernel

private def box19941_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram34_left.bind (run row19941Orientation.signs 4 0xb073705175baa5b4))).map Grid.toRows)
private def box19941_1_gram35_run0 : Option (Grid 12) := box19941_1_gram35_run0Rows.map Grid.ofRows
private theorem box19941_1_gram35_run0_eq : (box19941_1_gram34_left.bind (run row19941Orientation.signs 4 0xb073705175baa5b4)) = box19941_1_gram35_run0 := by decide +kernel

private theorem box19941_1_gram35_run : box19941_1_gram34_left.bind (run row19941Orientation.signs 4 0xb073705175baa5b4) = box19941_1_gram35_run0 :=
  box19941_1_gram35_run0_eq

private def box19941_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram35_run0 0 0 1 11 (49772361584959) false).map Grid.toRows)
private def box19941_1_gram35_left : Option (Grid 12) := box19941_1_gram35_leftRows.map Grid.ofRows
private theorem box19941_1_gram35_left_eq : splitChild? row19941Orientation.signs box19941_1_gram35_run0 0 0 1 11 (49772361584959) false = box19941_1_gram35_left := by decide +kernel

private def box19941_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram35_run0 0 0 1 11 (49772361584959) true).map Grid.toRows)
private def box19941_1_gram35_right : Option (Grid 12) := box19941_1_gram35_rightRows.map Grid.ofRows
private theorem box19941_1_gram35_right_eq : splitChild? row19941Orientation.signs box19941_1_gram35_run0 0 0 1 11 (49772361584959) true = box19941_1_gram35_right := by decide +kernel

private def box19941_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram35_left.bind (run row19941Orientation.signs 21 0xb671612060b486946532b67184b064b063206120605250b140b1b671b073b65254b170b1b251b051b731))).map Grid.toRows)
private def box19941_1_gram36_run0 : Option (Grid 12) := box19941_1_gram36_run0Rows.map Grid.ofRows
private theorem box19941_1_gram36_run0_eq : (box19941_1_gram35_left.bind (run row19941Orientation.signs 21 0xb671612060b486946532b67184b064b063206120605250b140b1b671b073b65254b170b1b251b051b731)) = box19941_1_gram36_run0 := by decide +kernel

private theorem box19941_1_gram36_run : box19941_1_gram35_left.bind (run row19941Orientation.signs 21 0xb671612060b486946532b67184b064b063206120605250b140b1b671b073b65254b170b1b251b051b731) = box19941_1_gram36_run0 :=
  box19941_1_gram36_run0_eq

private def box19941_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram36_run0 0 0 3 11 (-144778489252951) false).map Grid.toRows)
private def box19941_1_gram36_left : Option (Grid 12) := box19941_1_gram36_leftRows.map Grid.ofRows
private theorem box19941_1_gram36_left_eq : splitChild? row19941Orientation.signs box19941_1_gram36_run0 0 0 3 11 (-144778489252951) false = box19941_1_gram36_left := by decide +kernel

private def box19941_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram36_run0 0 0 3 11 (-144778489252951) true).map Grid.toRows)
private def box19941_1_gram36_right : Option (Grid 12) := box19941_1_gram36_rightRows.map Grid.ofRows
private theorem box19941_1_gram36_right_eq : splitChild? row19941Orientation.signs box19941_1_gram36_run0 0 0 3 11 (-144778489252951) true = box19941_1_gram36_right := by decide +kernel

private def box19941_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram36_left.bind (run row19941Orientation.signs 24 0xb680b640649884968694b0545062605264b150b140b1b671867184b081b0612061b460b487b381b3b073b671b731b031))).map Grid.toRows)
private def box19941_1_gram37_run0 : Option (Grid 12) := box19941_1_gram37_run0Rows.map Grid.ofRows
private theorem box19941_1_gram37_run0_eq : (box19941_1_gram36_left.bind (run row19941Orientation.signs 24 0xb680b640649884968694b0545062605264b150b140b1b671867184b081b0612061b460b487b381b3b073b671b731b031)) = box19941_1_gram37_run0 := by decide +kernel

private theorem box19941_1_gram37_run : box19941_1_gram36_left.bind (run row19941Orientation.signs 24 0xb680b640649884968694b0545062605264b150b140b1b671867184b081b0612061b460b487b381b3b073b671b731b031) = box19941_1_gram37_run0 :=
  box19941_1_gram37_run0_eq

def box19941_1_gram37 : Tree 12 := .close 24 0xb680b640649884968694b0545062605264b150b140b1b671867184b081b0612061b460b487b381b3b073b671b731b031
private theorem box19941_1_gram37_checked : box19941_1_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram37_run (by decide +kernel)

private def box19941_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram36_right.bind (run row19941Orientation.signs 8 0xb680b64060b480b3605250b140b1b031))).map Grid.toRows)
private def box19941_1_gram38_run0 : Option (Grid 12) := box19941_1_gram38_run0Rows.map Grid.ofRows
private theorem box19941_1_gram38_run0_eq : (box19941_1_gram36_right.bind (run row19941Orientation.signs 8 0xb680b64060b480b3605250b140b1b031)) = box19941_1_gram38_run0 := by decide +kernel

private theorem box19941_1_gram38_run : box19941_1_gram36_right.bind (run row19941Orientation.signs 8 0xb680b64060b480b3605250b140b1b031) = box19941_1_gram38_run0 :=
  box19941_1_gram38_run0_eq

def box19941_1_gram38 : Tree 12 := .close 8 0xb680b64060b480b3605250b140b1b031
private theorem box19941_1_gram38_checked : box19941_1_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram36_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram38_run (by decide +kernel)

def box19941_1_gram36 : Tree 12 := .split 21 0xb671612060b486946532b67184b064b063206120605250b140b1b671b073b65254b170b1b251b051b731 3 11 (-144778489252951) box19941_1_gram37 box19941_1_gram38
private theorem box19941_1_gram36_checked : box19941_1_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram35_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram36_run box19941_1_gram36_left_eq box19941_1_gram36_right_eq box19941_1_gram37_checked box19941_1_gram38_checked

private def box19941_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram35_right.bind (run row19941Orientation.signs 27 0x869464b1b67161b464b1b671612061b460b4605250b140b1b671435184b06120b073605274b164b154b170b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_1_gram39_run0 : Option (Grid 12) := box19941_1_gram39_run0Rows.map Grid.ofRows
private theorem box19941_1_gram39_run0_eq : (box19941_1_gram35_right.bind (run row19941Orientation.signs 27 0x869464b1b67161b464b1b671612061b460b4605250b140b1b671435184b06120b073605274b164b154b170b150b140b1b671b051b731)) = box19941_1_gram39_run0 := by decide +kernel

private theorem box19941_1_gram39_run : box19941_1_gram35_right.bind (run row19941Orientation.signs 27 0x869464b1b67161b464b1b671612061b460b4605250b140b1b671435184b06120b073605274b164b154b170b150b140b1b671b051b731) = box19941_1_gram39_run0 :=
  box19941_1_gram39_run0_eq

private def box19941_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram39_run0 0 0 3 11 (-144778489252951) false).map Grid.toRows)
private def box19941_1_gram39_left : Option (Grid 12) := box19941_1_gram39_leftRows.map Grid.ofRows
private theorem box19941_1_gram39_left_eq : splitChild? row19941Orientation.signs box19941_1_gram39_run0 0 0 3 11 (-144778489252951) false = box19941_1_gram39_left := by decide +kernel

private def box19941_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram39_run0 0 0 3 11 (-144778489252951) true).map Grid.toRows)
private def box19941_1_gram39_right : Option (Grid 12) := box19941_1_gram39_rightRows.map Grid.ofRows
private theorem box19941_1_gram39_right_eq : splitChild? row19941Orientation.signs box19941_1_gram39_run0 0 0 3 11 (-144778489252951) true = box19941_1_gram39_right := by decide +kernel

private def box19941_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram39_left.bind (run row19941Orientation.signs 15 0x80949062605250b140b19231903184b093b860b4918481b3b073b671b731))).map Grid.toRows)
private def box19941_1_gram40_run0 : Option (Grid 12) := box19941_1_gram40_run0Rows.map Grid.ofRows
private theorem box19941_1_gram40_run0_eq : (box19941_1_gram39_left.bind (run row19941Orientation.signs 15 0x80949062605250b140b19231903184b093b860b4918481b3b073b671b731)) = box19941_1_gram40_run0 := by decide +kernel

private theorem box19941_1_gram40_run : box19941_1_gram39_left.bind (run row19941Orientation.signs 15 0x80949062605250b140b19231903184b093b860b4918481b3b073b671b731) = box19941_1_gram40_run0 :=
  box19941_1_gram40_run0_eq

def box19941_1_gram40 : Tree 12 := .close 15 0x80949062605250b140b19231903184b093b860b4918481b3b073b671b731
private theorem box19941_1_gram40_checked : box19941_1_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram39_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram40_run (by decide +kernel)

private def box19941_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram39_right.bind (run row19941Orientation.signs 30 0x60949084906292719761726184b061b0b68061b460b486949184976481736052653250b140b1635184b064b061b0b680743060b487b381b370b3b073))).map Grid.toRows)
private def box19941_1_gram41_run0 : Option (Grid 12) := box19941_1_gram41_run0Rows.map Grid.ofRows
private theorem box19941_1_gram41_run0_eq : (box19941_1_gram39_right.bind (run row19941Orientation.signs 30 0x60949084906292719761726184b061b0b68061b460b486949184976481736052653250b140b1635184b064b061b0b680743060b487b381b370b3b073)) = box19941_1_gram41_run0 := by decide +kernel

private theorem box19941_1_gram41_run : box19941_1_gram39_right.bind (run row19941Orientation.signs 30 0x60949084906292719761726184b061b0b68061b460b486949184976481736052653250b140b1635184b064b061b0b680743060b487b381b370b3b073) = box19941_1_gram41_run0 :=
  box19941_1_gram41_run0_eq

def box19941_1_gram41 : Tree 12 := .close 30 0x60949084906292719761726184b061b0b68061b460b486949184976481736052653250b140b1635184b064b061b0b680743060b487b381b370b3b073
private theorem box19941_1_gram41_checked : box19941_1_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram41_run (by decide +kernel)

def box19941_1_gram39 : Tree 12 := .split 27 0x869464b1b67161b464b1b671612061b460b4605250b140b1b671435184b06120b073605274b164b154b170b150b140b1b671b051b731 3 11 (-144778489252951) box19941_1_gram40 box19941_1_gram41
private theorem box19941_1_gram39_checked : box19941_1_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram35_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram39_run box19941_1_gram39_left_eq box19941_1_gram39_right_eq box19941_1_gram40_checked box19941_1_gram41_checked

def box19941_1_gram35 : Tree 12 := .split 4 0xb073705175baa5b4 1 11 (49772361584959) box19941_1_gram36 box19941_1_gram39
private theorem box19941_1_gram35_checked : box19941_1_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram35_run box19941_1_gram35_left_eq box19941_1_gram35_right_eq box19941_1_gram36_checked box19941_1_gram39_checked

private def box19941_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram34_right.bind (run row19941Orientation.signs 13 0xb7a1b74174ba71bab7a474b1b74174bab7a474b1b74174baa1b4))).map Grid.toRows)
private def box19941_1_gram42_run0 : Option (Grid 12) := box19941_1_gram42_run0Rows.map Grid.ofRows
private theorem box19941_1_gram42_run0_eq : (box19941_1_gram34_right.bind (run row19941Orientation.signs 13 0xb7a1b74174ba71bab7a474b1b74174bab7a474b1b74174baa1b4)) = box19941_1_gram42_run0 := by decide +kernel

private theorem box19941_1_gram42_run : box19941_1_gram34_right.bind (run row19941Orientation.signs 13 0xb7a1b74174ba71bab7a474b1b74174bab7a474b1b74174baa1b4) = box19941_1_gram42_run0 :=
  box19941_1_gram42_run0_eq

def box19941_1_gram42 : Tree 12 := .close 13 0xb7a1b74174ba71bab7a474b1b74174bab7a474b1b74174baa1b4
private theorem box19941_1_gram42_checked : box19941_1_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram42_run (by decide +kernel)

def box19941_1_gram34 : Tree 12 := .split 3 0x817387b3b731 4 11 (37896595626460) box19941_1_gram35 box19941_1_gram42
private theorem box19941_1_gram34_checked : box19941_1_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram34_run box19941_1_gram34_left_eq box19941_1_gram34_right_eq box19941_1_gram35_checked box19941_1_gram42_checked

private def box19941_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram33_right.bind (run row19941Orientation.signs 3 0x7430708387b3))).map Grid.toRows)
private def box19941_1_gram43_run0 : Option (Grid 12) := box19941_1_gram43_run0Rows.map Grid.ofRows
private theorem box19941_1_gram43_run0_eq : (box19941_1_gram33_right.bind (run row19941Orientation.signs 3 0x7430708387b3)) = box19941_1_gram43_run0 := by decide +kernel

private theorem box19941_1_gram43_run : box19941_1_gram33_right.bind (run row19941Orientation.signs 3 0x7430708387b3) = box19941_1_gram43_run0 :=
  box19941_1_gram43_run0_eq

private def box19941_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram43_run0 0 0 4 11 (37896595626460) false).map Grid.toRows)
private def box19941_1_gram43_left : Option (Grid 12) := box19941_1_gram43_leftRows.map Grid.ofRows
private theorem box19941_1_gram43_left_eq : splitChild? row19941Orientation.signs box19941_1_gram43_run0 0 0 4 11 (37896595626460) false = box19941_1_gram43_left := by decide +kernel

private def box19941_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram43_run0 0 0 4 11 (37896595626460) true).map Grid.toRows)
private def box19941_1_gram43_right : Option (Grid 12) := box19941_1_gram43_rightRows.map Grid.ofRows
private theorem box19941_1_gram43_right_eq : splitChild? row19941Orientation.signs box19941_1_gram43_run0 0 0 4 11 (37896595626460) true = box19941_1_gram43_right := by decide +kernel

private def box19941_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram43_left.bind (run row19941Orientation.signs 2 0x437174b1))).map Grid.toRows)
private def box19941_1_gram44_run0 : Option (Grid 12) := box19941_1_gram44_run0Rows.map Grid.ofRows
private theorem box19941_1_gram44_run0_eq : (box19941_1_gram43_left.bind (run row19941Orientation.signs 2 0x437174b1)) = box19941_1_gram44_run0 := by decide +kernel

private theorem box19941_1_gram44_run : box19941_1_gram43_left.bind (run row19941Orientation.signs 2 0x437174b1) = box19941_1_gram44_run0 :=
  box19941_1_gram44_run0_eq

private def box19941_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram44_run0 0 0 1 11 (49772361584959) false).map Grid.toRows)
private def box19941_1_gram44_left : Option (Grid 12) := box19941_1_gram44_leftRows.map Grid.ofRows
private theorem box19941_1_gram44_left_eq : splitChild? row19941Orientation.signs box19941_1_gram44_run0 0 0 1 11 (49772361584959) false = box19941_1_gram44_left := by decide +kernel

private def box19941_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram44_run0 0 0 1 11 (49772361584959) true).map Grid.toRows)
private def box19941_1_gram44_right : Option (Grid 12) := box19941_1_gram44_rightRows.map Grid.ofRows
private theorem box19941_1_gram44_right_eq : splitChild? row19941Orientation.signs box19941_1_gram44_run0 0 0 1 11 (49772361584959) true = box19941_1_gram44_right := by decide +kernel

private def box19941_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram44_left.bind (run row19941Orientation.signs 3 0xb45354b143b1))).map Grid.toRows)
private def box19941_1_gram45_run0 : Option (Grid 12) := box19941_1_gram45_run0Rows.map Grid.ofRows
private theorem box19941_1_gram45_run0_eq : (box19941_1_gram44_left.bind (run row19941Orientation.signs 3 0xb45354b143b1)) = box19941_1_gram45_run0 := by decide +kernel

private theorem box19941_1_gram45_run : box19941_1_gram44_left.bind (run row19941Orientation.signs 3 0xb45354b143b1) = box19941_1_gram45_run0 :=
  box19941_1_gram45_run0_eq

def box19941_1_gram45 : Tree 12 := .close 3 0xb45354b143b1
private theorem box19941_1_gram45_checked : box19941_1_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram45_run (by decide +kernel)

private def box19941_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram44_right.bind (run row19941Orientation.signs 13 0xb15353b1b310531050b1b031b073705175baa5b454b1b051b731))).map Grid.toRows)
private def box19941_1_gram46_run0 : Option (Grid 12) := box19941_1_gram46_run0Rows.map Grid.ofRows
private theorem box19941_1_gram46_run0_eq : (box19941_1_gram44_right.bind (run row19941Orientation.signs 13 0xb15353b1b310531050b1b031b073705175baa5b454b1b051b731)) = box19941_1_gram46_run0 := by decide +kernel

private theorem box19941_1_gram46_run : box19941_1_gram44_right.bind (run row19941Orientation.signs 13 0xb15353b1b310531050b1b031b073705175baa5b454b1b051b731) = box19941_1_gram46_run0 :=
  box19941_1_gram46_run0_eq

def box19941_1_gram46 : Tree 12 := .close 13 0xb15353b1b310531050b1b031b073705175baa5b454b1b051b731
private theorem box19941_1_gram46_checked : box19941_1_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram44_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram46_run (by decide +kernel)

def box19941_1_gram44 : Tree 12 := .split 2 0x437174b1 1 11 (49772361584959) box19941_1_gram45 box19941_1_gram46
private theorem box19941_1_gram44_checked : box19941_1_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram43_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram44_run box19941_1_gram44_left_eq box19941_1_gram44_right_eq box19941_1_gram45_checked box19941_1_gram46_checked

private def box19941_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram43_right.bind (run row19941Orientation.signs 32 0xb683b68263b1823186b0b680b6406340613063208694b6526052653243b1b67184b064b081b0632061204310b210605250b140b1b031b073705175bab7a474b1b7a474b1b7a474b1b7a474b1743043b5a5b4b7a474b154b1))).map Grid.toRows)
private def box19941_1_gram47_run0 : Option (Grid 12) := box19941_1_gram47_run0Rows.map Grid.ofRows
private theorem box19941_1_gram47_run0_eq : (box19941_1_gram43_right.bind (run row19941Orientation.signs 32 0xb683b68263b1823186b0b680b6406340613063208694b6526052653243b1b67184b064b081b0632061204310b210605250b140b1b031b073705175bab7a474b1b7a474b1b7a474b1b7a474b1743043b5a5b4b7a474b154b1)) = box19941_1_gram47_run0 := by decide +kernel

private def box19941_1_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram47_run0.bind (run row19941Orientation.signs 12 0xb683b68263b1823186b0b680b6406340613063208694b652))).map Grid.toRows)
private def box19941_1_gram47_run32 : Option (Grid 12) := box19941_1_gram47_run32Rows.map Grid.ofRows
private theorem box19941_1_gram47_run32_eq : (box19941_1_gram47_run0.bind (run row19941Orientation.signs 12 0xb683b68263b1823186b0b680b6406340613063208694b652)) = box19941_1_gram47_run32 := by decide +kernel

private theorem box19941_1_gram47_run : box19941_1_gram43_right.bind (run row19941Orientation.signs 44 0xb683b68263b1823186b0b680b6406340613063208694b6526052653243b1b67184b064b081b0632061204310b210605250b140b1b031b073705175bab7a474b1b7a474b1b7a474b1b7a474b1743043b5a5b4b7a474b154b1) = box19941_1_gram47_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xb683b68263b1823186b0b680b6406340613063208694b6526052653243b1b67184b064b081b0632061204310b210605250b140b1b031b073705175bab7a474b1b7a474b1b7a474b1b7a474b1743043b5a5b4b7a474b154b1 box19941_1_gram47_run0_eq (box19941_1_gram47_run32_eq)

def box19941_1_gram47 : Tree 12 := .close 44 0xb683b68263b1823186b0b680b6406340613063208694b6526052653243b1b67184b064b081b0632061204310b210605250b140b1b031b073705175bab7a474b1b7a474b1b7a474b1b7a474b1743043b5a5b4b7a474b154b1
private theorem box19941_1_gram47_checked : box19941_1_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram47_run (by decide +kernel)

def box19941_1_gram43 : Tree 12 := .split 3 0x7430708387b3 4 11 (37896595626460) box19941_1_gram44 box19941_1_gram47
private theorem box19941_1_gram43_checked : box19941_1_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram43_run box19941_1_gram43_left_eq box19941_1_gram43_right_eq box19941_1_gram44_checked box19941_1_gram47_checked

def box19941_1_gram33 : Tree 12 := .split 7 0x4351b65254b1b671b251b051b731 3 11 (-132902723294452) box19941_1_gram34 box19941_1_gram43
private theorem box19941_1_gram33_checked : box19941_1_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram33_run box19941_1_gram33_left_eq box19941_1_gram33_right_eq box19941_1_gram34_checked box19941_1_gram43_checked

def box19941_1_gram19 : Tree 12 := .split 0 0x0 1 11 (37896595626460) box19941_1_gram20 box19941_1_gram33
private theorem box19941_1_gram19_checked : box19941_1_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram19_run box19941_1_gram19_left_eq box19941_1_gram19_right_eq box19941_1_gram20_checked box19941_1_gram33_checked

private theorem box19941_1_gram48_run : box19941_1_gram18_right.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram18_right :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram18_right

private def box19941_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram18_right 0 0 1 11 (37896595626460) false).map Grid.toRows)
private def box19941_1_gram48_left : Option (Grid 12) := box19941_1_gram48_leftRows.map Grid.ofRows
private theorem box19941_1_gram48_left_eq : splitChild? row19941Orientation.signs box19941_1_gram18_right 0 0 1 11 (37896595626460) false = box19941_1_gram48_left := by decide +kernel

private def box19941_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram18_right 0 0 1 11 (37896595626460) true).map Grid.toRows)
private def box19941_1_gram48_right : Option (Grid 12) := box19941_1_gram48_rightRows.map Grid.ofRows
private theorem box19941_1_gram48_right_eq : splitChild? row19941Orientation.signs box19941_1_gram18_right 0 0 1 11 (37896595626460) true = box19941_1_gram48_right := by decide +kernel

private def box19941_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram48_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b4b051b731))).map Grid.toRows)
private def box19941_1_gram49_run0 : Option (Grid 12) := box19941_1_gram49_run0Rows.map Grid.ofRows
private theorem box19941_1_gram49_run0_eq : (box19941_1_gram48_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b4b051b731)) = box19941_1_gram49_run0 := by decide +kernel

private theorem box19941_1_gram49_run : box19941_1_gram48_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b4b051b731) = box19941_1_gram49_run0 :=
  box19941_1_gram49_run0_eq

private def box19941_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram49_run0 0 0 3 11 (-132902723294452) false).map Grid.toRows)
private def box19941_1_gram49_left : Option (Grid 12) := box19941_1_gram49_leftRows.map Grid.ofRows
private theorem box19941_1_gram49_left_eq : splitChild? row19941Orientation.signs box19941_1_gram49_run0 0 0 3 11 (-132902723294452) false = box19941_1_gram49_left := by decide +kernel

private def box19941_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram49_run0 0 0 3 11 (-132902723294452) true).map Grid.toRows)
private def box19941_1_gram49_right : Option (Grid 12) := box19941_1_gram49_rightRows.map Grid.ofRows
private theorem box19941_1_gram49_right_eq : splitChild? row19941Orientation.signs box19941_1_gram49_run0 0 0 3 11 (-132902723294452) true = box19941_1_gram49_right := by decide +kernel

private def box19941_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram49_left.bind (run row19941Orientation.signs 3 0xb74174bab731))).map Grid.toRows)
private def box19941_1_gram50_run0 : Option (Grid 12) := box19941_1_gram50_run0Rows.map Grid.ofRows
private theorem box19941_1_gram50_run0_eq : (box19941_1_gram49_left.bind (run row19941Orientation.signs 3 0xb74174bab731)) = box19941_1_gram50_run0 := by decide +kernel

private theorem box19941_1_gram50_run : box19941_1_gram49_left.bind (run row19941Orientation.signs 3 0xb74174bab731) = box19941_1_gram50_run0 :=
  box19941_1_gram50_run0_eq

def box19941_1_gram50 : Tree 12 := .close 3 0xb74174bab731
private theorem box19941_1_gram50_checked : box19941_1_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram49_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram50_run (by decide +kernel)

private def box19941_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram49_right.bind (run row19941Orientation.signs 4 0xb052b210b231b031))).map Grid.toRows)
private def box19941_1_gram51_run0 : Option (Grid 12) := box19941_1_gram51_run0Rows.map Grid.ofRows
private theorem box19941_1_gram51_run0_eq : (box19941_1_gram49_right.bind (run row19941Orientation.signs 4 0xb052b210b231b031)) = box19941_1_gram51_run0 := by decide +kernel

private theorem box19941_1_gram51_run : box19941_1_gram49_right.bind (run row19941Orientation.signs 4 0xb052b210b231b031) = box19941_1_gram51_run0 :=
  box19941_1_gram51_run0_eq

private def box19941_1_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram51_run0 0 0 4 11 (85399659460456) false).map Grid.toRows)
private def box19941_1_gram51_left : Option (Grid 12) := box19941_1_gram51_leftRows.map Grid.ofRows
private theorem box19941_1_gram51_left_eq : splitChild? row19941Orientation.signs box19941_1_gram51_run0 0 0 4 11 (85399659460456) false = box19941_1_gram51_left := by decide +kernel

private def box19941_1_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram51_run0 0 0 4 11 (85399659460456) true).map Grid.toRows)
private def box19941_1_gram51_right : Option (Grid 12) := box19941_1_gram51_rightRows.map Grid.ofRows
private theorem box19941_1_gram51_right_eq : splitChild? row19941Orientation.signs box19941_1_gram51_run0 0 0 4 11 (85399659460456) true = box19941_1_gram51_right := by decide +kernel

private def box19941_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram51_left.bind (run row19941Orientation.signs 6 0xb253b210b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_1_gram52_run0 : Option (Grid 12) := box19941_1_gram52_run0Rows.map Grid.ofRows
private theorem box19941_1_gram52_run0_eq : (box19941_1_gram51_left.bind (run row19941Orientation.signs 6 0xb253b210b07370b1b7a1a1b4)) = box19941_1_gram52_run0 := by decide +kernel

private theorem box19941_1_gram52_run : box19941_1_gram51_left.bind (run row19941Orientation.signs 6 0xb253b210b07370b1b7a1a1b4) = box19941_1_gram52_run0 :=
  box19941_1_gram52_run0_eq

private def box19941_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram52_run0 0 0 1 11 (26020829667961) false).map Grid.toRows)
private def box19941_1_gram52_left : Option (Grid 12) := box19941_1_gram52_leftRows.map Grid.ofRows
private theorem box19941_1_gram52_left_eq : splitChild? row19941Orientation.signs box19941_1_gram52_run0 0 0 1 11 (26020829667961) false = box19941_1_gram52_left := by decide +kernel

private def box19941_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram52_run0 0 0 1 11 (26020829667961) true).map Grid.toRows)
private def box19941_1_gram52_right : Option (Grid 12) := box19941_1_gram52_rightRows.map Grid.ofRows
private theorem box19941_1_gram52_right_eq : splitChild? row19941Orientation.signs box19941_1_gram52_run0 0 0 1 11 (26020829667961) true = box19941_1_gram52_right := by decide +kernel

private def box19941_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram52_left.bind (run row19941Orientation.signs 29 0x327663858675869487b372535362653284b064306320321085b76052753243b172b140b1b7a1b7315321502121b0b310a1b487b371b3b052b031))).map Grid.toRows)
private def box19941_1_gram53_run0 : Option (Grid 12) := box19941_1_gram53_run0Rows.map Grid.ofRows
private theorem box19941_1_gram53_run0_eq : (box19941_1_gram52_left.bind (run row19941Orientation.signs 29 0x327663858675869487b372535362653284b064306320321085b76052753243b172b140b1b7a1b7315321502121b0b310a1b487b371b3b052b031)) = box19941_1_gram53_run0 := by decide +kernel

private theorem box19941_1_gram53_run : box19941_1_gram52_left.bind (run row19941Orientation.signs 29 0x327663858675869487b372535362653284b064306320321085b76052753243b172b140b1b7a1b7315321502121b0b310a1b487b371b3b052b031) = box19941_1_gram53_run0 :=
  box19941_1_gram53_run0_eq

def box19941_1_gram53 : Tree 12 := .close 29 0x327663858675869487b372535362653284b064306320321085b76052753243b172b140b1b7a1b7315321502121b0b310a1b487b371b3b052b031
private theorem box19941_1_gram53_checked : box19941_1_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram52_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram53_run (by decide +kernel)

private def box19941_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram52_right.bind (run row19941Orientation.signs 10 0x10b550b4b073b45354b143b170b1b7a1b051b731))).map Grid.toRows)
private def box19941_1_gram54_run0 : Option (Grid 12) := box19941_1_gram54_run0Rows.map Grid.ofRows
private theorem box19941_1_gram54_run0_eq : (box19941_1_gram52_right.bind (run row19941Orientation.signs 10 0x10b550b4b073b45354b143b170b1b7a1b051b731)) = box19941_1_gram54_run0 := by decide +kernel

private theorem box19941_1_gram54_run : box19941_1_gram52_right.bind (run row19941Orientation.signs 10 0x10b550b4b073b45354b143b170b1b7a1b051b731) = box19941_1_gram54_run0 :=
  box19941_1_gram54_run0_eq

def box19941_1_gram54 : Tree 12 := .close 10 0x10b550b4b073b45354b143b170b1b7a1b051b731
private theorem box19941_1_gram54_checked : box19941_1_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram52_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram54_run (by decide +kernel)

def box19941_1_gram52 : Tree 12 := .split 6 0xb253b210b07370b1b7a1a1b4 1 11 (26020829667961) box19941_1_gram53 box19941_1_gram54
private theorem box19941_1_gram52_checked : box19941_1_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram51_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram52_run box19941_1_gram52_left_eq box19941_1_gram52_right_eq box19941_1_gram53_checked box19941_1_gram54_checked

private def box19941_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram51_right.bind (run row19941Orientation.signs 32 0x91849164816461545463865384536453615365436152653263403210649885b784966085867575b486946052653287b021b0b78064303210649885b784b780b78675637575b4869487b374b3b073845350b2b0526052653274b170b140b1b7a1504121b0643085b784b754b7637575b487b374b371b3b073b253b0526052653274b170b140b1b7a15041b21054b7637575b474b371b3b073753274b172b170b1b7a1a1b454b143b140b1))).map Grid.toRows)
private def box19941_1_gram55_run0 : Option (Grid 12) := box19941_1_gram55_run0Rows.map Grid.ofRows
private theorem box19941_1_gram55_run0_eq : (box19941_1_gram51_right.bind (run row19941Orientation.signs 32 0x91849164816461545463865384536453615365436152653263403210649885b784966085867575b486946052653287b021b0b78064303210649885b784b780b78675637575b4869487b374b3b073845350b2b0526052653274b170b140b1b7a1504121b0643085b784b754b7637575b487b374b371b3b073b253b0526052653274b170b140b1b7a15041b21054b7637575b474b371b3b073753274b172b170b1b7a1a1b454b143b140b1)) = box19941_1_gram55_run0 := by decide +kernel

private def box19941_1_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram55_run0.bind (run row19941Orientation.signs 32 0x91849164816461545463865384536453615365436152653263403210649885b784966085867575b486946052653287b021b0b78064303210649885b784b780b78675637575b4869487b374b3b073845350b2b0526052653274b170b140b1b7a1504121b0643085b784b7))).map Grid.toRows)
private def box19941_1_gram55_run32 : Option (Grid 12) := box19941_1_gram55_run32Rows.map Grid.ofRows
private theorem box19941_1_gram55_run32_eq : (box19941_1_gram55_run0.bind (run row19941Orientation.signs 32 0x91849164816461545463865384536453615365436152653263403210649885b784966085867575b486946052653287b021b0b78064303210649885b784b780b78675637575b4869487b374b3b073845350b2b0526052653274b170b140b1b7a1504121b0643085b784b7)) = box19941_1_gram55_run32 := by decide +kernel

private def box19941_1_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram55_run32.bind (run row19941Orientation.signs 21 0x91849164816461545463865384536453615365436152653263403210649885b784966085867575b48694))).map Grid.toRows)
private def box19941_1_gram55_run64 : Option (Grid 12) := box19941_1_gram55_run64Rows.map Grid.ofRows
private theorem box19941_1_gram55_run64_eq : (box19941_1_gram55_run32.bind (run row19941Orientation.signs 21 0x91849164816461545463865384536453615365436152653263403210649885b784966085867575b48694)) = box19941_1_gram55_run64 := by decide +kernel

private theorem box19941_1_gram55_run : box19941_1_gram51_right.bind (run row19941Orientation.signs 85 0x91849164816461545463865384536453615365436152653263403210649885b784966085867575b486946052653287b021b0b78064303210649885b784b780b78675637575b4869487b374b3b073845350b2b0526052653274b170b140b1b7a1504121b0643085b784b754b7637575b487b374b371b3b073b253b0526052653274b170b140b1b7a15041b21054b7637575b474b371b3b073753274b172b170b1b7a1a1b454b143b140b1) = box19941_1_gram55_run64 :=
  run_from_eq row19941Orientation.signs 32 53 0x91849164816461545463865384536453615365436152653263403210649885b784966085867575b486946052653287b021b0b78064303210649885b784b780b78675637575b4869487b374b3b073845350b2b0526052653274b170b140b1b7a1504121b0643085b784b754b7637575b487b374b371b3b073b253b0526052653274b170b140b1b7a15041b21054b7637575b474b371b3b073753274b172b170b1b7a1a1b454b143b140b1 box19941_1_gram55_run0_eq (run_from_eq row19941Orientation.signs 32 21 0x91849164816461545463865384536453615365436152653263403210649885b784966085867575b486946052653287b021b0b78064303210649885b784b780b78675637575b4869487b374b3b073845350b2b0526052653274b170b140b1b7a1504121b0643085b784b7 box19941_1_gram55_run32_eq (box19941_1_gram55_run64_eq))

def box19941_1_gram55 : Tree 12 := .close 85 0x91849164816461545463865384536453615365436152653263403210649885b784966085867575b486946052653287b021b0b78064303210649885b784b780b78675637575b4869487b374b3b073845350b2b0526052653274b170b140b1b7a1504121b0643085b784b754b7637575b487b374b371b3b073b253b0526052653274b170b140b1b7a15041b21054b7637575b474b371b3b073753274b172b170b1b7a1a1b454b143b140b1
private theorem box19941_1_gram55_checked : box19941_1_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram51_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram55_run (by decide +kernel)

def box19941_1_gram51 : Tree 12 := .split 4 0xb052b210b231b031 4 11 (85399659460456) box19941_1_gram52 box19941_1_gram55
private theorem box19941_1_gram51_checked : box19941_1_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram49_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram51_run box19941_1_gram51_left_eq box19941_1_gram51_right_eq box19941_1_gram52_checked box19941_1_gram55_checked

def box19941_1_gram49 : Tree 12 := .split 6 0x43b774b1b7a1a1b4b051b731 3 11 (-132902723294452) box19941_1_gram50 box19941_1_gram51
private theorem box19941_1_gram49_checked : box19941_1_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram48_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram49_run box19941_1_gram49_left_eq box19941_1_gram49_right_eq box19941_1_gram50_checked box19941_1_gram51_checked

private def box19941_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram48_right.bind (run row19941Orientation.signs 13 0x753171b575b475a474b1b7a1b7a4a5b174b174baa1b454b1b731))).map Grid.toRows)
private def box19941_1_gram56_run0 : Option (Grid 12) := box19941_1_gram56_run0Rows.map Grid.ofRows
private theorem box19941_1_gram56_run0_eq : (box19941_1_gram48_right.bind (run row19941Orientation.signs 13 0x753171b575b475a474b1b7a1b7a4a5b174b174baa1b454b1b731)) = box19941_1_gram56_run0 := by decide +kernel

private theorem box19941_1_gram56_run : box19941_1_gram48_right.bind (run row19941Orientation.signs 13 0x753171b575b475a474b1b7a1b7a4a5b174b174baa1b454b1b731) = box19941_1_gram56_run0 :=
  box19941_1_gram56_run0_eq

def box19941_1_gram56 : Tree 12 := .close 13 0x753171b575b475a474b1b7a1b7a4a5b174b174baa1b454b1b731
private theorem box19941_1_gram56_checked : box19941_1_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram48_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram56_run (by decide +kernel)

def box19941_1_gram48 : Tree 12 := .split 0 0x0 1 11 (37896595626460) box19941_1_gram49 box19941_1_gram56
private theorem box19941_1_gram48_checked : box19941_1_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram48_run box19941_1_gram48_left_eq box19941_1_gram48_right_eq box19941_1_gram49_checked box19941_1_gram56_checked

def box19941_1_gram18 : Tree 12 := .split 0 0x0 4 11 (61648127543458) box19941_1_gram19 box19941_1_gram48
private theorem box19941_1_gram18_checked : box19941_1_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram18_run box19941_1_gram18_left_eq box19941_1_gram18_right_eq box19941_1_gram19_checked box19941_1_gram48_checked

def box19941_1_gram4 : Tree 12 := .split 0 0x0 3 11 (-156654255211450) box19941_1_gram5 box19941_1_gram18
theorem box19941_1_gram4_checked : box19941_1_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram4_run box19941_1_gram4_left_eq box19941_1_gram4_right_eq box19941_1_gram5_checked box19941_1_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
