module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02.Bounds

/-! # Gram checks for row 19941 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_2_gram4_run : box19941_2_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram3_left

private def box19941_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram3_left 0 0 3 11 (-156926711306594) false).map Grid.toRows)
private def box19941_2_gram4_left : Option (Grid 12) := box19941_2_gram4_leftRows.map Grid.ofRows
private theorem box19941_2_gram4_left_eq : splitChild? row19941Orientation.signs box19941_2_gram3_left 0 0 3 11 (-156926711306594) false = box19941_2_gram4_left := by decide +kernel

private def box19941_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram3_left 0 0 3 11 (-156926711306594) true).map Grid.toRows)
private def box19941_2_gram4_right : Option (Grid 12) := box19941_2_gram4_rightRows.map Grid.ofRows
private theorem box19941_2_gram4_right_eq : splitChild? row19941Orientation.signs box19941_2_gram3_left 0 0 3 11 (-156926711306594) true = box19941_2_gram4_right := by decide +kernel

private def box19941_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram4_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_2_gram5_run0 : Option (Grid 12) := box19941_2_gram5_run0Rows.map Grid.ofRows
private theorem box19941_2_gram5_run0_eq : (box19941_2_gram4_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_2_gram5_run0 := by decide +kernel

private theorem box19941_2_gram5_run : box19941_2_gram4_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_2_gram5_run0 :=
  box19941_2_gram5_run0_eq

private def box19941_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram5_run0 0 0 4 11 (62096059921958) false).map Grid.toRows)
private def box19941_2_gram5_left : Option (Grid 12) := box19941_2_gram5_leftRows.map Grid.ofRows
private theorem box19941_2_gram5_left_eq : splitChild? row19941Orientation.signs box19941_2_gram5_run0 0 0 4 11 (62096059921958) false = box19941_2_gram5_left := by decide +kernel

private def box19941_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram5_run0 0 0 4 11 (62096059921958) true).map Grid.toRows)
private def box19941_2_gram5_right : Option (Grid 12) := box19941_2_gram5_rightRows.map Grid.ofRows
private theorem box19941_2_gram5_right_eq : splitChild? row19941Orientation.signs box19941_2_gram5_run0 0 0 4 11 (62096059921958) true = box19941_2_gram5_right := by decide +kernel

private def box19941_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_2_gram6_run0 : Option (Grid 12) := box19941_2_gram6_run0Rows.map Grid.ofRows
private theorem box19941_2_gram6_run0_eq : (box19941_2_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_2_gram6_run0 := by decide +kernel

private theorem box19941_2_gram6_run : box19941_2_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_2_gram6_run0 :=
  box19941_2_gram6_run0_eq

private def box19941_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram6_run0 0 0 1 11 (38388397075799) false).map Grid.toRows)
private def box19941_2_gram6_left : Option (Grid 12) := box19941_2_gram6_leftRows.map Grid.ofRows
private theorem box19941_2_gram6_left_eq : splitChild? row19941Orientation.signs box19941_2_gram6_run0 0 0 1 11 (38388397075799) false = box19941_2_gram6_left := by decide +kernel

private def box19941_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram6_run0 0 0 1 11 (38388397075799) true).map Grid.toRows)
private def box19941_2_gram6_right : Option (Grid 12) := box19941_2_gram6_rightRows.map Grid.ofRows
private theorem box19941_2_gram6_right_eq : splitChild? row19941Orientation.signs box19941_2_gram6_run0 0 0 1 11 (38388397075799) true = box19941_2_gram6_right := by decide +kernel

private def box19941_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram6_left.bind (run row19941Orientation.signs 7 0x705175bab652a5b1b251b731b031))).map Grid.toRows)
private def box19941_2_gram7_run0 : Option (Grid 12) := box19941_2_gram7_run0Rows.map Grid.ofRows
private theorem box19941_2_gram7_run0_eq : (box19941_2_gram6_left.bind (run row19941Orientation.signs 7 0x705175bab652a5b1b251b731b031)) = box19941_2_gram7_run0 := by decide +kernel

private theorem box19941_2_gram7_run : box19941_2_gram6_left.bind (run row19941Orientation.signs 7 0x705175bab652a5b1b251b731b031) = box19941_2_gram7_run0 :=
  box19941_2_gram7_run0_eq

private def box19941_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram7_run0 0 0 3 11 (-180634374152753) false).map Grid.toRows)
private def box19941_2_gram7_left : Option (Grid 12) := box19941_2_gram7_leftRows.map Grid.ofRows
private theorem box19941_2_gram7_left_eq : splitChild? row19941Orientation.signs box19941_2_gram7_run0 0 0 3 11 (-180634374152753) false = box19941_2_gram7_left := by decide +kernel

private def box19941_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram7_run0 0 0 3 11 (-180634374152753) true).map Grid.toRows)
private def box19941_2_gram7_right : Option (Grid 12) := box19941_2_gram7_rightRows.map Grid.ofRows
private theorem box19941_2_gram7_right_eq : splitChild? row19941Orientation.signs box19941_2_gram7_run0 0 0 3 11 (-180634374152753) true = box19941_2_gram7_right := by decide +kernel

private def box19941_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram7_left.bind (run row19941Orientation.signs 15 0x6152653263b1b67121306120321061b460b4b0736153215353b1b671b731))).map Grid.toRows)
private def box19941_2_gram8_run0 : Option (Grid 12) := box19941_2_gram8_run0Rows.map Grid.ofRows
private theorem box19941_2_gram8_run0_eq : (box19941_2_gram7_left.bind (run row19941Orientation.signs 15 0x6152653263b1b67121306120321061b460b4b0736153215353b1b671b731)) = box19941_2_gram8_run0 := by decide +kernel

private theorem box19941_2_gram8_run : box19941_2_gram7_left.bind (run row19941Orientation.signs 15 0x6152653263b1b67121306120321061b460b4b0736153215353b1b671b731) = box19941_2_gram8_run0 :=
  box19941_2_gram8_run0_eq

def box19941_2_gram8 : Tree 12 := .close 15 0x6152653263b1b67121306120321061b460b4b0736153215353b1b671b731
private theorem box19941_2_gram8_checked : box19941_2_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram8_run (by decide +kernel)

private def box19941_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram7_right.bind (run row19941Orientation.signs 5 0x8173b07370b187b3b073))).map Grid.toRows)
private def box19941_2_gram9_run0 : Option (Grid 12) := box19941_2_gram9_run0Rows.map Grid.ofRows
private theorem box19941_2_gram9_run0_eq : (box19941_2_gram7_right.bind (run row19941Orientation.signs 5 0x8173b07370b187b3b073)) = box19941_2_gram9_run0 := by decide +kernel

private theorem box19941_2_gram9_run : box19941_2_gram7_right.bind (run row19941Orientation.signs 5 0x8173b07370b187b3b073) = box19941_2_gram9_run0 :=
  box19941_2_gram9_run0_eq

private def box19941_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram9_run0 0 0 4 11 (38388397075799) false).map Grid.toRows)
private def box19941_2_gram9_left : Option (Grid 12) := box19941_2_gram9_leftRows.map Grid.ofRows
private theorem box19941_2_gram9_left_eq : splitChild? row19941Orientation.signs box19941_2_gram9_run0 0 0 4 11 (38388397075799) false = box19941_2_gram9_left := by decide +kernel

private def box19941_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram9_run0 0 0 4 11 (38388397075799) true).map Grid.toRows)
private def box19941_2_gram9_right : Option (Grid 12) := box19941_2_gram9_rightRows.map Grid.ofRows
private theorem box19941_2_gram9_right_eq : splitChild? row19941Orientation.signs box19941_2_gram9_run0 0 0 4 11 (38388397075799) true = box19941_2_gram9_right := by decide +kernel

private theorem box19941_2_gram10_run : box19941_2_gram9_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram9_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram9_left

private def box19941_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram9_left 0 0 1 11 (26534565652719) false).map Grid.toRows)
private def box19941_2_gram10_left : Option (Grid 12) := box19941_2_gram10_leftRows.map Grid.ofRows
private theorem box19941_2_gram10_left_eq : splitChild? row19941Orientation.signs box19941_2_gram9_left 0 0 1 11 (26534565652719) false = box19941_2_gram10_left := by decide +kernel

private def box19941_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram9_left 0 0 1 11 (26534565652719) true).map Grid.toRows)
private def box19941_2_gram10_right : Option (Grid 12) := box19941_2_gram10_rightRows.map Grid.ofRows
private theorem box19941_2_gram10_right_eq : splitChild? row19941Orientation.signs box19941_2_gram9_left 0 0 1 11 (26534565652719) true = box19941_2_gram10_right := by decide +kernel

private def box19941_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram10_left.bind (run row19941Orientation.signs 32 0x864064988496869464b186b084b0b6526152b0526052653263b140b1b671b251502121306120321061b460b4b0732153b65264b153b170b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_2_gram11_run0 : Option (Grid 12) := box19941_2_gram11_run0Rows.map Grid.ofRows
private theorem box19941_2_gram11_run0_eq : (box19941_2_gram10_left.bind (run row19941Orientation.signs 32 0x864064988496869464b186b084b0b6526152b0526052653263b140b1b671b251502121306120321061b460b4b0732153b65264b153b170b140b1b671b251b731b031)) = box19941_2_gram11_run0 := by decide +kernel

private def box19941_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram11_run0.bind (run row19941Orientation.signs 1 0x8640))).map Grid.toRows)
private def box19941_2_gram11_run32 : Option (Grid 12) := box19941_2_gram11_run32Rows.map Grid.ofRows
private theorem box19941_2_gram11_run32_eq : (box19941_2_gram11_run0.bind (run row19941Orientation.signs 1 0x8640)) = box19941_2_gram11_run32 := by decide +kernel

private theorem box19941_2_gram11_run : box19941_2_gram10_left.bind (run row19941Orientation.signs 33 0x864064988496869464b186b084b0b6526152b0526052653263b140b1b671b251502121306120321061b460b4b0732153b65264b153b170b140b1b671b251b731b031) = box19941_2_gram11_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x864064988496869464b186b084b0b6526152b0526052653263b140b1b671b251502121306120321061b460b4b0732153b65264b153b170b140b1b671b251b731b031 box19941_2_gram11_run0_eq (box19941_2_gram11_run32_eq)

def box19941_2_gram11 : Tree 12 := .close 33 0x864064988496869464b186b084b0b6526152b0526052653263b140b1b671b251502121306120321061b460b4b0732153b65264b153b170b140b1b671b251b731b031
private theorem box19941_2_gram11_checked : box19941_2_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram11_run (by decide +kernel)

private def box19941_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram10_right.bind (run row19941Orientation.signs 32 0x8094906260529231903150212130321093b860b49184b9642153b65264b1b671b25184b021306120321061b460b481b3b073215364b153b170b140b1b671b731b031))).map Grid.toRows)
private def box19941_2_gram12_run0 : Option (Grid 12) := box19941_2_gram12_run0Rows.map Grid.ofRows
private theorem box19941_2_gram12_run0_eq : (box19941_2_gram10_right.bind (run row19941Orientation.signs 32 0x8094906260529231903150212130321093b860b49184b9642153b65264b1b671b25184b021306120321061b460b481b3b073215364b153b170b140b1b671b731b031)) = box19941_2_gram12_run0 := by decide +kernel

private def box19941_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram12_run0.bind (run row19941Orientation.signs 1 0x8094))).map Grid.toRows)
private def box19941_2_gram12_run32 : Option (Grid 12) := box19941_2_gram12_run32Rows.map Grid.ofRows
private theorem box19941_2_gram12_run32_eq : (box19941_2_gram12_run0.bind (run row19941Orientation.signs 1 0x8094)) = box19941_2_gram12_run32 := by decide +kernel

private theorem box19941_2_gram12_run : box19941_2_gram10_right.bind (run row19941Orientation.signs 33 0x8094906260529231903150212130321093b860b49184b9642153b65264b1b671b25184b021306120321061b460b481b3b073215364b153b170b140b1b671b731b031) = box19941_2_gram12_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x8094906260529231903150212130321093b860b49184b9642153b65264b1b671b25184b021306120321061b460b481b3b073215364b153b170b140b1b671b731b031 box19941_2_gram12_run0_eq (box19941_2_gram12_run32_eq)

def box19941_2_gram12 : Tree 12 := .close 33 0x8094906260529231903150212130321093b860b49184b9642153b65264b1b671b25184b021306120321061b460b481b3b073215364b153b170b140b1b671b731b031
private theorem box19941_2_gram12_checked : box19941_2_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram12_run (by decide +kernel)

def box19941_2_gram10 : Tree 12 := .split 0 0x0 1 11 (26534565652719) box19941_2_gram11 box19941_2_gram12
private theorem box19941_2_gram10_checked : box19941_2_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram10_run box19941_2_gram10_left_eq box19941_2_gram10_right_eq box19941_2_gram11_checked box19941_2_gram12_checked

private def box19941_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram9_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1))).map Grid.toRows)
private def box19941_2_gram13_run0 : Option (Grid 12) := box19941_2_gram13_run0Rows.map Grid.ofRows
private theorem box19941_2_gram13_run0_eq : (box19941_2_gram9_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1)) = box19941_2_gram13_run0 := by decide +kernel

private theorem box19941_2_gram13_run : box19941_2_gram9_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1) = box19941_2_gram13_run0 :=
  box19941_2_gram13_run0_eq

def box19941_2_gram13 : Tree 12 := .close 4 0x71baa1b4b7a474b1
private theorem box19941_2_gram13_checked : box19941_2_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram13_run (by decide +kernel)

def box19941_2_gram9 : Tree 12 := .split 5 0x8173b07370b187b3b073 4 11 (38388397075799) box19941_2_gram10 box19941_2_gram13
private theorem box19941_2_gram9_checked : box19941_2_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram9_run box19941_2_gram9_left_eq box19941_2_gram9_right_eq box19941_2_gram10_checked box19941_2_gram13_checked

def box19941_2_gram7 : Tree 12 := .split 7 0x705175bab652a5b1b251b731b031 3 11 (-180634374152753) box19941_2_gram8 box19941_2_gram9
private theorem box19941_2_gram7_checked : box19941_2_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram7_run box19941_2_gram7_left_eq box19941_2_gram7_right_eq box19941_2_gram8_checked box19941_2_gram9_checked

private def box19941_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram6_right.bind (run row19941Orientation.signs 32 0x61b460b464b1b671612061b460b4605264b1b671502121306120321061b460b42153605264b1b671502121306120321061b460b42153605264b1b671502121306120321061b460b44371215371838173b0737081b671b34161b487b381b364b143b1b3416153b65274b153b143b1b671b251b341b731b031))).map Grid.toRows)
private def box19941_2_gram14_run0 : Option (Grid 12) := box19941_2_gram14_run0Rows.map Grid.ofRows
private theorem box19941_2_gram14_run0_eq : (box19941_2_gram6_right.bind (run row19941Orientation.signs 32 0x61b460b464b1b671612061b460b4605264b1b671502121306120321061b460b42153605264b1b671502121306120321061b460b42153605264b1b671502121306120321061b460b44371215371838173b0737081b671b34161b487b381b364b143b1b3416153b65274b153b143b1b671b251b341b731b031)) = box19941_2_gram14_run0 := by decide +kernel

private def box19941_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram14_run0.bind (run row19941Orientation.signs 28 0x61b460b464b1b671612061b460b4605264b1b671502121306120321061b460b42153605264b1b671502121306120321061b460b421536052))).map Grid.toRows)
private def box19941_2_gram14_run32 : Option (Grid 12) := box19941_2_gram14_run32Rows.map Grid.ofRows
private theorem box19941_2_gram14_run32_eq : (box19941_2_gram14_run0.bind (run row19941Orientation.signs 28 0x61b460b464b1b671612061b460b4605264b1b671502121306120321061b460b42153605264b1b671502121306120321061b460b421536052)) = box19941_2_gram14_run32 := by decide +kernel

private theorem box19941_2_gram14_run : box19941_2_gram6_right.bind (run row19941Orientation.signs 60 0x61b460b464b1b671612061b460b4605264b1b671502121306120321061b460b42153605264b1b671502121306120321061b460b42153605264b1b671502121306120321061b460b44371215371838173b0737081b671b34161b487b381b364b143b1b3416153b65274b153b143b1b671b251b341b731b031) = box19941_2_gram14_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x61b460b464b1b671612061b460b4605264b1b671502121306120321061b460b42153605264b1b671502121306120321061b460b42153605264b1b671502121306120321061b460b44371215371838173b0737081b671b34161b487b381b364b143b1b3416153b65274b153b143b1b671b251b341b731b031 box19941_2_gram14_run0_eq (box19941_2_gram14_run32_eq)

private def box19941_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram14_run32 0 0 4 11 (38388397075799) false).map Grid.toRows)
private def box19941_2_gram14_left : Option (Grid 12) := box19941_2_gram14_leftRows.map Grid.ofRows
private theorem box19941_2_gram14_left_eq : splitChild? row19941Orientation.signs box19941_2_gram14_run32 0 0 4 11 (38388397075799) false = box19941_2_gram14_left := by decide +kernel

private def box19941_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram14_run32 0 0 4 11 (38388397075799) true).map Grid.toRows)
private def box19941_2_gram14_right : Option (Grid 12) := box19941_2_gram14_rightRows.map Grid.ofRows
private theorem box19941_2_gram14_right_eq : splitChild? row19941Orientation.signs box19941_2_gram14_run32 0 0 4 11 (38388397075799) true = box19941_2_gram14_right := by decide +kernel

private def box19941_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram14_left.bind (run row19941Orientation.signs 32 0x8496869464b1b671867184b061206498849661b460b4869471838173605264b150b140b1b671867184b0612061b460b487b381b3b07364b140b1b671b3416120))).map Grid.toRows)
private def box19941_2_gram15_run0 : Option (Grid 12) := box19941_2_gram15_run0Rows.map Grid.ofRows
private theorem box19941_2_gram15_run0_eq : (box19941_2_gram14_left.bind (run row19941Orientation.signs 32 0x8496869464b1b671867184b061206498849661b460b4869471838173605264b150b140b1b671867184b0612061b460b487b381b3b07364b140b1b671b3416120)) = box19941_2_gram15_run0 := by decide +kernel

private theorem box19941_2_gram15_run : box19941_2_gram14_left.bind (run row19941Orientation.signs 32 0x8496869464b1b671867184b061206498849661b460b4869471838173605264b150b140b1b671867184b0612061b460b487b381b3b07364b140b1b671b3416120) = box19941_2_gram15_run0 :=
  box19941_2_gram15_run0_eq

def box19941_2_gram15 : Tree 12 := .close 32 0x8496869464b1b671867184b061206498849661b460b4869471838173605264b150b140b1b671867184b0612061b460b487b381b3b07364b140b1b671b3416120
private theorem box19941_2_gram15_checked : box19941_2_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram15_run (by decide +kernel)

private def box19941_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram14_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_2_gram16_run0 : Option (Grid 12) := box19941_2_gram16_run0Rows.map Grid.ofRows
private theorem box19941_2_gram16_run0_eq : (box19941_2_gram14_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_2_gram16_run0 := by decide +kernel

private theorem box19941_2_gram16_run : box19941_2_gram14_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_2_gram16_run0 :=
  box19941_2_gram16_run0_eq

def box19941_2_gram16 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_2_gram16_checked : box19941_2_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram16_run (by decide +kernel)

def box19941_2_gram14 : Tree 12 := .split 60 0x61b460b464b1b671612061b460b4605264b1b671502121306120321061b460b42153605264b1b671502121306120321061b460b42153605264b1b671502121306120321061b460b44371215371838173b0737081b671b34161b487b381b364b143b1b3416153b65274b153b143b1b671b251b341b731b031 4 11 (38388397075799) box19941_2_gram15 box19941_2_gram16
private theorem box19941_2_gram14_checked : box19941_2_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram14_run box19941_2_gram14_left_eq box19941_2_gram14_right_eq box19941_2_gram15_checked box19941_2_gram16_checked

def box19941_2_gram6 : Tree 12 := .split 1 0xa1b4 1 11 (38388397075799) box19941_2_gram7 box19941_2_gram14
private theorem box19941_2_gram6_checked : box19941_2_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram6_run box19941_2_gram6_left_eq box19941_2_gram6_right_eq box19941_2_gram7_checked box19941_2_gram14_checked

private def box19941_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram5_right.bind (run row19941Orientation.signs 5 0xb47174ba71bab1a7a1b4))).map Grid.toRows)
private def box19941_2_gram17_run0 : Option (Grid 12) := box19941_2_gram17_run0Rows.map Grid.ofRows
private theorem box19941_2_gram17_run0_eq : (box19941_2_gram5_right.bind (run row19941Orientation.signs 5 0xb47174ba71bab1a7a1b4)) = box19941_2_gram17_run0 := by decide +kernel

private theorem box19941_2_gram17_run : box19941_2_gram5_right.bind (run row19941Orientation.signs 5 0xb47174ba71bab1a7a1b4) = box19941_2_gram17_run0 :=
  box19941_2_gram17_run0_eq

def box19941_2_gram17 : Tree 12 := .close 5 0xb47174ba71bab1a7a1b4
private theorem box19941_2_gram17_checked : box19941_2_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram17_run (by decide +kernel)

def box19941_2_gram5 : Tree 12 := .split 1 0xb731 4 11 (62096059921958) box19941_2_gram6 box19941_2_gram17
private theorem box19941_2_gram5_checked : box19941_2_gram5.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram5_run box19941_2_gram5_left_eq box19941_2_gram5_right_eq box19941_2_gram6_checked box19941_2_gram17_checked

private theorem box19941_2_gram18_run : box19941_2_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram4_right

private def box19941_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram4_right 0 0 4 11 (62096059921958) false).map Grid.toRows)
private def box19941_2_gram18_left : Option (Grid 12) := box19941_2_gram18_leftRows.map Grid.ofRows
private theorem box19941_2_gram18_left_eq : splitChild? row19941Orientation.signs box19941_2_gram4_right 0 0 4 11 (62096059921958) false = box19941_2_gram18_left := by decide +kernel

private def box19941_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram4_right 0 0 4 11 (62096059921958) true).map Grid.toRows)
private def box19941_2_gram18_right : Option (Grid 12) := box19941_2_gram18_rightRows.map Grid.ofRows
private theorem box19941_2_gram18_right_eq : splitChild? row19941Orientation.signs box19941_2_gram4_right 0 0 4 11 (62096059921958) true = box19941_2_gram18_right := by decide +kernel

private theorem box19941_2_gram19_run : box19941_2_gram18_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram18_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram18_left

private def box19941_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram18_left 0 0 1 11 (38388397075799) false).map Grid.toRows)
private def box19941_2_gram19_left : Option (Grid 12) := box19941_2_gram19_leftRows.map Grid.ofRows
private theorem box19941_2_gram19_left_eq : splitChild? row19941Orientation.signs box19941_2_gram18_left 0 0 1 11 (38388397075799) false = box19941_2_gram19_left := by decide +kernel

private def box19941_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram18_left 0 0 1 11 (38388397075799) true).map Grid.toRows)
private def box19941_2_gram19_right : Option (Grid 12) := box19941_2_gram19_rightRows.map Grid.ofRows
private theorem box19941_2_gram19_right_eq : splitChild? row19941Orientation.signs box19941_2_gram18_left 0 0 1 11 (38388397075799) true = box19941_2_gram19_right := by decide +kernel

private def box19941_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram19_left.bind (run row19941Orientation.signs 3 0x437174b1b051))).map Grid.toRows)
private def box19941_2_gram20_run0 : Option (Grid 12) := box19941_2_gram20_run0Rows.map Grid.ofRows
private theorem box19941_2_gram20_run0_eq : (box19941_2_gram19_left.bind (run row19941Orientation.signs 3 0x437174b1b051)) = box19941_2_gram20_run0 := by decide +kernel

private theorem box19941_2_gram20_run : box19941_2_gram19_left.bind (run row19941Orientation.signs 3 0x437174b1b051) = box19941_2_gram20_run0 :=
  box19941_2_gram20_run0_eq

private def box19941_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram20_run0 0 0 3 11 (-133219048460435) false).map Grid.toRows)
private def box19941_2_gram20_left : Option (Grid 12) := box19941_2_gram20_leftRows.map Grid.ofRows
private theorem box19941_2_gram20_left_eq : splitChild? row19941Orientation.signs box19941_2_gram20_run0 0 0 3 11 (-133219048460435) false = box19941_2_gram20_left := by decide +kernel

private def box19941_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram20_run0 0 0 3 11 (-133219048460435) true).map Grid.toRows)
private def box19941_2_gram20_right : Option (Grid 12) := box19941_2_gram20_rightRows.map Grid.ofRows
private theorem box19941_2_gram20_right_eq : splitChild? row19941Orientation.signs box19941_2_gram20_run0 0 0 3 11 (-133219048460435) true = box19941_2_gram20_right := by decide +kernel

private def box19941_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram20_left.bind (run row19941Orientation.signs 7 0xb031b0737083857393b887b3b731))).map Grid.toRows)
private def box19941_2_gram21_run0 : Option (Grid 12) := box19941_2_gram21_run0Rows.map Grid.ofRows
private theorem box19941_2_gram21_run0_eq : (box19941_2_gram20_left.bind (run row19941Orientation.signs 7 0xb031b0737083857393b887b3b731)) = box19941_2_gram21_run0 := by decide +kernel

private theorem box19941_2_gram21_run : box19941_2_gram20_left.bind (run row19941Orientation.signs 7 0xb031b0737083857393b887b3b731) = box19941_2_gram21_run0 :=
  box19941_2_gram21_run0_eq

private def box19941_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram21_run0 0 0 4 11 (38388397075799) false).map Grid.toRows)
private def box19941_2_gram21_left : Option (Grid 12) := box19941_2_gram21_leftRows.map Grid.ofRows
private theorem box19941_2_gram21_left_eq : splitChild? row19941Orientation.signs box19941_2_gram21_run0 0 0 4 11 (38388397075799) false = box19941_2_gram21_left := by decide +kernel

private def box19941_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram21_run0 0 0 4 11 (38388397075799) true).map Grid.toRows)
private def box19941_2_gram21_right : Option (Grid 12) := box19941_2_gram21_rightRows.map Grid.ofRows
private theorem box19941_2_gram21_right_eq : splitChild? row19941Orientation.signs box19941_2_gram21_run0 0 0 4 11 (38388397075799) true = box19941_2_gram21_right := by decide +kernel

private theorem box19941_2_gram22_run : box19941_2_gram21_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram21_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram21_left

private def box19941_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram21_left 0 0 1 11 (26534565652719) false).map Grid.toRows)
private def box19941_2_gram22_left : Option (Grid 12) := box19941_2_gram22_leftRows.map Grid.ofRows
private theorem box19941_2_gram22_left_eq : splitChild? row19941Orientation.signs box19941_2_gram21_left 0 0 1 11 (26534565652719) false = box19941_2_gram22_left := by decide +kernel

private def box19941_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram21_left 0 0 1 11 (26534565652719) true).map Grid.toRows)
private def box19941_2_gram22_right : Option (Grid 12) := box19941_2_gram22_rightRows.map Grid.ofRows
private theorem box19941_2_gram22_right_eq : splitChild? row19941Orientation.signs box19941_2_gram21_left 0 0 1 11 (26534565652719) true = box19941_2_gram22_right := by decide +kernel

private def box19941_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram22_left.bind (run row19941Orientation.signs 22 0x4390934093b89083b94390626032324093b84296b943924364b093b8b943b65243b142b140b1b671b251b031))).map Grid.toRows)
private def box19941_2_gram23_run0 : Option (Grid 12) := box19941_2_gram23_run0Rows.map Grid.ofRows
private theorem box19941_2_gram23_run0_eq : (box19941_2_gram22_left.bind (run row19941Orientation.signs 22 0x4390934093b89083b94390626032324093b84296b943924364b093b8b943b65243b142b140b1b671b251b031)) = box19941_2_gram23_run0 := by decide +kernel

private theorem box19941_2_gram23_run : box19941_2_gram22_left.bind (run row19941Orientation.signs 22 0x4390934093b89083b94390626032324093b84296b943924364b093b8b943b65243b142b140b1b671b251b031) = box19941_2_gram23_run0 :=
  box19941_2_gram23_run0_eq

def box19941_2_gram23 : Tree 12 := .close 22 0x4390934093b89083b94390626032324093b84296b943924364b093b8b943b65243b142b140b1b671b251b031
private theorem box19941_2_gram23_checked : box19941_2_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram23_run (by decide +kernel)

private def box19941_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram22_right.bind (run row19941Orientation.signs 28 0xb196b98661b561b48694b654653263b1b67186b064b061b0b6409184605250b1b67184b081b050b481b3b65254b140b1b251b051b731b031))).map Grid.toRows)
private def box19941_2_gram24_run0 : Option (Grid 12) := box19941_2_gram24_run0Rows.map Grid.ofRows
private theorem box19941_2_gram24_run0_eq : (box19941_2_gram22_right.bind (run row19941Orientation.signs 28 0xb196b98661b561b48694b654653263b1b67186b064b061b0b6409184605250b1b67184b081b050b481b3b65254b140b1b251b051b731b031)) = box19941_2_gram24_run0 := by decide +kernel

private theorem box19941_2_gram24_run : box19941_2_gram22_right.bind (run row19941Orientation.signs 28 0xb196b98661b561b48694b654653263b1b67186b064b061b0b6409184605250b1b67184b081b050b481b3b65254b140b1b251b051b731b031) = box19941_2_gram24_run0 :=
  box19941_2_gram24_run0_eq

def box19941_2_gram24 : Tree 12 := .close 28 0xb196b98661b561b48694b654653263b1b67186b064b061b0b6409184605250b1b67184b081b050b481b3b65254b140b1b251b051b731b031
private theorem box19941_2_gram24_checked : box19941_2_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram24_run (by decide +kernel)

def box19941_2_gram22 : Tree 12 := .split 0 0x0 1 11 (26534565652719) box19941_2_gram23 box19941_2_gram24
private theorem box19941_2_gram22_checked : box19941_2_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram22_run box19941_2_gram22_left_eq box19941_2_gram22_right_eq box19941_2_gram23_checked box19941_2_gram24_checked

private def box19941_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram21_right.bind (run row19941Orientation.signs 31 0x64988496869464536498849686756475637586946453653285b763756532637587b343b184b075ba43b7b073a5b174b170b1b7a174baa1b4b7a474b154b1))).map Grid.toRows)
private def box19941_2_gram25_run0 : Option (Grid 12) := box19941_2_gram25_run0Rows.map Grid.ofRows
private theorem box19941_2_gram25_run0_eq : (box19941_2_gram21_right.bind (run row19941Orientation.signs 31 0x64988496869464536498849686756475637586946453653285b763756532637587b343b184b075ba43b7b073a5b174b170b1b7a174baa1b4b7a474b154b1)) = box19941_2_gram25_run0 := by decide +kernel

private theorem box19941_2_gram25_run : box19941_2_gram21_right.bind (run row19941Orientation.signs 31 0x64988496869464536498849686756475637586946453653285b763756532637587b343b184b075ba43b7b073a5b174b170b1b7a174baa1b4b7a474b154b1) = box19941_2_gram25_run0 :=
  box19941_2_gram25_run0_eq

def box19941_2_gram25 : Tree 12 := .close 31 0x64988496869464536498849686756475637586946453653285b763756532637587b343b184b075ba43b7b073a5b174b170b1b7a174baa1b4b7a474b154b1
private theorem box19941_2_gram25_checked : box19941_2_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram25_run (by decide +kernel)

def box19941_2_gram21 : Tree 12 := .split 7 0xb031b0737083857393b887b3b731 4 11 (38388397075799) box19941_2_gram22 box19941_2_gram25
private theorem box19941_2_gram21_checked : box19941_2_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram21_run box19941_2_gram21_left_eq box19941_2_gram21_right_eq box19941_2_gram22_checked box19941_2_gram25_checked

private def box19941_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram20_right.bind (run row19941Orientation.signs 6 0xb05281b0b210b052b231b031))).map Grid.toRows)
private def box19941_2_gram26_run0 : Option (Grid 12) := box19941_2_gram26_run0Rows.map Grid.ofRows
private theorem box19941_2_gram26_run0_eq : (box19941_2_gram20_right.bind (run row19941Orientation.signs 6 0xb05281b0b210b052b231b031)) = box19941_2_gram26_run0 := by decide +kernel

private theorem box19941_2_gram26_run : box19941_2_gram20_right.bind (run row19941Orientation.signs 6 0xb05281b0b210b052b231b031) = box19941_2_gram26_run0 :=
  box19941_2_gram26_run0_eq

private def box19941_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram26_run0 0 0 4 11 (38388397075799) false).map Grid.toRows)
private def box19941_2_gram26_left : Option (Grid 12) := box19941_2_gram26_leftRows.map Grid.ofRows
private theorem box19941_2_gram26_left_eq : splitChild? row19941Orientation.signs box19941_2_gram26_run0 0 0 4 11 (38388397075799) false = box19941_2_gram26_left := by decide +kernel

private def box19941_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram26_run0 0 0 4 11 (38388397075799) true).map Grid.toRows)
private def box19941_2_gram26_right : Option (Grid 12) := box19941_2_gram26_rightRows.map Grid.ofRows
private theorem box19941_2_gram26_right_eq : splitChild? row19941Orientation.signs box19941_2_gram26_run0 0 0 4 11 (38388397075799) true = box19941_2_gram26_right := by decide +kernel

private theorem box19941_2_gram27_run : box19941_2_gram26_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram26_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram26_left

private def box19941_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram26_left 0 0 1 11 (26534565652719) false).map Grid.toRows)
private def box19941_2_gram27_left : Option (Grid 12) := box19941_2_gram27_leftRows.map Grid.ofRows
private theorem box19941_2_gram27_left_eq : splitChild? row19941Orientation.signs box19941_2_gram26_left 0 0 1 11 (26534565652719) false = box19941_2_gram27_left := by decide +kernel

private def box19941_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram26_left 0 0 1 11 (26534565652719) true).map Grid.toRows)
private def box19941_2_gram27_right : Option (Grid 12) := box19941_2_gram27_rightRows.map Grid.ofRows
private theorem box19941_2_gram27_right_eq : splitChild? row19941Orientation.signs box19941_2_gram26_left 0 0 1 11 (26534565652719) true = box19941_2_gram27_right := by decide +kernel

private def box19941_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram27_left.bind (run row19941Orientation.signs 19 0x90439062605290326032321093b8b9439243502142b021b093b8b94343b142b140b1b031b210))).map Grid.toRows)
private def box19941_2_gram28_run0 : Option (Grid 12) := box19941_2_gram28_run0Rows.map Grid.ofRows
private theorem box19941_2_gram28_run0_eq : (box19941_2_gram27_left.bind (run row19941Orientation.signs 19 0x90439062605290326032321093b8b9439243502142b021b093b8b94343b142b140b1b031b210)) = box19941_2_gram28_run0 := by decide +kernel

private theorem box19941_2_gram28_run : box19941_2_gram27_left.bind (run row19941Orientation.signs 19 0x90439062605290326032321093b8b9439243502142b021b093b8b94343b142b140b1b031b210) = box19941_2_gram28_run0 :=
  box19941_2_gram28_run0_eq

def box19941_2_gram28 : Tree 12 := .close 19 0x90439062605290326032321093b8b9439243502142b021b093b8b94343b142b140b1b031b210
private theorem box19941_2_gram28_checked : box19941_2_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram28_run (by decide +kernel)

private def box19941_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram27_right.bind (run row19941Orientation.signs 5 0xb43043b554b143b1b051))).map Grid.toRows)
private def box19941_2_gram29_run0 : Option (Grid 12) := box19941_2_gram29_run0Rows.map Grid.ofRows
private theorem box19941_2_gram29_run0_eq : (box19941_2_gram27_right.bind (run row19941Orientation.signs 5 0xb43043b554b143b1b051)) = box19941_2_gram29_run0 := by decide +kernel

private theorem box19941_2_gram29_run : box19941_2_gram27_right.bind (run row19941Orientation.signs 5 0xb43043b554b143b1b051) = box19941_2_gram29_run0 :=
  box19941_2_gram29_run0_eq

def box19941_2_gram29 : Tree 12 := .close 5 0xb43043b554b143b1b051
private theorem box19941_2_gram29_checked : box19941_2_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram29_run (by decide +kernel)

def box19941_2_gram27 : Tree 12 := .split 0 0x0 1 11 (26534565652719) box19941_2_gram28 box19941_2_gram29
private theorem box19941_2_gram27_checked : box19941_2_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram27_run box19941_2_gram27_left_eq box19941_2_gram27_right_eq box19941_2_gram28_checked box19941_2_gram29_checked

private theorem box19941_2_gram30_run : box19941_2_gram26_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram26_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram26_right

private def box19941_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram26_right 0 0 1 11 (26534565652719) false).map Grid.toRows)
private def box19941_2_gram30_left : Option (Grid 12) := box19941_2_gram30_leftRows.map Grid.ofRows
private theorem box19941_2_gram30_left_eq : splitChild? row19941Orientation.signs box19941_2_gram26_right 0 0 1 11 (26534565652719) false = box19941_2_gram30_left := by decide +kernel

private def box19941_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram26_right 0 0 1 11 (26534565652719) true).map Grid.toRows)
private def box19941_2_gram30_right : Option (Grid 12) := box19941_2_gram30_rightRows.map Grid.ofRows
private theorem box19941_2_gram30_right_eq : splitChild? row19941Orientation.signs box19941_2_gram26_right 0 0 1 11 (26534565652719) true = box19941_2_gram30_right := by decide +kernel

private def box19941_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram30_left.bind (run row19941Orientation.signs 32 0xb680b64086406430649884966085869486526052653240b1b671b7318231502184b021b0643063206120b3103210b0526052653285b140b1502121b0632081b3b253b652b052605243b150b1b031b210))).map Grid.toRows)
private def box19941_2_gram31_run0 : Option (Grid 12) := box19941_2_gram31_run0Rows.map Grid.ofRows
private theorem box19941_2_gram31_run0_eq : (box19941_2_gram30_left.bind (run row19941Orientation.signs 32 0xb680b64086406430649884966085869486526052653240b1b671b7318231502184b021b0643063206120b3103210b0526052653285b140b1502121b0632081b3b253b652b052605243b150b1b031b210)) = box19941_2_gram31_run0 := by decide +kernel

private def box19941_2_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram31_run0.bind (run row19941Orientation.signs 8 0xb680b640864064306498849660858694))).map Grid.toRows)
private def box19941_2_gram31_run32 : Option (Grid 12) := box19941_2_gram31_run32Rows.map Grid.ofRows
private theorem box19941_2_gram31_run32_eq : (box19941_2_gram31_run0.bind (run row19941Orientation.signs 8 0xb680b640864064306498849660858694)) = box19941_2_gram31_run32 := by decide +kernel

private theorem box19941_2_gram31_run : box19941_2_gram30_left.bind (run row19941Orientation.signs 40 0xb680b64086406430649884966085869486526052653240b1b671b7318231502184b021b0643063206120b3103210b0526052653285b140b1502121b0632081b3b253b652b052605243b150b1b031b210) = box19941_2_gram31_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0xb680b64086406430649884966085869486526052653240b1b671b7318231502184b021b0643063206120b3103210b0526052653285b140b1502121b0632081b3b253b652b052605243b150b1b031b210 box19941_2_gram31_run0_eq (box19941_2_gram31_run32_eq)

def box19941_2_gram31 : Tree 12 := .close 40 0xb680b64086406430649884966085869486526052653240b1b671b7318231502184b021b0643063206120b3103210b0526052653285b140b1502121b0632081b3b253b652b052605243b150b1b031b210
private theorem box19941_2_gram31_checked : box19941_2_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram31_run (by decide +kernel)

private def box19941_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram30_right.bind (run row19941Orientation.signs 4 0x543143b554b143b1))).map Grid.toRows)
private def box19941_2_gram32_run0 : Option (Grid 12) := box19941_2_gram32_run0Rows.map Grid.ofRows
private theorem box19941_2_gram32_run0_eq : (box19941_2_gram30_right.bind (run row19941Orientation.signs 4 0x543143b554b143b1)) = box19941_2_gram32_run0 := by decide +kernel

private theorem box19941_2_gram32_run : box19941_2_gram30_right.bind (run row19941Orientation.signs 4 0x543143b554b143b1) = box19941_2_gram32_run0 :=
  box19941_2_gram32_run0_eq

def box19941_2_gram32 : Tree 12 := .close 4 0x543143b554b143b1
private theorem box19941_2_gram32_checked : box19941_2_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram32_run (by decide +kernel)

def box19941_2_gram30 : Tree 12 := .split 0 0x0 1 11 (26534565652719) box19941_2_gram31 box19941_2_gram32
private theorem box19941_2_gram30_checked : box19941_2_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram30_run box19941_2_gram30_left_eq box19941_2_gram30_right_eq box19941_2_gram31_checked box19941_2_gram32_checked

def box19941_2_gram26 : Tree 12 := .split 6 0xb05281b0b210b052b231b031 4 11 (38388397075799) box19941_2_gram27 box19941_2_gram30
private theorem box19941_2_gram26_checked : box19941_2_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram26_run box19941_2_gram26_left_eq box19941_2_gram26_right_eq box19941_2_gram27_checked box19941_2_gram30_checked

def box19941_2_gram20 : Tree 12 := .split 3 0x437174b1b051 3 11 (-133219048460435) box19941_2_gram21 box19941_2_gram26
private theorem box19941_2_gram20_checked : box19941_2_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram20_run box19941_2_gram20_left_eq box19941_2_gram20_right_eq box19941_2_gram21_checked box19941_2_gram26_checked

private def box19941_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram19_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_2_gram33_run0 : Option (Grid 12) := box19941_2_gram33_run0Rows.map Grid.ofRows
private theorem box19941_2_gram33_run0_eq : (box19941_2_gram19_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_2_gram33_run0 := by decide +kernel

private theorem box19941_2_gram33_run : box19941_2_gram19_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_2_gram33_run0 :=
  box19941_2_gram33_run0_eq

private def box19941_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram33_run0 0 0 3 11 (-133219048460435) false).map Grid.toRows)
private def box19941_2_gram33_left : Option (Grid 12) := box19941_2_gram33_leftRows.map Grid.ofRows
private theorem box19941_2_gram33_left_eq : splitChild? row19941Orientation.signs box19941_2_gram33_run0 0 0 3 11 (-133219048460435) false = box19941_2_gram33_left := by decide +kernel

private def box19941_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram33_run0 0 0 3 11 (-133219048460435) true).map Grid.toRows)
private def box19941_2_gram33_right : Option (Grid 12) := box19941_2_gram33_rightRows.map Grid.ofRows
private theorem box19941_2_gram33_right_eq : splitChild? row19941Orientation.signs box19941_2_gram33_run0 0 0 3 11 (-133219048460435) true = box19941_2_gram33_right := by decide +kernel

private def box19941_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram33_left.bind (run row19941Orientation.signs 4 0x817393b887b3b731))).map Grid.toRows)
private def box19941_2_gram34_run0 : Option (Grid 12) := box19941_2_gram34_run0Rows.map Grid.ofRows
private theorem box19941_2_gram34_run0_eq : (box19941_2_gram33_left.bind (run row19941Orientation.signs 4 0x817393b887b3b731)) = box19941_2_gram34_run0 := by decide +kernel

private theorem box19941_2_gram34_run : box19941_2_gram33_left.bind (run row19941Orientation.signs 4 0x817393b887b3b731) = box19941_2_gram34_run0 :=
  box19941_2_gram34_run0_eq

private def box19941_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram34_run0 0 0 4 11 (38388397075799) false).map Grid.toRows)
private def box19941_2_gram34_left : Option (Grid 12) := box19941_2_gram34_leftRows.map Grid.ofRows
private theorem box19941_2_gram34_left_eq : splitChild? row19941Orientation.signs box19941_2_gram34_run0 0 0 4 11 (38388397075799) false = box19941_2_gram34_left := by decide +kernel

private def box19941_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram34_run0 0 0 4 11 (38388397075799) true).map Grid.toRows)
private def box19941_2_gram34_right : Option (Grid 12) := box19941_2_gram34_rightRows.map Grid.ofRows
private theorem box19941_2_gram34_right_eq : splitChild? row19941Orientation.signs box19941_2_gram34_run0 0 0 4 11 (38388397075799) true = box19941_2_gram34_right := by decide +kernel

private def box19941_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram34_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1))).map Grid.toRows)
private def box19941_2_gram35_run0 : Option (Grid 12) := box19941_2_gram35_run0Rows.map Grid.ofRows
private theorem box19941_2_gram35_run0_eq : (box19941_2_gram34_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1)) = box19941_2_gram35_run0 := by decide +kernel

private theorem box19941_2_gram35_run : box19941_2_gram34_left.bind (run row19941Orientation.signs 5 0xb073705175baa5b454b1) = box19941_2_gram35_run0 :=
  box19941_2_gram35_run0_eq

private def box19941_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram35_run0 0 0 1 11 (50242228498878) false).map Grid.toRows)
private def box19941_2_gram35_left : Option (Grid 12) := box19941_2_gram35_leftRows.map Grid.ofRows
private theorem box19941_2_gram35_left_eq : splitChild? row19941Orientation.signs box19941_2_gram35_run0 0 0 1 11 (50242228498878) false = box19941_2_gram35_left := by decide +kernel

private def box19941_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram35_run0 0 0 1 11 (50242228498878) true).map Grid.toRows)
private def box19941_2_gram35_right : Option (Grid 12) := box19941_2_gram35_rightRows.map Grid.ofRows
private theorem box19941_2_gram35_right_eq : splitChild? row19941Orientation.signs box19941_2_gram35_run0 0 0 1 11 (50242228498878) true = box19941_2_gram35_right := by decide +kernel

private def box19941_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram35_left.bind (run row19941Orientation.signs 22 0x869464b1612061b460b464b16532b67184b063206120605250b140b1b073b65274b154b170b1b251b051b731))).map Grid.toRows)
private def box19941_2_gram36_run0 : Option (Grid 12) := box19941_2_gram36_run0Rows.map Grid.ofRows
private theorem box19941_2_gram36_run0_eq : (box19941_2_gram35_left.bind (run row19941Orientation.signs 22 0x869464b1612061b460b464b16532b67184b063206120605250b140b1b073b65274b154b170b1b251b051b731)) = box19941_2_gram36_run0 := by decide +kernel

private theorem box19941_2_gram36_run : box19941_2_gram35_left.bind (run row19941Orientation.signs 22 0x869464b1612061b460b464b16532b67184b063206120605250b140b1b073b65274b154b170b1b251b051b731) = box19941_2_gram36_run0 :=
  box19941_2_gram36_run0_eq

private def box19941_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram36_run0 0 0 3 11 (-145072879883515) false).map Grid.toRows)
private def box19941_2_gram36_left : Option (Grid 12) := box19941_2_gram36_leftRows.map Grid.ofRows
private theorem box19941_2_gram36_left_eq : splitChild? row19941Orientation.signs box19941_2_gram36_run0 0 0 3 11 (-145072879883515) false = box19941_2_gram36_left := by decide +kernel

private def box19941_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram36_run0 0 0 3 11 (-145072879883515) true).map Grid.toRows)
private def box19941_2_gram36_right : Option (Grid 12) := box19941_2_gram36_rightRows.map Grid.ofRows
private theorem box19941_2_gram36_right_eq : splitChild? row19941Orientation.signs box19941_2_gram36_run0 0 0 3 11 (-145072879883515) true = box19941_2_gram36_right := by decide +kernel

private def box19941_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram36_left.bind (run row19941Orientation.signs 32 0x90849064906292719761903164b061b0b68064988496869491849764605264b150b140b1b671867184b07430612061b460b487b381b3b07343b1b671b731b031))).map Grid.toRows)
private def box19941_2_gram37_run0 : Option (Grid 12) := box19941_2_gram37_run0Rows.map Grid.ofRows
private theorem box19941_2_gram37_run0_eq : (box19941_2_gram36_left.bind (run row19941Orientation.signs 32 0x90849064906292719761903164b061b0b68064988496869491849764605264b150b140b1b671867184b07430612061b460b487b381b3b07343b1b671b731b031)) = box19941_2_gram37_run0 := by decide +kernel

private theorem box19941_2_gram37_run : box19941_2_gram36_left.bind (run row19941Orientation.signs 32 0x90849064906292719761903164b061b0b68064988496869491849764605264b150b140b1b671867184b07430612061b460b487b381b3b07343b1b671b731b031) = box19941_2_gram37_run0 :=
  box19941_2_gram37_run0_eq

def box19941_2_gram37 : Tree 12 := .close 32 0x90849064906292719761903164b061b0b68064988496869491849764605264b150b140b1b671867184b07430612061b460b487b381b3b07343b1b671b731b031
private theorem box19941_2_gram37_checked : box19941_2_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram37_run (by decide +kernel)

private def box19941_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram36_right.bind (run row19941Orientation.signs 11 0xb651b64161b0b680654080b3605260b150b140b1b031))).map Grid.toRows)
private def box19941_2_gram38_run0 : Option (Grid 12) := box19941_2_gram38_run0Rows.map Grid.ofRows
private theorem box19941_2_gram38_run0_eq : (box19941_2_gram36_right.bind (run row19941Orientation.signs 11 0xb651b64161b0b680654080b3605260b150b140b1b031)) = box19941_2_gram38_run0 := by decide +kernel

private theorem box19941_2_gram38_run : box19941_2_gram36_right.bind (run row19941Orientation.signs 11 0xb651b64161b0b680654080b3605260b150b140b1b031) = box19941_2_gram38_run0 :=
  box19941_2_gram38_run0_eq

def box19941_2_gram38 : Tree 12 := .close 11 0xb651b64161b0b680654080b3605260b150b140b1b031
private theorem box19941_2_gram38_checked : box19941_2_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram38_run (by decide +kernel)

def box19941_2_gram36 : Tree 12 := .split 22 0x869464b1612061b460b464b16532b67184b063206120605250b140b1b073b65274b154b170b1b251b051b731 3 11 (-145072879883515) box19941_2_gram37 box19941_2_gram38
private theorem box19941_2_gram36_checked : box19941_2_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram35_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram36_run box19941_2_gram36_left_eq box19941_2_gram36_right_eq box19941_2_gram37_checked box19941_2_gram38_checked

private def box19941_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram35_right.bind (run row19941Orientation.signs 32 0x869464b1b67161b4b67161b464b1b671612061b460b4b671612061b460b464b1b671612061b460b4b671612061b460b4653264b1b67184b06320612060b47183605250b140b1b67181b3b073b65270b1b251b051b731))).map Grid.toRows)
private def box19941_2_gram39_run0 : Option (Grid 12) := box19941_2_gram39_run0Rows.map Grid.ofRows
private theorem box19941_2_gram39_run0_eq : (box19941_2_gram35_right.bind (run row19941Orientation.signs 32 0x869464b1b67161b4b67161b464b1b671612061b460b4b671612061b460b464b1b671612061b460b4b671612061b460b4653264b1b67184b06320612060b47183605250b140b1b67181b3b073b65270b1b251b051b731)) = box19941_2_gram39_run0 := by decide +kernel

private def box19941_2_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram39_run0.bind (run row19941Orientation.signs 11 0x869464b1b67161b4b67161b464b1b671612061b460b4))).map Grid.toRows)
private def box19941_2_gram39_run32 : Option (Grid 12) := box19941_2_gram39_run32Rows.map Grid.ofRows
private theorem box19941_2_gram39_run32_eq : (box19941_2_gram39_run0.bind (run row19941Orientation.signs 11 0x869464b1b67161b4b67161b464b1b671612061b460b4)) = box19941_2_gram39_run32 := by decide +kernel

private theorem box19941_2_gram39_run : box19941_2_gram35_right.bind (run row19941Orientation.signs 43 0x869464b1b67161b4b67161b464b1b671612061b460b4b671612061b460b464b1b671612061b460b4b671612061b460b4653264b1b67184b06320612060b47183605250b140b1b67181b3b073b65270b1b251b051b731) = box19941_2_gram39_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x869464b1b67161b4b67161b464b1b671612061b460b4b671612061b460b464b1b671612061b460b4b671612061b460b4653264b1b67184b06320612060b47183605250b140b1b67181b3b073b65270b1b251b051b731 box19941_2_gram39_run0_eq (box19941_2_gram39_run32_eq)

private def box19941_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram39_run32 0 0 3 11 (-145072879883515) false).map Grid.toRows)
private def box19941_2_gram39_left : Option (Grid 12) := box19941_2_gram39_leftRows.map Grid.ofRows
private theorem box19941_2_gram39_left_eq : splitChild? row19941Orientation.signs box19941_2_gram39_run32 0 0 3 11 (-145072879883515) false = box19941_2_gram39_left := by decide +kernel

private def box19941_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram39_run32 0 0 3 11 (-145072879883515) true).map Grid.toRows)
private def box19941_2_gram39_right : Option (Grid 12) := box19941_2_gram39_rightRows.map Grid.ofRows
private theorem box19941_2_gram39_right_eq : splitChild? row19941Orientation.signs box19941_2_gram39_run32 0 0 3 11 (-145072879883515) true = box19941_2_gram39_right := by decide +kernel

private def box19941_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram39_left.bind (run row19941Orientation.signs 15 0x80949062605250b140b19231903184b093b860b4918481b3b073b631b031))).map Grid.toRows)
private def box19941_2_gram40_run0 : Option (Grid 12) := box19941_2_gram40_run0Rows.map Grid.ofRows
private theorem box19941_2_gram40_run0_eq : (box19941_2_gram39_left.bind (run row19941Orientation.signs 15 0x80949062605250b140b19231903184b093b860b4918481b3b073b631b031)) = box19941_2_gram40_run0 := by decide +kernel

private theorem box19941_2_gram40_run : box19941_2_gram39_left.bind (run row19941Orientation.signs 15 0x80949062605250b140b19231903184b093b860b4918481b3b073b631b031) = box19941_2_gram40_run0 :=
  box19941_2_gram40_run0_eq

def box19941_2_gram40 : Tree 12 := .close 15 0x80949062605250b140b19231903184b093b860b4918481b3b073b631b031
private theorem box19941_2_gram40_checked : box19941_2_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram40_run (by decide +kernel)

private def box19941_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram39_right.bind (run row19941Orientation.signs 21 0x8094906260529231903184b0652060b4918481735062605250b140b184b064b0b68060b487b381b3b073))).map Grid.toRows)
private def box19941_2_gram41_run0 : Option (Grid 12) := box19941_2_gram41_run0Rows.map Grid.ofRows
private theorem box19941_2_gram41_run0_eq : (box19941_2_gram39_right.bind (run row19941Orientation.signs 21 0x8094906260529231903184b0652060b4918481735062605250b140b184b064b0b68060b487b381b3b073)) = box19941_2_gram41_run0 := by decide +kernel

private theorem box19941_2_gram41_run : box19941_2_gram39_right.bind (run row19941Orientation.signs 21 0x8094906260529231903184b0652060b4918481735062605250b140b184b064b0b68060b487b381b3b073) = box19941_2_gram41_run0 :=
  box19941_2_gram41_run0_eq

def box19941_2_gram41 : Tree 12 := .close 21 0x8094906260529231903184b0652060b4918481735062605250b140b184b064b0b68060b487b381b3b073
private theorem box19941_2_gram41_checked : box19941_2_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram41_run (by decide +kernel)

def box19941_2_gram39 : Tree 12 := .split 43 0x869464b1b67161b4b67161b464b1b671612061b460b4b671612061b460b464b1b671612061b460b4b671612061b460b4653264b1b67184b06320612060b47183605250b140b1b67181b3b073b65270b1b251b051b731 3 11 (-145072879883515) box19941_2_gram40 box19941_2_gram41
private theorem box19941_2_gram39_checked : box19941_2_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram35_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram39_run box19941_2_gram39_left_eq box19941_2_gram39_right_eq box19941_2_gram40_checked box19941_2_gram41_checked

def box19941_2_gram35 : Tree 12 := .split 5 0xb073705175baa5b454b1 1 11 (50242228498878) box19941_2_gram36 box19941_2_gram39
private theorem box19941_2_gram35_checked : box19941_2_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram35_run box19941_2_gram35_left_eq box19941_2_gram35_right_eq box19941_2_gram36_checked box19941_2_gram39_checked

private def box19941_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram34_right.bind (run row19941Orientation.signs 14 0xa17474b1b7a174ba71bab7a474b1b74174bab7a4b74174baa1b474b1))).map Grid.toRows)
private def box19941_2_gram42_run0 : Option (Grid 12) := box19941_2_gram42_run0Rows.map Grid.ofRows
private theorem box19941_2_gram42_run0_eq : (box19941_2_gram34_right.bind (run row19941Orientation.signs 14 0xa17474b1b7a174ba71bab7a474b1b74174bab7a4b74174baa1b474b1)) = box19941_2_gram42_run0 := by decide +kernel

private theorem box19941_2_gram42_run : box19941_2_gram34_right.bind (run row19941Orientation.signs 14 0xa17474b1b7a174ba71bab7a474b1b74174bab7a4b74174baa1b474b1) = box19941_2_gram42_run0 :=
  box19941_2_gram42_run0_eq

def box19941_2_gram42 : Tree 12 := .close 14 0xa17474b1b7a174ba71bab7a474b1b74174bab7a4b74174baa1b474b1
private theorem box19941_2_gram42_checked : box19941_2_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram42_run (by decide +kernel)

def box19941_2_gram34 : Tree 12 := .split 4 0x817393b887b3b731 4 11 (38388397075799) box19941_2_gram35 box19941_2_gram42
private theorem box19941_2_gram34_checked : box19941_2_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram34_run box19941_2_gram34_left_eq box19941_2_gram34_right_eq box19941_2_gram35_checked box19941_2_gram42_checked

private def box19941_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram33_right.bind (run row19941Orientation.signs 3 0xb073708387b3))).map Grid.toRows)
private def box19941_2_gram43_run0 : Option (Grid 12) := box19941_2_gram43_run0Rows.map Grid.ofRows
private theorem box19941_2_gram43_run0_eq : (box19941_2_gram33_right.bind (run row19941Orientation.signs 3 0xb073708387b3)) = box19941_2_gram43_run0 := by decide +kernel

private theorem box19941_2_gram43_run : box19941_2_gram33_right.bind (run row19941Orientation.signs 3 0xb073708387b3) = box19941_2_gram43_run0 :=
  box19941_2_gram43_run0_eq

private def box19941_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram43_run0 0 0 4 11 (38388397075799) false).map Grid.toRows)
private def box19941_2_gram43_left : Option (Grid 12) := box19941_2_gram43_leftRows.map Grid.ofRows
private theorem box19941_2_gram43_left_eq : splitChild? row19941Orientation.signs box19941_2_gram43_run0 0 0 4 11 (38388397075799) false = box19941_2_gram43_left := by decide +kernel

private def box19941_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram43_run0 0 0 4 11 (38388397075799) true).map Grid.toRows)
private def box19941_2_gram43_right : Option (Grid 12) := box19941_2_gram43_rightRows.map Grid.ofRows
private theorem box19941_2_gram43_right_eq : splitChild? row19941Orientation.signs box19941_2_gram43_run0 0 0 4 11 (38388397075799) true = box19941_2_gram43_right := by decide +kernel

private theorem box19941_2_gram44_run : box19941_2_gram43_left.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram43_left :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram43_left

private def box19941_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram43_left 0 0 1 11 (50242228498878) false).map Grid.toRows)
private def box19941_2_gram44_left : Option (Grid 12) := box19941_2_gram44_leftRows.map Grid.ofRows
private theorem box19941_2_gram44_left_eq : splitChild? row19941Orientation.signs box19941_2_gram43_left 0 0 1 11 (50242228498878) false = box19941_2_gram44_left := by decide +kernel

private def box19941_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram43_left 0 0 1 11 (50242228498878) true).map Grid.toRows)
private def box19941_2_gram44_right : Option (Grid 12) := box19941_2_gram44_rightRows.map Grid.ofRows
private theorem box19941_2_gram44_right_eq : splitChild? row19941Orientation.signs box19941_2_gram43_left 0 0 1 11 (50242228498878) true = box19941_2_gram44_right := by decide +kernel

private def box19941_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram44_left.bind (run row19941Orientation.signs 3 0x10b3b051b031))).map Grid.toRows)
private def box19941_2_gram45_run0 : Option (Grid 12) := box19941_2_gram45_run0Rows.map Grid.ofRows
private theorem box19941_2_gram45_run0_eq : (box19941_2_gram44_left.bind (run row19941Orientation.signs 3 0x10b3b051b031)) = box19941_2_gram45_run0 := by decide +kernel

private theorem box19941_2_gram45_run : box19941_2_gram44_left.bind (run row19941Orientation.signs 3 0x10b3b051b031) = box19941_2_gram45_run0 :=
  box19941_2_gram45_run0_eq

def box19941_2_gram45 : Tree 12 := .close 3 0x10b3b051b031
private theorem box19941_2_gram45_checked : box19941_2_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram44_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram45_run (by decide +kernel)

private def box19941_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram44_right.bind (run row19941Orientation.signs 19 0x51b3b15353b1b310531050b1b031b073705175bab754743075ba43b5a5b474b154b1b051b731))).map Grid.toRows)
private def box19941_2_gram46_run0 : Option (Grid 12) := box19941_2_gram46_run0Rows.map Grid.ofRows
private theorem box19941_2_gram46_run0_eq : (box19941_2_gram44_right.bind (run row19941Orientation.signs 19 0x51b3b15353b1b310531050b1b031b073705175bab754743075ba43b5a5b474b154b1b051b731)) = box19941_2_gram46_run0 := by decide +kernel

private theorem box19941_2_gram46_run : box19941_2_gram44_right.bind (run row19941Orientation.signs 19 0x51b3b15353b1b310531050b1b031b073705175bab754743075ba43b5a5b474b154b1b051b731) = box19941_2_gram46_run0 :=
  box19941_2_gram46_run0_eq

def box19941_2_gram46 : Tree 12 := .close 19 0x51b3b15353b1b310531050b1b031b073705175bab754743075ba43b5a5b474b154b1b051b731
private theorem box19941_2_gram46_checked : box19941_2_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram44_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram46_run (by decide +kernel)

def box19941_2_gram44 : Tree 12 := .split 0 0x0 1 11 (50242228498878) box19941_2_gram45 box19941_2_gram46
private theorem box19941_2_gram44_checked : box19941_2_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram43_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram44_run box19941_2_gram44_left_eq box19941_2_gram44_right_eq box19941_2_gram45_checked box19941_2_gram46_checked

private theorem box19941_2_gram47_run : box19941_2_gram43_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram43_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram43_right

private def box19941_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram43_right 0 0 1 11 (50242228498878) false).map Grid.toRows)
private def box19941_2_gram47_left : Option (Grid 12) := box19941_2_gram47_leftRows.map Grid.ofRows
private theorem box19941_2_gram47_left_eq : splitChild? row19941Orientation.signs box19941_2_gram43_right 0 0 1 11 (50242228498878) false = box19941_2_gram47_left := by decide +kernel

private def box19941_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram43_right 0 0 1 11 (50242228498878) true).map Grid.toRows)
private def box19941_2_gram47_right : Option (Grid 12) := box19941_2_gram47_rightRows.map Grid.ofRows
private theorem box19941_2_gram47_right_eq : splitChild? row19941Orientation.signs box19941_2_gram43_right 0 0 1 11 (50242228498878) true = box19941_2_gram47_right := by decide +kernel

private def box19941_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram47_left.bind (run row19941Orientation.signs 3 0x10b3b051b031))).map Grid.toRows)
private def box19941_2_gram48_run0 : Option (Grid 12) := box19941_2_gram48_run0Rows.map Grid.ofRows
private theorem box19941_2_gram48_run0_eq : (box19941_2_gram47_left.bind (run row19941Orientation.signs 3 0x10b3b051b031)) = box19941_2_gram48_run0 := by decide +kernel

private theorem box19941_2_gram48_run : box19941_2_gram47_left.bind (run row19941Orientation.signs 3 0x10b3b051b031) = box19941_2_gram48_run0 :=
  box19941_2_gram48_run0_eq

def box19941_2_gram48 : Tree 12 := .close 3 0x10b3b051b031
private theorem box19941_2_gram48_checked : box19941_2_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram48_run (by decide +kernel)

private def box19941_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram47_right.bind (run row19941Orientation.signs 21 0xb7a1b731b730b31071bab754b031703174ba71bab754b07374b1705175ba74baa5b4a1b454b1b051b731))).map Grid.toRows)
private def box19941_2_gram49_run0 : Option (Grid 12) := box19941_2_gram49_run0Rows.map Grid.ofRows
private theorem box19941_2_gram49_run0_eq : (box19941_2_gram47_right.bind (run row19941Orientation.signs 21 0xb7a1b731b730b31071bab754b031703174ba71bab754b07374b1705175ba74baa5b4a1b454b1b051b731)) = box19941_2_gram49_run0 := by decide +kernel

private theorem box19941_2_gram49_run : box19941_2_gram47_right.bind (run row19941Orientation.signs 21 0xb7a1b731b730b31071bab754b031703174ba71bab754b07374b1705175ba74baa5b4a1b454b1b051b731) = box19941_2_gram49_run0 :=
  box19941_2_gram49_run0_eq

def box19941_2_gram49 : Tree 12 := .close 21 0xb7a1b731b730b31071bab754b031703174ba71bab754b07374b1705175ba74baa5b4a1b454b1b051b731
private theorem box19941_2_gram49_checked : box19941_2_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram47_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram49_run (by decide +kernel)

def box19941_2_gram47 : Tree 12 := .split 0 0x0 1 11 (50242228498878) box19941_2_gram48 box19941_2_gram49
private theorem box19941_2_gram47_checked : box19941_2_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram43_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram47_run box19941_2_gram47_left_eq box19941_2_gram47_right_eq box19941_2_gram48_checked box19941_2_gram49_checked

def box19941_2_gram43 : Tree 12 := .split 3 0xb073708387b3 4 11 (38388397075799) box19941_2_gram44 box19941_2_gram47
private theorem box19941_2_gram43_checked : box19941_2_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram33_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram43_run box19941_2_gram43_left_eq box19941_2_gram43_right_eq box19941_2_gram44_checked box19941_2_gram47_checked

def box19941_2_gram33 : Tree 12 := .split 1 0xb731 3 11 (-133219048460435) box19941_2_gram34 box19941_2_gram43
private theorem box19941_2_gram33_checked : box19941_2_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram33_run box19941_2_gram33_left_eq box19941_2_gram33_right_eq box19941_2_gram34_checked box19941_2_gram43_checked

def box19941_2_gram19 : Tree 12 := .split 0 0x0 1 11 (38388397075799) box19941_2_gram20 box19941_2_gram33
private theorem box19941_2_gram19_checked : box19941_2_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram19_run box19941_2_gram19_left_eq box19941_2_gram19_right_eq box19941_2_gram20_checked box19941_2_gram33_checked

private theorem box19941_2_gram50_run : box19941_2_gram18_right.bind (run row19941Orientation.signs 0 0x0) = box19941_2_gram18_right :=
  run_from_zero row19941Orientation.signs 0 box19941_2_gram18_right

private def box19941_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram18_right 0 0 1 11 (38388397075799) false).map Grid.toRows)
private def box19941_2_gram50_left : Option (Grid 12) := box19941_2_gram50_leftRows.map Grid.ofRows
private theorem box19941_2_gram50_left_eq : splitChild? row19941Orientation.signs box19941_2_gram18_right 0 0 1 11 (38388397075799) false = box19941_2_gram50_left := by decide +kernel

private def box19941_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram18_right 0 0 1 11 (38388397075799) true).map Grid.toRows)
private def box19941_2_gram50_right : Option (Grid 12) := box19941_2_gram50_rightRows.map Grid.ofRows
private theorem box19941_2_gram50_right_eq : splitChild? row19941Orientation.signs box19941_2_gram18_right 0 0 1 11 (38388397075799) true = box19941_2_gram50_right := by decide +kernel

private def box19941_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram50_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b4b051b731))).map Grid.toRows)
private def box19941_2_gram51_run0 : Option (Grid 12) := box19941_2_gram51_run0Rows.map Grid.ofRows
private theorem box19941_2_gram51_run0_eq : (box19941_2_gram50_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b4b051b731)) = box19941_2_gram51_run0 := by decide +kernel

private theorem box19941_2_gram51_run : box19941_2_gram50_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b4b051b731) = box19941_2_gram51_run0 :=
  box19941_2_gram51_run0_eq

private def box19941_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram51_run0 0 0 3 11 (-133219048460435) false).map Grid.toRows)
private def box19941_2_gram51_left : Option (Grid 12) := box19941_2_gram51_leftRows.map Grid.ofRows
private theorem box19941_2_gram51_left_eq : splitChild? row19941Orientation.signs box19941_2_gram51_run0 0 0 3 11 (-133219048460435) false = box19941_2_gram51_left := by decide +kernel

private def box19941_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram51_run0 0 0 3 11 (-133219048460435) true).map Grid.toRows)
private def box19941_2_gram51_right : Option (Grid 12) := box19941_2_gram51_rightRows.map Grid.ofRows
private theorem box19941_2_gram51_right_eq : splitChild? row19941Orientation.signs box19941_2_gram51_run0 0 0 3 11 (-133219048460435) true = box19941_2_gram51_right := by decide +kernel

private def box19941_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram51_left.bind (run row19941Orientation.signs 3 0xb74174bab731))).map Grid.toRows)
private def box19941_2_gram52_run0 : Option (Grid 12) := box19941_2_gram52_run0Rows.map Grid.ofRows
private theorem box19941_2_gram52_run0_eq : (box19941_2_gram51_left.bind (run row19941Orientation.signs 3 0xb74174bab731)) = box19941_2_gram52_run0 := by decide +kernel

private theorem box19941_2_gram52_run : box19941_2_gram51_left.bind (run row19941Orientation.signs 3 0xb74174bab731) = box19941_2_gram52_run0 :=
  box19941_2_gram52_run0_eq

def box19941_2_gram52 : Tree 12 := .close 3 0xb74174bab731
private theorem box19941_2_gram52_checked : box19941_2_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram51_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram52_run (by decide +kernel)

private def box19941_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram51_right.bind (run row19941Orientation.signs 4 0xb052b210b231b031))).map Grid.toRows)
private def box19941_2_gram53_run0 : Option (Grid 12) := box19941_2_gram53_run0Rows.map Grid.ofRows
private theorem box19941_2_gram53_run0_eq : (box19941_2_gram51_right.bind (run row19941Orientation.signs 4 0xb052b210b231b031)) = box19941_2_gram53_run0 := by decide +kernel

private theorem box19941_2_gram53_run : box19941_2_gram51_right.bind (run row19941Orientation.signs 4 0xb052b210b231b031) = box19941_2_gram53_run0 :=
  box19941_2_gram53_run0_eq

private def box19941_2_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram53_run0 0 0 4 11 (85803722768117) false).map Grid.toRows)
private def box19941_2_gram53_left : Option (Grid 12) := box19941_2_gram53_leftRows.map Grid.ofRows
private theorem box19941_2_gram53_left_eq : splitChild? row19941Orientation.signs box19941_2_gram53_run0 0 0 4 11 (85803722768117) false = box19941_2_gram53_left := by decide +kernel

private def box19941_2_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram53_run0 0 0 4 11 (85803722768117) true).map Grid.toRows)
private def box19941_2_gram53_right : Option (Grid 12) := box19941_2_gram53_rightRows.map Grid.ofRows
private theorem box19941_2_gram53_right_eq : splitChild? row19941Orientation.signs box19941_2_gram53_run0 0 0 4 11 (85803722768117) true = box19941_2_gram53_right := by decide +kernel

private def box19941_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram53_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_2_gram54_run0 : Option (Grid 12) := box19941_2_gram54_run0Rows.map Grid.ofRows
private theorem box19941_2_gram54_run0_eq : (box19941_2_gram53_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_2_gram54_run0 := by decide +kernel

private theorem box19941_2_gram54_run : box19941_2_gram53_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_2_gram54_run0 :=
  box19941_2_gram54_run0_eq

private def box19941_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram54_run0 0 0 1 11 (26534565652719) false).map Grid.toRows)
private def box19941_2_gram54_left : Option (Grid 12) := box19941_2_gram54_leftRows.map Grid.ofRows
private theorem box19941_2_gram54_left_eq : splitChild? row19941Orientation.signs box19941_2_gram54_run0 0 0 1 11 (26534565652719) false = box19941_2_gram54_left := by decide +kernel

private def box19941_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_2_gram54_run0 0 0 1 11 (26534565652719) true).map Grid.toRows)
private def box19941_2_gram54_right : Option (Grid 12) := box19941_2_gram54_rightRows.map Grid.ofRows
private theorem box19941_2_gram54_right_eq : splitChild? row19941Orientation.signs box19941_2_gram54_run0 0 0 1 11 (26534565652719) true = box19941_2_gram54_right := by decide +kernel

private def box19941_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram54_left.bind (run row19941Orientation.signs 32 0x649884968675869487b37532653272b1b7a1b73184b021b064306320b310321085b787b371b3b05260527532653272b140b1b7a1502121b06320a1b4b253b052605243b150b1b031b210))).map Grid.toRows)
private def box19941_2_gram55_run0 : Option (Grid 12) := box19941_2_gram55_run0Rows.map Grid.ofRows
private theorem box19941_2_gram55_run0_eq : (box19941_2_gram54_left.bind (run row19941Orientation.signs 32 0x649884968675869487b37532653272b1b7a1b73184b021b064306320b310321085b787b371b3b05260527532653272b140b1b7a1502121b06320a1b4b253b052605243b150b1b031b210)) = box19941_2_gram55_run0 := by decide +kernel

private def box19941_2_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram55_run0.bind (run row19941Orientation.signs 5 0x649884968675869487b3))).map Grid.toRows)
private def box19941_2_gram55_run32 : Option (Grid 12) := box19941_2_gram55_run32Rows.map Grid.ofRows
private theorem box19941_2_gram55_run32_eq : (box19941_2_gram55_run0.bind (run row19941Orientation.signs 5 0x649884968675869487b3)) = box19941_2_gram55_run32 := by decide +kernel

private theorem box19941_2_gram55_run : box19941_2_gram54_left.bind (run row19941Orientation.signs 37 0x649884968675869487b37532653272b1b7a1b73184b021b064306320b310321085b787b371b3b05260527532653272b140b1b7a1502121b06320a1b4b253b052605243b150b1b031b210) = box19941_2_gram55_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x649884968675869487b37532653272b1b7a1b73184b021b064306320b310321085b787b371b3b05260527532653272b140b1b7a1502121b06320a1b4b253b052605243b150b1b031b210 box19941_2_gram55_run0_eq (box19941_2_gram55_run32_eq)

def box19941_2_gram55 : Tree 12 := .close 37 0x649884968675869487b37532653272b1b7a1b73184b021b064306320b310321085b787b371b3b05260527532653272b140b1b7a1502121b06320a1b4b253b052605243b150b1b031b210
private theorem box19941_2_gram55_checked : box19941_2_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram54_left = true :=
  Tree.checkToFrom_close_eq box19941_2_gram55_run (by decide +kernel)

private def box19941_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram54_right.bind (run row19941Orientation.signs 13 0xb71071b575b475a474b371b3b45374b154b143b1b7a1b051b731))).map Grid.toRows)
private def box19941_2_gram56_run0 : Option (Grid 12) := box19941_2_gram56_run0Rows.map Grid.ofRows
private theorem box19941_2_gram56_run0_eq : (box19941_2_gram54_right.bind (run row19941Orientation.signs 13 0xb71071b575b475a474b371b3b45374b154b143b1b7a1b051b731)) = box19941_2_gram56_run0 := by decide +kernel

private theorem box19941_2_gram56_run : box19941_2_gram54_right.bind (run row19941Orientation.signs 13 0xb71071b575b475a474b371b3b45374b154b143b1b7a1b051b731) = box19941_2_gram56_run0 :=
  box19941_2_gram56_run0_eq

def box19941_2_gram56 : Tree 12 := .close 13 0xb71071b575b475a474b371b3b45374b154b143b1b7a1b051b731
private theorem box19941_2_gram56_checked : box19941_2_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram54_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram56_run (by decide +kernel)

def box19941_2_gram54 : Tree 12 := .split 1 0xa1b4 1 11 (26534565652719) box19941_2_gram55 box19941_2_gram56
private theorem box19941_2_gram54_checked : box19941_2_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram53_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram54_run box19941_2_gram54_left_eq box19941_2_gram54_right_eq box19941_2_gram55_checked box19941_2_gram56_checked

private def box19941_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram53_right.bind (run row19941Orientation.signs 32 0x32766385869464536532634032406498849642768675637575b48694845360436052653274b140b164303210649885b760858675637575b48694b073845350b26052653270b140b1b7a187b021b06430321085b784b754b7637575b487b374b371b3b07350b2b0526052653270b140b1b7a15041637575b474b371b3b073b253b052653274b172b170b140b1b7a1b21054b7637575b474b371b3b0734253753274b172b170b1b7a1a1b454b143b1))).map Grid.toRows)
private def box19941_2_gram57_run0 : Option (Grid 12) := box19941_2_gram57_run0Rows.map Grid.ofRows
private theorem box19941_2_gram57_run0_eq : (box19941_2_gram53_right.bind (run row19941Orientation.signs 32 0x32766385869464536532634032406498849642768675637575b48694845360436052653274b140b164303210649885b760858675637575b48694b073845350b26052653270b140b1b7a187b021b06430321085b784b754b7637575b487b374b371b3b07350b2b0526052653270b140b1b7a15041637575b474b371b3b073b253b052653274b172b170b140b1b7a1b21054b7637575b474b371b3b0734253753274b172b170b1b7a1a1b454b143b1)) = box19941_2_gram57_run0 := by decide +kernel

private def box19941_2_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram57_run0.bind (run row19941Orientation.signs 32 0x32766385869464536532634032406498849642768675637575b48694845360436052653274b140b164303210649885b760858675637575b48694b073845350b26052653270b140b1b7a187b021b06430321085b784b754b7637575b487b374b371b3b07350b2b0526052653270b1))).map Grid.toRows)
private def box19941_2_gram57_run32 : Option (Grid 12) := box19941_2_gram57_run32Rows.map Grid.ofRows
private theorem box19941_2_gram57_run32_eq : (box19941_2_gram57_run0.bind (run row19941Orientation.signs 32 0x32766385869464536532634032406498849642768675637575b48694845360436052653274b140b164303210649885b760858675637575b48694b073845350b26052653270b140b1b7a187b021b06430321085b784b754b7637575b487b374b371b3b07350b2b0526052653270b1)) = box19941_2_gram57_run32 := by decide +kernel

private def box19941_2_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram57_run32.bind (run row19941Orientation.signs 23 0x32766385869464536532634032406498849642768675637575b48694845360436052653274b140b1643032106498))).map Grid.toRows)
private def box19941_2_gram57_run64 : Option (Grid 12) := box19941_2_gram57_run64Rows.map Grid.ofRows
private theorem box19941_2_gram57_run64_eq : (box19941_2_gram57_run32.bind (run row19941Orientation.signs 23 0x32766385869464536532634032406498849642768675637575b48694845360436052653274b140b1643032106498)) = box19941_2_gram57_run64 := by decide +kernel

private theorem box19941_2_gram57_run : box19941_2_gram53_right.bind (run row19941Orientation.signs 87 0x32766385869464536532634032406498849642768675637575b48694845360436052653274b140b164303210649885b760858675637575b48694b073845350b26052653270b140b1b7a187b021b06430321085b784b754b7637575b487b374b371b3b07350b2b0526052653270b140b1b7a15041637575b474b371b3b073b253b052653274b172b170b140b1b7a1b21054b7637575b474b371b3b0734253753274b172b170b1b7a1a1b454b143b1) = box19941_2_gram57_run64 :=
  run_from_eq row19941Orientation.signs 32 55 0x32766385869464536532634032406498849642768675637575b48694845360436052653274b140b164303210649885b760858675637575b48694b073845350b26052653270b140b1b7a187b021b06430321085b784b754b7637575b487b374b371b3b07350b2b0526052653270b140b1b7a15041637575b474b371b3b073b253b052653274b172b170b140b1b7a1b21054b7637575b474b371b3b0734253753274b172b170b1b7a1a1b454b143b1 box19941_2_gram57_run0_eq (run_from_eq row19941Orientation.signs 32 23 0x32766385869464536532634032406498849642768675637575b48694845360436052653274b140b164303210649885b760858675637575b48694b073845350b26052653270b140b1b7a187b021b06430321085b784b754b7637575b487b374b371b3b07350b2b0526052653270b1 box19941_2_gram57_run32_eq (box19941_2_gram57_run64_eq))

def box19941_2_gram57 : Tree 12 := .close 87 0x32766385869464536532634032406498849642768675637575b48694845360436052653274b140b164303210649885b760858675637575b48694b073845350b26052653270b140b1b7a187b021b06430321085b784b754b7637575b487b374b371b3b07350b2b0526052653270b140b1b7a15041637575b474b371b3b073b253b052653274b172b170b140b1b7a1b21054b7637575b474b371b3b0734253753274b172b170b1b7a1a1b454b143b1
private theorem box19941_2_gram57_checked : box19941_2_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram53_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram57_run (by decide +kernel)

def box19941_2_gram53 : Tree 12 := .split 4 0xb052b210b231b031 4 11 (85803722768117) box19941_2_gram54 box19941_2_gram57
private theorem box19941_2_gram53_checked : box19941_2_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram51_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram53_run box19941_2_gram53_left_eq box19941_2_gram53_right_eq box19941_2_gram54_checked box19941_2_gram57_checked

def box19941_2_gram51 : Tree 12 := .split 6 0x43b774b1b7a1a1b4b051b731 3 11 (-133219048460435) box19941_2_gram52 box19941_2_gram53
private theorem box19941_2_gram51_checked : box19941_2_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram50_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram51_run box19941_2_gram51_left_eq box19941_2_gram51_right_eq box19941_2_gram52_checked box19941_2_gram53_checked

private def box19941_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_2_gram50_right.bind (run row19941Orientation.signs 13 0xb74171b575b475a474b1b7a1b7a4a5b174baa1b474b154b1b731))).map Grid.toRows)
private def box19941_2_gram58_run0 : Option (Grid 12) := box19941_2_gram58_run0Rows.map Grid.ofRows
private theorem box19941_2_gram58_run0_eq : (box19941_2_gram50_right.bind (run row19941Orientation.signs 13 0xb74171b575b475a474b1b7a1b7a4a5b174baa1b474b154b1b731)) = box19941_2_gram58_run0 := by decide +kernel

private theorem box19941_2_gram58_run : box19941_2_gram50_right.bind (run row19941Orientation.signs 13 0xb74171b575b475a474b1b7a1b7a4a5b174baa1b474b154b1b731) = box19941_2_gram58_run0 :=
  box19941_2_gram58_run0_eq

def box19941_2_gram58 : Tree 12 := .close 13 0xb74171b575b475a474b1b7a1b7a4a5b174baa1b474b154b1b731
private theorem box19941_2_gram58_checked : box19941_2_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box19941_2_gram58_run (by decide +kernel)

def box19941_2_gram50 : Tree 12 := .split 0 0x0 1 11 (38388397075799) box19941_2_gram51 box19941_2_gram58
private theorem box19941_2_gram50_checked : box19941_2_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram50_run box19941_2_gram50_left_eq box19941_2_gram50_right_eq box19941_2_gram51_checked box19941_2_gram58_checked

def box19941_2_gram18 : Tree 12 := .split 0 0x0 4 11 (62096059921958) box19941_2_gram19 box19941_2_gram50
private theorem box19941_2_gram18_checked : box19941_2_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_2_gram18_run box19941_2_gram18_left_eq box19941_2_gram18_right_eq box19941_2_gram19_checked box19941_2_gram50_checked

def box19941_2_gram4 : Tree 12 := .split 0 0x0 3 11 (-156926711306594) box19941_2_gram5 box19941_2_gram18
theorem box19941_2_gram4_checked : box19941_2_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_2_gram4_run box19941_2_gram4_left_eq box19941_2_gram4_right_eq box19941_2_gram5_checked box19941_2_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
