module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.Bounds

/-! # Gram checks for row 19941 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram4_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_3_gram5_run0 : Option (Grid 12) := box19941_3_gram5_run0Rows.map Grid.ofRows
private theorem box19941_3_gram5_run0_eq : (box19941_3_gram4_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_3_gram5_run0 := by decide +kernel

private theorem box19941_3_gram5_run : box19941_3_gram4_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_3_gram5_run0 :=
  box19941_3_gram5_run0_eq

private def box19941_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram5_run0 0 0 4 11 (62544355963930) false).map Grid.toRows)
private def box19941_3_gram5_left : Option (Grid 12) := box19941_3_gram5_leftRows.map Grid.ofRows
private theorem box19941_3_gram5_left_eq : splitChild? row19941Orientation.signs box19941_3_gram5_run0 0 0 4 11 (62544355963930) false = box19941_3_gram5_left := by decide +kernel

private def box19941_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram5_run0 0 0 4 11 (62544355963930) true).map Grid.toRows)
private def box19941_3_gram5_right : Option (Grid 12) := box19941_3_gram5_rightRows.map Grid.ofRows
private theorem box19941_3_gram5_right_eq : splitChild? row19941Orientation.signs box19941_3_gram5_run0 0 0 4 11 (62544355963930) true = box19941_3_gram5_right := by decide +kernel

private def box19941_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_3_gram6_run0 : Option (Grid 12) := box19941_3_gram6_run0Rows.map Grid.ofRows
private theorem box19941_3_gram6_run0_eq : (box19941_3_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_3_gram6_run0 := by decide +kernel

private theorem box19941_3_gram6_run : box19941_3_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_3_gram6_run0 :=
  box19941_3_gram6_run0_eq

private def box19941_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram6_run0 0 0 1 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram6_left : Option (Grid 12) := box19941_3_gram6_leftRows.map Grid.ofRows
private theorem box19941_3_gram6_left_eq : splitChild? row19941Orientation.signs box19941_3_gram6_run0 0 0 1 11 (38880622799189) false = box19941_3_gram6_left := by decide +kernel

private def box19941_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram6_run0 0 0 1 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram6_right : Option (Grid 12) := box19941_3_gram6_rightRows.map Grid.ofRows
private theorem box19941_3_gram6_right_eq : splitChild? row19941Orientation.signs box19941_3_gram6_run0 0 0 1 11 (38880622799189) true = box19941_3_gram6_right := by decide +kernel

private def box19941_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram6_left.bind (run row19941Orientation.signs 7 0x705175ba74bab652a5b1b251b731))).map Grid.toRows)
private def box19941_3_gram7_run0 : Option (Grid 12) := box19941_3_gram7_run0Rows.map Grid.ofRows
private theorem box19941_3_gram7_run0_eq : (box19941_3_gram6_left.bind (run row19941Orientation.signs 7 0x705175ba74bab652a5b1b251b731)) = box19941_3_gram7_run0 := by decide +kernel

private theorem box19941_3_gram7_run : box19941_3_gram6_left.bind (run row19941Orientation.signs 7 0x705175ba74bab652a5b1b251b731) = box19941_3_gram7_run0 :=
  box19941_3_gram7_run0_eq

private def box19941_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram7_run0 0 0 3 11 (-180863021787638) false).map Grid.toRows)
private def box19941_3_gram7_left : Option (Grid 12) := box19941_3_gram7_leftRows.map Grid.ofRows
private theorem box19941_3_gram7_left_eq : splitChild? row19941Orientation.signs box19941_3_gram7_run0 0 0 3 11 (-180863021787638) false = box19941_3_gram7_left := by decide +kernel

private def box19941_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram7_run0 0 0 3 11 (-180863021787638) true).map Grid.toRows)
private def box19941_3_gram7_right : Option (Grid 12) := box19941_3_gram7_rightRows.map Grid.ofRows
private theorem box19941_3_gram7_right_eq : splitChild? row19941Orientation.signs box19941_3_gram7_run0 0 0 3 11 (-180863021787638) true = box19941_3_gram7_right := by decide +kernel

private def box19941_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram7_left.bind (run row19941Orientation.signs 17 0x6052653260215021213063206120321061b460b4b073b153215364b153b1b671b731))).map Grid.toRows)
private def box19941_3_gram8_run0 : Option (Grid 12) := box19941_3_gram8_run0Rows.map Grid.ofRows
private theorem box19941_3_gram8_run0_eq : (box19941_3_gram7_left.bind (run row19941Orientation.signs 17 0x6052653260215021213063206120321061b460b4b073b153215364b153b1b671b731)) = box19941_3_gram8_run0 := by decide +kernel

private theorem box19941_3_gram8_run : box19941_3_gram7_left.bind (run row19941Orientation.signs 17 0x6052653260215021213063206120321061b460b4b073b153215364b153b1b671b731) = box19941_3_gram8_run0 :=
  box19941_3_gram8_run0_eq

def box19941_3_gram8 : Tree 12 := .close 17 0x6052653260215021213063206120321061b460b4b073b153215364b153b1b671b731
private theorem box19941_3_gram8_checked : box19941_3_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram8_run (by decide +kernel)

private def box19941_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram7_right.bind (run row19941Orientation.signs 3 0x8173b07387b3))).map Grid.toRows)
private def box19941_3_gram9_run0 : Option (Grid 12) := box19941_3_gram9_run0Rows.map Grid.ofRows
private theorem box19941_3_gram9_run0_eq : (box19941_3_gram7_right.bind (run row19941Orientation.signs 3 0x8173b07387b3)) = box19941_3_gram9_run0 := by decide +kernel

private theorem box19941_3_gram9_run : box19941_3_gram7_right.bind (run row19941Orientation.signs 3 0x8173b07387b3) = box19941_3_gram9_run0 :=
  box19941_3_gram9_run0_eq

private def box19941_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram9_run0 0 0 4 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram9_left : Option (Grid 12) := box19941_3_gram9_leftRows.map Grid.ofRows
private theorem box19941_3_gram9_left_eq : splitChild? row19941Orientation.signs box19941_3_gram9_run0 0 0 4 11 (38880622799189) false = box19941_3_gram9_left := by decide +kernel

private def box19941_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram9_run0 0 0 4 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram9_right : Option (Grid 12) := box19941_3_gram9_rightRows.map Grid.ofRows
private theorem box19941_3_gram9_right_eq : splitChild? row19941Orientation.signs box19941_3_gram9_run0 0 0 4 11 (38880622799189) true = box19941_3_gram9_right := by decide +kernel

private theorem box19941_3_gram10_run : box19941_3_gram9_left.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram9_left :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram9_left

private def box19941_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram9_left 0 0 1 11 (27048756216818) false).map Grid.toRows)
private def box19941_3_gram10_left : Option (Grid 12) := box19941_3_gram10_leftRows.map Grid.ofRows
private theorem box19941_3_gram10_left_eq : splitChild? row19941Orientation.signs box19941_3_gram9_left 0 0 1 11 (27048756216818) false = box19941_3_gram10_left := by decide +kernel

private def box19941_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram9_left 0 0 1 11 (27048756216818) true).map Grid.toRows)
private def box19941_3_gram10_right : Option (Grid 12) := box19941_3_gram10_rightRows.map Grid.ofRows
private theorem box19941_3_gram10_right_eq : splitChild? row19941Orientation.signs box19941_3_gram9_left 0 0 1 11 (27048756216818) true = box19941_3_gram10_right := by decide +kernel

private def box19941_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram10_left.bind (run row19941Orientation.signs 32 0x64988496869464b1b67186b084b061b4b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_3_gram11_run0 : Option (Grid 12) := box19941_3_gram11_run0Rows.map Grid.ofRows
private theorem box19941_3_gram11_run0_eq : (box19941_3_gram10_left.bind (run row19941Orientation.signs 32 0x64988496869464b1b67186b084b061b4b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b031)) = box19941_3_gram11_run0 := by decide +kernel

private def box19941_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram11_run0.bind (run row19941Orientation.signs 1 0x6498))).map Grid.toRows)
private def box19941_3_gram11_run32 : Option (Grid 12) := box19941_3_gram11_run32Rows.map Grid.ofRows
private theorem box19941_3_gram11_run32_eq : (box19941_3_gram11_run0.bind (run row19941Orientation.signs 1 0x6498)) = box19941_3_gram11_run32 := by decide +kernel

private theorem box19941_3_gram11_run : box19941_3_gram10_left.bind (run row19941Orientation.signs 33 0x64988496869464b1b67186b084b061b4b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b031) = box19941_3_gram11_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x64988496869464b1b67186b084b061b4b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b031 box19941_3_gram11_run0_eq (box19941_3_gram11_run32_eq)

def box19941_3_gram11 : Tree 12 := .close 33 0x64988496869464b1b67186b084b061b4b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b731b031
private theorem box19941_3_gram11_checked : box19941_3_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram11_run (by decide +kernel)

private def box19941_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram10_right.bind (run row19941Orientation.signs 32 0x80949062927197617261612061b460b4918497642153605264b140b1b671502184b021306120321074ba61b460b481b3b0732153b65274b164b153b170b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_3_gram12_run0 : Option (Grid 12) := box19941_3_gram12_run0Rows.map Grid.ofRows
private theorem box19941_3_gram12_run0_eq : (box19941_3_gram10_right.bind (run row19941Orientation.signs 32 0x80949062927197617261612061b460b4918497642153605264b140b1b671502184b021306120321074ba61b460b481b3b0732153b65274b164b153b170b140b1b671b251b731b031)) = box19941_3_gram12_run0 := by decide +kernel

private def box19941_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram12_run0.bind (run row19941Orientation.signs 4 0x8094906292719761))).map Grid.toRows)
private def box19941_3_gram12_run32 : Option (Grid 12) := box19941_3_gram12_run32Rows.map Grid.ofRows
private theorem box19941_3_gram12_run32_eq : (box19941_3_gram12_run0.bind (run row19941Orientation.signs 4 0x8094906292719761)) = box19941_3_gram12_run32 := by decide +kernel

private theorem box19941_3_gram12_run : box19941_3_gram10_right.bind (run row19941Orientation.signs 36 0x80949062927197617261612061b460b4918497642153605264b140b1b671502184b021306120321074ba61b460b481b3b0732153b65274b164b153b170b140b1b671b251b731b031) = box19941_3_gram12_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x80949062927197617261612061b460b4918497642153605264b140b1b671502184b021306120321074ba61b460b481b3b0732153b65274b164b153b170b140b1b671b251b731b031 box19941_3_gram12_run0_eq (box19941_3_gram12_run32_eq)

def box19941_3_gram12 : Tree 12 := .close 36 0x80949062927197617261612061b460b4918497642153605264b140b1b671502184b021306120321074ba61b460b481b3b0732153b65274b164b153b170b140b1b671b251b731b031
private theorem box19941_3_gram12_checked : box19941_3_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram12_run (by decide +kernel)

def box19941_3_gram10 : Tree 12 := .split 0 0x0 1 11 (27048756216818) box19941_3_gram11 box19941_3_gram12
private theorem box19941_3_gram10_checked : box19941_3_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram10_run box19941_3_gram10_left_eq box19941_3_gram10_right_eq box19941_3_gram11_checked box19941_3_gram12_checked

private def box19941_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram9_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1))).map Grid.toRows)
private def box19941_3_gram13_run0 : Option (Grid 12) := box19941_3_gram13_run0Rows.map Grid.ofRows
private theorem box19941_3_gram13_run0_eq : (box19941_3_gram9_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1)) = box19941_3_gram13_run0 := by decide +kernel

private theorem box19941_3_gram13_run : box19941_3_gram9_right.bind (run row19941Orientation.signs 4 0x71baa1b4b7a474b1) = box19941_3_gram13_run0 :=
  box19941_3_gram13_run0_eq

def box19941_3_gram13 : Tree 12 := .close 4 0x71baa1b4b7a474b1
private theorem box19941_3_gram13_checked : box19941_3_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram13_run (by decide +kernel)

def box19941_3_gram9 : Tree 12 := .split 3 0x8173b07387b3 4 11 (38880622799189) box19941_3_gram10 box19941_3_gram13
private theorem box19941_3_gram9_checked : box19941_3_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram9_run box19941_3_gram9_left_eq box19941_3_gram9_right_eq box19941_3_gram10_checked box19941_3_gram13_checked

def box19941_3_gram7 : Tree 12 := .split 7 0x705175ba74bab652a5b1b251b731 3 11 (-180863021787638) box19941_3_gram8 box19941_3_gram9
private theorem box19941_3_gram7_checked : box19941_3_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram7_run box19941_3_gram7_left_eq box19941_3_gram7_right_eq box19941_3_gram8_checked box19941_3_gram9_checked

private def box19941_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram6_right.bind (run row19941Orientation.signs 32 0x61b460b42153605264b1b671502121306120321061b460b464b1b67121306120321061b460b42153605264b1b671502121306120321061b460b4b6714371803121306120321061b460b471838173215364b140b1b6716120321061b460b487b381b3b0732153605264b170b140b1b671b341502121306120321061b460b4b0732153605264b143b17081b671b341502121306120321074ba87b381b361532153b65274b153b143b1b251b341b731b031))).map Grid.toRows)
private def box19941_3_gram14_run0 : Option (Grid 12) := box19941_3_gram14_run0Rows.map Grid.ofRows
private theorem box19941_3_gram14_run0_eq : (box19941_3_gram6_right.bind (run row19941Orientation.signs 32 0x61b460b42153605264b1b671502121306120321061b460b464b1b67121306120321061b460b42153605264b1b671502121306120321061b460b4b6714371803121306120321061b460b471838173215364b140b1b6716120321061b460b487b381b3b0732153605264b170b140b1b671b341502121306120321061b460b4b0732153605264b143b17081b671b341502121306120321074ba87b381b361532153b65274b153b143b1b251b341b731b031)) = box19941_3_gram14_run0 := by decide +kernel

private def box19941_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram14_run0.bind (run row19941Orientation.signs 32 0x61b460b42153605264b1b671502121306120321061b460b464b1b67121306120321061b460b42153605264b1b671502121306120321061b460b4b6714371803121306120321061b460b471838173215364b140b1b6716120321061b460b487b381b3b0732153605264b170b140b1b671))).map Grid.toRows)
private def box19941_3_gram14_run32 : Option (Grid 12) := box19941_3_gram14_run32Rows.map Grid.ofRows
private theorem box19941_3_gram14_run32_eq : (box19941_3_gram14_run0.bind (run row19941Orientation.signs 32 0x61b460b42153605264b1b671502121306120321061b460b464b1b67121306120321061b460b42153605264b1b671502121306120321061b460b4b6714371803121306120321061b460b471838173215364b140b1b6716120321061b460b487b381b3b0732153605264b170b140b1b671)) = box19941_3_gram14_run32 := by decide +kernel

private def box19941_3_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram14_run32.bind (run row19941Orientation.signs 24 0x61b460b42153605264b1b671502121306120321061b460b464b1b67121306120321061b460b42153605264b1b6715021))).map Grid.toRows)
private def box19941_3_gram14_run64 : Option (Grid 12) := box19941_3_gram14_run64Rows.map Grid.ofRows
private theorem box19941_3_gram14_run64_eq : (box19941_3_gram14_run32.bind (run row19941Orientation.signs 24 0x61b460b42153605264b1b671502121306120321061b460b464b1b67121306120321061b460b42153605264b1b6715021)) = box19941_3_gram14_run64 := by decide +kernel

private theorem box19941_3_gram14_run : box19941_3_gram6_right.bind (run row19941Orientation.signs 88 0x61b460b42153605264b1b671502121306120321061b460b464b1b67121306120321061b460b42153605264b1b671502121306120321061b460b4b6714371803121306120321061b460b471838173215364b140b1b6716120321061b460b487b381b3b0732153605264b170b140b1b671b341502121306120321061b460b4b0732153605264b143b17081b671b341502121306120321074ba87b381b361532153b65274b153b143b1b251b341b731b031) = box19941_3_gram14_run64 :=
  run_from_eq row19941Orientation.signs 32 56 0x61b460b42153605264b1b671502121306120321061b460b464b1b67121306120321061b460b42153605264b1b671502121306120321061b460b4b6714371803121306120321061b460b471838173215364b140b1b6716120321061b460b487b381b3b0732153605264b170b140b1b671b341502121306120321061b460b4b0732153605264b143b17081b671b341502121306120321074ba87b381b361532153b65274b153b143b1b251b341b731b031 box19941_3_gram14_run0_eq (run_from_eq row19941Orientation.signs 32 24 0x61b460b42153605264b1b671502121306120321061b460b464b1b67121306120321061b460b42153605264b1b671502121306120321061b460b4b6714371803121306120321061b460b471838173215364b140b1b6716120321061b460b487b381b3b0732153605264b170b140b1b671 box19941_3_gram14_run32_eq (box19941_3_gram14_run64_eq))

private def box19941_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram14_run64 0 0 4 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram14_left : Option (Grid 12) := box19941_3_gram14_leftRows.map Grid.ofRows
private theorem box19941_3_gram14_left_eq : splitChild? row19941Orientation.signs box19941_3_gram14_run64 0 0 4 11 (38880622799189) false = box19941_3_gram14_left := by decide +kernel

private def box19941_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram14_run64 0 0 4 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram14_right : Option (Grid 12) := box19941_3_gram14_rightRows.map Grid.ofRows
private theorem box19941_3_gram14_right_eq : splitChild? row19941Orientation.signs box19941_3_gram14_run64 0 0 4 11 (38880622799189) true = box19941_3_gram14_right := by decide +kernel

private def box19941_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram14_left.bind (run row19941Orientation.signs 28 0xb6406498849660b48694b07364b140b1b6718671b34184b043b0612061b460b487b381b3b073605264b140b1b671b3415021213061203210))).map Grid.toRows)
private def box19941_3_gram15_run0 : Option (Grid 12) := box19941_3_gram15_run0Rows.map Grid.ofRows
private theorem box19941_3_gram15_run0_eq : (box19941_3_gram14_left.bind (run row19941Orientation.signs 28 0xb6406498849660b48694b07364b140b1b6718671b34184b043b0612061b460b487b381b3b073605264b140b1b671b3415021213061203210)) = box19941_3_gram15_run0 := by decide +kernel

private theorem box19941_3_gram15_run : box19941_3_gram14_left.bind (run row19941Orientation.signs 28 0xb6406498849660b48694b07364b140b1b6718671b34184b043b0612061b460b487b381b3b073605264b140b1b671b3415021213061203210) = box19941_3_gram15_run0 :=
  box19941_3_gram15_run0_eq

def box19941_3_gram15 : Tree 12 := .close 28 0xb6406498849660b48694b07364b140b1b6718671b34184b043b0612061b460b487b381b3b073605264b140b1b671b3415021213061203210
private theorem box19941_3_gram15_checked : box19941_3_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram15_run (by decide +kernel)

private def box19941_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram14_right.bind (run row19941Orientation.signs 4 0xb1a7a1b4b7a474b1))).map Grid.toRows)
private def box19941_3_gram16_run0 : Option (Grid 12) := box19941_3_gram16_run0Rows.map Grid.ofRows
private theorem box19941_3_gram16_run0_eq : (box19941_3_gram14_right.bind (run row19941Orientation.signs 4 0xb1a7a1b4b7a474b1)) = box19941_3_gram16_run0 := by decide +kernel

private theorem box19941_3_gram16_run : box19941_3_gram14_right.bind (run row19941Orientation.signs 4 0xb1a7a1b4b7a474b1) = box19941_3_gram16_run0 :=
  box19941_3_gram16_run0_eq

def box19941_3_gram16 : Tree 12 := .close 4 0xb1a7a1b4b7a474b1
private theorem box19941_3_gram16_checked : box19941_3_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram16_run (by decide +kernel)

def box19941_3_gram14 : Tree 12 := .split 88 0x61b460b42153605264b1b671502121306120321061b460b464b1b67121306120321061b460b42153605264b1b671502121306120321061b460b4b6714371803121306120321061b460b471838173215364b140b1b6716120321061b460b487b381b3b0732153605264b170b140b1b671b341502121306120321061b460b4b0732153605264b143b17081b671b341502121306120321074ba87b381b361532153b65274b153b143b1b251b341b731b031 4 11 (38880622799189) box19941_3_gram15 box19941_3_gram16
private theorem box19941_3_gram14_checked : box19941_3_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram14_run box19941_3_gram14_left_eq box19941_3_gram14_right_eq box19941_3_gram15_checked box19941_3_gram16_checked

def box19941_3_gram6 : Tree 12 := .split 1 0xa1b4 1 11 (38880622799189) box19941_3_gram7 box19941_3_gram14
private theorem box19941_3_gram6_checked : box19941_3_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram6_run box19941_3_gram6_left_eq box19941_3_gram6_right_eq box19941_3_gram7_checked box19941_3_gram14_checked

private def box19941_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram5_right.bind (run row19941Orientation.signs 8 0xb1a4b174a174b47174ba71baa1b474b1))).map Grid.toRows)
private def box19941_3_gram17_run0 : Option (Grid 12) := box19941_3_gram17_run0Rows.map Grid.ofRows
private theorem box19941_3_gram17_run0_eq : (box19941_3_gram5_right.bind (run row19941Orientation.signs 8 0xb1a4b174a174b47174ba71baa1b474b1)) = box19941_3_gram17_run0 := by decide +kernel

private theorem box19941_3_gram17_run : box19941_3_gram5_right.bind (run row19941Orientation.signs 8 0xb1a4b174a174b47174ba71baa1b474b1) = box19941_3_gram17_run0 :=
  box19941_3_gram17_run0_eq

def box19941_3_gram17 : Tree 12 := .close 8 0xb1a4b174a174b47174ba71baa1b474b1
private theorem box19941_3_gram17_checked : box19941_3_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram17_run (by decide +kernel)

def box19941_3_gram5 : Tree 12 := .split 1 0xb731 4 11 (62544355963930) box19941_3_gram6 box19941_3_gram17
theorem box19941_3_gram5_checked : box19941_3_gram5.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram5_run box19941_3_gram5_left_eq box19941_3_gram5_right_eq box19941_3_gram6_checked box19941_3_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
