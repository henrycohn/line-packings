module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

/-! # Gram checks for row 19941 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram4_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_6_gram5_run0 : Option (Grid 12) := box19941_6_gram5_run0Rows.map Grid.ofRows
private theorem box19941_6_gram5_run0_eq : (box19941_6_gram4_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_6_gram5_run0 := by decide +kernel

private theorem box19941_6_gram5_run : box19941_6_gram4_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_6_gram5_run0 :=
  box19941_6_gram5_run0_eq

private def box19941_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram5_run0 0 0 4 11 (63891426070676) false).map Grid.toRows)
private def box19941_6_gram5_left : Option (Grid 12) := box19941_6_gram5_leftRows.map Grid.ofRows
private theorem box19941_6_gram5_left_eq : splitChild? row19941Orientation.signs box19941_6_gram5_run0 0 0 4 11 (63891426070676) false = box19941_6_gram5_left := by decide +kernel

private def box19941_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram5_run0 0 0 4 11 (63891426070676) true).map Grid.toRows)
private def box19941_6_gram5_right : Option (Grid 12) := box19941_6_gram5_rightRows.map Grid.ofRows
private theorem box19941_6_gram5_right_eq : splitChild? row19941Orientation.signs box19941_6_gram5_run0 0 0 4 11 (63891426070676) true = box19941_6_gram5_right := by decide +kernel

private def box19941_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_6_gram6_run0 : Option (Grid 12) := box19941_6_gram6_run0Rows.map Grid.ofRows
private theorem box19941_6_gram6_run0_eq : (box19941_6_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_6_gram6_run0 := by decide +kernel

private theorem box19941_6_gram6_run : box19941_6_gram5_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_6_gram6_run0 :=
  box19941_6_gram6_run0_eq

private def box19941_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram6_run0 0 0 1 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram6_left : Option (Grid 12) := box19941_6_gram6_leftRows.map Grid.ofRows
private theorem box19941_6_gram6_left_eq : splitChild? row19941Orientation.signs box19941_6_gram6_run0 0 0 1 11 (40359845613659) false = box19941_6_gram6_left := by decide +kernel

private def box19941_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram6_run0 0 0 1 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram6_right : Option (Grid 12) := box19941_6_gram6_rightRows.map Grid.ofRows
private theorem box19941_6_gram6_right_eq : splitChild? row19941Orientation.signs box19941_6_gram6_run0 0 0 1 11 (40359845613659) true = box19941_6_gram6_right := by decide +kernel

private def box19941_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram6_left.bind (run row19941Orientation.signs 4 0x705175baa5b1b731))).map Grid.toRows)
private def box19941_6_gram7_run0 : Option (Grid 12) := box19941_6_gram7_run0Rows.map Grid.ofRows
private theorem box19941_6_gram7_run0_eq : (box19941_6_gram6_left.bind (run row19941Orientation.signs 4 0x705175baa5b1b731)) = box19941_6_gram7_run0 := by decide +kernel

private theorem box19941_6_gram7_run : box19941_6_gram6_left.bind (run row19941Orientation.signs 4 0x705175baa5b1b731) = box19941_6_gram7_run0 :=
  box19941_6_gram7_run0_eq

private def box19941_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram7_run0 0 0 3 11 (-181549328355761) false).map Grid.toRows)
private def box19941_6_gram7_left : Option (Grid 12) := box19941_6_gram7_leftRows.map Grid.ofRows
private theorem box19941_6_gram7_left_eq : splitChild? row19941Orientation.signs box19941_6_gram7_run0 0 0 3 11 (-181549328355761) false = box19941_6_gram7_left := by decide +kernel

private def box19941_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram7_run0 0 0 3 11 (-181549328355761) true).map Grid.toRows)
private def box19941_6_gram7_right : Option (Grid 12) := box19941_6_gram7_rightRows.map Grid.ofRows
private theorem box19941_6_gram7_right_eq : splitChild? row19941Orientation.signs box19941_6_gram7_run0 0 0 3 11 (-181549328355761) true = box19941_6_gram7_right := by decide +kernel

private def box19941_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram7_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_6_gram8_run0 : Option (Grid 12) := box19941_6_gram8_run0Rows.map Grid.ofRows
private theorem box19941_6_gram8_run0_eq : (box19941_6_gram7_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_6_gram8_run0 := by decide +kernel

private theorem box19941_6_gram8_run : box19941_6_gram7_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_6_gram8_run0 :=
  box19941_6_gram8_run0_eq

def box19941_6_gram8 : Tree 12 := .close 1 0xb031
private theorem box19941_6_gram8_checked : box19941_6_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram8_run (by decide +kernel)

private def box19941_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram7_right.bind (run row19941Orientation.signs 3 0x8173b07387b3))).map Grid.toRows)
private def box19941_6_gram9_run0 : Option (Grid 12) := box19941_6_gram9_run0Rows.map Grid.ofRows
private theorem box19941_6_gram9_run0_eq : (box19941_6_gram7_right.bind (run row19941Orientation.signs 3 0x8173b07387b3)) = box19941_6_gram9_run0 := by decide +kernel

private theorem box19941_6_gram9_run : box19941_6_gram7_right.bind (run row19941Orientation.signs 3 0x8173b07387b3) = box19941_6_gram9_run0 :=
  box19941_6_gram9_run0_eq

private def box19941_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram9_run0 0 0 4 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram9_left : Option (Grid 12) := box19941_6_gram9_leftRows.map Grid.ofRows
private theorem box19941_6_gram9_left_eq : splitChild? row19941Orientation.signs box19941_6_gram9_run0 0 0 4 11 (40359845613659) false = box19941_6_gram9_left := by decide +kernel

private def box19941_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram9_run0 0 0 4 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram9_right : Option (Grid 12) := box19941_6_gram9_rightRows.map Grid.ofRows
private theorem box19941_6_gram9_right_eq : splitChild? row19941Orientation.signs box19941_6_gram9_run0 0 0 4 11 (40359845613659) true = box19941_6_gram9_right := by decide +kernel

private theorem box19941_6_gram10_run : box19941_6_gram9_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram9_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram9_left

private def box19941_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram9_left 0 0 1 11 (28594055385150) false).map Grid.toRows)
private def box19941_6_gram10_left : Option (Grid 12) := box19941_6_gram10_leftRows.map Grid.ofRows
private theorem box19941_6_gram10_left_eq : splitChild? row19941Orientation.signs box19941_6_gram9_left 0 0 1 11 (28594055385150) false = box19941_6_gram10_left := by decide +kernel

private def box19941_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram9_left 0 0 1 11 (28594055385150) true).map Grid.toRows)
private def box19941_6_gram10_right : Option (Grid 12) := box19941_6_gram10_rightRows.map Grid.ofRows
private theorem box19941_6_gram10_right_eq : splitChild? row19941Orientation.signs box19941_6_gram9_left 0 0 1 11 (28594055385150) true = box19941_6_gram10_right := by decide +kernel

private def box19941_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram10_left.bind (run row19941Orientation.signs 31 0x8496869464b1b67186b084b061b4b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b031))).map Grid.toRows)
private def box19941_6_gram11_run0 : Option (Grid 12) := box19941_6_gram11_run0Rows.map Grid.ofRows
private theorem box19941_6_gram11_run0_eq : (box19941_6_gram10_left.bind (run row19941Orientation.signs 31 0x8496869464b1b67186b084b061b4b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b031)) = box19941_6_gram11_run0 := by decide +kernel

private theorem box19941_6_gram11_run : box19941_6_gram10_left.bind (run row19941Orientation.signs 31 0x8496869464b1b67186b084b061b4b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b031) = box19941_6_gram11_run0 :=
  box19941_6_gram11_run0_eq

def box19941_6_gram11 : Tree 12 := .close 31 0x8496869464b1b67186b084b061b4b6526152b0526052653264b163b140b1b671b251502121306120321060b4b0732153b65253b170b140b1b671b251b031
private theorem box19941_6_gram11_checked : box19941_6_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram11_run (by decide +kernel)

private def box19941_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram10_right.bind (run row19941Orientation.signs 32 0x80949062927197617261612061b460b49184976481b3605264b140b1502184b021306120321074ba61b460b4b0732153b65274b164b153b170b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_6_gram12_run0 : Option (Grid 12) := box19941_6_gram12_run0Rows.map Grid.ofRows
private theorem box19941_6_gram12_run0_eq : (box19941_6_gram10_right.bind (run row19941Orientation.signs 32 0x80949062927197617261612061b460b49184976481b3605264b140b1502184b021306120321074ba61b460b4b0732153b65274b164b153b170b140b1b671b251b731b031)) = box19941_6_gram12_run0 := by decide +kernel

private def box19941_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram12_run0.bind (run row19941Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box19941_6_gram12_run32 : Option (Grid 12) := box19941_6_gram12_run32Rows.map Grid.ofRows
private theorem box19941_6_gram12_run32_eq : (box19941_6_gram12_run0.bind (run row19941Orientation.signs 2 0x80949062)) = box19941_6_gram12_run32 := by decide +kernel

private theorem box19941_6_gram12_run : box19941_6_gram10_right.bind (run row19941Orientation.signs 34 0x80949062927197617261612061b460b49184976481b3605264b140b1502184b021306120321074ba61b460b4b0732153b65274b164b153b170b140b1b671b251b731b031) = box19941_6_gram12_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x80949062927197617261612061b460b49184976481b3605264b140b1502184b021306120321074ba61b460b4b0732153b65274b164b153b170b140b1b671b251b731b031 box19941_6_gram12_run0_eq (box19941_6_gram12_run32_eq)

def box19941_6_gram12 : Tree 12 := .close 34 0x80949062927197617261612061b460b49184976481b3605264b140b1502184b021306120321074ba61b460b4b0732153b65274b164b153b170b140b1b671b251b731b031
private theorem box19941_6_gram12_checked : box19941_6_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram12_run (by decide +kernel)

def box19941_6_gram10 : Tree 12 := .split 0 0x0 1 11 (28594055385150) box19941_6_gram11 box19941_6_gram12
private theorem box19941_6_gram10_checked : box19941_6_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram10_run box19941_6_gram10_left_eq box19941_6_gram10_right_eq box19941_6_gram11_checked box19941_6_gram12_checked

private def box19941_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram9_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71bab1a7a1b4b7a474b1))).map Grid.toRows)
private def box19941_6_gram13_run0 : Option (Grid 12) := box19941_6_gram13_run0Rows.map Grid.ofRows
private theorem box19941_6_gram13_run0_eq : (box19941_6_gram9_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71bab1a7a1b4b7a474b1)) = box19941_6_gram13_run0 := by decide +kernel

private theorem box19941_6_gram13_run : box19941_6_gram9_right.bind (run row19941Orientation.signs 8 0xba71b74174ba71bab1a7a1b4b7a474b1) = box19941_6_gram13_run0 :=
  box19941_6_gram13_run0_eq

def box19941_6_gram13 : Tree 12 := .close 8 0xba71b74174ba71bab1a7a1b4b7a474b1
private theorem box19941_6_gram13_checked : box19941_6_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram13_run (by decide +kernel)

def box19941_6_gram9 : Tree 12 := .split 3 0x8173b07387b3 4 11 (40359845613659) box19941_6_gram10 box19941_6_gram13
private theorem box19941_6_gram9_checked : box19941_6_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram9_run box19941_6_gram9_left_eq box19941_6_gram9_right_eq box19941_6_gram10_checked box19941_6_gram13_checked

def box19941_6_gram7 : Tree 12 := .split 4 0x705175baa5b1b731 3 11 (-181549328355761) box19941_6_gram8 box19941_6_gram9
private theorem box19941_6_gram7_checked : box19941_6_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram7_run box19941_6_gram7_left_eq box19941_6_gram7_right_eq box19941_6_gram8_checked box19941_6_gram9_checked

private def box19941_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram6_right.bind (run row19941Orientation.signs 32 0xb680b6406498b6a784968694a6535362605264b140b1b67186718031502184b0213061203210b6a761b460b487b381b371838173b073a65321535362b6526052653264b140b1b671b251b34150212130632061203210a3b761b460b487b381b370b37183b0732153b652605264b143b17081b671b251b3418731502121306120321087b381b32153b65253b143b1b341b731b031))).map Grid.toRows)
private def box19941_6_gram14_run0 : Option (Grid 12) := box19941_6_gram14_run0Rows.map Grid.ofRows
private theorem box19941_6_gram14_run0_eq : (box19941_6_gram6_right.bind (run row19941Orientation.signs 32 0xb680b6406498b6a784968694a6535362605264b140b1b67186718031502184b0213061203210b6a761b460b487b381b371838173b073a65321535362b6526052653264b140b1b671b251b34150212130632061203210a3b761b460b487b381b370b37183b0732153b652605264b143b17081b671b251b3418731502121306120321087b381b32153b65253b143b1b341b731b031)) = box19941_6_gram14_run0 := by decide +kernel

private def box19941_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram14_run0.bind (run row19941Orientation.signs 32 0xb680b6406498b6a784968694a6535362605264b140b1b67186718031502184b0213061203210b6a761b460b487b381b371838173b073a65321535362b6526052653264b140b1b671b251b3415021213063206120))).map Grid.toRows)
private def box19941_6_gram14_run32 : Option (Grid 12) := box19941_6_gram14_run32Rows.map Grid.ofRows
private theorem box19941_6_gram14_run32_eq : (box19941_6_gram14_run0.bind (run row19941Orientation.signs 32 0xb680b6406498b6a784968694a6535362605264b140b1b67186718031502184b0213061203210b6a761b460b487b381b371838173b073a65321535362b6526052653264b140b1b671b251b3415021213063206120)) = box19941_6_gram14_run32 := by decide +kernel

private def box19941_6_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram14_run32.bind (run row19941Orientation.signs 10 0xb680b6406498b6a784968694a6535362605264b1))).map Grid.toRows)
private def box19941_6_gram14_run64 : Option (Grid 12) := box19941_6_gram14_run64Rows.map Grid.ofRows
private theorem box19941_6_gram14_run64_eq : (box19941_6_gram14_run32.bind (run row19941Orientation.signs 10 0xb680b6406498b6a784968694a6535362605264b1)) = box19941_6_gram14_run64 := by decide +kernel

private theorem box19941_6_gram14_run : box19941_6_gram6_right.bind (run row19941Orientation.signs 74 0xb680b6406498b6a784968694a6535362605264b140b1b67186718031502184b0213061203210b6a761b460b487b381b371838173b073a65321535362b6526052653264b140b1b671b251b34150212130632061203210a3b761b460b487b381b370b37183b0732153b652605264b143b17081b671b251b3418731502121306120321087b381b32153b65253b143b1b341b731b031) = box19941_6_gram14_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0xb680b6406498b6a784968694a6535362605264b140b1b67186718031502184b0213061203210b6a761b460b487b381b371838173b073a65321535362b6526052653264b140b1b671b251b34150212130632061203210a3b761b460b487b381b370b37183b0732153b652605264b143b17081b671b251b3418731502121306120321087b381b32153b65253b143b1b341b731b031 box19941_6_gram14_run0_eq (run_from_eq row19941Orientation.signs 32 10 0xb680b6406498b6a784968694a6535362605264b140b1b67186718031502184b0213061203210b6a761b460b487b381b371838173b073a65321535362b6526052653264b140b1b671b251b3415021213063206120 box19941_6_gram14_run32_eq (box19941_6_gram14_run64_eq))

def box19941_6_gram14 : Tree 12 := .close 74 0xb680b6406498b6a784968694a6535362605264b140b1b67186718031502184b0213061203210b6a761b460b487b381b371838173b073a65321535362b6526052653264b140b1b671b251b34150212130632061203210a3b761b460b487b381b370b37183b0732153b652605264b143b17081b671b251b3418731502121306120321087b381b32153b65253b143b1b341b731b031
private theorem box19941_6_gram14_checked : box19941_6_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram14_run (by decide +kernel)

def box19941_6_gram6 : Tree 12 := .split 1 0xa1b4 1 11 (40359845613659) box19941_6_gram7 box19941_6_gram14
private theorem box19941_6_gram6_checked : box19941_6_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram6_run box19941_6_gram6_left_eq box19941_6_gram6_right_eq box19941_6_gram7_checked box19941_6_gram14_checked

private def box19941_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram5_right.bind (run row19941Orientation.signs 7 0xb1a4a17474b1b47174ba71baa1b4))).map Grid.toRows)
private def box19941_6_gram15_run0 : Option (Grid 12) := box19941_6_gram15_run0Rows.map Grid.ofRows
private theorem box19941_6_gram15_run0_eq : (box19941_6_gram5_right.bind (run row19941Orientation.signs 7 0xb1a4a17474b1b47174ba71baa1b4)) = box19941_6_gram15_run0 := by decide +kernel

private theorem box19941_6_gram15_run : box19941_6_gram5_right.bind (run row19941Orientation.signs 7 0xb1a4a17474b1b47174ba71baa1b4) = box19941_6_gram15_run0 :=
  box19941_6_gram15_run0_eq

def box19941_6_gram15 : Tree 12 := .close 7 0xb1a4a17474b1b47174ba71baa1b4
private theorem box19941_6_gram15_checked : box19941_6_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram15_run (by decide +kernel)

def box19941_6_gram5 : Tree 12 := .split 1 0xb731 4 11 (63891426070676) box19941_6_gram6 box19941_6_gram15
theorem box19941_6_gram5_checked : box19941_6_gram5.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram5_run box19941_6_gram5_left_eq box19941_6_gram5_right_eq box19941_6_gram6_checked box19941_6_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
