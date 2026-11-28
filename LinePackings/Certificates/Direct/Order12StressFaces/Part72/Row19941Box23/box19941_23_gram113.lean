module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_23_gram113_run : box19941_23_gram81_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram81_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram81_right

private def box19941_23_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram81_right 0 0 1 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram113_left : Option (Grid 12) := box19941_23_gram113_leftRows.map Grid.ofRows
private theorem box19941_23_gram113_left_eq : splitChild? row19941Orientation.signs box19941_23_gram81_right 0 0 1 11 (60200440474820) false = box19941_23_gram113_left := by decide +kernel

private def box19941_23_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram81_right 0 0 1 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram113_right : Option (Grid 12) := box19941_23_gram113_rightRows.map Grid.ofRows
private theorem box19941_23_gram113_right_eq : splitChild? row19941Orientation.signs box19941_23_gram81_right 0 0 1 11 (60200440474820) true = box19941_23_gram113_right := by decide +kernel

private def box19941_23_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram113_left.bind (run row19941Orientation.signs 10 0xb073705175baa5b1a1b4b652b671b251b051b731))).map Grid.toRows)
private def box19941_23_gram114_run0 : Option (Grid 12) := box19941_23_gram114_run0Rows.map Grid.ofRows
private theorem box19941_23_gram114_run0_eq : (box19941_23_gram113_left.bind (run row19941Orientation.signs 10 0xb073705175baa5b1a1b4b652b671b251b051b731)) = box19941_23_gram114_run0 := by decide +kernel

private theorem box19941_23_gram114_run : box19941_23_gram113_left.bind (run row19941Orientation.signs 10 0xb073705175baa5b1a1b4b652b671b251b051b731) = box19941_23_gram114_run0 :=
  box19941_23_gram114_run0_eq

private def box19941_23_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram114_run0 0 0 3 11 (-128517674419538) false).map Grid.toRows)
private def box19941_23_gram114_left : Option (Grid 12) := box19941_23_gram114_leftRows.map Grid.ofRows
private theorem box19941_23_gram114_left_eq : splitChild? row19941Orientation.signs box19941_23_gram114_run0 0 0 3 11 (-128517674419538) false = box19941_23_gram114_left := by decide +kernel

private def box19941_23_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram114_run0 0 0 3 11 (-128517674419538) true).map Grid.toRows)
private def box19941_23_gram114_right : Option (Grid 12) := box19941_23_gram114_rightRows.map Grid.ofRows
private theorem box19941_23_gram114_right_eq : splitChild? row19941Orientation.signs box19941_23_gram114_run0 0 0 3 11 (-128517674419538) true = box19941_23_gram114_right := by decide +kernel

private def box19941_23_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram114_left.bind (run row19941Orientation.signs 15 0x653263206120605250b1b073657170316175708174ba71ba87b381b3b731))).map Grid.toRows)
private def box19941_23_gram115_run0 : Option (Grid 12) := box19941_23_gram115_run0Rows.map Grid.ofRows
private theorem box19941_23_gram115_run0_eq : (box19941_23_gram114_left.bind (run row19941Orientation.signs 15 0x653263206120605250b1b073657170316175708174ba71ba87b381b3b731)) = box19941_23_gram115_run0 := by decide +kernel

private theorem box19941_23_gram115_run : box19941_23_gram114_left.bind (run row19941Orientation.signs 15 0x653263206120605250b1b073657170316175708174ba71ba87b381b3b731) = box19941_23_gram115_run0 :=
  box19941_23_gram115_run0_eq

private def box19941_23_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram115_run0 0 0 4 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram115_left : Option (Grid 12) := box19941_23_gram115_leftRows.map Grid.ofRows
private theorem box19941_23_gram115_left_eq : splitChild? row19941Orientation.signs box19941_23_gram115_run0 0 0 4 11 (60200440474820) false = box19941_23_gram115_left := by decide +kernel

private def box19941_23_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram115_run0 0 0 4 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram115_right : Option (Grid 12) := box19941_23_gram115_rightRows.map Grid.ofRows
private theorem box19941_23_gram115_right_eq : splitChild? row19941Orientation.signs box19941_23_gram115_run0 0 0 4 11 (60200440474820) true = box19941_23_gram115_right := by decide +kernel

private def box19941_23_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram115_left.bind (run row19941Orientation.signs 2 0x64b0b671))).map Grid.toRows)
private def box19941_23_gram116_run0 : Option (Grid 12) := box19941_23_gram116_run0Rows.map Grid.ofRows
private theorem box19941_23_gram116_run0_eq : (box19941_23_gram115_left.bind (run row19941Orientation.signs 2 0x64b0b671)) = box19941_23_gram116_run0 := by decide +kernel

private theorem box19941_23_gram116_run : box19941_23_gram115_left.bind (run row19941Orientation.signs 2 0x64b0b671) = box19941_23_gram116_run0 :=
  box19941_23_gram116_run0_eq

private def box19941_23_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram116_run0 0 0 1 11 (54507337646093) false).map Grid.toRows)
private def box19941_23_gram116_left : Option (Grid 12) := box19941_23_gram116_leftRows.map Grid.ofRows
private theorem box19941_23_gram116_left_eq : splitChild? row19941Orientation.signs box19941_23_gram116_run0 0 0 1 11 (54507337646093) false = box19941_23_gram116_left := by decide +kernel

private def box19941_23_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram116_run0 0 0 1 11 (54507337646093) true).map Grid.toRows)
private def box19941_23_gram116_right : Option (Grid 12) := box19941_23_gram116_rightRows.map Grid.ofRows
private theorem box19941_23_gram116_right_eq : splitChild? row19941Orientation.signs box19941_23_gram116_run0 0 0 1 11 (54507337646093) true = box19941_23_gram116_right := by decide +kernel

private def box19941_23_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram116_left.bind (run row19941Orientation.signs 27 0xb680b640869480436052653264b143b1b6716351435184b061b0431071baa1b461b4b652605254b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_23_gram117_run0 : Option (Grid 12) := box19941_23_gram117_run0Rows.map Grid.ofRows
private theorem box19941_23_gram117_run0_eq : (box19941_23_gram116_left.bind (run row19941Orientation.signs 27 0xb680b640869480436052653264b143b1b6716351435184b061b0431071baa1b461b4b652605254b150b140b1b671b251b051b731b031)) = box19941_23_gram117_run0 := by decide +kernel

private theorem box19941_23_gram117_run : box19941_23_gram116_left.bind (run row19941Orientation.signs 27 0xb680b640869480436052653264b143b1b6716351435184b061b0431071baa1b461b4b652605254b150b140b1b671b251b051b731b031) = box19941_23_gram117_run0 :=
  box19941_23_gram117_run0_eq

def box19941_23_gram117 : Tree 12 := .close 27 0xb680b640869480436052653264b143b1b6716351435184b061b0431071baa1b461b4b652605254b150b140b1b671b251b051b731b031
private theorem box19941_23_gram117_checked : box19941_23_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram116_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram117_run (by decide +kernel)

private def box19941_23_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram116_right.bind (run row19941Orientation.signs 27 0x61b460b46152653264b1b671637061b460b461526532b6716370612060b46052b6717031612071baa1b460b454b150b140b1b671b731))).map Grid.toRows)
private def box19941_23_gram118_run0 : Option (Grid 12) := box19941_23_gram118_run0Rows.map Grid.ofRows
private theorem box19941_23_gram118_run0_eq : (box19941_23_gram116_right.bind (run row19941Orientation.signs 27 0x61b460b46152653264b1b671637061b460b461526532b6716370612060b46052b6717031612071baa1b460b454b150b140b1b671b731)) = box19941_23_gram118_run0 := by decide +kernel

private theorem box19941_23_gram118_run : box19941_23_gram116_right.bind (run row19941Orientation.signs 27 0x61b460b46152653264b1b671637061b460b461526532b6716370612060b46052b6717031612071baa1b460b454b150b140b1b671b731) = box19941_23_gram118_run0 :=
  box19941_23_gram118_run0_eq

private def box19941_23_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram118_run0 0 0 3 11 (-134210777248265) false).map Grid.toRows)
private def box19941_23_gram118_left : Option (Grid 12) := box19941_23_gram118_leftRows.map Grid.ofRows
private theorem box19941_23_gram118_left_eq : splitChild? row19941Orientation.signs box19941_23_gram118_run0 0 0 3 11 (-134210777248265) false = box19941_23_gram118_left := by decide +kernel

private def box19941_23_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram118_run0 0 0 3 11 (-134210777248265) true).map Grid.toRows)
private def box19941_23_gram118_right : Option (Grid 12) := box19941_23_gram118_rightRows.map Grid.ofRows
private theorem box19941_23_gram118_right_eq : splitChild? row19941Orientation.signs box19941_23_gram118_run0 0 0 3 11 (-134210777248265) true = box19941_23_gram118_right := by decide +kernel

private def box19941_23_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram118_left.bind (run row19941Orientation.signs 32 0x9084906490626052653264b1b6a163719271976184b061b07260b63061b460b49184976481738073b6526052653274b150b140b1b251b031703184b064b063702130321074ba71ba60b487b381b3b073215353b1b671b731b031))).map Grid.toRows)
private def box19941_23_gram119_run0 : Option (Grid 12) := box19941_23_gram119_run0Rows.map Grid.ofRows
private theorem box19941_23_gram119_run0_eq : (box19941_23_gram118_left.bind (run row19941Orientation.signs 32 0x9084906490626052653264b1b6a163719271976184b061b07260b63061b460b49184976481738073b6526052653274b150b140b1b251b031703184b064b063702130321074ba71ba60b487b381b3b073215353b1b671b731b031)) = box19941_23_gram119_run0 := by decide +kernel

private def box19941_23_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram119_run0.bind (run row19941Orientation.signs 13 0x9084906490626052653264b1b6a163719271976184b061b07260))).map Grid.toRows)
private def box19941_23_gram119_run32 : Option (Grid 12) := box19941_23_gram119_run32Rows.map Grid.ofRows
private theorem box19941_23_gram119_run32_eq : (box19941_23_gram119_run0.bind (run row19941Orientation.signs 13 0x9084906490626052653264b1b6a163719271976184b061b07260)) = box19941_23_gram119_run32 := by decide +kernel

private theorem box19941_23_gram119_run : box19941_23_gram118_left.bind (run row19941Orientation.signs 45 0x9084906490626052653264b1b6a163719271976184b061b07260b63061b460b49184976481738073b6526052653274b150b140b1b251b031703184b064b063702130321074ba71ba60b487b381b3b073215353b1b671b731b031) = box19941_23_gram119_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x9084906490626052653264b1b6a163719271976184b061b07260b63061b460b49184976481738073b6526052653274b150b140b1b251b031703184b064b063702130321074ba71ba60b487b381b3b073215353b1b671b731b031 box19941_23_gram119_run0_eq (box19941_23_gram119_run32_eq)

def box19941_23_gram119 : Tree 12 := .close 45 0x9084906490626052653264b1b6a163719271976184b061b07260b63061b460b49184976481738073b6526052653274b150b140b1b251b031703184b064b063702130321074ba71ba60b487b381b3b073215353b1b671b731b031
private theorem box19941_23_gram119_checked : box19941_23_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram118_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram119_run (by decide +kernel)

private def box19941_23_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram118_right.bind (run row19941Orientation.signs 13 0x6540652060b4b05450626052653260b150b140b1b671b0316370))).map Grid.toRows)
private def box19941_23_gram120_run0 : Option (Grid 12) := box19941_23_gram120_run0Rows.map Grid.ofRows
private theorem box19941_23_gram120_run0_eq : (box19941_23_gram118_right.bind (run row19941Orientation.signs 13 0x6540652060b4b05450626052653260b150b140b1b671b0316370)) = box19941_23_gram120_run0 := by decide +kernel

private theorem box19941_23_gram120_run : box19941_23_gram118_right.bind (run row19941Orientation.signs 13 0x6540652060b4b05450626052653260b150b140b1b671b0316370) = box19941_23_gram120_run0 :=
  box19941_23_gram120_run0_eq

def box19941_23_gram120 : Tree 12 := .close 13 0x6540652060b4b05450626052653260b150b140b1b671b0316370
private theorem box19941_23_gram120_checked : box19941_23_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram118_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram120_run (by decide +kernel)

def box19941_23_gram118 : Tree 12 := .split 27 0x61b460b46152653264b1b671637061b460b461526532b6716370612060b46052b6717031612071baa1b460b454b150b140b1b671b731 3 11 (-134210777248265) box19941_23_gram119 box19941_23_gram120
private theorem box19941_23_gram118_checked : box19941_23_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram116_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram118_run box19941_23_gram118_left_eq box19941_23_gram118_right_eq box19941_23_gram119_checked box19941_23_gram120_checked

def box19941_23_gram116 : Tree 12 := .split 2 0x64b0b671 1 11 (54507337646093) box19941_23_gram117 box19941_23_gram118
private theorem box19941_23_gram116_checked : box19941_23_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram115_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram116_run box19941_23_gram116_left_eq box19941_23_gram116_right_eq box19941_23_gram117_checked box19941_23_gram118_checked

private def box19941_23_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram115_right.bind (run row19941Orientation.signs 7 0xb7a1b74174ba71baa1b4b7a474b1))).map Grid.toRows)
private def box19941_23_gram121_run0 : Option (Grid 12) := box19941_23_gram121_run0Rows.map Grid.ofRows
private theorem box19941_23_gram121_run0_eq : (box19941_23_gram115_right.bind (run row19941Orientation.signs 7 0xb7a1b74174ba71baa1b4b7a474b1)) = box19941_23_gram121_run0 := by decide +kernel

private theorem box19941_23_gram121_run : box19941_23_gram115_right.bind (run row19941Orientation.signs 7 0xb7a1b74174ba71baa1b4b7a474b1) = box19941_23_gram121_run0 :=
  box19941_23_gram121_run0_eq

def box19941_23_gram121 : Tree 12 := .close 7 0xb7a1b74174ba71baa1b4b7a474b1
private theorem box19941_23_gram121_checked : box19941_23_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram115_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram121_run (by decide +kernel)

def box19941_23_gram115 : Tree 12 := .split 15 0x653263206120605250b1b073657170316175708174ba71ba87b381b3b731 4 11 (60200440474820) box19941_23_gram116 box19941_23_gram121
private theorem box19941_23_gram115_checked : box19941_23_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram114_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram115_run box19941_23_gram115_left_eq box19941_23_gram115_right_eq box19941_23_gram116_checked box19941_23_gram121_checked

private def box19941_23_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram114_right.bind (run row19941Orientation.signs 25 0xb680b64086946052653260326351503164b061b0321021536052653253b1b671635184b061b0531080b3605250b140b1b031))).map Grid.toRows)
private def box19941_23_gram122_run0 : Option (Grid 12) := box19941_23_gram122_run0Rows.map Grid.ofRows
private theorem box19941_23_gram122_run0_eq : (box19941_23_gram114_right.bind (run row19941Orientation.signs 25 0xb680b64086946052653260326351503164b061b0321021536052653253b1b671635184b061b0531080b3605250b140b1b031)) = box19941_23_gram122_run0 := by decide +kernel

private theorem box19941_23_gram122_run : box19941_23_gram114_right.bind (run row19941Orientation.signs 25 0xb680b64086946052653260326351503164b061b0321021536052653253b1b671635184b061b0531080b3605250b140b1b031) = box19941_23_gram122_run0 :=
  box19941_23_gram122_run0_eq

def box19941_23_gram122 : Tree 12 := .close 25 0xb680b64086946052653260326351503164b061b0321021536052653253b1b671635184b061b0531080b3605250b140b1b031
private theorem box19941_23_gram122_checked : box19941_23_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram114_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram122_run (by decide +kernel)

def box19941_23_gram114 : Tree 12 := .split 10 0xb073705175baa5b1a1b4b652b671b251b051b731 3 11 (-128517674419538) box19941_23_gram115 box19941_23_gram122
private theorem box19941_23_gram114_checked : box19941_23_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram113_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram114_run box19941_23_gram114_left_eq box19941_23_gram114_right_eq box19941_23_gram115_checked box19941_23_gram122_checked

private def box19941_23_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram113_right.bind (run row19941Orientation.signs 9 0x705175baa5b174baa1b4b652b251b051b731))).map Grid.toRows)
private def box19941_23_gram123_run0 : Option (Grid 12) := box19941_23_gram123_run0Rows.map Grid.ofRows
private theorem box19941_23_gram123_run0_eq : (box19941_23_gram113_right.bind (run row19941Orientation.signs 9 0x705175baa5b174baa1b4b652b251b051b731)) = box19941_23_gram123_run0 := by decide +kernel

private theorem box19941_23_gram123_run : box19941_23_gram113_right.bind (run row19941Orientation.signs 9 0x705175baa5b174baa1b4b652b251b051b731) = box19941_23_gram123_run0 :=
  box19941_23_gram123_run0_eq

private def box19941_23_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram123_run0 0 0 3 11 (-128517674419538) false).map Grid.toRows)
private def box19941_23_gram123_left : Option (Grid 12) := box19941_23_gram123_leftRows.map Grid.ofRows
private theorem box19941_23_gram123_left_eq : splitChild? row19941Orientation.signs box19941_23_gram123_run0 0 0 3 11 (-128517674419538) false = box19941_23_gram123_left := by decide +kernel

private def box19941_23_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram123_run0 0 0 3 11 (-128517674419538) true).map Grid.toRows)
private def box19941_23_gram123_right : Option (Grid 12) := box19941_23_gram123_rightRows.map Grid.ofRows
private theorem box19941_23_gram123_right_eq : splitChild? row19941Orientation.signs box19941_23_gram123_run0 0 0 3 11 (-128517674419538) true = box19941_23_gram123_right := by decide +kernel

private def box19941_23_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram123_left.bind (run row19941Orientation.signs 16 0x64b0605250b140b18173b073b6716571703171ba70b487b381b3b073b731b031))).map Grid.toRows)
private def box19941_23_gram124_run0 : Option (Grid 12) := box19941_23_gram124_run0Rows.map Grid.ofRows
private theorem box19941_23_gram124_run0_eq : (box19941_23_gram123_left.bind (run row19941Orientation.signs 16 0x64b0605250b140b18173b073b6716571703171ba70b487b381b3b073b731b031)) = box19941_23_gram124_run0 := by decide +kernel

private theorem box19941_23_gram124_run : box19941_23_gram123_left.bind (run row19941Orientation.signs 16 0x64b0605250b140b18173b073b6716571703171ba70b487b381b3b073b731b031) = box19941_23_gram124_run0 :=
  box19941_23_gram124_run0_eq

private def box19941_23_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram124_run0 0 0 4 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram124_left : Option (Grid 12) := box19941_23_gram124_leftRows.map Grid.ofRows
private theorem box19941_23_gram124_left_eq : splitChild? row19941Orientation.signs box19941_23_gram124_run0 0 0 4 11 (60200440474820) false = box19941_23_gram124_left := by decide +kernel

private def box19941_23_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram124_run0 0 0 4 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram124_right : Option (Grid 12) := box19941_23_gram124_rightRows.map Grid.ofRows
private theorem box19941_23_gram124_right_eq : splitChild? row19941Orientation.signs box19941_23_gram124_run0 0 0 4 11 (60200440474820) true = box19941_23_gram124_right := by decide +kernel

private def box19941_23_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram124_left.bind (run row19941Orientation.signs 13 0x65326370612060b4b671612060b48073b671703184b071baa1b4))).map Grid.toRows)
private def box19941_23_gram125_run0 : Option (Grid 12) := box19941_23_gram125_run0Rows.map Grid.ofRows
private theorem box19941_23_gram125_run0_eq : (box19941_23_gram124_left.bind (run row19941Orientation.signs 13 0x65326370612060b4b671612060b48073b671703184b071baa1b4)) = box19941_23_gram125_run0 := by decide +kernel

private theorem box19941_23_gram125_run : box19941_23_gram124_left.bind (run row19941Orientation.signs 13 0x65326370612060b4b671612060b48073b671703184b071baa1b4) = box19941_23_gram125_run0 :=
  box19941_23_gram125_run0_eq

private def box19941_23_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram125_run0 0 0 1 11 (65893543303546) false).map Grid.toRows)
private def box19941_23_gram125_left : Option (Grid 12) := box19941_23_gram125_leftRows.map Grid.ofRows
private theorem box19941_23_gram125_left_eq : splitChild? row19941Orientation.signs box19941_23_gram125_run0 0 0 1 11 (65893543303546) false = box19941_23_gram125_left := by decide +kernel

private def box19941_23_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram125_run0 0 0 1 11 (65893543303546) true).map Grid.toRows)
private def box19941_23_gram125_right : Option (Grid 12) := box19941_23_gram125_rightRows.map Grid.ofRows
private theorem box19941_23_gram125_right_eq : splitChild? row19941Orientation.signs box19941_23_gram125_run0 0 0 1 11 (65893543303546) true = box19941_23_gram125_right := by decide +kernel

private def box19941_23_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram125_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b491849764b6546152653264b184b063702130321021b5b26561b460b4b654b05450626152653264b16370b6a761b460b4b654a6536152653264b06370b6a760b480736052a6b174b150b140b1b6717031612074ba71baa5b4a1b461b460b487b3b073b652605254b1a3b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_23_gram126_run0 : Option (Grid 12) := box19941_23_gram126_run0Rows.map Grid.ofRows
private theorem box19941_23_gram126_run0_eq : (box19941_23_gram125_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b491849764b6546152653264b184b063702130321021b5b26561b460b4b654b05450626152653264b16370b6a761b460b4b654a6536152653264b06370b6a760b480736052a6b174b150b140b1b6717031612074ba71baa5b4a1b461b460b487b3b073b652605254b1a3b150b140b1b671b251b731b031)) = box19941_23_gram126_run0 := by decide +kernel

private def box19941_23_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram126_run0.bind (run row19941Orientation.signs 32 0x8094906292719761726161b491849764b6546152653264b184b063702130321021b5b26561b460b4b654b05450626152653264b16370b6a761b460b4b654a6536152))).map Grid.toRows)
private def box19941_23_gram126_run32 : Option (Grid 12) := box19941_23_gram126_run32Rows.map Grid.ofRows
private theorem box19941_23_gram126_run32_eq : (box19941_23_gram126_run0.bind (run row19941Orientation.signs 32 0x8094906292719761726161b491849764b6546152653264b184b063702130321021b5b26561b460b4b654b05450626152653264b16370b6a761b460b4b654a6536152)) = box19941_23_gram126_run32 := by decide +kernel

private def box19941_23_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram126_run32.bind (run row19941Orientation.signs 1 0x8094))).map Grid.toRows)
private def box19941_23_gram126_run64 : Option (Grid 12) := box19941_23_gram126_run64Rows.map Grid.ofRows
private theorem box19941_23_gram126_run64_eq : (box19941_23_gram126_run32.bind (run row19941Orientation.signs 1 0x8094)) = box19941_23_gram126_run64 := by decide +kernel

private theorem box19941_23_gram126_run : box19941_23_gram125_left.bind (run row19941Orientation.signs 65 0x8094906292719761726161b491849764b6546152653264b184b063702130321021b5b26561b460b4b654b05450626152653264b16370b6a761b460b4b654a6536152653264b06370b6a760b480736052a6b174b150b140b1b6717031612074ba71baa5b4a1b461b460b487b3b073b652605254b1a3b150b140b1b671b251b731b031) = box19941_23_gram126_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x8094906292719761726161b491849764b6546152653264b184b063702130321021b5b26561b460b4b654b05450626152653264b16370b6a761b460b4b654a6536152653264b06370b6a760b480736052a6b174b150b140b1b6717031612074ba71baa5b4a1b461b460b487b3b073b652605254b1a3b150b140b1b671b251b731b031 box19941_23_gram126_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x8094906292719761726161b491849764b6546152653264b184b063702130321021b5b26561b460b4b654b05450626152653264b16370b6a761b460b4b654a6536152 box19941_23_gram126_run32_eq (box19941_23_gram126_run64_eq))

def box19941_23_gram126 : Tree 12 := .close 65 0x8094906292719761726161b491849764b6546152653264b184b063702130321021b5b26561b460b4b654b05450626152653264b16370b6a761b460b4b654a6536152653264b06370b6a760b480736052a6b174b150b140b1b6717031612074ba71baa5b4a1b461b460b487b3b073b652605254b1a3b150b140b1b671b251b731b031
private theorem box19941_23_gram126_checked : box19941_23_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram125_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram126_run (by decide +kernel)

private def box19941_23_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram125_right.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b460b4869491848073605264b150b19781b671703184b0612071ba61b460b4918487b381b3b0732153605253b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_23_gram127_run0 : Option (Grid 12) := box19941_23_gram127_run0Rows.map Grid.ofRows
private theorem box19941_23_gram127_run0_eq : (box19941_23_gram125_right.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b460b4869491848073605264b150b19781b671703184b0612071ba61b460b4918487b381b3b0732153605253b150b140b1b671b731b031)) = box19941_23_gram127_run0 := by decide +kernel

private def box19941_23_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram127_run0.bind (run row19941Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box19941_23_gram127_run32 : Option (Grid 12) := box19941_23_gram127_run32Rows.map Grid.ofRows
private theorem box19941_23_gram127_run32_eq : (box19941_23_gram127_run0.bind (run row19941Orientation.signs 2 0x80949062)) = box19941_23_gram127_run32 := by decide +kernel

private theorem box19941_23_gram127_run : box19941_23_gram125_right.bind (run row19941Orientation.signs 34 0x80949062927197617261618061b460b4869491848073605264b150b19781b671703184b0612071ba61b460b4918487b381b3b0732153605253b150b140b1b671b731b031) = box19941_23_gram127_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x80949062927197617261618061b460b4869491848073605264b150b19781b671703184b0612071ba61b460b4918487b381b3b0732153605253b150b140b1b671b731b031 box19941_23_gram127_run0_eq (box19941_23_gram127_run32_eq)

def box19941_23_gram127 : Tree 12 := .close 34 0x80949062927197617261618061b460b4869491848073605264b150b19781b671703184b0612071ba61b460b4918487b381b3b0732153605253b150b140b1b671b731b031
private theorem box19941_23_gram127_checked : box19941_23_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram125_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram127_run (by decide +kernel)

def box19941_23_gram125 : Tree 12 := .split 13 0x65326370612060b4b671612060b48073b671703184b071baa1b4 1 11 (65893543303546) box19941_23_gram126 box19941_23_gram127
private theorem box19941_23_gram125_checked : box19941_23_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram124_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram125_run box19941_23_gram125_left_eq box19941_23_gram125_right_eq box19941_23_gram126_checked box19941_23_gram127_checked

private def box19941_23_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram124_right.bind (run row19941Orientation.signs 5 0xba71b74174bab7a1a1b4))).map Grid.toRows)
private def box19941_23_gram128_run0 : Option (Grid 12) := box19941_23_gram128_run0Rows.map Grid.ofRows
private theorem box19941_23_gram128_run0_eq : (box19941_23_gram124_right.bind (run row19941Orientation.signs 5 0xba71b74174bab7a1a1b4)) = box19941_23_gram128_run0 := by decide +kernel

private theorem box19941_23_gram128_run : box19941_23_gram124_right.bind (run row19941Orientation.signs 5 0xba71b74174bab7a1a1b4) = box19941_23_gram128_run0 :=
  box19941_23_gram128_run0_eq

def box19941_23_gram128 : Tree 12 := .close 5 0xba71b74174bab7a1a1b4
private theorem box19941_23_gram128_checked : box19941_23_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram124_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram128_run (by decide +kernel)

def box19941_23_gram124 : Tree 12 := .split 16 0x64b0605250b140b18173b073b6716571703171ba70b487b381b3b073b731b031 4 11 (60200440474820) box19941_23_gram125 box19941_23_gram128
private theorem box19941_23_gram124_checked : box19941_23_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram123_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram124_run box19941_23_gram124_left_eq box19941_23_gram124_right_eq box19941_23_gram125_checked box19941_23_gram128_checked

private def box19941_23_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram123_right.bind (run row19941Orientation.signs 19 0x6153615265326320605265326320605250b165716120b073605270b150b1708187b381b3b073))).map Grid.toRows)
private def box19941_23_gram129_run0 : Option (Grid 12) := box19941_23_gram129_run0Rows.map Grid.ofRows
private theorem box19941_23_gram129_run0_eq : (box19941_23_gram123_right.bind (run row19941Orientation.signs 19 0x6153615265326320605265326320605250b165716120b073605270b150b1708187b381b3b073)) = box19941_23_gram129_run0 := by decide +kernel

private theorem box19941_23_gram129_run : box19941_23_gram123_right.bind (run row19941Orientation.signs 19 0x6153615265326320605265326320605250b165716120b073605270b150b1708187b381b3b073) = box19941_23_gram129_run0 :=
  box19941_23_gram129_run0_eq

private def box19941_23_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram129_run0 0 0 4 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram129_left : Option (Grid 12) := box19941_23_gram129_leftRows.map Grid.ofRows
private theorem box19941_23_gram129_left_eq : splitChild? row19941Orientation.signs box19941_23_gram129_run0 0 0 4 11 (60200440474820) false = box19941_23_gram129_left := by decide +kernel

private def box19941_23_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram129_run0 0 0 4 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram129_right : Option (Grid 12) := box19941_23_gram129_rightRows.map Grid.ofRows
private theorem box19941_23_gram129_right_eq : splitChild? row19941Orientation.signs box19941_23_gram129_run0 0 0 4 11 (60200440474820) true = box19941_23_gram129_right := by decide +kernel

private def box19941_23_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram129_left.bind (run row19941Orientation.signs 5 0x703171baa1b4a0b440b1))).map Grid.toRows)
private def box19941_23_gram130_run0 : Option (Grid 12) := box19941_23_gram130_run0Rows.map Grid.ofRows
private theorem box19941_23_gram130_run0_eq : (box19941_23_gram129_left.bind (run row19941Orientation.signs 5 0x703171baa1b4a0b440b1)) = box19941_23_gram130_run0 := by decide +kernel

private theorem box19941_23_gram130_run : box19941_23_gram129_left.bind (run row19941Orientation.signs 5 0x703171baa1b4a0b440b1) = box19941_23_gram130_run0 :=
  box19941_23_gram130_run0_eq

private def box19941_23_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram130_run0 0 0 1 11 (65893543303546) false).map Grid.toRows)
private def box19941_23_gram130_left : Option (Grid 12) := box19941_23_gram130_leftRows.map Grid.ofRows
private theorem box19941_23_gram130_left_eq : splitChild? row19941Orientation.signs box19941_23_gram130_run0 0 0 1 11 (65893543303546) false = box19941_23_gram130_left := by decide +kernel

private def box19941_23_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram130_run0 0 0 1 11 (65893543303546) true).map Grid.toRows)
private def box19941_23_gram130_right : Option (Grid 12) := box19941_23_gram130_rightRows.map Grid.ofRows
private theorem box19941_23_gram130_right_eq : splitChild? row19941Orientation.signs box19941_23_gram130_run0 0 0 1 11 (65893543303546) true = box19941_23_gram130_right := by decide +kernel

private def box19941_23_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram130_left.bind (run row19941Orientation.signs 27 0x506260b1b6a1b67161b06540b730a630642071ba42b5a1b461b460b4b652605264b154b1a3b1a0b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_23_gram131_run0 : Option (Grid 12) := box19941_23_gram131_run0Rows.map Grid.ofRows
private theorem box19941_23_gram131_run0_eq : (box19941_23_gram130_left.bind (run row19941Orientation.signs 27 0x506260b1b6a1b67161b06540b730a630642071ba42b5a1b461b460b4b652605264b154b1a3b1a0b150b140b1b671b251b051b731b031)) = box19941_23_gram131_run0 := by decide +kernel

private theorem box19941_23_gram131_run : box19941_23_gram130_left.bind (run row19941Orientation.signs 27 0x506260b1b6a1b67161b06540b730a630642071ba42b5a1b461b460b4b652605264b154b1a3b1a0b150b140b1b671b251b051b731b031) = box19941_23_gram131_run0 :=
  box19941_23_gram131_run0_eq

def box19941_23_gram131 : Tree 12 := .close 27 0x506260b1b6a1b67161b06540b730a630642071ba42b5a1b461b460b4b652605264b154b1a3b1a0b150b140b1b671b251b051b731b031
private theorem box19941_23_gram131_checked : box19941_23_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram130_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram131_run (by decide +kernel)

private def box19941_23_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram130_right.bind (run row19941Orientation.signs 25 0x60526540605264b0652060b46052653250b140b1b671b03164b06320612071bab073b652605254b150b1b671b251b051b731))).map Grid.toRows)
private def box19941_23_gram132_run0 : Option (Grid 12) := box19941_23_gram132_run0Rows.map Grid.ofRows
private theorem box19941_23_gram132_run0_eq : (box19941_23_gram130_right.bind (run row19941Orientation.signs 25 0x60526540605264b0652060b46052653250b140b1b671b03164b06320612071bab073b652605254b150b1b671b251b051b731)) = box19941_23_gram132_run0 := by decide +kernel

private theorem box19941_23_gram132_run : box19941_23_gram130_right.bind (run row19941Orientation.signs 25 0x60526540605264b0652060b46052653250b140b1b671b03164b06320612071bab073b652605254b150b1b671b251b051b731) = box19941_23_gram132_run0 :=
  box19941_23_gram132_run0_eq

def box19941_23_gram132 : Tree 12 := .close 25 0x60526540605264b0652060b46052653250b140b1b671b03164b06320612071bab073b652605254b150b1b671b251b051b731
private theorem box19941_23_gram132_checked : box19941_23_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram130_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram132_run (by decide +kernel)

def box19941_23_gram130 : Tree 12 := .split 5 0x703171baa1b4a0b440b1 1 11 (65893543303546) box19941_23_gram131 box19941_23_gram132
private theorem box19941_23_gram130_checked : box19941_23_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram129_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram130_run box19941_23_gram130_left_eq box19941_23_gram130_right_eq box19941_23_gram131_checked box19941_23_gram132_checked

private def box19941_23_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram129_right.bind (run row19941Orientation.signs 8 0x6175703175ba74ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_23_gram133_run0 : Option (Grid 12) := box19941_23_gram133_run0Rows.map Grid.ofRows
private theorem box19941_23_gram133_run0_eq : (box19941_23_gram129_right.bind (run row19941Orientation.signs 8 0x6175703175ba74ba71baa5b4a1b454b1)) = box19941_23_gram133_run0 := by decide +kernel

private theorem box19941_23_gram133_run : box19941_23_gram129_right.bind (run row19941Orientation.signs 8 0x6175703175ba74ba71baa5b4a1b454b1) = box19941_23_gram133_run0 :=
  box19941_23_gram133_run0_eq

private def box19941_23_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram133_run0 0 0 1 11 (65893543303546) false).map Grid.toRows)
private def box19941_23_gram133_left : Option (Grid 12) := box19941_23_gram133_leftRows.map Grid.ofRows
private theorem box19941_23_gram133_left_eq : splitChild? row19941Orientation.signs box19941_23_gram133_run0 0 0 1 11 (65893543303546) false = box19941_23_gram133_left := by decide +kernel

private def box19941_23_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram133_run0 0 0 1 11 (65893543303546) true).map Grid.toRows)
private def box19941_23_gram133_right : Option (Grid 12) := box19941_23_gram133_rightRows.map Grid.ofRows
private theorem box19941_23_gram133_right_eq : splitChild? row19941Orientation.signs box19941_23_gram133_run0 0 0 1 11 (65893543303546) true = box19941_23_gram133_right := by decide +kernel

private def box19941_23_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram133_left.bind (run row19941Orientation.signs 14 0x60b4b674607470b3605274b164b150b140b1b7a1b671b051b731b031))).map Grid.toRows)
private def box19941_23_gram134_run0 : Option (Grid 12) := box19941_23_gram134_run0Rows.map Grid.ofRows
private theorem box19941_23_gram134_run0_eq : (box19941_23_gram133_left.bind (run row19941Orientation.signs 14 0x60b4b674607470b3605274b164b150b140b1b7a1b671b051b731b031)) = box19941_23_gram134_run0 := by decide +kernel

private theorem box19941_23_gram134_run : box19941_23_gram133_left.bind (run row19941Orientation.signs 14 0x60b4b674607470b3605274b164b150b140b1b7a1b671b051b731b031) = box19941_23_gram134_run0 :=
  box19941_23_gram134_run0_eq

def box19941_23_gram134 : Tree 12 := .close 14 0x60b4b674607470b3605274b164b150b140b1b7a1b671b051b731b031
private theorem box19941_23_gram134_checked : box19941_23_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram133_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram134_run (by decide +kernel)

private def box19941_23_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram133_right.bind (run row19941Orientation.signs 27 0x60a7a675a0b460b4b073a6536532a5b175b140b1b7a1a051b741b0317031637074ba71baa1b460b4b0736052a3b150b140b1b671b731))).map Grid.toRows)
private def box19941_23_gram135_run0 : Option (Grid 12) := box19941_23_gram135_run0Rows.map Grid.ofRows
private theorem box19941_23_gram135_run0_eq : (box19941_23_gram133_right.bind (run row19941Orientation.signs 27 0x60a7a675a0b460b4b073a6536532a5b175b140b1b7a1a051b741b0317031637074ba71baa1b460b4b0736052a3b150b140b1b671b731)) = box19941_23_gram135_run0 := by decide +kernel

private theorem box19941_23_gram135_run : box19941_23_gram133_right.bind (run row19941Orientation.signs 27 0x60a7a675a0b460b4b073a6536532a5b175b140b1b7a1a051b741b0317031637074ba71baa1b460b4b0736052a3b150b140b1b671b731) = box19941_23_gram135_run0 :=
  box19941_23_gram135_run0_eq

def box19941_23_gram135 : Tree 12 := .close 27 0x60a7a675a0b460b4b073a6536532a5b175b140b1b7a1a051b741b0317031637074ba71baa1b460b4b0736052a3b150b140b1b671b731
private theorem box19941_23_gram135_checked : box19941_23_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram133_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram135_run (by decide +kernel)

def box19941_23_gram133 : Tree 12 := .split 8 0x6175703175ba74ba71baa5b4a1b454b1 1 11 (65893543303546) box19941_23_gram134 box19941_23_gram135
private theorem box19941_23_gram133_checked : box19941_23_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram129_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram133_run box19941_23_gram133_left_eq box19941_23_gram133_right_eq box19941_23_gram134_checked box19941_23_gram135_checked

def box19941_23_gram129 : Tree 12 := .split 19 0x6153615265326320605265326320605250b165716120b073605270b150b1708187b381b3b073 4 11 (60200440474820) box19941_23_gram130 box19941_23_gram133
private theorem box19941_23_gram129_checked : box19941_23_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram123_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram129_run box19941_23_gram129_left_eq box19941_23_gram129_right_eq box19941_23_gram130_checked box19941_23_gram133_checked

def box19941_23_gram123 : Tree 12 := .split 9 0x705175baa5b174baa1b4b652b251b051b731 3 11 (-128517674419538) box19941_23_gram124 box19941_23_gram129
private theorem box19941_23_gram123_checked : box19941_23_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram113_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram123_run box19941_23_gram123_left_eq box19941_23_gram123_right_eq box19941_23_gram124_checked box19941_23_gram129_checked

def box19941_23_gram113 : Tree 12 := .split 0 0x0 1 11 (60200440474820) box19941_23_gram114 box19941_23_gram123
theorem box19941_23_gram113_checked : box19941_23_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram81_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram113_run box19941_23_gram113_left_eq box19941_23_gram113_right_eq box19941_23_gram114_checked box19941_23_gram123_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
