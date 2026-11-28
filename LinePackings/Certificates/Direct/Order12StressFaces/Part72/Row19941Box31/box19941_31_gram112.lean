module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_31_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram111_left.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
private def box19941_31_gram112_run0 : Option (Grid 12) := box19941_31_gram112_run0Rows.map Grid.ofRows
private theorem box19941_31_gram112_run0_eq : (box19941_31_gram111_left.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_31_gram112_run0 := by decide +kernel

private theorem box19941_31_gram112_run : box19941_31_gram111_left.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_31_gram112_run0 :=
  box19941_31_gram112_run0_eq

private def box19941_31_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram112_run0 0 0 3 11 (-131267027983806) false).map Grid.toRows)
private def box19941_31_gram112_left : Option (Grid 12) := box19941_31_gram112_leftRows.map Grid.ofRows
private theorem box19941_31_gram112_left_eq : splitChild? row19941Orientation.signs box19941_31_gram112_run0 0 0 3 11 (-131267027983806) false = box19941_31_gram112_left := by decide +kernel

private def box19941_31_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram112_run0 0 0 3 11 (-131267027983806) true).map Grid.toRows)
private def box19941_31_gram112_right : Option (Grid 12) := box19941_31_gram112_rightRows.map Grid.ofRows
private theorem box19941_31_gram112_right_eq : splitChild? row19941Orientation.signs box19941_31_gram112_run0 0 0 3 11 (-131267027983806) true = box19941_31_gram112_right := by decide +kernel

private def box19941_31_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram112_left.bind (run row19941Orientation.signs 4 0x708187b381b3b731))).map Grid.toRows)
private def box19941_31_gram113_run0 : Option (Grid 12) := box19941_31_gram113_run0Rows.map Grid.ofRows
private theorem box19941_31_gram113_run0_eq : (box19941_31_gram112_left.bind (run row19941Orientation.signs 4 0x708187b381b3b731)) = box19941_31_gram113_run0 := by decide +kernel

private theorem box19941_31_gram113_run : box19941_31_gram112_left.bind (run row19941Orientation.signs 4 0x708187b381b3b731) = box19941_31_gram113_run0 :=
  box19941_31_gram113_run0_eq

private def box19941_31_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram113_run0 0 0 4 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram113_left : Option (Grid 12) := box19941_31_gram113_leftRows.map Grid.ofRows
private theorem box19941_31_gram113_left_eq : splitChild? row19941Orientation.signs box19941_31_gram113_run0 0 0 4 11 (64039745413261) false = box19941_31_gram113_left := by decide +kernel

private def box19941_31_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram113_run0 0 0 4 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram113_right : Option (Grid 12) := box19941_31_gram113_rightRows.map Grid.ofRows
private theorem box19941_31_gram113_right_eq : splitChild? row19941Orientation.signs box19941_31_gram113_run0 0 0 4 11 (64039745413261) true = box19941_31_gram113_right := by decide +kernel

private theorem box19941_31_gram114_run : box19941_31_gram113_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram113_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram113_left

private def box19941_31_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram113_left 0 0 1 11 (58437471865716) false).map Grid.toRows)
private def box19941_31_gram114_left : Option (Grid 12) := box19941_31_gram114_leftRows.map Grid.ofRows
private theorem box19941_31_gram114_left_eq : splitChild? row19941Orientation.signs box19941_31_gram113_left 0 0 1 11 (58437471865716) false = box19941_31_gram114_left := by decide +kernel

private def box19941_31_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram113_left 0 0 1 11 (58437471865716) true).map Grid.toRows)
private def box19941_31_gram114_right : Option (Grid 12) := box19941_31_gram114_rightRows.map Grid.ofRows
private theorem box19941_31_gram114_right_eq : splitChild? row19941Orientation.signs box19941_31_gram113_left 0 0 1 11 (58437471865716) true = box19941_31_gram114_right := by decide +kernel

private def box19941_31_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram114_left.bind (run row19941Orientation.signs 32 0x53625321213032102153536221303210215353622130321021535362321021535362213032102153536265322130321021532130632032102153605250b1503121303210b073215353b1))).map Grid.toRows)
private def box19941_31_gram115_run0 : Option (Grid 12) := box19941_31_gram115_run0Rows.map Grid.ofRows
private theorem box19941_31_gram115_run0_eq : (box19941_31_gram114_left.bind (run row19941Orientation.signs 32 0x53625321213032102153536221303210215353622130321021535362321021535362213032102153536265322130321021532130632032102153605250b1503121303210b073215353b1)) = box19941_31_gram115_run0 := by decide +kernel

private def box19941_31_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram115_run0.bind (run row19941Orientation.signs 5 0x53625321213032102153))).map Grid.toRows)
private def box19941_31_gram115_run32 : Option (Grid 12) := box19941_31_gram115_run32Rows.map Grid.ofRows
private theorem box19941_31_gram115_run32_eq : (box19941_31_gram115_run0.bind (run row19941Orientation.signs 5 0x53625321213032102153)) = box19941_31_gram115_run32 := by decide +kernel

private theorem box19941_31_gram115_run : box19941_31_gram114_left.bind (run row19941Orientation.signs 37 0x53625321213032102153536221303210215353622130321021535362321021535362213032102153536265322130321021532130632032102153605250b1503121303210b073215353b1) = box19941_31_gram115_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x53625321213032102153536221303210215353622130321021535362321021535362213032102153536265322130321021532130632032102153605250b1503121303210b073215353b1 box19941_31_gram115_run0_eq (box19941_31_gram115_run32_eq)

def box19941_31_gram115 : Tree 12 := .close 37 0x53625321213032102153536221303210215353622130321021535362321021535362213032102153536265322130321021532130632032102153605250b1503121303210b073215353b1
private theorem box19941_31_gram115_checked : box19941_31_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram114_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram115_run (by decide +kernel)

private def box19941_31_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram114_right.bind (run row19941Orientation.signs 17 0x536253212130321021535362321021535362653232102153213063203210215353b1))).map Grid.toRows)
private def box19941_31_gram116_run0 : Option (Grid 12) := box19941_31_gram116_run0Rows.map Grid.ofRows
private theorem box19941_31_gram116_run0_eq : (box19941_31_gram114_right.bind (run row19941Orientation.signs 17 0x536253212130321021535362321021535362653232102153213063203210215353b1)) = box19941_31_gram116_run0 := by decide +kernel

private theorem box19941_31_gram116_run : box19941_31_gram114_right.bind (run row19941Orientation.signs 17 0x536253212130321021535362321021535362653232102153213063203210215353b1) = box19941_31_gram116_run0 :=
  box19941_31_gram116_run0_eq

def box19941_31_gram116 : Tree 12 := .close 17 0x536253212130321021535362321021535362653232102153213063203210215353b1
private theorem box19941_31_gram116_checked : box19941_31_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram114_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram116_run (by decide +kernel)

def box19941_31_gram114 : Tree 12 := .split 0 0x0 1 11 (58437471865716) box19941_31_gram115 box19941_31_gram116
private theorem box19941_31_gram114_checked : box19941_31_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram113_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram114_run box19941_31_gram114_left_eq box19941_31_gram114_right_eq box19941_31_gram115_checked box19941_31_gram116_checked

private def box19941_31_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram113_right.bind (run row19941Orientation.signs 2 0x71baa1b4))).map Grid.toRows)
private def box19941_31_gram117_run0 : Option (Grid 12) := box19941_31_gram117_run0Rows.map Grid.ofRows
private theorem box19941_31_gram117_run0_eq : (box19941_31_gram113_right.bind (run row19941Orientation.signs 2 0x71baa1b4)) = box19941_31_gram117_run0 := by decide +kernel

private theorem box19941_31_gram117_run : box19941_31_gram113_right.bind (run row19941Orientation.signs 2 0x71baa1b4) = box19941_31_gram117_run0 :=
  box19941_31_gram117_run0_eq

private def box19941_31_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram117_run0 0 0 4 11 (69642018960806) false).map Grid.toRows)
private def box19941_31_gram117_left : Option (Grid 12) := box19941_31_gram117_leftRows.map Grid.ofRows
private theorem box19941_31_gram117_left_eq : splitChild? row19941Orientation.signs box19941_31_gram117_run0 0 0 4 11 (69642018960806) false = box19941_31_gram117_left := by decide +kernel

private def box19941_31_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram117_run0 0 0 4 11 (69642018960806) true).map Grid.toRows)
private def box19941_31_gram117_right : Option (Grid 12) := box19941_31_gram117_rightRows.map Grid.ofRows
private theorem box19941_31_gram117_right_eq : splitChild? row19941Orientation.signs box19941_31_gram117_run0 0 0 4 11 (69642018960806) true = box19941_31_gram117_right := by decide +kernel

private def box19941_31_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram117_left.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_31_gram118_run0 : Option (Grid 12) := box19941_31_gram118_run0Rows.map Grid.ofRows
private theorem box19941_31_gram118_run0_eq : (box19941_31_gram117_left.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_31_gram118_run0 := by decide +kernel

private theorem box19941_31_gram118_run : box19941_31_gram117_left.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_31_gram118_run0 :=
  box19941_31_gram118_run0_eq

def box19941_31_gram118 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_31_gram118_checked : box19941_31_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram117_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram118_run (by decide +kernel)

private def box19941_31_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram117_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_31_gram119_run0 : Option (Grid 12) := box19941_31_gram119_run0Rows.map Grid.ofRows
private theorem box19941_31_gram119_run0_eq : (box19941_31_gram117_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_31_gram119_run0 := by decide +kernel

private theorem box19941_31_gram119_run : box19941_31_gram117_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_31_gram119_run0 :=
  box19941_31_gram119_run0_eq

def box19941_31_gram119 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_31_gram119_checked : box19941_31_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram117_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram119_run (by decide +kernel)

def box19941_31_gram117 : Tree 12 := .split 2 0x71baa1b4 4 11 (69642018960806) box19941_31_gram118 box19941_31_gram119
private theorem box19941_31_gram117_checked : box19941_31_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram113_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram117_run box19941_31_gram117_left_eq box19941_31_gram117_right_eq box19941_31_gram118_checked box19941_31_gram119_checked

def box19941_31_gram113 : Tree 12 := .split 4 0x708187b381b3b731 4 11 (64039745413261) box19941_31_gram114 box19941_31_gram117
private theorem box19941_31_gram113_checked : box19941_31_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram112_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram113_run box19941_31_gram113_left_eq box19941_31_gram113_right_eq box19941_31_gram114_checked box19941_31_gram117_checked

private def box19941_31_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram112_right.bind (run row19941Orientation.signs 3 0x708187b381b3))).map Grid.toRows)
private def box19941_31_gram120_run0 : Option (Grid 12) := box19941_31_gram120_run0Rows.map Grid.ofRows
private theorem box19941_31_gram120_run0_eq : (box19941_31_gram112_right.bind (run row19941Orientation.signs 3 0x708187b381b3)) = box19941_31_gram120_run0 := by decide +kernel

private theorem box19941_31_gram120_run : box19941_31_gram112_right.bind (run row19941Orientation.signs 3 0x708187b381b3) = box19941_31_gram120_run0 :=
  box19941_31_gram120_run0_eq

private def box19941_31_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram120_run0 0 0 4 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram120_left : Option (Grid 12) := box19941_31_gram120_leftRows.map Grid.ofRows
private theorem box19941_31_gram120_left_eq : splitChild? row19941Orientation.signs box19941_31_gram120_run0 0 0 4 11 (64039745413261) false = box19941_31_gram120_left := by decide +kernel

private def box19941_31_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram120_run0 0 0 4 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram120_right : Option (Grid 12) := box19941_31_gram120_rightRows.map Grid.ofRows
private theorem box19941_31_gram120_right_eq : splitChild? row19941Orientation.signs box19941_31_gram120_run0 0 0 4 11 (64039745413261) true = box19941_31_gram120_right := by decide +kernel

private def box19941_31_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram120_left.bind (run row19941Orientation.signs 8 0xb07370818173435171ba42b5a1b454b1))).map Grid.toRows)
private def box19941_31_gram121_run0 : Option (Grid 12) := box19941_31_gram121_run0Rows.map Grid.ofRows
private theorem box19941_31_gram121_run0_eq : (box19941_31_gram120_left.bind (run row19941Orientation.signs 8 0xb07370818173435171ba42b5a1b454b1)) = box19941_31_gram121_run0 := by decide +kernel

private theorem box19941_31_gram121_run : box19941_31_gram120_left.bind (run row19941Orientation.signs 8 0xb07370818173435171ba42b5a1b454b1) = box19941_31_gram121_run0 :=
  box19941_31_gram121_run0_eq

private def box19941_31_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram121_run0 0 0 3 11 (-125664754436261) false).map Grid.toRows)
private def box19941_31_gram121_left : Option (Grid 12) := box19941_31_gram121_leftRows.map Grid.ofRows
private theorem box19941_31_gram121_left_eq : splitChild? row19941Orientation.signs box19941_31_gram121_run0 0 0 3 11 (-125664754436261) false = box19941_31_gram121_left := by decide +kernel

private def box19941_31_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram121_run0 0 0 3 11 (-125664754436261) true).map Grid.toRows)
private def box19941_31_gram121_right : Option (Grid 12) := box19941_31_gram121_rightRows.map Grid.ofRows
private theorem box19941_31_gram121_right_eq : splitChild? row19941Orientation.signs box19941_31_gram121_run0 0 0 3 11 (-125664754436261) true = box19941_31_gram121_right := by decide +kernel

private def box19941_31_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram121_left.bind (run row19941Orientation.signs 32 0x61b42153b6526052653264b1b6716351b25161b02130321061b42153b6526052653264b1b6716351b25161b0213032102153b65260526532b6716351b25161b0213032102153b652213032102153b25153416052653243b1b67184b043b0652071ba63b850b140b1b671b731b031))).map Grid.toRows)
private def box19941_31_gram122_run0 : Option (Grid 12) := box19941_31_gram122_run0Rows.map Grid.ofRows
private theorem box19941_31_gram122_run0_eq : (box19941_31_gram121_left.bind (run row19941Orientation.signs 32 0x61b42153b6526052653264b1b6716351b25161b02130321061b42153b6526052653264b1b6716351b25161b0213032102153b65260526532b6716351b25161b0213032102153b652213032102153b25153416052653243b1b67184b043b0652071ba63b850b140b1b671b731b031)) = box19941_31_gram122_run0 := by decide +kernel

private def box19941_31_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram122_run0.bind (run row19941Orientation.signs 23 0x61b42153b6526052653264b1b6716351b25161b02130321061b42153b6526052653264b1b6716351b25161b02130))).map Grid.toRows)
private def box19941_31_gram122_run32 : Option (Grid 12) := box19941_31_gram122_run32Rows.map Grid.ofRows
private theorem box19941_31_gram122_run32_eq : (box19941_31_gram122_run0.bind (run row19941Orientation.signs 23 0x61b42153b6526052653264b1b6716351b25161b02130321061b42153b6526052653264b1b6716351b25161b02130)) = box19941_31_gram122_run32 := by decide +kernel

private theorem box19941_31_gram122_run : box19941_31_gram121_left.bind (run row19941Orientation.signs 55 0x61b42153b6526052653264b1b6716351b25161b02130321061b42153b6526052653264b1b6716351b25161b0213032102153b65260526532b6716351b25161b0213032102153b652213032102153b25153416052653243b1b67184b043b0652071ba63b850b140b1b671b731b031) = box19941_31_gram122_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x61b42153b6526052653264b1b6716351b25161b02130321061b42153b6526052653264b1b6716351b25161b0213032102153b65260526532b6716351b25161b0213032102153b652213032102153b25153416052653243b1b67184b043b0652071ba63b850b140b1b671b731b031 box19941_31_gram122_run0_eq (box19941_31_gram122_run32_eq)

private def box19941_31_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram122_run32 0 0 1 11 (58437471865716) false).map Grid.toRows)
private def box19941_31_gram122_left : Option (Grid 12) := box19941_31_gram122_leftRows.map Grid.ofRows
private theorem box19941_31_gram122_left_eq : splitChild? row19941Orientation.signs box19941_31_gram122_run32 0 0 1 11 (58437471865716) false = box19941_31_gram122_left := by decide +kernel

private def box19941_31_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram122_run32 0 0 1 11 (58437471865716) true).map Grid.toRows)
private def box19941_31_gram122_right : Option (Grid 12) := box19941_31_gram122_rightRows.map Grid.ofRows
private theorem box19941_31_gram122_right_eq : splitChild? row19941Orientation.signs box19941_31_gram122_run32 0 0 1 11 (58437471865716) true = box19941_31_gram122_right := by decide +kernel

private def box19941_31_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram122_left.bind (run row19941Orientation.signs 13 0x63b06350b6406340b652605253b143b160b150b140b1b251b031))).map Grid.toRows)
private def box19941_31_gram123_run0 : Option (Grid 12) := box19941_31_gram123_run0Rows.map Grid.ofRows
private theorem box19941_31_gram123_run0_eq : (box19941_31_gram122_left.bind (run row19941Orientation.signs 13 0x63b06350b6406340b652605253b143b160b150b140b1b251b031)) = box19941_31_gram123_run0 := by decide +kernel

private theorem box19941_31_gram123_run : box19941_31_gram122_left.bind (run row19941Orientation.signs 13 0x63b06350b6406340b652605253b143b160b150b140b1b251b031) = box19941_31_gram123_run0 :=
  box19941_31_gram123_run0_eq

def box19941_31_gram123 : Tree 12 := .close 13 0x63b06350b6406340b652605253b143b160b150b140b1b251b031
private theorem box19941_31_gram123_checked : box19941_31_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram122_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram123_run (by decide +kernel)

private def box19941_31_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram122_right.bind (run row19941Orientation.signs 32 0x6530631061b460b45062b652605253b1534161b0b6806340b240652042b5b26560b4869484b380b3b6526052653264b154b143b150b140b1b6716351b251b731b03161b03210))).map Grid.toRows)
private def box19941_31_gram124_run0 : Option (Grid 12) := box19941_31_gram124_run0Rows.map Grid.ofRows
private theorem box19941_31_gram124_run0_eq : (box19941_31_gram122_right.bind (run row19941Orientation.signs 32 0x6530631061b460b45062b652605253b1534161b0b6806340b240652042b5b26560b4869484b380b3b6526052653264b154b143b150b140b1b6716351b251b731b03161b03210)) = box19941_31_gram124_run0 := by decide +kernel

private def box19941_31_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram124_run0.bind (run row19941Orientation.signs 3 0x6530631061b4))).map Grid.toRows)
private def box19941_31_gram124_run32 : Option (Grid 12) := box19941_31_gram124_run32Rows.map Grid.ofRows
private theorem box19941_31_gram124_run32_eq : (box19941_31_gram124_run0.bind (run row19941Orientation.signs 3 0x6530631061b4)) = box19941_31_gram124_run32 := by decide +kernel

private theorem box19941_31_gram124_run : box19941_31_gram122_right.bind (run row19941Orientation.signs 35 0x6530631061b460b45062b652605253b1534161b0b6806340b240652042b5b26560b4869484b380b3b6526052653264b154b143b150b140b1b6716351b251b731b03161b03210) = box19941_31_gram124_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x6530631061b460b45062b652605253b1534161b0b6806340b240652042b5b26560b4869484b380b3b6526052653264b154b143b150b140b1b6716351b251b731b03161b03210 box19941_31_gram124_run0_eq (box19941_31_gram124_run32_eq)

def box19941_31_gram124 : Tree 12 := .close 35 0x6530631061b460b45062b652605253b1534161b0b6806340b240652042b5b26560b4869484b380b3b6526052653264b154b143b150b140b1b6716351b251b731b03161b03210
private theorem box19941_31_gram124_checked : box19941_31_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram122_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram124_run (by decide +kernel)

def box19941_31_gram122 : Tree 12 := .split 55 0x61b42153b6526052653264b1b6716351b25161b02130321061b42153b6526052653264b1b6716351b25161b0213032102153b65260526532b6716351b25161b0213032102153b652213032102153b25153416052653243b1b67184b043b0652071ba63b850b140b1b671b731b031 1 11 (58437471865716) box19941_31_gram123 box19941_31_gram124
private theorem box19941_31_gram122_checked : box19941_31_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram121_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram122_run box19941_31_gram122_left_eq box19941_31_gram122_right_eq box19941_31_gram123_checked box19941_31_gram124_checked

private def box19941_31_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram121_right.bind (run row19941Orientation.signs 32 0x609490626052653260b16351503161b0b68060b486949084615392436052653253b1b671635153419041803164b061b032109384918484b381b342532153b6526052653243b1b67184b043b081b0b24065206320531080b3605250b140b1b031))).map Grid.toRows)
private def box19941_31_gram125_run0 : Option (Grid 12) := box19941_31_gram125_run0Rows.map Grid.ofRows
private theorem box19941_31_gram125_run0_eq : (box19941_31_gram121_right.bind (run row19941Orientation.signs 32 0x609490626052653260b16351503161b0b68060b486949084615392436052653253b1b671635153419041803164b061b032109384918484b381b342532153b6526052653243b1b67184b043b081b0b24065206320531080b3605250b140b1b031)) = box19941_31_gram125_run0 := by decide +kernel

private def box19941_31_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram125_run0.bind (run row19941Orientation.signs 16 0x609490626052653260b16351503161b0b68060b4869490846153924360526532))).map Grid.toRows)
private def box19941_31_gram125_run32 : Option (Grid 12) := box19941_31_gram125_run32Rows.map Grid.ofRows
private theorem box19941_31_gram125_run32_eq : (box19941_31_gram125_run0.bind (run row19941Orientation.signs 16 0x609490626052653260b16351503161b0b68060b4869490846153924360526532)) = box19941_31_gram125_run32 := by decide +kernel

private theorem box19941_31_gram125_run : box19941_31_gram121_right.bind (run row19941Orientation.signs 48 0x609490626052653260b16351503161b0b68060b486949084615392436052653253b1b671635153419041803164b061b032109384918484b381b342532153b6526052653243b1b67184b043b081b0b24065206320531080b3605250b140b1b031) = box19941_31_gram125_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x609490626052653260b16351503161b0b68060b486949084615392436052653253b1b671635153419041803164b061b032109384918484b381b342532153b6526052653243b1b67184b043b081b0b24065206320531080b3605250b140b1b031 box19941_31_gram125_run0_eq (box19941_31_gram125_run32_eq)

def box19941_31_gram125 : Tree 12 := .close 48 0x609490626052653260b16351503161b0b68060b486949084615392436052653253b1b671635153419041803164b061b032109384918484b381b342532153b6526052653243b1b67184b043b081b0b24065206320531080b3605250b140b1b031
private theorem box19941_31_gram125_checked : box19941_31_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram125_run (by decide +kernel)

def box19941_31_gram121 : Tree 12 := .split 8 0xb07370818173435171ba42b5a1b454b1 3 11 (-125664754436261) box19941_31_gram122 box19941_31_gram125
private theorem box19941_31_gram121_checked : box19941_31_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram120_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram121_run box19941_31_gram121_left_eq box19941_31_gram121_right_eq box19941_31_gram122_checked box19941_31_gram125_checked

private def box19941_31_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram120_right.bind (run row19941Orientation.signs 23 0x2153b65260526532b671b25184b043b0632061205310605250b140b1b031b07365719541703174ba71baa1b454b1))).map Grid.toRows)
private def box19941_31_gram126_run0 : Option (Grid 12) := box19941_31_gram126_run0Rows.map Grid.ofRows
private theorem box19941_31_gram126_run0_eq : (box19941_31_gram120_right.bind (run row19941Orientation.signs 23 0x2153b65260526532b671b25184b043b0632061205310605250b140b1b031b07365719541703174ba71baa1b454b1)) = box19941_31_gram126_run0 := by decide +kernel

private theorem box19941_31_gram126_run : box19941_31_gram120_right.bind (run row19941Orientation.signs 23 0x2153b65260526532b671b25184b043b0632061205310605250b140b1b031b07365719541703174ba71baa1b454b1) = box19941_31_gram126_run0 :=
  box19941_31_gram126_run0_eq

private def box19941_31_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram126_run0 0 0 3 11 (-125664754436261) false).map Grid.toRows)
private def box19941_31_gram126_left : Option (Grid 12) := box19941_31_gram126_leftRows.map Grid.ofRows
private theorem box19941_31_gram126_left_eq : splitChild? row19941Orientation.signs box19941_31_gram126_run0 0 0 3 11 (-125664754436261) false = box19941_31_gram126_left := by decide +kernel

private def box19941_31_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram126_run0 0 0 3 11 (-125664754436261) true).map Grid.toRows)
private def box19941_31_gram126_right : Option (Grid 12) := box19941_31_gram126_rightRows.map Grid.ofRows
private theorem box19941_31_gram126_right_eq : splitChild? row19941Orientation.signs box19941_31_gram126_run0 0 0 3 11 (-125664754436261) true = box19941_31_gram126_right := by decide +kernel

private def box19941_31_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram126_left.bind (run row19941Orientation.signs 32 0x90879765809495749074976487b390626052653275b174b164b190b160b1b7a1b6716371b051b73161b0b98074ba71ba9076976561b491a4918495749274a964976484b3425395439243804350626052653275b174b164b160b1b6a1b671a6716371437175619041b731703161b07260b9407240321074ba71ba42b5b26561b4b7a4918490626052653264b1b6a1b67184b061b0637074302130321074ba71ba61b460b4b7a481738073425321536052653264b1b6a1b6715341703161b06370743074ba71ba93b842b561b460b487b384b381b37253b6526052653243b140b1b6716351b251b731b03164b061b021303210))).map Grid.toRows)
private def box19941_31_gram127_run0 : Option (Grid 12) := box19941_31_gram127_run0Rows.map Grid.ofRows
private theorem box19941_31_gram127_run0_eq : (box19941_31_gram126_left.bind (run row19941Orientation.signs 32 0x90879765809495749074976487b390626052653275b174b164b190b160b1b7a1b6716371b051b73161b0b98074ba71ba9076976561b491a4918495749274a964976484b3425395439243804350626052653275b174b164b160b1b6a1b671a6716371437175619041b731703161b07260b9407240321074ba71ba42b5b26561b4b7a4918490626052653264b1b6a1b67184b061b0637074302130321074ba71ba61b460b4b7a481738073425321536052653264b1b6a1b6715341703161b06370743074ba71ba93b842b561b460b487b384b381b37253b6526052653243b140b1b6716351b251b731b03164b061b021303210)) = box19941_31_gram127_run0 := by decide +kernel

private def box19941_31_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram127_run0.bind (run row19941Orientation.signs 32 0x90879765809495749074976487b390626052653275b174b164b190b160b1b7a1b6716371b051b73161b0b98074ba71ba9076976561b491a4918495749274a964976484b3425395439243804350626052653275b174b164b160b1b6a1b671a6716371437175619041b731703161b07260b9407240321074ba71ba42b5b26561b4b7a4918490626052653264b1b6a1b67184b061b0637074302130321074ba71ba61b460b4b7a4817380734253215360526532))).map Grid.toRows)
private def box19941_31_gram127_run32 : Option (Grid 12) := box19941_31_gram127_run32Rows.map Grid.ofRows
private theorem box19941_31_gram127_run32_eq : (box19941_31_gram127_run0.bind (run row19941Orientation.signs 32 0x90879765809495749074976487b390626052653275b174b164b190b160b1b7a1b6716371b051b73161b0b98074ba71ba9076976561b491a4918495749274a964976484b3425395439243804350626052653275b174b164b160b1b6a1b671a6716371437175619041b731703161b07260b9407240321074ba71ba42b5b26561b4b7a4918490626052653264b1b6a1b67184b061b0637074302130321074ba71ba61b460b4b7a4817380734253215360526532)) = box19941_31_gram127_run32 := by decide +kernel

private def box19941_31_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram127_run32.bind (run row19941Orientation.signs 32 0x90879765809495749074976487b390626052653275b174b164b190b160b1b7a1b6716371b051b73161b0b98074ba71ba9076976561b491a4918495749274a964976484b3425395439243804350626052653275b174b164b160b1b6a1b671a6716371437175619041b731703161b07260b940))).map Grid.toRows)
private def box19941_31_gram127_run64 : Option (Grid 12) := box19941_31_gram127_run64Rows.map Grid.ofRows
private theorem box19941_31_gram127_run64_eq : (box19941_31_gram127_run32.bind (run row19941Orientation.signs 32 0x90879765809495749074976487b390626052653275b174b164b190b160b1b7a1b6716371b051b73161b0b98074ba71ba9076976561b491a4918495749274a964976484b3425395439243804350626052653275b174b164b160b1b6a1b671a6716371437175619041b731703161b07260b940)) = box19941_31_gram127_run64 := by decide +kernel

private def box19941_31_gram127_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram127_run64.bind (run row19941Orientation.signs 25 0x90879765809495749074976487b390626052653275b174b164b190b160b1b7a1b6716371b051b73161b0b98074ba71ba9076))).map Grid.toRows)
private def box19941_31_gram127_run96 : Option (Grid 12) := box19941_31_gram127_run96Rows.map Grid.ofRows
private theorem box19941_31_gram127_run96_eq : (box19941_31_gram127_run64.bind (run row19941Orientation.signs 25 0x90879765809495749074976487b390626052653275b174b164b190b160b1b7a1b6716371b051b73161b0b98074ba71ba9076)) = box19941_31_gram127_run96 := by decide +kernel

private theorem box19941_31_gram127_run : box19941_31_gram126_left.bind (run row19941Orientation.signs 121 0x90879765809495749074976487b390626052653275b174b164b190b160b1b7a1b6716371b051b73161b0b98074ba71ba9076976561b491a4918495749274a964976484b3425395439243804350626052653275b174b164b160b1b6a1b671a6716371437175619041b731703161b07260b9407240321074ba71ba42b5b26561b4b7a4918490626052653264b1b6a1b67184b061b0637074302130321074ba71ba61b460b4b7a481738073425321536052653264b1b6a1b6715341703161b06370743074ba71ba93b842b561b460b487b384b381b37253b6526052653243b140b1b6716351b251b731b03164b061b021303210) = box19941_31_gram127_run96 :=
  run_from_eq row19941Orientation.signs 32 89 0x90879765809495749074976487b390626052653275b174b164b190b160b1b7a1b6716371b051b73161b0b98074ba71ba9076976561b491a4918495749274a964976484b3425395439243804350626052653275b174b164b160b1b6a1b671a6716371437175619041b731703161b07260b9407240321074ba71ba42b5b26561b4b7a4918490626052653264b1b6a1b67184b061b0637074302130321074ba71ba61b460b4b7a481738073425321536052653264b1b6a1b6715341703161b06370743074ba71ba93b842b561b460b487b384b381b37253b6526052653243b140b1b6716351b251b731b03164b061b021303210 box19941_31_gram127_run0_eq (run_from_eq row19941Orientation.signs 32 57 0x90879765809495749074976487b390626052653275b174b164b190b160b1b7a1b6716371b051b73161b0b98074ba71ba9076976561b491a4918495749274a964976484b3425395439243804350626052653275b174b164b160b1b6a1b671a6716371437175619041b731703161b07260b9407240321074ba71ba42b5b26561b4b7a4918490626052653264b1b6a1b67184b061b0637074302130321074ba71ba61b460b4b7a4817380734253215360526532 box19941_31_gram127_run32_eq (run_from_eq row19941Orientation.signs 32 25 0x90879765809495749074976487b390626052653275b174b164b190b160b1b7a1b6716371b051b73161b0b98074ba71ba9076976561b491a4918495749274a964976484b3425395439243804350626052653275b174b164b160b1b6a1b671a6716371437175619041b731703161b07260b940 box19941_31_gram127_run64_eq (box19941_31_gram127_run96_eq)))

def box19941_31_gram127 : Tree 12 := .close 121 0x90879765809495749074976487b390626052653275b174b164b190b160b1b7a1b6716371b051b73161b0b98074ba71ba9076976561b491a4918495749274a964976484b3425395439243804350626052653275b174b164b160b1b6a1b671a6716371437175619041b731703161b07260b9407240321074ba71ba42b5b26561b4b7a4918490626052653264b1b6a1b67184b061b0637074302130321074ba71ba61b460b4b7a481738073425321536052653264b1b6a1b6715341703161b06370743074ba71ba93b842b561b460b487b384b381b37253b6526052653243b140b1b6716351b251b731b03164b061b021303210
private theorem box19941_31_gram127_checked : box19941_31_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram126_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram127_run (by decide +kernel)

private def box19941_31_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram126_right.bind (run row19941Orientation.signs 32 0x9086907686949084976460b36052653263b150b19041b63186b084b064b061b0b6409184b67484b381b380b3b07381436052653274b143b160b150b140b1b7a1b6716351b731b03164b061b0))).map Grid.toRows)
private def box19941_31_gram128_run0 : Option (Grid 12) := box19941_31_gram128_run0Rows.map Grid.ofRows
private theorem box19941_31_gram128_run0_eq : (box19941_31_gram126_right.bind (run row19941Orientation.signs 32 0x9086907686949084976460b36052653263b150b19041b63186b084b064b061b0b6409184b67484b381b380b3b07381436052653274b143b160b150b140b1b7a1b6716351b731b03164b061b0)) = box19941_31_gram128_run0 := by decide +kernel

private def box19941_31_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram128_run0.bind (run row19941Orientation.signs 6 0x9086907686949084976460b3))).map Grid.toRows)
private def box19941_31_gram128_run32 : Option (Grid 12) := box19941_31_gram128_run32Rows.map Grid.ofRows
private theorem box19941_31_gram128_run32_eq : (box19941_31_gram128_run0.bind (run row19941Orientation.signs 6 0x9086907686949084976460b3)) = box19941_31_gram128_run32 := by decide +kernel

private theorem box19941_31_gram128_run : box19941_31_gram126_right.bind (run row19941Orientation.signs 38 0x9086907686949084976460b36052653263b150b19041b63186b084b064b061b0b6409184b67484b381b380b3b07381436052653274b143b160b150b140b1b7a1b6716351b731b03164b061b0) = box19941_31_gram128_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x9086907686949084976460b36052653263b150b19041b63186b084b064b061b0b6409184b67484b381b380b3b07381436052653274b143b160b150b140b1b7a1b6716351b731b03164b061b0 box19941_31_gram128_run0_eq (box19941_31_gram128_run32_eq)

def box19941_31_gram128 : Tree 12 := .close 38 0x9086907686949084976460b36052653263b150b19041b63186b084b064b061b0b6409184b67484b381b380b3b07381436052653274b143b160b150b140b1b7a1b6716351b731b03164b061b0
private theorem box19941_31_gram128_checked : box19941_31_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram126_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram128_run (by decide +kernel)

def box19941_31_gram126 : Tree 12 := .split 23 0x2153b65260526532b671b25184b043b0632061205310605250b140b1b031b07365719541703174ba71baa1b454b1 3 11 (-125664754436261) box19941_31_gram127 box19941_31_gram128
private theorem box19941_31_gram126_checked : box19941_31_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram120_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram126_run box19941_31_gram126_left_eq box19941_31_gram126_right_eq box19941_31_gram127_checked box19941_31_gram128_checked

def box19941_31_gram120 : Tree 12 := .split 3 0x708187b381b3 4 11 (64039745413261) box19941_31_gram121 box19941_31_gram126
private theorem box19941_31_gram120_checked : box19941_31_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram112_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram120_run box19941_31_gram120_left_eq box19941_31_gram120_right_eq box19941_31_gram121_checked box19941_31_gram126_checked

def box19941_31_gram112 : Tree 12 := .split 2 0xb051b731 3 11 (-131267027983806) box19941_31_gram113 box19941_31_gram120
theorem box19941_31_gram112_checked : box19941_31_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram111_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram112_run box19941_31_gram112_left_eq box19941_31_gram112_right_eq box19941_31_gram113_checked box19941_31_gram120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
