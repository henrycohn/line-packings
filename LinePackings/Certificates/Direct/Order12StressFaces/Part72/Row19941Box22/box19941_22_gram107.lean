module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_22_gram107_run : box19941_22_gram85_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram85_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram85_right

private def box19941_22_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram85_right 0 0 1 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram107_left : Option (Grid 12) := box19941_22_gram107_leftRows.map Grid.ofRows
private theorem box19941_22_gram107_left_eq : splitChild? row19941Orientation.signs box19941_22_gram85_right 0 0 1 11 (59722300216936) false = box19941_22_gram107_left := by decide +kernel

private def box19941_22_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram85_right 0 0 1 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram107_right : Option (Grid 12) := box19941_22_gram107_rightRows.map Grid.ofRows
private theorem box19941_22_gram107_right_eq : splitChild? row19941Orientation.signs box19941_22_gram85_right 0 0 1 11 (59722300216936) true = box19941_22_gram107_right := by decide +kernel

private def box19941_22_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram107_left.bind (run row19941Orientation.signs 9 0xb073705175baa5b1a1b4b652b251b051b731))).map Grid.toRows)
private def box19941_22_gram108_run0 : Option (Grid 12) := box19941_22_gram108_run0Rows.map Grid.ofRows
private theorem box19941_22_gram108_run0_eq : (box19941_22_gram107_left.bind (run row19941Orientation.signs 9 0xb073705175baa5b1a1b4b652b251b051b731)) = box19941_22_gram108_run0 := by decide +kernel

private theorem box19941_22_gram108_run : box19941_22_gram107_left.bind (run row19941Orientation.signs 9 0xb073705175baa5b1a1b4b652b251b051b731) = box19941_22_gram108_run0 :=
  box19941_22_gram108_run0_eq

private def box19941_22_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram108_run0 0 0 3 11 (-128174959840616) false).map Grid.toRows)
private def box19941_22_gram108_left : Option (Grid 12) := box19941_22_gram108_leftRows.map Grid.ofRows
private theorem box19941_22_gram108_left_eq : splitChild? row19941Orientation.signs box19941_22_gram108_run0 0 0 3 11 (-128174959840616) false = box19941_22_gram108_left := by decide +kernel

private def box19941_22_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram108_run0 0 0 3 11 (-128174959840616) true).map Grid.toRows)
private def box19941_22_gram108_right : Option (Grid 12) := box19941_22_gram108_rightRows.map Grid.ofRows
private theorem box19941_22_gram108_right_eq : splitChild? row19941Orientation.signs box19941_22_gram108_run0 0 0 3 11 (-128174959840616) true = box19941_22_gram108_right := by decide +kernel

private def box19941_22_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram108_left.bind (run row19941Orientation.signs 16 0x6052653250b16571b0316320b073605250b17031b073705175ba74ba71bab731))).map Grid.toRows)
private def box19941_22_gram109_run0 : Option (Grid 12) := box19941_22_gram109_run0Rows.map Grid.ofRows
private theorem box19941_22_gram109_run0_eq : (box19941_22_gram108_left.bind (run row19941Orientation.signs 16 0x6052653250b16571b0316320b073605250b17031b073705175ba74ba71bab731)) = box19941_22_gram109_run0 := by decide +kernel

private theorem box19941_22_gram109_run : box19941_22_gram108_left.bind (run row19941Orientation.signs 16 0x6052653250b16571b0316320b073605250b17031b073705175ba74ba71bab731) = box19941_22_gram109_run0 :=
  box19941_22_gram109_run0_eq

private def box19941_22_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram109_run0 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram109_left : Option (Grid 12) := box19941_22_gram109_leftRows.map Grid.ofRows
private theorem box19941_22_gram109_left_eq : splitChild? row19941Orientation.signs box19941_22_gram109_run0 0 0 4 11 (59722300216936) false = box19941_22_gram109_left := by decide +kernel

private def box19941_22_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram109_run0 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram109_right : Option (Grid 12) := box19941_22_gram109_rightRows.map Grid.ofRows
private theorem box19941_22_gram109_right_eq : splitChild? row19941Orientation.signs box19941_22_gram109_run0 0 0 4 11 (59722300216936) true = box19941_22_gram109_right := by decide +kernel

private def box19941_22_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram109_left.bind (run row19941Orientation.signs 4 0x61b0b67161b0b671))).map Grid.toRows)
private def box19941_22_gram110_run0 : Option (Grid 12) := box19941_22_gram110_run0Rows.map Grid.ofRows
private theorem box19941_22_gram110_run0_eq : (box19941_22_gram109_left.bind (run row19941Orientation.signs 4 0x61b0b67161b0b671)) = box19941_22_gram110_run0 := by decide +kernel

private theorem box19941_22_gram110_run : box19941_22_gram109_left.bind (run row19941Orientation.signs 4 0x61b0b67161b0b671) = box19941_22_gram110_run0 :=
  box19941_22_gram110_run0_eq

private def box19941_22_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram110_run0 0 0 1 11 (54017911914963) false).map Grid.toRows)
private def box19941_22_gram110_left : Option (Grid 12) := box19941_22_gram110_leftRows.map Grid.ofRows
private theorem box19941_22_gram110_left_eq : splitChild? row19941Orientation.signs box19941_22_gram110_run0 0 0 1 11 (54017911914963) false = box19941_22_gram110_left := by decide +kernel

private def box19941_22_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram110_run0 0 0 1 11 (54017911914963) true).map Grid.toRows)
private def box19941_22_gram110_right : Option (Grid 12) := box19941_22_gram110_rightRows.map Grid.ofRows
private theorem box19941_22_gram110_right_eq : splitChild? row19941Orientation.signs box19941_22_gram110_run0 0 0 1 11 (54017911914963) true = box19941_22_gram110_right := by decide +kernel

private def box19941_22_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram110_left.bind (run row19941Orientation.signs 20 0x6052653265b163b1b64061b460b4b6526052653264b150b140b1b6716351b251b051b731b03161b0))).map Grid.toRows)
private def box19941_22_gram111_run0 : Option (Grid 12) := box19941_22_gram111_run0Rows.map Grid.ofRows
private theorem box19941_22_gram111_run0_eq : (box19941_22_gram110_left.bind (run row19941Orientation.signs 20 0x6052653265b163b1b64061b460b4b6526052653264b150b140b1b6716351b251b051b731b03161b0)) = box19941_22_gram111_run0 := by decide +kernel

private theorem box19941_22_gram111_run : box19941_22_gram110_left.bind (run row19941Orientation.signs 20 0x6052653265b163b1b64061b460b4b6526052653264b150b140b1b6716351b251b051b731b03161b0) = box19941_22_gram111_run0 :=
  box19941_22_gram111_run0_eq

def box19941_22_gram111 : Tree 12 := .close 20 0x6052653265b163b1b64061b460b4b6526052653264b150b140b1b6716351b251b051b731b03161b0
private theorem box19941_22_gram111_checked : box19941_22_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram110_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram111_run (by decide +kernel)

private def box19941_22_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram110_right.bind (run row19941Orientation.signs 25 0x60526540652060b45062605264b1b6a1b67161b0652071baa1b461b460b46052a6b164b154b150b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_22_gram112_run0 : Option (Grid 12) := box19941_22_gram112_run0Rows.map Grid.ofRows
private theorem box19941_22_gram112_run0_eq : (box19941_22_gram110_right.bind (run row19941Orientation.signs 25 0x60526540652060b45062605264b1b6a1b67161b0652071baa1b461b460b46052a6b164b154b150b140b1b671b051b731b031)) = box19941_22_gram112_run0 := by decide +kernel

private theorem box19941_22_gram112_run : box19941_22_gram110_right.bind (run row19941Orientation.signs 25 0x60526540652060b45062605264b1b6a1b67161b0652071baa1b461b460b46052a6b164b154b150b140b1b671b051b731b031) = box19941_22_gram112_run0 :=
  box19941_22_gram112_run0_eq

def box19941_22_gram112 : Tree 12 := .close 25 0x60526540652060b45062605264b1b6a1b67161b0652071baa1b461b460b46052a6b164b154b150b140b1b671b051b731b031
private theorem box19941_22_gram112_checked : box19941_22_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram110_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram112_run (by decide +kernel)

def box19941_22_gram110 : Tree 12 := .split 4 0x61b0b67161b0b671 1 11 (54017911914963) box19941_22_gram111 box19941_22_gram112
private theorem box19941_22_gram110_checked : box19941_22_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram109_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram110_run box19941_22_gram110_left_eq box19941_22_gram110_right_eq box19941_22_gram111_checked box19941_22_gram112_checked

private def box19941_22_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram109_right.bind (run row19941Orientation.signs 7 0xb7a1b74174ba71baa1b4b7a474b1))).map Grid.toRows)
private def box19941_22_gram113_run0 : Option (Grid 12) := box19941_22_gram113_run0Rows.map Grid.ofRows
private theorem box19941_22_gram113_run0_eq : (box19941_22_gram109_right.bind (run row19941Orientation.signs 7 0xb7a1b74174ba71baa1b4b7a474b1)) = box19941_22_gram113_run0 := by decide +kernel

private theorem box19941_22_gram113_run : box19941_22_gram109_right.bind (run row19941Orientation.signs 7 0xb7a1b74174ba71baa1b4b7a474b1) = box19941_22_gram113_run0 :=
  box19941_22_gram113_run0_eq

def box19941_22_gram113 : Tree 12 := .close 7 0xb7a1b74174ba71baa1b4b7a474b1
private theorem box19941_22_gram113_checked : box19941_22_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram109_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram113_run (by decide +kernel)

def box19941_22_gram109 : Tree 12 := .split 16 0x6052653250b16571b0316320b073605250b17031b073705175ba74ba71bab731 4 11 (59722300216936) box19941_22_gram110 box19941_22_gram113
private theorem box19941_22_gram109_checked : box19941_22_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram108_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram109_run box19941_22_gram109_left_eq box19941_22_gram109_right_eq box19941_22_gram110_checked box19941_22_gram113_checked

private def box19941_22_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram108_right.bind (run row19941Orientation.signs 10 0xb153536265323210215353b12150531050b1b031))).map Grid.toRows)
private def box19941_22_gram114_run0 : Option (Grid 12) := box19941_22_gram114_run0Rows.map Grid.ofRows
private theorem box19941_22_gram114_run0_eq : (box19941_22_gram108_right.bind (run row19941Orientation.signs 10 0xb153536265323210215353b12150531050b1b031)) = box19941_22_gram114_run0 := by decide +kernel

private theorem box19941_22_gram114_run : box19941_22_gram108_right.bind (run row19941Orientation.signs 10 0xb153536265323210215353b12150531050b1b031) = box19941_22_gram114_run0 :=
  box19941_22_gram114_run0_eq

def box19941_22_gram114 : Tree 12 := .close 10 0xb153536265323210215353b12150531050b1b031
private theorem box19941_22_gram114_checked : box19941_22_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram108_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram114_run (by decide +kernel)

def box19941_22_gram108 : Tree 12 := .split 9 0xb073705175baa5b1a1b4b652b251b051b731 3 11 (-128174959840616) box19941_22_gram109 box19941_22_gram114
private theorem box19941_22_gram108_checked : box19941_22_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram107_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram108_run box19941_22_gram108_left_eq box19941_22_gram108_right_eq box19941_22_gram109_checked box19941_22_gram114_checked

private def box19941_22_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram107_right.bind (run row19941Orientation.signs 26 0x70b4b07340b170b4b07340b170b4b07340b170b4b07340b170b4b07340b170b4b07370b474ba71baa1b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_22_gram115_run0 : Option (Grid 12) := box19941_22_gram115_run0Rows.map Grid.ofRows
private theorem box19941_22_gram115_run0_eq : (box19941_22_gram107_right.bind (run row19941Orientation.signs 26 0x70b4b07340b170b4b07340b170b4b07340b170b4b07340b170b4b07340b170b4b07370b474ba71baa1b4b65254b1b251b051b731)) = box19941_22_gram115_run0 := by decide +kernel

private theorem box19941_22_gram115_run : box19941_22_gram107_right.bind (run row19941Orientation.signs 26 0x70b4b07340b170b4b07340b170b4b07340b170b4b07340b170b4b07340b170b4b07370b474ba71baa1b4b65254b1b251b051b731) = box19941_22_gram115_run0 :=
  box19941_22_gram115_run0_eq

private def box19941_22_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram115_run0 0 0 3 11 (-128174959840616) false).map Grid.toRows)
private def box19941_22_gram115_left : Option (Grid 12) := box19941_22_gram115_leftRows.map Grid.ofRows
private theorem box19941_22_gram115_left_eq : splitChild? row19941Orientation.signs box19941_22_gram115_run0 0 0 3 11 (-128174959840616) false = box19941_22_gram115_left := by decide +kernel

private def box19941_22_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram115_run0 0 0 3 11 (-128174959840616) true).map Grid.toRows)
private def box19941_22_gram115_right : Option (Grid 12) := box19941_22_gram115_rightRows.map Grid.ofRows
private theorem box19941_22_gram115_right_eq : splitChild? row19941Orientation.signs box19941_22_gram115_run0 0 0 3 11 (-128174959840616) true = box19941_22_gram115_right := by decide +kernel

private def box19941_22_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram115_left.bind (run row19941Orientation.signs 10 0x8173b073605250b1703171ba87b381b3b073b731))).map Grid.toRows)
private def box19941_22_gram116_run0 : Option (Grid 12) := box19941_22_gram116_run0Rows.map Grid.ofRows
private theorem box19941_22_gram116_run0_eq : (box19941_22_gram115_left.bind (run row19941Orientation.signs 10 0x8173b073605250b1703171ba87b381b3b073b731)) = box19941_22_gram116_run0 := by decide +kernel

private theorem box19941_22_gram116_run : box19941_22_gram115_left.bind (run row19941Orientation.signs 10 0x8173b073605250b1703171ba87b381b3b073b731) = box19941_22_gram116_run0 :=
  box19941_22_gram116_run0_eq

private def box19941_22_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram116_run0 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram116_left : Option (Grid 12) := box19941_22_gram116_leftRows.map Grid.ofRows
private theorem box19941_22_gram116_left_eq : splitChild? row19941Orientation.signs box19941_22_gram116_run0 0 0 4 11 (59722300216936) false = box19941_22_gram116_left := by decide +kernel

private def box19941_22_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram116_run0 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram116_right : Option (Grid 12) := box19941_22_gram116_rightRows.map Grid.ofRows
private theorem box19941_22_gram116_right_eq : splitChild? row19941Orientation.signs box19941_22_gram116_run0 0 0 4 11 (59722300216936) true = box19941_22_gram116_right := by decide +kernel

private def box19941_22_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram116_left.bind (run row19941Orientation.signs 16 0x65326370612060b4b67184b0612061b460b4807364b1b6717031612071baa1b4))).map Grid.toRows)
private def box19941_22_gram117_run0 : Option (Grid 12) := box19941_22_gram117_run0Rows.map Grid.ofRows
private theorem box19941_22_gram117_run0_eq : (box19941_22_gram116_left.bind (run row19941Orientation.signs 16 0x65326370612060b4b67184b0612061b460b4807364b1b6717031612071baa1b4)) = box19941_22_gram117_run0 := by decide +kernel

private theorem box19941_22_gram117_run : box19941_22_gram116_left.bind (run row19941Orientation.signs 16 0x65326370612060b4b67184b0612061b460b4807364b1b6717031612071baa1b4) = box19941_22_gram117_run0 :=
  box19941_22_gram117_run0_eq

private def box19941_22_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram117_run0 0 0 1 11 (65426688518909) false).map Grid.toRows)
private def box19941_22_gram117_left : Option (Grid 12) := box19941_22_gram117_leftRows.map Grid.ofRows
private theorem box19941_22_gram117_left_eq : splitChild? row19941Orientation.signs box19941_22_gram117_run0 0 0 1 11 (65426688518909) false = box19941_22_gram117_left := by decide +kernel

private def box19941_22_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram117_run0 0 0 1 11 (65426688518909) true).map Grid.toRows)
private def box19941_22_gram117_right : Option (Grid 12) := box19941_22_gram117_rightRows.map Grid.ofRows
private theorem box19941_22_gram117_right_eq : splitChild? row19941Orientation.signs box19941_22_gram117_run0 0 0 1 11 (65426688518909) true = box19941_22_gram117_right := by decide +kernel

private def box19941_22_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram117_left.bind (run row19941Orientation.signs 32 0x809490629271976161b49764b6546152653264b172616370613021303210b6a721b5b26561b460b49184b654a6546532a6b164b1b67184b063706120b6a761b460b480736052a6b1a5b150b140b1b6717031612074ba71baa1b461b460b487b3b073b652605274b154b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_22_gram118_run0 : Option (Grid 12) := box19941_22_gram118_run0Rows.map Grid.ofRows
private theorem box19941_22_gram118_run0_eq : (box19941_22_gram117_left.bind (run row19941Orientation.signs 32 0x809490629271976161b49764b6546152653264b172616370613021303210b6a721b5b26561b460b49184b654a6546532a6b164b1b67184b063706120b6a761b460b480736052a6b1a5b150b140b1b6717031612074ba71baa1b461b460b487b3b073b652605274b154b150b140b1b671b251b731b031)) = box19941_22_gram118_run0 := by decide +kernel

private def box19941_22_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram118_run0.bind (run row19941Orientation.signs 27 0x809490629271976161b49764b6546152653264b172616370613021303210b6a721b5b26561b460b49184b654a6546532a6b164b1b671))).map Grid.toRows)
private def box19941_22_gram118_run32 : Option (Grid 12) := box19941_22_gram118_run32Rows.map Grid.ofRows
private theorem box19941_22_gram118_run32_eq : (box19941_22_gram118_run0.bind (run row19941Orientation.signs 27 0x809490629271976161b49764b6546152653264b172616370613021303210b6a721b5b26561b460b49184b654a6546532a6b164b1b671)) = box19941_22_gram118_run32 := by decide +kernel

private theorem box19941_22_gram118_run : box19941_22_gram117_left.bind (run row19941Orientation.signs 59 0x809490629271976161b49764b6546152653264b172616370613021303210b6a721b5b26561b460b49184b654a6546532a6b164b1b67184b063706120b6a761b460b480736052a6b1a5b150b140b1b6717031612074ba71baa1b461b460b487b3b073b652605274b154b150b140b1b671b251b731b031) = box19941_22_gram118_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x809490629271976161b49764b6546152653264b172616370613021303210b6a721b5b26561b460b49184b654a6546532a6b164b1b67184b063706120b6a761b460b480736052a6b1a5b150b140b1b6717031612074ba71baa1b461b460b487b3b073b652605274b154b150b140b1b671b251b731b031 box19941_22_gram118_run0_eq (box19941_22_gram118_run32_eq)

def box19941_22_gram118 : Tree 12 := .close 59 0x809490629271976161b49764b6546152653264b172616370613021303210b6a721b5b26561b460b49184b654a6546532a6b164b1b67184b063706120b6a761b460b480736052a6b1a5b150b140b1b6717031612074ba71baa1b461b460b487b3b073b652605274b154b150b140b1b671b251b731b031
private theorem box19941_22_gram118_checked : box19941_22_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram117_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram118_run (by decide +kernel)

private def box19941_22_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram117_right.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b4869491848073605264b150b19781b671703184b0612071bab6a761b460b4918487b381b3b07321536052a6b164b153b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_22_gram119_run0 : Option (Grid 12) := box19941_22_gram119_run0Rows.map Grid.ofRows
private theorem box19941_22_gram119_run0_eq : (box19941_22_gram117_right.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b4869491848073605264b150b19781b671703184b0612071bab6a761b460b4918487b381b3b07321536052a6b164b153b150b140b1b671b731b031)) = box19941_22_gram119_run0 := by decide +kernel

private def box19941_22_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram119_run0.bind (run row19941Orientation.signs 4 0x8094906292719761))).map Grid.toRows)
private def box19941_22_gram119_run32 : Option (Grid 12) := box19941_22_gram119_run32Rows.map Grid.ofRows
private theorem box19941_22_gram119_run32_eq : (box19941_22_gram119_run0.bind (run row19941Orientation.signs 4 0x8094906292719761)) = box19941_22_gram119_run32 := by decide +kernel

private theorem box19941_22_gram119_run : box19941_22_gram117_right.bind (run row19941Orientation.signs 36 0x80949062927197617261618061b4869491848073605264b150b19781b671703184b0612071bab6a761b460b4918487b381b3b07321536052a6b164b153b150b140b1b671b731b031) = box19941_22_gram119_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x80949062927197617261618061b4869491848073605264b150b19781b671703184b0612071bab6a761b460b4918487b381b3b07321536052a6b164b153b150b140b1b671b731b031 box19941_22_gram119_run0_eq (box19941_22_gram119_run32_eq)

def box19941_22_gram119 : Tree 12 := .close 36 0x80949062927197617261618061b4869491848073605264b150b19781b671703184b0612071bab6a761b460b4918487b381b3b07321536052a6b164b153b150b140b1b671b731b031
private theorem box19941_22_gram119_checked : box19941_22_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram117_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram119_run (by decide +kernel)

def box19941_22_gram117 : Tree 12 := .split 16 0x65326370612060b4b67184b0612061b460b4807364b1b6717031612071baa1b4 1 11 (65426688518909) box19941_22_gram118 box19941_22_gram119
private theorem box19941_22_gram117_checked : box19941_22_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram116_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram117_run box19941_22_gram117_left_eq box19941_22_gram117_right_eq box19941_22_gram118_checked box19941_22_gram119_checked

private def box19941_22_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram116_right.bind (run row19941Orientation.signs 7 0xb1a7b7a474b1b7a174ba71baa1b4))).map Grid.toRows)
private def box19941_22_gram120_run0 : Option (Grid 12) := box19941_22_gram120_run0Rows.map Grid.ofRows
private theorem box19941_22_gram120_run0_eq : (box19941_22_gram116_right.bind (run row19941Orientation.signs 7 0xb1a7b7a474b1b7a174ba71baa1b4)) = box19941_22_gram120_run0 := by decide +kernel

private theorem box19941_22_gram120_run : box19941_22_gram116_right.bind (run row19941Orientation.signs 7 0xb1a7b7a474b1b7a174ba71baa1b4) = box19941_22_gram120_run0 :=
  box19941_22_gram120_run0_eq

def box19941_22_gram120 : Tree 12 := .close 7 0xb1a7b7a474b1b7a174ba71baa1b4
private theorem box19941_22_gram120_checked : box19941_22_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram116_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram120_run (by decide +kernel)

def box19941_22_gram116 : Tree 12 := .split 10 0x8173b073605250b1703171ba87b381b3b073b731 4 11 (59722300216936) box19941_22_gram117 box19941_22_gram120
private theorem box19941_22_gram116_checked : box19941_22_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram115_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram116_run box19941_22_gram116_left_eq box19941_22_gram116_right_eq box19941_22_gram117_checked box19941_22_gram120_checked

private def box19941_22_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram115_right.bind (run row19941Orientation.signs 32 0xb65161b0b6406540b63061b460b45062605264b1b6a1b05161b0b6806520b6a761b460b48694506260526532a6b164b1635161b0b6803210b6a761b460b486942153b65260526532a6b16351b25164b061b0b6802130321061b486942153b65260526532b251534164b0b680213063203210869421536052653243b1b67184b064b061b063205310431080b36052653250b140b1b6716571b03163206120b073605270b150b1b073))).map Grid.toRows)
private def box19941_22_gram121_run0 : Option (Grid 12) := box19941_22_gram121_run0Rows.map Grid.ofRows
private theorem box19941_22_gram121_run0_eq : (box19941_22_gram115_right.bind (run row19941Orientation.signs 32 0xb65161b0b6406540b63061b460b45062605264b1b6a1b05161b0b6806520b6a761b460b48694506260526532a6b164b1635161b0b6803210b6a761b460b486942153b65260526532a6b16351b25164b061b0b6802130321061b486942153b65260526532b251534164b0b680213063203210869421536052653243b1b67184b064b061b063205310431080b36052653250b140b1b6716571b03163206120b073605270b150b1b073)) = box19941_22_gram121_run0 := by decide +kernel

private def box19941_22_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram121_run0.bind (run row19941Orientation.signs 32 0xb65161b0b6406540b63061b460b45062605264b1b6a1b05161b0b6806520b6a761b460b48694506260526532a6b164b1635161b0b6803210b6a761b460b486942153b65260526532a6b16351b25164b061b0b6802130321061b486942153b65260526532b2515341))).map Grid.toRows)
private def box19941_22_gram121_run32 : Option (Grid 12) := box19941_22_gram121_run32Rows.map Grid.ofRows
private theorem box19941_22_gram121_run32_eq : (box19941_22_gram121_run0.bind (run row19941Orientation.signs 32 0xb65161b0b6406540b63061b460b45062605264b1b6a1b05161b0b6806520b6a761b460b48694506260526532a6b164b1635161b0b6803210b6a761b460b486942153b65260526532a6b16351b25164b061b0b6802130321061b486942153b65260526532b2515341)) = box19941_22_gram121_run32 := by decide +kernel

private def box19941_22_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram121_run32.bind (run row19941Orientation.signs 20 0xb65161b0b6406540b63061b460b45062605264b1b6a1b05161b0b6806520b6a761b460b486945062))).map Grid.toRows)
private def box19941_22_gram121_run64 : Option (Grid 12) := box19941_22_gram121_run64Rows.map Grid.ofRows
private theorem box19941_22_gram121_run64_eq : (box19941_22_gram121_run32.bind (run row19941Orientation.signs 20 0xb65161b0b6406540b63061b460b45062605264b1b6a1b05161b0b6806520b6a761b460b486945062)) = box19941_22_gram121_run64 := by decide +kernel

private theorem box19941_22_gram121_run : box19941_22_gram115_right.bind (run row19941Orientation.signs 84 0xb65161b0b6406540b63061b460b45062605264b1b6a1b05161b0b6806520b6a761b460b48694506260526532a6b164b1635161b0b6803210b6a761b460b486942153b65260526532a6b16351b25164b061b0b6802130321061b486942153b65260526532b251534164b0b680213063203210869421536052653243b1b67184b064b061b063205310431080b36052653250b140b1b6716571b03163206120b073605270b150b1b073) = box19941_22_gram121_run64 :=
  run_from_eq row19941Orientation.signs 32 52 0xb65161b0b6406540b63061b460b45062605264b1b6a1b05161b0b6806520b6a761b460b48694506260526532a6b164b1635161b0b6803210b6a761b460b486942153b65260526532a6b16351b25164b061b0b6802130321061b486942153b65260526532b251534164b0b680213063203210869421536052653243b1b67184b064b061b063205310431080b36052653250b140b1b6716571b03163206120b073605270b150b1b073 box19941_22_gram121_run0_eq (run_from_eq row19941Orientation.signs 32 20 0xb65161b0b6406540b63061b460b45062605264b1b6a1b05161b0b6806520b6a761b460b48694506260526532a6b164b1635161b0b6803210b6a761b460b486942153b65260526532a6b16351b25164b061b0b6802130321061b486942153b65260526532b2515341 box19941_22_gram121_run32_eq (box19941_22_gram121_run64_eq))

def box19941_22_gram121 : Tree 12 := .close 84 0xb65161b0b6406540b63061b460b45062605264b1b6a1b05161b0b6806520b6a761b460b48694506260526532a6b164b1635161b0b6803210b6a761b460b486942153b65260526532a6b16351b25164b061b0b6802130321061b486942153b65260526532b251534164b0b680213063203210869421536052653243b1b67184b064b061b063205310431080b36052653250b140b1b6716571b03163206120b073605270b150b1b073
private theorem box19941_22_gram121_checked : box19941_22_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram115_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram121_run (by decide +kernel)

def box19941_22_gram115 : Tree 12 := .split 26 0x70b4b07340b170b4b07340b170b4b07340b170b4b07340b170b4b07340b170b4b07370b474ba71baa1b4b65254b1b251b051b731 3 11 (-128174959840616) box19941_22_gram116 box19941_22_gram121
private theorem box19941_22_gram115_checked : box19941_22_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram107_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram115_run box19941_22_gram115_left_eq box19941_22_gram115_right_eq box19941_22_gram116_checked box19941_22_gram121_checked

def box19941_22_gram107 : Tree 12 := .split 0 0x0 1 11 (59722300216936) box19941_22_gram108 box19941_22_gram115
theorem box19941_22_gram107_checked : box19941_22_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram85_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram107_run box19941_22_gram107_left_eq box19941_22_gram107_right_eq box19941_22_gram108_checked box19941_22_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
