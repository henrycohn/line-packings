module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_4_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram181_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_4_gram182_run0 : Option (Grid 12) := box12112_4_gram182_run0Rows.map Grid.ofRows
private theorem box12112_4_gram182_run0_eq : (box12112_4_gram181_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_4_gram182_run0 := by decide +kernel

private theorem box12112_4_gram182_run : box12112_4_gram181_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_4_gram182_run0 :=
  box12112_4_gram182_run0_eq

private def box12112_4_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram182_run0 0 0 3 6 (-37358548929089) false).map Grid.toRows)
private def box12112_4_gram182_left : Option (Grid 12) := box12112_4_gram182_leftRows.map Grid.ofRows
private theorem box12112_4_gram182_left_eq : splitChild? row12112Orientation.signs box12112_4_gram182_run0 0 0 3 6 (-37358548929089) false = box12112_4_gram182_left := by decide +kernel

private def box12112_4_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram182_run0 0 0 3 6 (-37358548929089) true).map Grid.toRows)
private def box12112_4_gram182_right : Option (Grid 12) := box12112_4_gram182_rightRows.map Grid.ofRows
private theorem box12112_4_gram182_right_eq : splitChild? row12112Orientation.signs box12112_4_gram182_run0 0 0 3 6 (-37358548929089) true = box12112_4_gram182_right := by decide +kernel

private def box12112_4_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram182_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_4_gram183_run0 : Option (Grid 12) := box12112_4_gram183_run0Rows.map Grid.ofRows
private theorem box12112_4_gram183_run0_eq : (box12112_4_gram182_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_4_gram183_run0 := by decide +kernel

private theorem box12112_4_gram183_run : box12112_4_gram182_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_4_gram183_run0 :=
  box12112_4_gram183_run0_eq

private def box12112_4_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram183_run0 0 0 2 8 (-62993015669376) false).map Grid.toRows)
private def box12112_4_gram183_left : Option (Grid 12) := box12112_4_gram183_leftRows.map Grid.ofRows
private theorem box12112_4_gram183_left_eq : splitChild? row12112Orientation.signs box12112_4_gram183_run0 0 0 2 8 (-62993015669376) false = box12112_4_gram183_left := by decide +kernel

private def box12112_4_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram183_run0 0 0 2 8 (-62993015669376) true).map Grid.toRows)
private def box12112_4_gram183_right : Option (Grid 12) := box12112_4_gram183_rightRows.map Grid.ofRows
private theorem box12112_4_gram183_right_eq : splitChild? row12112Orientation.signs box12112_4_gram183_run0 0 0 2 8 (-62993015669376) true = box12112_4_gram183_right := by decide +kernel

private theorem box12112_4_gram184_run : box12112_4_gram183_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram183_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram183_left

private def box12112_4_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram183_left 0 0 2 3 (49002248976534) false).map Grid.toRows)
private def box12112_4_gram184_left : Option (Grid 12) := box12112_4_gram184_leftRows.map Grid.ofRows
private theorem box12112_4_gram184_left_eq : splitChild? row12112Orientation.signs box12112_4_gram183_left 0 0 2 3 (49002248976534) false = box12112_4_gram184_left := by decide +kernel

private def box12112_4_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram183_left 0 0 2 3 (49002248976534) true).map Grid.toRows)
private def box12112_4_gram184_right : Option (Grid 12) := box12112_4_gram184_rightRows.map Grid.ofRows
private theorem box12112_4_gram184_right_eq : splitChild? row12112Orientation.signs box12112_4_gram183_left 0 0 2 3 (49002248976534) true = box12112_4_gram184_right := by decide +kernel

private def box12112_4_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram184_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_4_gram185_run0 : Option (Grid 12) := box12112_4_gram185_run0Rows.map Grid.ofRows
private theorem box12112_4_gram185_run0_eq : (box12112_4_gram184_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_4_gram185_run0 := by decide +kernel

private theorem box12112_4_gram185_run : box12112_4_gram184_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_4_gram185_run0 :=
  box12112_4_gram185_run0_eq

private def box12112_4_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram185_run0 0 0 3 6 (-61565551112582) false).map Grid.toRows)
private def box12112_4_gram185_left : Option (Grid 12) := box12112_4_gram185_leftRows.map Grid.ofRows
private theorem box12112_4_gram185_left_eq : splitChild? row12112Orientation.signs box12112_4_gram185_run0 0 0 3 6 (-61565551112582) false = box12112_4_gram185_left := by decide +kernel

private def box12112_4_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram185_run0 0 0 3 6 (-61565551112582) true).map Grid.toRows)
private def box12112_4_gram185_right : Option (Grid 12) := box12112_4_gram185_rightRows.map Grid.ofRows
private theorem box12112_4_gram185_right_eq : splitChild? row12112Orientation.signs box12112_4_gram185_run0 0 0 3 6 (-61565551112582) true = box12112_4_gram185_right := by decide +kernel

private def box12112_4_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram185_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_4_gram186_run0 : Option (Grid 12) := box12112_4_gram186_run0Rows.map Grid.ofRows
private theorem box12112_4_gram186_run0_eq : (box12112_4_gram185_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_4_gram186_run0 := by decide +kernel

private theorem box12112_4_gram186_run : box12112_4_gram185_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_4_gram186_run0 :=
  box12112_4_gram186_run0_eq

private def box12112_4_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram186_run0 0 0 2 8 (-86612758542121) false).map Grid.toRows)
private def box12112_4_gram186_left : Option (Grid 12) := box12112_4_gram186_leftRows.map Grid.ofRows
private theorem box12112_4_gram186_left_eq : splitChild? row12112Orientation.signs box12112_4_gram186_run0 0 0 2 8 (-86612758542121) false = box12112_4_gram186_left := by decide +kernel

private def box12112_4_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram186_run0 0 0 2 8 (-86612758542121) true).map Grid.toRows)
private def box12112_4_gram186_right : Option (Grid 12) := box12112_4_gram186_rightRows.map Grid.ofRows
private theorem box12112_4_gram186_right_eq : splitChild? row12112Orientation.signs box12112_4_gram186_run0 0 0 2 8 (-86612758542121) true = box12112_4_gram186_right := by decide +kernel

private def box12112_4_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram186_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_4_gram187_run0 : Option (Grid 12) := box12112_4_gram187_run0Rows.map Grid.ofRows
private theorem box12112_4_gram187_run0_eq : (box12112_4_gram186_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_4_gram187_run0 := by decide +kernel

private theorem box12112_4_gram187_run : box12112_4_gram186_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_4_gram187_run0 :=
  box12112_4_gram187_run0_eq

private def box12112_4_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram187_run0 0 0 2 3 (32377889450210) false).map Grid.toRows)
private def box12112_4_gram187_left : Option (Grid 12) := box12112_4_gram187_leftRows.map Grid.ofRows
private theorem box12112_4_gram187_left_eq : splitChild? row12112Orientation.signs box12112_4_gram187_run0 0 0 2 3 (32377889450210) false = box12112_4_gram187_left := by decide +kernel

private def box12112_4_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram187_run0 0 0 2 3 (32377889450210) true).map Grid.toRows)
private def box12112_4_gram187_right : Option (Grid 12) := box12112_4_gram187_rightRows.map Grid.ofRows
private theorem box12112_4_gram187_right_eq : splitChild? row12112Orientation.signs box12112_4_gram187_run0 0 0 2 3 (32377889450210) true = box12112_4_gram187_right := by decide +kernel

private def box12112_4_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram187_left.bind (run row12112Orientation.signs 24 0x9286927686b376b3b873b387b873b863b387b873b832b3879283b873b3729362b832b376b27676837283863292712130))).map Grid.toRows)
private def box12112_4_gram188_run0 : Option (Grid 12) := box12112_4_gram188_run0Rows.map Grid.ofRows
private theorem box12112_4_gram188_run0_eq : (box12112_4_gram187_left.bind (run row12112Orientation.signs 24 0x9286927686b376b3b873b387b873b863b387b873b832b3879283b873b3729362b832b376b27676837283863292712130)) = box12112_4_gram188_run0 := by decide +kernel

private theorem box12112_4_gram188_run : box12112_4_gram187_left.bind (run row12112Orientation.signs 24 0x9286927686b376b3b873b387b873b863b387b873b832b3879283b873b3729362b832b376b27676837283863292712130) = box12112_4_gram188_run0 :=
  box12112_4_gram188_run0_eq

def box12112_4_gram188 : Tree 12 := .close 24 0x9286927686b376b3b873b387b873b863b387b873b832b3879283b873b3729362b832b376b27676837283863292712130
private theorem box12112_4_gram188_checked : box12112_4_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram187_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram188_run (by decide +kernel)

private def box12112_4_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram187_right.bind (run row12112Orientation.signs 10 0x6194648040314381918286328132613260322130))).map Grid.toRows)
private def box12112_4_gram189_run0 : Option (Grid 12) := box12112_4_gram189_run0Rows.map Grid.ofRows
private theorem box12112_4_gram189_run0_eq : (box12112_4_gram187_right.bind (run row12112Orientation.signs 10 0x6194648040314381918286328132613260322130)) = box12112_4_gram189_run0 := by decide +kernel

private theorem box12112_4_gram189_run : box12112_4_gram187_right.bind (run row12112Orientation.signs 10 0x6194648040314381918286328132613260322130) = box12112_4_gram189_run0 :=
  box12112_4_gram189_run0_eq

def box12112_4_gram189 : Tree 12 := .close 10 0x6194648040314381918286328132613260322130
private theorem box12112_4_gram189_checked : box12112_4_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram187_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram189_run (by decide +kernel)

def box12112_4_gram187 : Tree 12 := .split 1 0x7283 2 3 (32377889450210) box12112_4_gram188 box12112_4_gram189
private theorem box12112_4_gram187_checked : box12112_4_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram186_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram187_run box12112_4_gram187_left_eq box12112_4_gram187_right_eq box12112_4_gram188_checked box12112_4_gram189_checked

private def box12112_4_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram186_right.bind (run row12112Orientation.signs 15 0x63b77683863263b77683863263b77683863263b77683863263b776838632))).map Grid.toRows)
private def box12112_4_gram190_run0 : Option (Grid 12) := box12112_4_gram190_run0Rows.map Grid.ofRows
private theorem box12112_4_gram190_run0_eq : (box12112_4_gram186_right.bind (run row12112Orientation.signs 15 0x63b77683863263b77683863263b77683863263b77683863263b776838632)) = box12112_4_gram190_run0 := by decide +kernel

private theorem box12112_4_gram190_run : box12112_4_gram186_right.bind (run row12112Orientation.signs 15 0x63b77683863263b77683863263b77683863263b77683863263b776838632) = box12112_4_gram190_run0 :=
  box12112_4_gram190_run0_eq

def box12112_4_gram190 : Tree 12 := .close 15 0x63b77683863263b77683863263b77683863263b77683863263b776838632
private theorem box12112_4_gram190_checked : box12112_4_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram186_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram190_run (by decide +kernel)

def box12112_4_gram186 : Tree 12 := .split 2 0x61306032 2 8 (-86612758542121) box12112_4_gram187 box12112_4_gram190
private theorem box12112_4_gram186_checked : box12112_4_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram185_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram186_run box12112_4_gram186_left_eq box12112_4_gram186_right_eq box12112_4_gram187_checked box12112_4_gram190_checked

private def box12112_4_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram185_right.bind (run row12112Orientation.signs 4 0x8632865265326130))).map Grid.toRows)
private def box12112_4_gram191_run0 : Option (Grid 12) := box12112_4_gram191_run0Rows.map Grid.ofRows
private theorem box12112_4_gram191_run0_eq : (box12112_4_gram185_right.bind (run row12112Orientation.signs 4 0x8632865265326130)) = box12112_4_gram191_run0 := by decide +kernel

private theorem box12112_4_gram191_run : box12112_4_gram185_right.bind (run row12112Orientation.signs 4 0x8632865265326130) = box12112_4_gram191_run0 :=
  box12112_4_gram191_run0_eq

private def box12112_4_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram191_run0 0 0 2 8 (-86612758542121) false).map Grid.toRows)
private def box12112_4_gram191_left : Option (Grid 12) := box12112_4_gram191_leftRows.map Grid.ofRows
private theorem box12112_4_gram191_left_eq : splitChild? row12112Orientation.signs box12112_4_gram191_run0 0 0 2 8 (-86612758542121) false = box12112_4_gram191_left := by decide +kernel

private def box12112_4_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram191_run0 0 0 2 8 (-86612758542121) true).map Grid.toRows)
private def box12112_4_gram191_right : Option (Grid 12) := box12112_4_gram191_rightRows.map Grid.ofRows
private theorem box12112_4_gram191_right_eq : splitChild? row12112Orientation.signs box12112_4_gram191_run0 0 0 2 8 (-86612758542121) true = box12112_4_gram191_right := by decide +kernel

private theorem box12112_4_gram192_run : box12112_4_gram191_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram191_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram191_left

private def box12112_4_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram191_left 0 0 2 3 (32377889450210) false).map Grid.toRows)
private def box12112_4_gram192_left : Option (Grid 12) := box12112_4_gram192_leftRows.map Grid.ofRows
private theorem box12112_4_gram192_left_eq : splitChild? row12112Orientation.signs box12112_4_gram191_left 0 0 2 3 (32377889450210) false = box12112_4_gram192_left := by decide +kernel

private def box12112_4_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram191_left 0 0 2 3 (32377889450210) true).map Grid.toRows)
private def box12112_4_gram192_right : Option (Grid 12) := box12112_4_gram192_rightRows.map Grid.ofRows
private theorem box12112_4_gram192_right_eq : splitChild? row12112Orientation.signs box12112_4_gram191_left 0 0 2 3 (32377889450210) true = box12112_4_gram192_right := by decide +kernel

private def box12112_4_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram192_left.bind (run row12112Orientation.signs 13 0x32b6b37676b37683b273b372863263b7b27676837283b2638632))).map Grid.toRows)
private def box12112_4_gram193_run0 : Option (Grid 12) := box12112_4_gram193_run0Rows.map Grid.ofRows
private theorem box12112_4_gram193_run0_eq : (box12112_4_gram192_left.bind (run row12112Orientation.signs 13 0x32b6b37676b37683b273b372863263b7b27676837283b2638632)) = box12112_4_gram193_run0 := by decide +kernel

private theorem box12112_4_gram193_run : box12112_4_gram192_left.bind (run row12112Orientation.signs 13 0x32b6b37676b37683b273b372863263b7b27676837283b2638632) = box12112_4_gram193_run0 :=
  box12112_4_gram193_run0_eq

def box12112_4_gram193 : Tree 12 := .close 13 0x32b6b37676b37683b273b372863263b7b27676837283b2638632
private theorem box12112_4_gram193_checked : box12112_4_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram192_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram193_run (by decide +kernel)

private def box12112_4_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram192_right.bind (run row12112Orientation.signs 9 0x619464804031438191828132613260322130))).map Grid.toRows)
private def box12112_4_gram194_run0 : Option (Grid 12) := box12112_4_gram194_run0Rows.map Grid.ofRows
private theorem box12112_4_gram194_run0_eq : (box12112_4_gram192_right.bind (run row12112Orientation.signs 9 0x619464804031438191828132613260322130)) = box12112_4_gram194_run0 := by decide +kernel

private theorem box12112_4_gram194_run : box12112_4_gram192_right.bind (run row12112Orientation.signs 9 0x619464804031438191828132613260322130) = box12112_4_gram194_run0 :=
  box12112_4_gram194_run0_eq

def box12112_4_gram194 : Tree 12 := .close 9 0x619464804031438191828132613260322130
private theorem box12112_4_gram194_checked : box12112_4_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram192_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram194_run (by decide +kernel)

def box12112_4_gram192 : Tree 12 := .split 0 0x0 2 3 (32377889450210) box12112_4_gram193 box12112_4_gram194
private theorem box12112_4_gram192_checked : box12112_4_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram191_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram192_run box12112_4_gram192_left_eq box12112_4_gram192_right_eq box12112_4_gram193_checked box12112_4_gram194_checked

private def box12112_4_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram191_right.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632))).map Grid.toRows)
private def box12112_4_gram195_run0 : Option (Grid 12) := box12112_4_gram195_run0Rows.map Grid.ofRows
private theorem box12112_4_gram195_run0_eq : (box12112_4_gram191_right.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632)) = box12112_4_gram195_run0 := by decide +kernel

private theorem box12112_4_gram195_run : box12112_4_gram191_right.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632) = box12112_4_gram195_run0 :=
  box12112_4_gram195_run0_eq

def box12112_4_gram195 : Tree 12 := .close 11 0x32b772b6b2767683b273863263b7b376768372838632
private theorem box12112_4_gram195_checked : box12112_4_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram191_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram195_run (by decide +kernel)

def box12112_4_gram191 : Tree 12 := .split 4 0x8632865265326130 2 8 (-86612758542121) box12112_4_gram192 box12112_4_gram195
private theorem box12112_4_gram191_checked : box12112_4_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram191_run box12112_4_gram191_left_eq box12112_4_gram191_right_eq box12112_4_gram192_checked box12112_4_gram195_checked

def box12112_4_gram185 : Tree 12 := .split 3 0x865265326032 3 6 (-61565551112582) box12112_4_gram186 box12112_4_gram191
private theorem box12112_4_gram185_checked : box12112_4_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram184_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram185_run box12112_4_gram185_left_eq box12112_4_gram185_right_eq box12112_4_gram186_checked box12112_4_gram191_checked

private def box12112_4_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram184_right.bind (run row12112Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box12112_4_gram196_run0 : Option (Grid 12) := box12112_4_gram196_run0Rows.map Grid.ofRows
private theorem box12112_4_gram196_run0_eq : (box12112_4_gram184_right.bind (run row12112Orientation.signs 2 0x61202130)) = box12112_4_gram196_run0 := by decide +kernel

private theorem box12112_4_gram196_run : box12112_4_gram184_right.bind (run row12112Orientation.signs 2 0x61202130) = box12112_4_gram196_run0 :=
  box12112_4_gram196_run0_eq

private def box12112_4_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram196_run0 0 0 3 6 (-61565551112582) false).map Grid.toRows)
private def box12112_4_gram196_left : Option (Grid 12) := box12112_4_gram196_leftRows.map Grid.ofRows
private theorem box12112_4_gram196_left_eq : splitChild? row12112Orientation.signs box12112_4_gram196_run0 0 0 3 6 (-61565551112582) false = box12112_4_gram196_left := by decide +kernel

private def box12112_4_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram196_run0 0 0 3 6 (-61565551112582) true).map Grid.toRows)
private def box12112_4_gram196_right : Option (Grid 12) := box12112_4_gram196_rightRows.map Grid.ofRows
private theorem box12112_4_gram196_right_eq : splitChild? row12112Orientation.signs box12112_4_gram196_run0 0 0 3 6 (-61565551112582) true = box12112_4_gram196_right := by decide +kernel

private theorem box12112_4_gram197_run : box12112_4_gram196_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram196_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram196_left

private def box12112_4_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram196_left 0 0 2 8 (-86612758542121) false).map Grid.toRows)
private def box12112_4_gram197_left : Option (Grid 12) := box12112_4_gram197_leftRows.map Grid.ofRows
private theorem box12112_4_gram197_left_eq : splitChild? row12112Orientation.signs box12112_4_gram196_left 0 0 2 8 (-86612758542121) false = box12112_4_gram197_left := by decide +kernel

private def box12112_4_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram196_left 0 0 2 8 (-86612758542121) true).map Grid.toRows)
private def box12112_4_gram197_right : Option (Grid 12) := box12112_4_gram197_rightRows.map Grid.ofRows
private theorem box12112_4_gram197_right_eq : splitChild? row12112Orientation.signs box12112_4_gram196_left 0 0 2 8 (-86612758542121) true = box12112_4_gram197_right := by decide +kernel

private def box12112_4_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram197_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_4_gram198_run0 : Option (Grid 12) := box12112_4_gram198_run0Rows.map Grid.ofRows
private theorem box12112_4_gram198_run0_eq : (box12112_4_gram197_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_4_gram198_run0 := by decide +kernel

private theorem box12112_4_gram198_run : box12112_4_gram197_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_4_gram198_run0 :=
  box12112_4_gram198_run0_eq

private def box12112_4_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram198_run0 0 0 2 3 (65626608502858) false).map Grid.toRows)
private def box12112_4_gram198_left : Option (Grid 12) := box12112_4_gram198_leftRows.map Grid.ofRows
private theorem box12112_4_gram198_left_eq : splitChild? row12112Orientation.signs box12112_4_gram198_run0 0 0 2 3 (65626608502858) false = box12112_4_gram198_left := by decide +kernel

private def box12112_4_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram198_run0 0 0 2 3 (65626608502858) true).map Grid.toRows)
private def box12112_4_gram198_right : Option (Grid 12) := box12112_4_gram198_rightRows.map Grid.ofRows
private theorem box12112_4_gram198_right_eq : splitChild? row12112Orientation.signs box12112_4_gram198_run0 0 0 2 3 (65626608502858) true = box12112_4_gram198_right := by decide +kernel

private def box12112_4_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram198_left.bind (run row12112Orientation.signs 12 0x829692858652659895635382956293628632653292712130))).map Grid.toRows)
private def box12112_4_gram199_run0 : Option (Grid 12) := box12112_4_gram199_run0Rows.map Grid.ofRows
private theorem box12112_4_gram199_run0_eq : (box12112_4_gram198_left.bind (run row12112Orientation.signs 12 0x829692858652659895635382956293628632653292712130)) = box12112_4_gram199_run0 := by decide +kernel

private theorem box12112_4_gram199_run : box12112_4_gram198_left.bind (run row12112Orientation.signs 12 0x829692858652659895635382956293628632653292712130) = box12112_4_gram199_run0 :=
  box12112_4_gram199_run0_eq

def box12112_4_gram199 : Tree 12 := .close 12 0x829692858652659895635382956293628632653292712130
private theorem box12112_4_gram199_checked : box12112_4_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram198_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram199_run (by decide +kernel)

private def box12112_4_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram198_right.bind (run row12112Orientation.signs 9 0x829692859563956293628632653292712130))).map Grid.toRows)
private def box12112_4_gram200_run0 : Option (Grid 12) := box12112_4_gram200_run0Rows.map Grid.ofRows
private theorem box12112_4_gram200_run0_eq : (box12112_4_gram198_right.bind (run row12112Orientation.signs 9 0x829692859563956293628632653292712130)) = box12112_4_gram200_run0 := by decide +kernel

private theorem box12112_4_gram200_run : box12112_4_gram198_right.bind (run row12112Orientation.signs 9 0x829692859563956293628632653292712130) = box12112_4_gram200_run0 :=
  box12112_4_gram200_run0_eq

def box12112_4_gram200 : Tree 12 := .close 9 0x829692859563956293628632653292712130
private theorem box12112_4_gram200_checked : box12112_4_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram198_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram200_run (by decide +kernel)

def box12112_4_gram198 : Tree 12 := .split 1 0x7283 2 3 (65626608502858) box12112_4_gram199 box12112_4_gram200
private theorem box12112_4_gram198_checked : box12112_4_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram197_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram198_run box12112_4_gram198_left_eq box12112_4_gram198_right_eq box12112_4_gram199_checked box12112_4_gram200_checked

private def box12112_4_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram197_right.bind (run row12112Orientation.signs 5 0x50215132428551838132))).map Grid.toRows)
private def box12112_4_gram201_run0 : Option (Grid 12) := box12112_4_gram201_run0Rows.map Grid.ofRows
private theorem box12112_4_gram201_run0_eq : (box12112_4_gram197_right.bind (run row12112Orientation.signs 5 0x50215132428551838132)) = box12112_4_gram201_run0 := by decide +kernel

private theorem box12112_4_gram201_run : box12112_4_gram197_right.bind (run row12112Orientation.signs 5 0x50215132428551838132) = box12112_4_gram201_run0 :=
  box12112_4_gram201_run0_eq

private def box12112_4_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram201_run0 0 0 2 3 (65626608502858) false).map Grid.toRows)
private def box12112_4_gram201_left : Option (Grid 12) := box12112_4_gram201_leftRows.map Grid.ofRows
private theorem box12112_4_gram201_left_eq : splitChild? row12112Orientation.signs box12112_4_gram201_run0 0 0 2 3 (65626608502858) false = box12112_4_gram201_left := by decide +kernel

private def box12112_4_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram201_run0 0 0 2 3 (65626608502858) true).map Grid.toRows)
private def box12112_4_gram201_right : Option (Grid 12) := box12112_4_gram201_rightRows.map Grid.ofRows
private theorem box12112_4_gram201_right_eq : splitChild? row12112Orientation.signs box12112_4_gram201_run0 0 0 2 3 (65626608502858) true = box12112_4_gram201_right := by decide +kernel

private def box12112_4_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram201_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104031863243818652653281322130))).map Grid.toRows)
private def box12112_4_gram202_run0 : Option (Grid 12) := box12112_4_gram202_run0Rows.map Grid.ofRows
private theorem box12112_4_gram202_run0_eq : (box12112_4_gram201_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104031863243818652653281322130)) = box12112_4_gram202_run0 := by decide +kernel

private theorem box12112_4_gram202_run : box12112_4_gram201_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104031863243818652653281322130) = box12112_4_gram202_run0 :=
  box12112_4_gram202_run0_eq

def box12112_4_gram202 : Tree 12 := .close 13 0x8642428184314321431042104031863243818652653281322130
private theorem box12112_4_gram202_checked : box12112_4_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram201_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram202_run (by decide +kernel)

private def box12112_4_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram201_right.bind (run row12112Orientation.signs 32 0x6194648084a9a985a8218690a285a194956391829062a82192866582a1829071a2518690a194938291829362906290719286905286329563956286526532703250329271613072837183538291825182813251328032603272812130))).map Grid.toRows)
private def box12112_4_gram203_run0 : Option (Grid 12) := box12112_4_gram203_run0Rows.map Grid.ofRows
private theorem box12112_4_gram203_run0_eq : (box12112_4_gram201_right.bind (run row12112Orientation.signs 32 0x6194648084a9a985a8218690a285a194956391829062a82192866582a1829071a2518690a194938291829362906290719286905286329563956286526532703250329271613072837183538291825182813251328032603272812130)) = box12112_4_gram203_run0 := by decide +kernel

private def box12112_4_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram203_run0.bind (run row12112Orientation.signs 14 0x6194648084a9a985a8218690a285a194956391829062a82192866582))).map Grid.toRows)
private def box12112_4_gram203_run32 : Option (Grid 12) := box12112_4_gram203_run32Rows.map Grid.ofRows
private theorem box12112_4_gram203_run32_eq : (box12112_4_gram203_run0.bind (run row12112Orientation.signs 14 0x6194648084a9a985a8218690a285a194956391829062a82192866582)) = box12112_4_gram203_run32 := by decide +kernel

private theorem box12112_4_gram203_run : box12112_4_gram201_right.bind (run row12112Orientation.signs 46 0x6194648084a9a985a8218690a285a194956391829062a82192866582a1829071a2518690a194938291829362906290719286905286329563956286526532703250329271613072837183538291825182813251328032603272812130) = box12112_4_gram203_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x6194648084a9a985a8218690a285a194956391829062a82192866582a1829071a2518690a194938291829362906290719286905286329563956286526532703250329271613072837183538291825182813251328032603272812130 box12112_4_gram203_run0_eq (box12112_4_gram203_run32_eq)

def box12112_4_gram203 : Tree 12 := .close 46 0x6194648084a9a985a8218690a285a194956391829062a82192866582a1829071a2518690a194938291829362906290719286905286329563956286526532703250329271613072837183538291825182813251328032603272812130
private theorem box12112_4_gram203_checked : box12112_4_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram201_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram203_run (by decide +kernel)

def box12112_4_gram201 : Tree 12 := .split 5 0x50215132428551838132 2 3 (65626608502858) box12112_4_gram202 box12112_4_gram203
private theorem box12112_4_gram201_checked : box12112_4_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram197_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram201_run box12112_4_gram201_left_eq box12112_4_gram201_right_eq box12112_4_gram202_checked box12112_4_gram203_checked

def box12112_4_gram197 : Tree 12 := .split 0 0x0 2 8 (-86612758542121) box12112_4_gram198 box12112_4_gram201
private theorem box12112_4_gram197_checked : box12112_4_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram196_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram197_run box12112_4_gram197_left_eq box12112_4_gram197_right_eq box12112_4_gram198_checked box12112_4_gram201_checked

private def box12112_4_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram196_right.bind (run row12112Orientation.signs 6 0x513251207263506365326032))).map Grid.toRows)
private def box12112_4_gram204_run0 : Option (Grid 12) := box12112_4_gram204_run0Rows.map Grid.ofRows
private theorem box12112_4_gram204_run0_eq : (box12112_4_gram196_right.bind (run row12112Orientation.signs 6 0x513251207263506365326032)) = box12112_4_gram204_run0 := by decide +kernel

private theorem box12112_4_gram204_run : box12112_4_gram196_right.bind (run row12112Orientation.signs 6 0x513251207263506365326032) = box12112_4_gram204_run0 :=
  box12112_4_gram204_run0_eq

private def box12112_4_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram204_run0 0 0 2 8 (-86612758542121) false).map Grid.toRows)
private def box12112_4_gram204_left : Option (Grid 12) := box12112_4_gram204_leftRows.map Grid.ofRows
private theorem box12112_4_gram204_left_eq : splitChild? row12112Orientation.signs box12112_4_gram204_run0 0 0 2 8 (-86612758542121) false = box12112_4_gram204_left := by decide +kernel

private def box12112_4_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram204_run0 0 0 2 8 (-86612758542121) true).map Grid.toRows)
private def box12112_4_gram204_right : Option (Grid 12) := box12112_4_gram204_rightRows.map Grid.ofRows
private theorem box12112_4_gram204_right_eq : splitChild? row12112Orientation.signs box12112_4_gram204_run0 0 0 2 8 (-86612758542121) true = box12112_4_gram204_right := by decide +kernel

private def box12112_4_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram204_left.bind (run row12112Orientation.signs 2 0x72838152))).map Grid.toRows)
private def box12112_4_gram205_run0 : Option (Grid 12) := box12112_4_gram205_run0Rows.map Grid.ofRows
private theorem box12112_4_gram205_run0_eq : (box12112_4_gram204_left.bind (run row12112Orientation.signs 2 0x72838152)) = box12112_4_gram205_run0 := by decide +kernel

private theorem box12112_4_gram205_run : box12112_4_gram204_left.bind (run row12112Orientation.signs 2 0x72838152) = box12112_4_gram205_run0 :=
  box12112_4_gram205_run0_eq

private def box12112_4_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram205_run0 0 0 2 3 (65626608502858) false).map Grid.toRows)
private def box12112_4_gram205_left : Option (Grid 12) := box12112_4_gram205_leftRows.map Grid.ofRows
private theorem box12112_4_gram205_left_eq : splitChild? row12112Orientation.signs box12112_4_gram205_run0 0 0 2 3 (65626608502858) false = box12112_4_gram205_left := by decide +kernel

private def box12112_4_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram205_run0 0 0 2 3 (65626608502858) true).map Grid.toRows)
private def box12112_4_gram205_right : Option (Grid 12) := box12112_4_gram205_rightRows.map Grid.ofRows
private theorem box12112_4_gram205_right_eq : splitChild? row12112Orientation.signs box12112_4_gram205_run0 0 0 2 3 (65626608502858) true = box12112_4_gram205_right := by decide +kernel

private def box12112_4_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram205_left.bind (run row12112Orientation.signs 6 0x728391828652653281322130))).map Grid.toRows)
private def box12112_4_gram206_run0 : Option (Grid 12) := box12112_4_gram206_run0Rows.map Grid.ofRows
private theorem box12112_4_gram206_run0_eq : (box12112_4_gram205_left.bind (run row12112Orientation.signs 6 0x728391828652653281322130)) = box12112_4_gram206_run0 := by decide +kernel

private theorem box12112_4_gram206_run : box12112_4_gram205_left.bind (run row12112Orientation.signs 6 0x728391828652653281322130) = box12112_4_gram206_run0 :=
  box12112_4_gram206_run0_eq

private def box12112_4_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram206_run0 0 0 3 6 (-49462050020836) false).map Grid.toRows)
private def box12112_4_gram206_left : Option (Grid 12) := box12112_4_gram206_leftRows.map Grid.ofRows
private theorem box12112_4_gram206_left_eq : splitChild? row12112Orientation.signs box12112_4_gram206_run0 0 0 3 6 (-49462050020836) false = box12112_4_gram206_left := by decide +kernel

private def box12112_4_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram206_run0 0 0 3 6 (-49462050020836) true).map Grid.toRows)
private def box12112_4_gram206_right : Option (Grid 12) := box12112_4_gram206_rightRows.map Grid.ofRows
private theorem box12112_4_gram206_right_eq : splitChild? row12112Orientation.signs box12112_4_gram206_run0 0 0 3 6 (-49462050020836) true = box12112_4_gram206_right := by decide +kernel

private def box12112_4_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram206_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b276768386326532))).map Grid.toRows)
private def box12112_4_gram207_run0 : Option (Grid 12) := box12112_4_gram207_run0Rows.map Grid.ofRows
private theorem box12112_4_gram207_run0_eq : (box12112_4_gram206_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b276768386326532)) = box12112_4_gram207_run0 := by decide +kernel

private theorem box12112_4_gram207_run : box12112_4_gram206_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b276768386326532) = box12112_4_gram207_run0 :=
  box12112_4_gram207_run0_eq

private def box12112_4_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram207_run0 0 0 2 8 (-98422629978494) false).map Grid.toRows)
private def box12112_4_gram207_left : Option (Grid 12) := box12112_4_gram207_leftRows.map Grid.ofRows
private theorem box12112_4_gram207_left_eq : splitChild? row12112Orientation.signs box12112_4_gram207_run0 0 0 2 8 (-98422629978494) false = box12112_4_gram207_left := by decide +kernel

private def box12112_4_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram207_run0 0 0 2 8 (-98422629978494) true).map Grid.toRows)
private def box12112_4_gram207_right : Option (Grid 12) := box12112_4_gram207_rightRows.map Grid.ofRows
private theorem box12112_4_gram207_right_eq : splitChild? row12112Orientation.signs box12112_4_gram207_run0 0 0 2 8 (-98422629978494) true = box12112_4_gram207_right := by decide +kernel

private def box12112_4_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram207_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632))).map Grid.toRows)
private def box12112_4_gram208_run0 : Option (Grid 12) := box12112_4_gram208_run0Rows.map Grid.ofRows
private theorem box12112_4_gram208_run0_eq : (box12112_4_gram207_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632)) = box12112_4_gram208_run0 := by decide +kernel

private theorem box12112_4_gram208_run : box12112_4_gram207_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632) = box12112_4_gram208_run0 :=
  box12112_4_gram208_run0_eq

def box12112_4_gram208 : Tree 12 := .close 6 0x829692859563658253828632
private theorem box12112_4_gram208_checked : box12112_4_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram207_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram208_run (by decide +kernel)

private def box12112_4_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram207_right.bind (run row12112Orientation.signs 13 0x829692869276928576b376837283956365825382b37286327281))).map Grid.toRows)
private def box12112_4_gram209_run0 : Option (Grid 12) := box12112_4_gram209_run0Rows.map Grid.ofRows
private theorem box12112_4_gram209_run0_eq : (box12112_4_gram207_right.bind (run row12112Orientation.signs 13 0x829692869276928576b376837283956365825382b37286327281)) = box12112_4_gram209_run0 := by decide +kernel

private theorem box12112_4_gram209_run : box12112_4_gram207_right.bind (run row12112Orientation.signs 13 0x829692869276928576b376837283956365825382b37286327281) = box12112_4_gram209_run0 :=
  box12112_4_gram209_run0_eq

def box12112_4_gram209 : Tree 12 := .close 13 0x829692869276928576b376837283956365825382b37286327281
private theorem box12112_4_gram209_checked : box12112_4_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram207_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram209_run (by decide +kernel)

def box12112_4_gram207 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b276768386326532 2 8 (-98422629978494) box12112_4_gram208 box12112_4_gram209
private theorem box12112_4_gram207_checked : box12112_4_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram206_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram207_run box12112_4_gram207_left_eq box12112_4_gram207_right_eq box12112_4_gram208_checked box12112_4_gram209_checked

private def box12112_4_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram206_right.bind (run row12112Orientation.signs 8 0x81948461619464808063863261326032))).map Grid.toRows)
private def box12112_4_gram210_run0 : Option (Grid 12) := box12112_4_gram210_run0Rows.map Grid.ofRows
private theorem box12112_4_gram210_run0_eq : (box12112_4_gram206_right.bind (run row12112Orientation.signs 8 0x81948461619464808063863261326032)) = box12112_4_gram210_run0 := by decide +kernel

private theorem box12112_4_gram210_run : box12112_4_gram206_right.bind (run row12112Orientation.signs 8 0x81948461619464808063863261326032) = box12112_4_gram210_run0 :=
  box12112_4_gram210_run0_eq

def box12112_4_gram210 : Tree 12 := .close 8 0x81948461619464808063863261326032
private theorem box12112_4_gram210_checked : box12112_4_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram206_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram210_run (by decide +kernel)

def box12112_4_gram206 : Tree 12 := .split 6 0x728391828652653281322130 3 6 (-49462050020836) box12112_4_gram207 box12112_4_gram210
private theorem box12112_4_gram206_checked : box12112_4_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram205_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram206_run box12112_4_gram206_left_eq box12112_4_gram206_right_eq box12112_4_gram207_checked box12112_4_gram210_checked

private def box12112_4_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram205_right.bind (run row12112Orientation.signs 15 0x92719071b165703290216130728371835382918286328132803292712130))).map Grid.toRows)
private def box12112_4_gram211_run0 : Option (Grid 12) := box12112_4_gram211_run0Rows.map Grid.ofRows
private theorem box12112_4_gram211_run0_eq : (box12112_4_gram205_right.bind (run row12112Orientation.signs 15 0x92719071b165703290216130728371835382918286328132803292712130)) = box12112_4_gram211_run0 := by decide +kernel

private theorem box12112_4_gram211_run : box12112_4_gram205_right.bind (run row12112Orientation.signs 15 0x92719071b165703290216130728371835382918286328132803292712130) = box12112_4_gram211_run0 :=
  box12112_4_gram211_run0_eq

private def box12112_4_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram211_run0 0 0 3 6 (-49462050020836) false).map Grid.toRows)
private def box12112_4_gram211_left : Option (Grid 12) := box12112_4_gram211_leftRows.map Grid.ofRows
private theorem box12112_4_gram211_left_eq : splitChild? row12112Orientation.signs box12112_4_gram211_run0 0 0 3 6 (-49462050020836) false = box12112_4_gram211_left := by decide +kernel

private def box12112_4_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram211_run0 0 0 3 6 (-49462050020836) true).map Grid.toRows)
private def box12112_4_gram211_right : Option (Grid 12) := box12112_4_gram211_rightRows.map Grid.ofRows
private theorem box12112_4_gram211_right_eq : splitChild? row12112Orientation.signs box12112_4_gram211_run0 0 0 3 6 (-49462050020836) true = box12112_4_gram211_right := by decide +kernel

private def box12112_4_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram211_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_4_gram212_run0 : Option (Grid 12) := box12112_4_gram212_run0Rows.map Grid.ofRows
private theorem box12112_4_gram212_run0_eq : (box12112_4_gram211_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_4_gram212_run0 := by decide +kernel

private theorem box12112_4_gram212_run : box12112_4_gram211_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_4_gram212_run0 :=
  box12112_4_gram212_run0_eq

def box12112_4_gram212 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_4_gram212_checked : box12112_4_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram211_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram212_run (by decide +kernel)

private def box12112_4_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram211_right.bind (run row12112Orientation.signs 32 0xb176b1a5a1946194768371836183b563816365829182b172a9525132869064805398619892869086b376b2767683956390639582658290829362905250328690958692868063869090739362865265326032))).map Grid.toRows)
private def box12112_4_gram213_run0 : Option (Grid 12) := box12112_4_gram213_run0Rows.map Grid.ofRows
private theorem box12112_4_gram213_run0_eq : (box12112_4_gram211_right.bind (run row12112Orientation.signs 32 0xb176b1a5a1946194768371836183b563816365829182b172a9525132869064805398619892869086b376b2767683956390639582658290829362905250328690958692868063869090739362865265326032)) = box12112_4_gram213_run0 := by decide +kernel

private def box12112_4_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram213_run0.bind (run row12112Orientation.signs 9 0xb176b1a5a1946194768371836183b5638163))).map Grid.toRows)
private def box12112_4_gram213_run32 : Option (Grid 12) := box12112_4_gram213_run32Rows.map Grid.ofRows
private theorem box12112_4_gram213_run32_eq : (box12112_4_gram213_run0.bind (run row12112Orientation.signs 9 0xb176b1a5a1946194768371836183b5638163)) = box12112_4_gram213_run32 := by decide +kernel

private theorem box12112_4_gram213_run : box12112_4_gram211_right.bind (run row12112Orientation.signs 41 0xb176b1a5a1946194768371836183b563816365829182b172a9525132869064805398619892869086b376b2767683956390639582658290829362905250328690958692868063869090739362865265326032) = box12112_4_gram213_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb176b1a5a1946194768371836183b563816365829182b172a9525132869064805398619892869086b376b2767683956390639582658290829362905250328690958692868063869090739362865265326032 box12112_4_gram213_run0_eq (box12112_4_gram213_run32_eq)

def box12112_4_gram213 : Tree 12 := .close 41 0xb176b1a5a1946194768371836183b563816365829182b172a9525132869064805398619892869086b376b2767683956390639582658290829362905250328690958692868063869090739362865265326032
private theorem box12112_4_gram213_checked : box12112_4_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram211_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram213_run (by decide +kernel)

def box12112_4_gram211 : Tree 12 := .split 15 0x92719071b165703290216130728371835382918286328132803292712130 3 6 (-49462050020836) box12112_4_gram212 box12112_4_gram213
private theorem box12112_4_gram211_checked : box12112_4_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram205_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram211_run box12112_4_gram211_left_eq box12112_4_gram211_right_eq box12112_4_gram212_checked box12112_4_gram213_checked

def box12112_4_gram205 : Tree 12 := .split 2 0x72838152 2 3 (65626608502858) box12112_4_gram206 box12112_4_gram211
private theorem box12112_4_gram205_checked : box12112_4_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram204_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram205_run box12112_4_gram205_left_eq box12112_4_gram205_right_eq box12112_4_gram206_checked box12112_4_gram211_checked

private def box12112_4_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram204_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_4_gram214_run0 : Option (Grid 12) := box12112_4_gram214_run0Rows.map Grid.ofRows
private theorem box12112_4_gram214_run0_eq : (box12112_4_gram204_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_4_gram214_run0 := by decide +kernel

private theorem box12112_4_gram214_run : box12112_4_gram204_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_4_gram214_run0 :=
  box12112_4_gram214_run0_eq

private def box12112_4_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram214_run0 0 0 2 3 (65626608502858) false).map Grid.toRows)
private def box12112_4_gram214_left : Option (Grid 12) := box12112_4_gram214_leftRows.map Grid.ofRows
private theorem box12112_4_gram214_left_eq : splitChild? row12112Orientation.signs box12112_4_gram214_run0 0 0 2 3 (65626608502858) false = box12112_4_gram214_left := by decide +kernel

private def box12112_4_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram214_run0 0 0 2 3 (65626608502858) true).map Grid.toRows)
private def box12112_4_gram214_right : Option (Grid 12) := box12112_4_gram214_rightRows.map Grid.ofRows
private theorem box12112_4_gram214_right_eq : splitChild? row12112Orientation.signs box12112_4_gram214_run0 0 0 2 3 (65626608502858) true = box12112_4_gram214_right := by decide +kernel

private def box12112_4_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram214_left.bind (run row12112Orientation.signs 16 0x6194918484616480619480737032648072839182863281326132803260322130))).map Grid.toRows)
private def box12112_4_gram215_run0 : Option (Grid 12) := box12112_4_gram215_run0Rows.map Grid.ofRows
private theorem box12112_4_gram215_run0_eq : (box12112_4_gram214_left.bind (run row12112Orientation.signs 16 0x6194918484616480619480737032648072839182863281326132803260322130)) = box12112_4_gram215_run0 := by decide +kernel

private theorem box12112_4_gram215_run : box12112_4_gram214_left.bind (run row12112Orientation.signs 16 0x6194918484616480619480737032648072839182863281326132803260322130) = box12112_4_gram215_run0 :=
  box12112_4_gram215_run0_eq

def box12112_4_gram215 : Tree 12 := .close 16 0x6194918484616480619480737032648072839182863281326132803260322130
private theorem box12112_4_gram215_checked : box12112_4_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram214_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram215_run (by decide +kernel)

private def box12112_4_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram214_right.bind (run row12112Orientation.signs 2 0x81322130))).map Grid.toRows)
private def box12112_4_gram216_run0 : Option (Grid 12) := box12112_4_gram216_run0Rows.map Grid.ofRows
private theorem box12112_4_gram216_run0_eq : (box12112_4_gram214_right.bind (run row12112Orientation.signs 2 0x81322130)) = box12112_4_gram216_run0 := by decide +kernel

private theorem box12112_4_gram216_run : box12112_4_gram214_right.bind (run row12112Orientation.signs 2 0x81322130) = box12112_4_gram216_run0 :=
  box12112_4_gram216_run0_eq

private def box12112_4_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram216_run0 0 0 3 6 (-49462050020836) false).map Grid.toRows)
private def box12112_4_gram216_left : Option (Grid 12) := box12112_4_gram216_leftRows.map Grid.ofRows
private theorem box12112_4_gram216_left_eq : splitChild? row12112Orientation.signs box12112_4_gram216_run0 0 0 3 6 (-49462050020836) false = box12112_4_gram216_left := by decide +kernel

private def box12112_4_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram216_run0 0 0 3 6 (-49462050020836) true).map Grid.toRows)
private def box12112_4_gram216_right : Option (Grid 12) := box12112_4_gram216_rightRows.map Grid.ofRows
private theorem box12112_4_gram216_right_eq : splitChild? row12112Orientation.signs box12112_4_gram216_run0 0 0 3 6 (-49462050020836) true = box12112_4_gram216_right := by decide +kernel

private def box12112_4_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram216_left.bind (run row12112Orientation.signs 8 0x63216130619491826480806386326032))).map Grid.toRows)
private def box12112_4_gram217_run0 : Option (Grid 12) := box12112_4_gram217_run0Rows.map Grid.ofRows
private theorem box12112_4_gram217_run0_eq : (box12112_4_gram216_left.bind (run row12112Orientation.signs 8 0x63216130619491826480806386326032)) = box12112_4_gram217_run0 := by decide +kernel

private theorem box12112_4_gram217_run : box12112_4_gram216_left.bind (run row12112Orientation.signs 8 0x63216130619491826480806386326032) = box12112_4_gram217_run0 :=
  box12112_4_gram217_run0_eq

def box12112_4_gram217 : Tree 12 := .close 8 0x63216130619491826480806386326032
private theorem box12112_4_gram217_checked : box12112_4_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram216_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram217_run (by decide +kernel)

private def box12112_4_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram216_right.bind (run row12112Orientation.signs 8 0x63216194918264808063863260326130))).map Grid.toRows)
private def box12112_4_gram218_run0 : Option (Grid 12) := box12112_4_gram218_run0Rows.map Grid.ofRows
private theorem box12112_4_gram218_run0_eq : (box12112_4_gram216_right.bind (run row12112Orientation.signs 8 0x63216194918264808063863260326130)) = box12112_4_gram218_run0 := by decide +kernel

private theorem box12112_4_gram218_run : box12112_4_gram216_right.bind (run row12112Orientation.signs 8 0x63216194918264808063863260326130) = box12112_4_gram218_run0 :=
  box12112_4_gram218_run0_eq

def box12112_4_gram218 : Tree 12 := .close 8 0x63216194918264808063863260326130
private theorem box12112_4_gram218_checked : box12112_4_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram216_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram218_run (by decide +kernel)

def box12112_4_gram216 : Tree 12 := .split 2 0x81322130 3 6 (-49462050020836) box12112_4_gram217 box12112_4_gram218
private theorem box12112_4_gram216_checked : box12112_4_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram214_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram216_run box12112_4_gram216_left_eq box12112_4_gram216_right_eq box12112_4_gram217_checked box12112_4_gram218_checked

def box12112_4_gram214 : Tree 12 := .split 1 0x8652 2 3 (65626608502858) box12112_4_gram215 box12112_4_gram216
private theorem box12112_4_gram214_checked : box12112_4_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram204_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram214_run box12112_4_gram214_left_eq box12112_4_gram214_right_eq box12112_4_gram215_checked box12112_4_gram216_checked

def box12112_4_gram204 : Tree 12 := .split 6 0x513251207263506365326032 2 8 (-86612758542121) box12112_4_gram205 box12112_4_gram214
private theorem box12112_4_gram204_checked : box12112_4_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram196_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram204_run box12112_4_gram204_left_eq box12112_4_gram204_right_eq box12112_4_gram205_checked box12112_4_gram214_checked

def box12112_4_gram196 : Tree 12 := .split 2 0x61202130 3 6 (-61565551112582) box12112_4_gram197 box12112_4_gram204
private theorem box12112_4_gram196_checked : box12112_4_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram184_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram196_run box12112_4_gram196_left_eq box12112_4_gram196_right_eq box12112_4_gram197_checked box12112_4_gram204_checked

def box12112_4_gram184 : Tree 12 := .split 0 0x0 2 3 (49002248976534) box12112_4_gram185 box12112_4_gram196
private theorem box12112_4_gram184_checked : box12112_4_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram183_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram184_run box12112_4_gram184_left_eq box12112_4_gram184_right_eq box12112_4_gram185_checked box12112_4_gram196_checked

private def box12112_4_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram183_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_4_gram219_run0 : Option (Grid 12) := box12112_4_gram219_run0Rows.map Grid.ofRows
private theorem box12112_4_gram219_run0_eq : (box12112_4_gram183_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_4_gram219_run0 := by decide +kernel

private theorem box12112_4_gram219_run : box12112_4_gram183_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_4_gram219_run0 :=
  box12112_4_gram219_run0_eq

private def box12112_4_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram219_run0 0 0 2 3 (49002248976534) false).map Grid.toRows)
private def box12112_4_gram219_left : Option (Grid 12) := box12112_4_gram219_leftRows.map Grid.ofRows
private theorem box12112_4_gram219_left_eq : splitChild? row12112Orientation.signs box12112_4_gram219_run0 0 0 2 3 (49002248976534) false = box12112_4_gram219_left := by decide +kernel

private def box12112_4_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram219_run0 0 0 2 3 (49002248976534) true).map Grid.toRows)
private def box12112_4_gram219_right : Option (Grid 12) := box12112_4_gram219_rightRows.map Grid.ofRows
private theorem box12112_4_gram219_right_eq : splitChild? row12112Orientation.signs box12112_4_gram219_run0 0 0 2 3 (49002248976534) true = box12112_4_gram219_right := by decide +kernel

private def box12112_4_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram219_left.bind (run row12112Orientation.signs 14 0x10838041403184214298928393628132438192712180813272302130))).map Grid.toRows)
private def box12112_4_gram220_run0 : Option (Grid 12) := box12112_4_gram220_run0Rows.map Grid.ofRows
private theorem box12112_4_gram220_run0_eq : (box12112_4_gram219_left.bind (run row12112Orientation.signs 14 0x10838041403184214298928393628132438192712180813272302130)) = box12112_4_gram220_run0 := by decide +kernel

private theorem box12112_4_gram220_run : box12112_4_gram219_left.bind (run row12112Orientation.signs 14 0x10838041403184214298928393628132438192712180813272302130) = box12112_4_gram220_run0 :=
  box12112_4_gram220_run0_eq

def box12112_4_gram220 : Tree 12 := .close 14 0x10838041403184214298928393628132438192712180813272302130
private theorem box12112_4_gram220_checked : box12112_4_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram219_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram220_run (by decide +kernel)

private def box12112_4_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram219_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_4_gram221_run0 : Option (Grid 12) := box12112_4_gram221_run0Rows.map Grid.ofRows
private theorem box12112_4_gram221_run0_eq : (box12112_4_gram219_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_4_gram221_run0 := by decide +kernel

private theorem box12112_4_gram221_run : box12112_4_gram219_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_4_gram221_run0 :=
  box12112_4_gram221_run0_eq

def box12112_4_gram221 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_4_gram221_checked : box12112_4_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram219_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram221_run (by decide +kernel)

def box12112_4_gram219 : Tree 12 := .split 1 0x4285 2 3 (49002248976534) box12112_4_gram220 box12112_4_gram221
private theorem box12112_4_gram219_checked : box12112_4_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram183_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram219_run box12112_4_gram219_left_eq box12112_4_gram219_right_eq box12112_4_gram220_checked box12112_4_gram221_checked

def box12112_4_gram183 : Tree 12 := .split 1 0x7263 2 8 (-62993015669376) box12112_4_gram184 box12112_4_gram219
private theorem box12112_4_gram183_checked : box12112_4_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram182_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram183_run box12112_4_gram183_left_eq box12112_4_gram183_right_eq box12112_4_gram184_checked box12112_4_gram219_checked

private def box12112_4_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram182_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
private def box12112_4_gram222_run0 : Option (Grid 12) := box12112_4_gram222_run0Rows.map Grid.ofRows
private theorem box12112_4_gram222_run0_eq : (box12112_4_gram182_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_4_gram222_run0 := by decide +kernel

private theorem box12112_4_gram222_run : box12112_4_gram182_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_4_gram222_run0 :=
  box12112_4_gram222_run0_eq

private def box12112_4_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram222_run0 0 0 2 8 (-62993015669376) false).map Grid.toRows)
private def box12112_4_gram222_left : Option (Grid 12) := box12112_4_gram222_leftRows.map Grid.ofRows
private theorem box12112_4_gram222_left_eq : splitChild? row12112Orientation.signs box12112_4_gram222_run0 0 0 2 8 (-62993015669376) false = box12112_4_gram222_left := by decide +kernel

private def box12112_4_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram222_run0 0 0 2 8 (-62993015669376) true).map Grid.toRows)
private def box12112_4_gram222_right : Option (Grid 12) := box12112_4_gram222_rightRows.map Grid.ofRows
private theorem box12112_4_gram222_right_eq : splitChild? row12112Orientation.signs box12112_4_gram222_run0 0 0 2 8 (-62993015669376) true = box12112_4_gram222_right := by decide +kernel

private theorem box12112_4_gram223_run : box12112_4_gram222_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram222_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram222_left

private def box12112_4_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram222_left 0 0 2 3 (49002248976534) false).map Grid.toRows)
private def box12112_4_gram223_left : Option (Grid 12) := box12112_4_gram223_leftRows.map Grid.ofRows
private theorem box12112_4_gram223_left_eq : splitChild? row12112Orientation.signs box12112_4_gram222_left 0 0 2 3 (49002248976534) false = box12112_4_gram223_left := by decide +kernel

private def box12112_4_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram222_left 0 0 2 3 (49002248976534) true).map Grid.toRows)
private def box12112_4_gram223_right : Option (Grid 12) := box12112_4_gram223_rightRows.map Grid.ofRows
private theorem box12112_4_gram223_right_eq : splitChild? row12112Orientation.signs box12112_4_gram222_left 0 0 2 3 (49002248976534) true = box12112_4_gram223_right := by decide +kernel

private def box12112_4_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram223_left.bind (run row12112Orientation.signs 3 0x863286526532))).map Grid.toRows)
private def box12112_4_gram224_run0 : Option (Grid 12) := box12112_4_gram224_run0Rows.map Grid.ofRows
private theorem box12112_4_gram224_run0_eq : (box12112_4_gram223_left.bind (run row12112Orientation.signs 3 0x863286526532)) = box12112_4_gram224_run0 := by decide +kernel

private theorem box12112_4_gram224_run : box12112_4_gram223_left.bind (run row12112Orientation.signs 3 0x863286526532) = box12112_4_gram224_run0 :=
  box12112_4_gram224_run0_eq

private def box12112_4_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram224_run0 0 0 3 6 (-13151546745596) false).map Grid.toRows)
private def box12112_4_gram224_left : Option (Grid 12) := box12112_4_gram224_leftRows.map Grid.ofRows
private theorem box12112_4_gram224_left_eq : splitChild? row12112Orientation.signs box12112_4_gram224_run0 0 0 3 6 (-13151546745596) false = box12112_4_gram224_left := by decide +kernel

private def box12112_4_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram224_run0 0 0 3 6 (-13151546745596) true).map Grid.toRows)
private def box12112_4_gram224_right : Option (Grid 12) := box12112_4_gram224_rightRows.map Grid.ofRows
private theorem box12112_4_gram224_right_eq : splitChild? row12112Orientation.signs box12112_4_gram224_run0 0 0 3 6 (-13151546745596) true = box12112_4_gram224_right := by decide +kernel

private def box12112_4_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram224_left.bind (run row12112Orientation.signs 8 0x63b77683863263b77683863263b77683))).map Grid.toRows)
private def box12112_4_gram225_run0 : Option (Grid 12) := box12112_4_gram225_run0Rows.map Grid.ofRows
private theorem box12112_4_gram225_run0_eq : (box12112_4_gram224_left.bind (run row12112Orientation.signs 8 0x63b77683863263b77683863263b77683)) = box12112_4_gram225_run0 := by decide +kernel

private theorem box12112_4_gram225_run : box12112_4_gram224_left.bind (run row12112Orientation.signs 8 0x63b77683863263b77683863263b77683) = box12112_4_gram225_run0 :=
  box12112_4_gram225_run0_eq

def box12112_4_gram225 : Tree 12 := .close 8 0x63b77683863263b77683863263b77683
private theorem box12112_4_gram225_checked : box12112_4_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram224_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram225_run (by decide +kernel)

private def box12112_4_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram224_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632))).map Grid.toRows)
private def box12112_4_gram226_run0 : Option (Grid 12) := box12112_4_gram226_run0Rows.map Grid.ofRows
private theorem box12112_4_gram226_run0_eq : (box12112_4_gram224_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632)) = box12112_4_gram226_run0 := by decide +kernel

private theorem box12112_4_gram226_run : box12112_4_gram224_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632) = box12112_4_gram226_run0 :=
  box12112_4_gram226_run0_eq

def box12112_4_gram226 : Tree 12 := .close 6 0x63b77683863263b776838632
private theorem box12112_4_gram226_checked : box12112_4_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram224_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram226_run (by decide +kernel)

def box12112_4_gram224 : Tree 12 := .split 3 0x863286526532 3 6 (-13151546745596) box12112_4_gram225 box12112_4_gram226
private theorem box12112_4_gram224_checked : box12112_4_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram223_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram224_run box12112_4_gram224_left_eq box12112_4_gram224_right_eq box12112_4_gram225_checked box12112_4_gram226_checked

private def box12112_4_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram223_right.bind (run row12112Orientation.signs 5 0x51325120506360322130))).map Grid.toRows)
private def box12112_4_gram227_run0 : Option (Grid 12) := box12112_4_gram227_run0Rows.map Grid.ofRows
private theorem box12112_4_gram227_run0_eq : (box12112_4_gram223_right.bind (run row12112Orientation.signs 5 0x51325120506360322130)) = box12112_4_gram227_run0 := by decide +kernel

private theorem box12112_4_gram227_run : box12112_4_gram223_right.bind (run row12112Orientation.signs 5 0x51325120506360322130) = box12112_4_gram227_run0 :=
  box12112_4_gram227_run0_eq

private def box12112_4_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram227_run0 0 0 3 6 (-13151546745596) false).map Grid.toRows)
private def box12112_4_gram227_left : Option (Grid 12) := box12112_4_gram227_leftRows.map Grid.ofRows
private theorem box12112_4_gram227_left_eq : splitChild? row12112Orientation.signs box12112_4_gram227_run0 0 0 3 6 (-13151546745596) false = box12112_4_gram227_left := by decide +kernel

private def box12112_4_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram227_run0 0 0 3 6 (-13151546745596) true).map Grid.toRows)
private def box12112_4_gram227_right : Option (Grid 12) := box12112_4_gram227_rightRows.map Grid.ofRows
private theorem box12112_4_gram227_right_eq : splitChild? row12112Orientation.signs box12112_4_gram227_run0 0 0 3 6 (-13151546745596) true = box12112_4_gram227_right := by decide +kernel

private def box12112_4_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram227_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
private def box12112_4_gram228_run0 : Option (Grid 12) := box12112_4_gram228_run0Rows.map Grid.ofRows
private theorem box12112_4_gram228_run0_eq : (box12112_4_gram227_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_4_gram228_run0 := by decide +kernel

private theorem box12112_4_gram228_run : box12112_4_gram227_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_4_gram228_run0 :=
  box12112_4_gram228_run0_eq

private def box12112_4_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram228_run0 0 0 2 8 (-86612758542121) false).map Grid.toRows)
private def box12112_4_gram228_left : Option (Grid 12) := box12112_4_gram228_leftRows.map Grid.ofRows
private theorem box12112_4_gram228_left_eq : splitChild? row12112Orientation.signs box12112_4_gram228_run0 0 0 2 8 (-86612758542121) false = box12112_4_gram228_left := by decide +kernel

private def box12112_4_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram228_run0 0 0 2 8 (-86612758542121) true).map Grid.toRows)
private def box12112_4_gram228_right : Option (Grid 12) := box12112_4_gram228_rightRows.map Grid.ofRows
private theorem box12112_4_gram228_right_eq : splitChild? row12112Orientation.signs box12112_4_gram228_run0 0 0 2 8 (-86612758542121) true = box12112_4_gram228_right := by decide +kernel

private def box12112_4_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram228_left.bind (run row12112Orientation.signs 2 0x72838152))).map Grid.toRows)
private def box12112_4_gram229_run0 : Option (Grid 12) := box12112_4_gram229_run0Rows.map Grid.ofRows
private theorem box12112_4_gram229_run0_eq : (box12112_4_gram228_left.bind (run row12112Orientation.signs 2 0x72838152)) = box12112_4_gram229_run0 := by decide +kernel

private theorem box12112_4_gram229_run : box12112_4_gram228_left.bind (run row12112Orientation.signs 2 0x72838152) = box12112_4_gram229_run0 :=
  box12112_4_gram229_run0_eq

private def box12112_4_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram229_run0 0 0 2 3 (65626608502858) false).map Grid.toRows)
private def box12112_4_gram229_left : Option (Grid 12) := box12112_4_gram229_leftRows.map Grid.ofRows
private theorem box12112_4_gram229_left_eq : splitChild? row12112Orientation.signs box12112_4_gram229_run0 0 0 2 3 (65626608502858) false = box12112_4_gram229_left := by decide +kernel

private def box12112_4_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram229_run0 0 0 2 3 (65626608502858) true).map Grid.toRows)
private def box12112_4_gram229_right : Option (Grid 12) := box12112_4_gram229_rightRows.map Grid.ofRows
private theorem box12112_4_gram229_right_eq : splitChild? row12112Orientation.signs box12112_4_gram229_run0 0 0 2 3 (65626608502858) true = box12112_4_gram229_right := by decide +kernel

private def box12112_4_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram229_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a1947183b273b563726381b29182b532b321b38753869286b1a586b376b3b873b563b263a182b132a251b387a8b5b873b832b387b873b563b263b832b387b873b863b263b372b263b372b276b165768386326532a1947283538291825182865265328132613251322130))).map Grid.toRows)
private def box12112_4_gram230_run0 : Option (Grid 12) := box12112_4_gram230_run0Rows.map Grid.ofRows
private theorem box12112_4_gram230_run0_eq : (box12112_4_gram229_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a1947183b273b563726381b29182b532b321b38753869286b1a586b376b3b873b563b263a182b132a251b387a8b5b873b832b387b873b563b263b832b387b873b863b263b372b263b372b276b165768386326532a1947283538291825182865265328132613251322130)) = box12112_4_gram230_run0 := by decide +kernel

private def box12112_4_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram230_run0.bind (run row12112Orientation.signs 23 0x21b7b1a5a1947183b273b563726381b29182b532b321b38753869286b1a586b376b3b873b563b263a182b132a251))).map Grid.toRows)
private def box12112_4_gram230_run32 : Option (Grid 12) := box12112_4_gram230_run32Rows.map Grid.ofRows
private theorem box12112_4_gram230_run32_eq : (box12112_4_gram230_run0.bind (run row12112Orientation.signs 23 0x21b7b1a5a1947183b273b563726381b29182b532b321b38753869286b1a586b376b3b873b563b263a182b132a251)) = box12112_4_gram230_run32 := by decide +kernel

private theorem box12112_4_gram230_run : box12112_4_gram229_left.bind (run row12112Orientation.signs 55 0x21b7b1a5a1947183b273b563726381b29182b532b321b38753869286b1a586b376b3b873b563b263a182b132a251b387a8b5b873b832b387b873b563b263b832b387b873b863b263b372b263b372b276b165768386326532a1947283538291825182865265328132613251322130) = box12112_4_gram230_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x21b7b1a5a1947183b273b563726381b29182b532b321b38753869286b1a586b376b3b873b563b263a182b132a251b387a8b5b873b832b387b873b563b263b832b387b873b863b263b372b263b372b276b165768386326532a1947283538291825182865265328132613251322130 box12112_4_gram230_run0_eq (box12112_4_gram230_run32_eq)

def box12112_4_gram230 : Tree 12 := .close 55 0x21b7b1a5a1947183b273b563726381b29182b532b321b38753869286b1a586b376b3b873b563b263a182b132a251b387a8b5b873b832b387b873b563b263b832b387b873b863b263b372b263b372b276b165768386326532a1947283538291825182865265328132613251322130
private theorem box12112_4_gram230_checked : box12112_4_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram229_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram230_run (by decide +kernel)

private def box12112_4_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram229_right.bind (run row12112Orientation.signs 16 0x8690907190218673907376327132703272837263918293628132603292712130))).map Grid.toRows)
private def box12112_4_gram231_run0 : Option (Grid 12) := box12112_4_gram231_run0Rows.map Grid.ofRows
private theorem box12112_4_gram231_run0_eq : (box12112_4_gram229_right.bind (run row12112Orientation.signs 16 0x8690907190218673907376327132703272837263918293628132603292712130)) = box12112_4_gram231_run0 := by decide +kernel

private theorem box12112_4_gram231_run : box12112_4_gram229_right.bind (run row12112Orientation.signs 16 0x8690907190218673907376327132703272837263918293628132603292712130) = box12112_4_gram231_run0 :=
  box12112_4_gram231_run0_eq

private def box12112_4_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram231_run0 0 0 3 6 (-25255047837343) false).map Grid.toRows)
private def box12112_4_gram231_left : Option (Grid 12) := box12112_4_gram231_leftRows.map Grid.ofRows
private theorem box12112_4_gram231_left_eq : splitChild? row12112Orientation.signs box12112_4_gram231_run0 0 0 3 6 (-25255047837343) false = box12112_4_gram231_left := by decide +kernel

private def box12112_4_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram231_run0 0 0 3 6 (-25255047837343) true).map Grid.toRows)
private def box12112_4_gram231_right : Option (Grid 12) := box12112_4_gram231_rightRows.map Grid.ofRows
private theorem box12112_4_gram231_right_eq : splitChild? row12112Orientation.signs box12112_4_gram231_run0 0 0 3 6 (-25255047837343) true = box12112_4_gram231_right := by decide +kernel

private def box12112_4_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram231_left.bind (run row12112Orientation.signs 27 0x918481639162613292718461326186909286619490626031869064809286619480638690648080638690906380639362863261326032))).map Grid.toRows)
private def box12112_4_gram232_run0 : Option (Grid 12) := box12112_4_gram232_run0Rows.map Grid.ofRows
private theorem box12112_4_gram232_run0_eq : (box12112_4_gram231_left.bind (run row12112Orientation.signs 27 0x918481639162613292718461326186909286619490626031869064809286619480638690648080638690906380639362863261326032)) = box12112_4_gram232_run0 := by decide +kernel

private theorem box12112_4_gram232_run : box12112_4_gram231_left.bind (run row12112Orientation.signs 27 0x918481639162613292718461326186909286619490626031869064809286619480638690648080638690906380639362863261326032) = box12112_4_gram232_run0 :=
  box12112_4_gram232_run0_eq

def box12112_4_gram232 : Tree 12 := .close 27 0x918481639162613292718461326186909286619490626031869064809286619480638690648080638690906380639362863261326032
private theorem box12112_4_gram232_checked : box12112_4_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram231_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram232_run (by decide +kernel)

private def box12112_4_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram231_right.bind (run row12112Orientation.signs 32 0x61949184846186906194816380639062603186906480619490718690648080637063869076b3b3729071b26380637063869076b3b372b2638063b372b263b3728690b2767683906380639362863261326032))).map Grid.toRows)
private def box12112_4_gram233_run0 : Option (Grid 12) := box12112_4_gram233_run0Rows.map Grid.ofRows
private theorem box12112_4_gram233_run0_eq : (box12112_4_gram231_right.bind (run row12112Orientation.signs 32 0x61949184846186906194816380639062603186906480619490718690648080637063869076b3b3729071b26380637063869076b3b372b2638063b372b263b3728690b2767683906380639362863261326032)) = box12112_4_gram233_run0 := by decide +kernel

private def box12112_4_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram233_run0.bind (run row12112Orientation.signs 9 0x619491848461869061948163806390626031))).map Grid.toRows)
private def box12112_4_gram233_run32 : Option (Grid 12) := box12112_4_gram233_run32Rows.map Grid.ofRows
private theorem box12112_4_gram233_run32_eq : (box12112_4_gram233_run0.bind (run row12112Orientation.signs 9 0x619491848461869061948163806390626031)) = box12112_4_gram233_run32 := by decide +kernel

private theorem box12112_4_gram233_run : box12112_4_gram231_right.bind (run row12112Orientation.signs 41 0x61949184846186906194816380639062603186906480619490718690648080637063869076b3b3729071b26380637063869076b3b372b2638063b372b263b3728690b2767683906380639362863261326032) = box12112_4_gram233_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x61949184846186906194816380639062603186906480619490718690648080637063869076b3b3729071b26380637063869076b3b372b2638063b372b263b3728690b2767683906380639362863261326032 box12112_4_gram233_run0_eq (box12112_4_gram233_run32_eq)

def box12112_4_gram233 : Tree 12 := .close 41 0x61949184846186906194816380639062603186906480619490718690648080637063869076b3b3729071b26380637063869076b3b372b2638063b372b263b3728690b2767683906380639362863261326032
private theorem box12112_4_gram233_checked : box12112_4_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram231_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram233_run (by decide +kernel)

def box12112_4_gram231 : Tree 12 := .split 16 0x8690907190218673907376327132703272837263918293628132603292712130 3 6 (-25255047837343) box12112_4_gram232 box12112_4_gram233
private theorem box12112_4_gram231_checked : box12112_4_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram229_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram231_run box12112_4_gram231_left_eq box12112_4_gram231_right_eq box12112_4_gram232_checked box12112_4_gram233_checked

def box12112_4_gram229 : Tree 12 := .split 2 0x72838152 2 3 (65626608502858) box12112_4_gram230 box12112_4_gram231
private theorem box12112_4_gram229_checked : box12112_4_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram228_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram229_run box12112_4_gram229_left_eq box12112_4_gram229_right_eq box12112_4_gram230_checked box12112_4_gram231_checked

private def box12112_4_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram228_right.bind (run row12112Orientation.signs 2 0x86328652))).map Grid.toRows)
private def box12112_4_gram234_run0 : Option (Grid 12) := box12112_4_gram234_run0Rows.map Grid.ofRows
private theorem box12112_4_gram234_run0_eq : (box12112_4_gram228_right.bind (run row12112Orientation.signs 2 0x86328652)) = box12112_4_gram234_run0 := by decide +kernel

private theorem box12112_4_gram234_run : box12112_4_gram228_right.bind (run row12112Orientation.signs 2 0x86328652) = box12112_4_gram234_run0 :=
  box12112_4_gram234_run0_eq

private def box12112_4_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram234_run0 0 0 2 3 (65626608502858) false).map Grid.toRows)
private def box12112_4_gram234_left : Option (Grid 12) := box12112_4_gram234_leftRows.map Grid.ofRows
private theorem box12112_4_gram234_left_eq : splitChild? row12112Orientation.signs box12112_4_gram234_run0 0 0 2 3 (65626608502858) false = box12112_4_gram234_left := by decide +kernel

private def box12112_4_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram234_run0 0 0 2 3 (65626608502858) true).map Grid.toRows)
private def box12112_4_gram234_right : Option (Grid 12) := box12112_4_gram234_rightRows.map Grid.ofRows
private theorem box12112_4_gram234_right_eq : splitChild? row12112Orientation.signs box12112_4_gram234_run0 0 0 2 3 (65626608502858) true = box12112_4_gram234_right := by decide +kernel

private def box12112_4_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram234_left.bind (run row12112Orientation.signs 11 0x61949184918284616480806386328132613260322130))).map Grid.toRows)
private def box12112_4_gram235_run0 : Option (Grid 12) := box12112_4_gram235_run0Rows.map Grid.ofRows
private theorem box12112_4_gram235_run0_eq : (box12112_4_gram234_left.bind (run row12112Orientation.signs 11 0x61949184918284616480806386328132613260322130)) = box12112_4_gram235_run0 := by decide +kernel

private theorem box12112_4_gram235_run : box12112_4_gram234_left.bind (run row12112Orientation.signs 11 0x61949184918284616480806386328132613260322130) = box12112_4_gram235_run0 :=
  box12112_4_gram235_run0_eq

def box12112_4_gram235 : Tree 12 := .close 11 0x61949184918284616480806386328132613260322130
private theorem box12112_4_gram235_checked : box12112_4_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram234_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram235_run (by decide +kernel)

private def box12112_4_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram234_right.bind (run row12112Orientation.signs 11 0x61949184846161946480806391828132613260322130))).map Grid.toRows)
private def box12112_4_gram236_run0 : Option (Grid 12) := box12112_4_gram236_run0Rows.map Grid.ofRows
private theorem box12112_4_gram236_run0_eq : (box12112_4_gram234_right.bind (run row12112Orientation.signs 11 0x61949184846161946480806391828132613260322130)) = box12112_4_gram236_run0 := by decide +kernel

private theorem box12112_4_gram236_run : box12112_4_gram234_right.bind (run row12112Orientation.signs 11 0x61949184846161946480806391828132613260322130) = box12112_4_gram236_run0 :=
  box12112_4_gram236_run0_eq

def box12112_4_gram236 : Tree 12 := .close 11 0x61949184846161946480806391828132613260322130
private theorem box12112_4_gram236_checked : box12112_4_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram234_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram236_run (by decide +kernel)

def box12112_4_gram234 : Tree 12 := .split 2 0x86328652 2 3 (65626608502858) box12112_4_gram235 box12112_4_gram236
private theorem box12112_4_gram234_checked : box12112_4_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram228_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram234_run box12112_4_gram234_left_eq box12112_4_gram234_right_eq box12112_4_gram235_checked box12112_4_gram236_checked

def box12112_4_gram228 : Tree 12 := .split 2 0xb2637263 2 8 (-86612758542121) box12112_4_gram229 box12112_4_gram234
private theorem box12112_4_gram228_checked : box12112_4_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram227_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram228_run box12112_4_gram228_left_eq box12112_4_gram228_right_eq box12112_4_gram229_checked box12112_4_gram234_checked

private def box12112_4_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram227_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_4_gram237_run0 : Option (Grid 12) := box12112_4_gram237_run0Rows.map Grid.ofRows
private theorem box12112_4_gram237_run0_eq : (box12112_4_gram227_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_4_gram237_run0 := by decide +kernel

private theorem box12112_4_gram237_run : box12112_4_gram227_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_4_gram237_run0 :=
  box12112_4_gram237_run0_eq

private def box12112_4_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram237_run0 0 0 2 8 (-86612758542121) false).map Grid.toRows)
private def box12112_4_gram237_left : Option (Grid 12) := box12112_4_gram237_leftRows.map Grid.ofRows
private theorem box12112_4_gram237_left_eq : splitChild? row12112Orientation.signs box12112_4_gram237_run0 0 0 2 8 (-86612758542121) false = box12112_4_gram237_left := by decide +kernel

private def box12112_4_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram237_run0 0 0 2 8 (-86612758542121) true).map Grid.toRows)
private def box12112_4_gram237_right : Option (Grid 12) := box12112_4_gram237_rightRows.map Grid.ofRows
private theorem box12112_4_gram237_right_eq : splitChild? row12112Orientation.signs box12112_4_gram237_run0 0 0 2 8 (-86612758542121) true = box12112_4_gram237_right := by decide +kernel

private def box12112_4_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram237_left.bind (run row12112Orientation.signs 1 0x8152))).map Grid.toRows)
private def box12112_4_gram238_run0 : Option (Grid 12) := box12112_4_gram238_run0Rows.map Grid.ofRows
private theorem box12112_4_gram238_run0_eq : (box12112_4_gram237_left.bind (run row12112Orientation.signs 1 0x8152)) = box12112_4_gram238_run0 := by decide +kernel

private theorem box12112_4_gram238_run : box12112_4_gram237_left.bind (run row12112Orientation.signs 1 0x8152) = box12112_4_gram238_run0 :=
  box12112_4_gram238_run0_eq

private def box12112_4_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram238_run0 0 0 2 3 (65626608502858) false).map Grid.toRows)
private def box12112_4_gram238_left : Option (Grid 12) := box12112_4_gram238_leftRows.map Grid.ofRows
private theorem box12112_4_gram238_left_eq : splitChild? row12112Orientation.signs box12112_4_gram238_run0 0 0 2 3 (65626608502858) false = box12112_4_gram238_left := by decide +kernel

private def box12112_4_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram238_run0 0 0 2 3 (65626608502858) true).map Grid.toRows)
private def box12112_4_gram238_right : Option (Grid 12) := box12112_4_gram238_rightRows.map Grid.ofRows
private theorem box12112_4_gram238_right_eq : splitChild? row12112Orientation.signs box12112_4_gram238_run0 0 0 2 3 (65626608502858) true = box12112_4_gram238_right := by decide +kernel

private def box12112_4_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram238_left.bind (run row12112Orientation.signs 19 0xb273b321b1a5b563b263b372b172653251325386b276768372837263b1628632653261322130))).map Grid.toRows)
private def box12112_4_gram239_run0 : Option (Grid 12) := box12112_4_gram239_run0Rows.map Grid.ofRows
private theorem box12112_4_gram239_run0_eq : (box12112_4_gram238_left.bind (run row12112Orientation.signs 19 0xb273b321b1a5b563b263b372b172653251325386b276768372837263b1628632653261322130)) = box12112_4_gram239_run0 := by decide +kernel

private theorem box12112_4_gram239_run : box12112_4_gram238_left.bind (run row12112Orientation.signs 19 0xb273b321b1a5b563b263b372b172653251325386b276768372837263b1628632653261322130) = box12112_4_gram239_run0 :=
  box12112_4_gram239_run0_eq

def box12112_4_gram239 : Tree 12 := .close 19 0xb273b321b1a5b563b263b372b172653251325386b276768372837263b1628632653261322130
private theorem box12112_4_gram239_checked : box12112_4_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram238_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram239_run (by decide +kernel)

private def box12112_4_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram238_right.bind (run row12112Orientation.signs 28 0x76b3b263b372b263b372b263b372863292718673b263b372763271327283b2637281a194538291825182b162813261325132927172302130))).map Grid.toRows)
private def box12112_4_gram240_run0 : Option (Grid 12) := box12112_4_gram240_run0Rows.map Grid.ofRows
private theorem box12112_4_gram240_run0_eq : (box12112_4_gram238_right.bind (run row12112Orientation.signs 28 0x76b3b263b372b263b372b263b372863292718673b263b372763271327283b2637281a194538291825182b162813261325132927172302130)) = box12112_4_gram240_run0 := by decide +kernel

private theorem box12112_4_gram240_run : box12112_4_gram238_right.bind (run row12112Orientation.signs 28 0x76b3b263b372b263b372b263b372863292718673b263b372763271327283b2637281a194538291825182b162813261325132927172302130) = box12112_4_gram240_run0 :=
  box12112_4_gram240_run0_eq

private def box12112_4_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram240_run0 0 0 3 6 (-1048045653849) false).map Grid.toRows)
private def box12112_4_gram240_left : Option (Grid 12) := box12112_4_gram240_leftRows.map Grid.ofRows
private theorem box12112_4_gram240_left_eq : splitChild? row12112Orientation.signs box12112_4_gram240_run0 0 0 3 6 (-1048045653849) false = box12112_4_gram240_left := by decide +kernel

private def box12112_4_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram240_run0 0 0 3 6 (-1048045653849) true).map Grid.toRows)
private def box12112_4_gram240_right : Option (Grid 12) := box12112_4_gram240_rightRows.map Grid.ofRows
private theorem box12112_4_gram240_right_eq : splitChild? row12112Orientation.signs box12112_4_gram240_run0 0 0 3 6 (-1048045653849) true = box12112_4_gram240_right := by decide +kernel

private def box12112_4_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram240_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a1525132a2b1a25151ba5386b1a5b563b263a1526532b1325132a2b1b3875386b1a5b8738673b863b563b263a1826532b132a2518690b3875386a8b576b3b8738673b863b5638063b37265329071869076b38673b263726380637063b3727132907176b38673b26372637063b37276b3b2639063b372936290626032))).map Grid.toRows)
private def box12112_4_gram241_run0 : Option (Grid 12) := box12112_4_gram241_run0Rows.map Grid.ofRows
private theorem box12112_4_gram241_run0_eq : (box12112_4_gram240_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a1525132a2b1a25151ba5386b1a5b563b263a1526532b1325132a2b1b3875386b1a5b8738673b863b563b263a1826532b132a2518690b3875386a8b576b3b8738673b863b5638063b37265329071869076b38673b263726380637063b3727132907176b38673b26372637063b37276b3b2639063b372936290626032)) = box12112_4_gram241_run0 := by decide +kernel

private def box12112_4_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram241_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2a1525132a2b1a25151ba5386b1a5b563b263a1526532b1325132a2b1b3875386b1a5b8738673b863b563b263a1826532b132a2518690b3875386a8b5))).map Grid.toRows)
private def box12112_4_gram241_run32 : Option (Grid 12) := box12112_4_gram241_run32Rows.map Grid.ofRows
private theorem box12112_4_gram241_run32_eq : (box12112_4_gram241_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2a1525132a2b1a25151ba5386b1a5b563b263a1526532b1325132a2b1b3875386b1a5b8738673b863b563b263a1826532b132a2518690b3875386a8b5)) = box12112_4_gram241_run32 := by decide +kernel

private theorem box12112_4_gram241_run : box12112_4_gram240_left.bind (run row12112Orientation.signs 64 0xa1b2b1a2a1525132a2b1a25151ba5386b1a5b563b263a1526532b1325132a2b1b3875386b1a5b8738673b863b563b263a1826532b132a2518690b3875386a8b576b3b8738673b863b5638063b37265329071869076b38673b263726380637063b3727132907176b38673b26372637063b37276b3b2639063b372936290626032) = box12112_4_gram241_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0xa1b2b1a2a1525132a2b1a25151ba5386b1a5b563b263a1526532b1325132a2b1b3875386b1a5b8738673b863b563b263a1826532b132a2518690b3875386a8b576b3b8738673b863b5638063b37265329071869076b38673b263726380637063b3727132907176b38673b26372637063b37276b3b2639063b372936290626032 box12112_4_gram241_run0_eq (box12112_4_gram241_run32_eq)

def box12112_4_gram241 : Tree 12 := .close 64 0xa1b2b1a2a1525132a2b1a25151ba5386b1a5b563b263a1526532b1325132a2b1b3875386b1a5b8738673b863b563b263a1826532b132a2518690b3875386a8b576b3b8738673b863b5638063b37265329071869076b38673b263726380637063b3727132907176b38673b26372637063b37276b3b2639063b372936290626032
private theorem box12112_4_gram241_checked : box12112_4_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram240_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram241_run (by decide +kernel)

private def box12112_4_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram240_right.bind (run row12112Orientation.signs 24 0x928686b3b8739271b321b387b1a5b873b863b563b26372636532b1327132b387538676b3b873b8637263b37286326532))).map Grid.toRows)
private def box12112_4_gram242_run0 : Option (Grid 12) := box12112_4_gram242_run0Rows.map Grid.ofRows
private theorem box12112_4_gram242_run0_eq : (box12112_4_gram240_right.bind (run row12112Orientation.signs 24 0x928686b3b8739271b321b387b1a5b873b863b563b26372636532b1327132b387538676b3b873b8637263b37286326532)) = box12112_4_gram242_run0 := by decide +kernel

private theorem box12112_4_gram242_run : box12112_4_gram240_right.bind (run row12112Orientation.signs 24 0x928686b3b8739271b321b387b1a5b873b863b563b26372636532b1327132b387538676b3b873b8637263b37286326532) = box12112_4_gram242_run0 :=
  box12112_4_gram242_run0_eq

def box12112_4_gram242 : Tree 12 := .close 24 0x928686b3b8739271b321b387b1a5b873b863b563b26372636532b1327132b387538676b3b873b8637263b37286326532
private theorem box12112_4_gram242_checked : box12112_4_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram240_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram242_run (by decide +kernel)

def box12112_4_gram240 : Tree 12 := .split 28 0x76b3b263b372b263b372b263b372863292718673b263b372763271327283b2637281a194538291825182b162813261325132927172302130 3 6 (-1048045653849) box12112_4_gram241 box12112_4_gram242
private theorem box12112_4_gram240_checked : box12112_4_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram238_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram240_run box12112_4_gram240_left_eq box12112_4_gram240_right_eq box12112_4_gram241_checked box12112_4_gram242_checked

def box12112_4_gram238 : Tree 12 := .split 1 0x8152 2 3 (65626608502858) box12112_4_gram239 box12112_4_gram240
private theorem box12112_4_gram238_checked : box12112_4_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram237_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram238_run box12112_4_gram238_left_eq box12112_4_gram238_right_eq box12112_4_gram239_checked box12112_4_gram240_checked

private def box12112_4_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram237_right.bind (run row12112Orientation.signs 18 0x619491849182846161806194816360826480618080639182608280636082863286528132))).map Grid.toRows)
private def box12112_4_gram243_run0 : Option (Grid 12) := box12112_4_gram243_run0Rows.map Grid.ofRows
private theorem box12112_4_gram243_run0_eq : (box12112_4_gram237_right.bind (run row12112Orientation.signs 18 0x619491849182846161806194816360826480618080639182608280636082863286528132)) = box12112_4_gram243_run0 := by decide +kernel

private theorem box12112_4_gram243_run : box12112_4_gram237_right.bind (run row12112Orientation.signs 18 0x619491849182846161806194816360826480618080639182608280636082863286528132) = box12112_4_gram243_run0 :=
  box12112_4_gram243_run0_eq

def box12112_4_gram243 : Tree 12 := .close 18 0x619491849182846161806194816360826480618080639182608280636082863286528132
private theorem box12112_4_gram243_checked : box12112_4_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram237_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram243_run (by decide +kernel)

def box12112_4_gram237 : Tree 12 := .split 2 0x86526532 2 8 (-86612758542121) box12112_4_gram238 box12112_4_gram243
private theorem box12112_4_gram237_checked : box12112_4_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram227_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram237_run box12112_4_gram237_left_eq box12112_4_gram237_right_eq box12112_4_gram238_checked box12112_4_gram243_checked

def box12112_4_gram227 : Tree 12 := .split 5 0x51325120506360322130 3 6 (-13151546745596) box12112_4_gram228 box12112_4_gram237
private theorem box12112_4_gram227_checked : box12112_4_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram223_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram227_run box12112_4_gram227_left_eq box12112_4_gram227_right_eq box12112_4_gram228_checked box12112_4_gram237_checked

def box12112_4_gram223 : Tree 12 := .split 0 0x0 2 3 (49002248976534) box12112_4_gram224 box12112_4_gram227
private theorem box12112_4_gram223_checked : box12112_4_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram222_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram223_run box12112_4_gram223_left_eq box12112_4_gram223_right_eq box12112_4_gram224_checked box12112_4_gram227_checked

private def box12112_4_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram222_right.bind (run row12112Orientation.signs 20 0x61949184918284216480618021304298928632868263806360828632813221303286428563828652))).map Grid.toRows)
private def box12112_4_gram244_run0 : Option (Grid 12) := box12112_4_gram244_run0Rows.map Grid.ofRows
private theorem box12112_4_gram244_run0_eq : (box12112_4_gram222_right.bind (run row12112Orientation.signs 20 0x61949184918284216480618021304298928632868263806360828632813221303286428563828652)) = box12112_4_gram244_run0 := by decide +kernel

private theorem box12112_4_gram244_run : box12112_4_gram222_right.bind (run row12112Orientation.signs 20 0x61949184918284216480618021304298928632868263806360828632813221303286428563828652) = box12112_4_gram244_run0 :=
  box12112_4_gram244_run0_eq

def box12112_4_gram244 : Tree 12 := .close 20 0x61949184918284216480618021304298928632868263806360828632813221303286428563828652
private theorem box12112_4_gram244_checked : box12112_4_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram222_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram244_run (by decide +kernel)

def box12112_4_gram222 : Tree 12 := .split 2 0x65326130 2 8 (-62993015669376) box12112_4_gram223 box12112_4_gram244
private theorem box12112_4_gram222_checked : box12112_4_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram182_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram222_run box12112_4_gram222_left_eq box12112_4_gram222_right_eq box12112_4_gram223_checked box12112_4_gram244_checked

def box12112_4_gram182 : Tree 12 := .split 1 0x6032 3 6 (-37358548929089) box12112_4_gram183 box12112_4_gram222
theorem box12112_4_gram182_checked : box12112_4_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram181_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram182_run box12112_4_gram182_left_eq box12112_4_gram182_right_eq box12112_4_gram183_checked box12112_4_gram222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
