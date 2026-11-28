module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_2_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram175_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_2_gram176_run0 : Option (Grid 12) := box12112_2_gram176_run0Rows.map Grid.ofRows
private theorem box12112_2_gram176_run0_eq : (box12112_2_gram175_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_2_gram176_run0 := by decide +kernel

private theorem box12112_2_gram176_run : box12112_2_gram175_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_2_gram176_run0 :=
  box12112_2_gram176_run0_eq

private def box12112_2_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram176_run0 0 0 3 6 (-38262903259016) false).map Grid.toRows)
private def box12112_2_gram176_left : Option (Grid 12) := box12112_2_gram176_leftRows.map Grid.ofRows
private theorem box12112_2_gram176_left_eq : splitChild? row12112Orientation.signs box12112_2_gram176_run0 0 0 3 6 (-38262903259016) false = box12112_2_gram176_left := by decide +kernel

private def box12112_2_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram176_run0 0 0 3 6 (-38262903259016) true).map Grid.toRows)
private def box12112_2_gram176_right : Option (Grid 12) := box12112_2_gram176_rightRows.map Grid.ofRows
private theorem box12112_2_gram176_right_eq : splitChild? row12112Orientation.signs box12112_2_gram176_run0 0 0 3 6 (-38262903259016) true = box12112_2_gram176_right := by decide +kernel

private def box12112_2_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram176_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
private def box12112_2_gram177_run0 : Option (Grid 12) := box12112_2_gram177_run0Rows.map Grid.ofRows
private theorem box12112_2_gram177_run0_eq : (box12112_2_gram176_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_2_gram177_run0 := by decide +kernel

private theorem box12112_2_gram177_run : box12112_2_gram176_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_2_gram177_run0 :=
  box12112_2_gram177_run0_eq

private def box12112_2_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram177_run0 0 0 2 8 (-62096059921958) false).map Grid.toRows)
private def box12112_2_gram177_left : Option (Grid 12) := box12112_2_gram177_leftRows.map Grid.ofRows
private theorem box12112_2_gram177_left_eq : splitChild? row12112Orientation.signs box12112_2_gram177_run0 0 0 2 8 (-62096059921958) false = box12112_2_gram177_left := by decide +kernel

private def box12112_2_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram177_run0 0 0 2 8 (-62096059921958) true).map Grid.toRows)
private def box12112_2_gram177_right : Option (Grid 12) := box12112_2_gram177_rightRows.map Grid.ofRows
private theorem box12112_2_gram177_right_eq : splitChild? row12112Orientation.signs box12112_2_gram177_run0 0 0 2 8 (-62096059921958) true = box12112_2_gram177_right := by decide +kernel

private theorem box12112_2_gram178_run : box12112_2_gram177_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram177_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram177_left

private def box12112_2_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram177_left 0 0 2 3 (48063492262626) false).map Grid.toRows)
private def box12112_2_gram178_left : Option (Grid 12) := box12112_2_gram178_leftRows.map Grid.ofRows
private theorem box12112_2_gram178_left_eq : splitChild? row12112Orientation.signs box12112_2_gram177_left 0 0 2 3 (48063492262626) false = box12112_2_gram178_left := by decide +kernel

private def box12112_2_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram177_left 0 0 2 3 (48063492262626) true).map Grid.toRows)
private def box12112_2_gram178_right : Option (Grid 12) := box12112_2_gram178_rightRows.map Grid.ofRows
private theorem box12112_2_gram178_right_eq : splitChild? row12112Orientation.signs box12112_2_gram177_left 0 0 2 3 (48063492262626) true = box12112_2_gram178_right := by decide +kernel

private def box12112_2_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram178_left.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_2_gram179_run0 : Option (Grid 12) := box12112_2_gram179_run0Rows.map Grid.ofRows
private theorem box12112_2_gram179_run0_eq : (box12112_2_gram178_left.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_2_gram179_run0 := by decide +kernel

private theorem box12112_2_gram179_run : box12112_2_gram178_left.bind (run row12112Orientation.signs 2 0x86526532) = box12112_2_gram179_run0 :=
  box12112_2_gram179_run0_eq

private def box12112_2_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram179_run0 0 0 3 6 (-62523397284809) false).map Grid.toRows)
private def box12112_2_gram179_left : Option (Grid 12) := box12112_2_gram179_leftRows.map Grid.ofRows
private theorem box12112_2_gram179_left_eq : splitChild? row12112Orientation.signs box12112_2_gram179_run0 0 0 3 6 (-62523397284809) false = box12112_2_gram179_left := by decide +kernel

private def box12112_2_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram179_run0 0 0 3 6 (-62523397284809) true).map Grid.toRows)
private def box12112_2_gram179_right : Option (Grid 12) := box12112_2_gram179_rightRows.map Grid.ofRows
private theorem box12112_2_gram179_right_eq : splitChild? row12112Orientation.signs box12112_2_gram179_run0 0 0 3 6 (-62523397284809) true = box12112_2_gram179_right := by decide +kernel

private def box12112_2_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram179_left.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_2_gram180_run0 : Option (Grid 12) := box12112_2_gram180_run0Rows.map Grid.ofRows
private theorem box12112_2_gram180_run0_eq : (box12112_2_gram179_left.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_2_gram180_run0 := by decide +kernel

private theorem box12112_2_gram180_run : box12112_2_gram179_left.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_2_gram180_run0 :=
  box12112_2_gram180_run0_eq

private def box12112_2_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram180_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram180_left : Option (Grid 12) := box12112_2_gram180_leftRows.map Grid.ofRows
private theorem box12112_2_gram180_left_eq : splitChild? row12112Orientation.signs box12112_2_gram180_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram180_left := by decide +kernel

private def box12112_2_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram180_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram180_right : Option (Grid 12) := box12112_2_gram180_rightRows.map Grid.ofRows
private theorem box12112_2_gram180_right_eq : splitChild? row12112Orientation.signs box12112_2_gram180_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram180_right := by decide +kernel

private def box12112_2_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram180_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_2_gram181_run0 : Option (Grid 12) := box12112_2_gram181_run0Rows.map Grid.ofRows
private theorem box12112_2_gram181_run0_eq : (box12112_2_gram180_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_2_gram181_run0 := by decide +kernel

private theorem box12112_2_gram181_run : box12112_2_gram180_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_2_gram181_run0 :=
  box12112_2_gram181_run0_eq

private def box12112_2_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram181_run0 0 0 2 3 (31372113246133) false).map Grid.toRows)
private def box12112_2_gram181_left : Option (Grid 12) := box12112_2_gram181_leftRows.map Grid.ofRows
private theorem box12112_2_gram181_left_eq : splitChild? row12112Orientation.signs box12112_2_gram181_run0 0 0 2 3 (31372113246133) false = box12112_2_gram181_left := by decide +kernel

private def box12112_2_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram181_run0 0 0 2 3 (31372113246133) true).map Grid.toRows)
private def box12112_2_gram181_right : Option (Grid 12) := box12112_2_gram181_rightRows.map Grid.ofRows
private theorem box12112_2_gram181_right_eq : splitChild? row12112Orientation.signs box12112_2_gram181_run0 0 0 2 3 (31372113246133) true = box12112_2_gram181_right := by decide +kernel

private def box12112_2_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram181_left.bind (run row12112Orientation.signs 24 0x82969286927686b376b3b873b387b873b832b387b27676b39283b873b3729362b832b376b27676837283863292712130))).map Grid.toRows)
private def box12112_2_gram182_run0 : Option (Grid 12) := box12112_2_gram182_run0Rows.map Grid.ofRows
private theorem box12112_2_gram182_run0_eq : (box12112_2_gram181_left.bind (run row12112Orientation.signs 24 0x82969286927686b376b3b873b387b873b832b387b27676b39283b873b3729362b832b376b27676837283863292712130)) = box12112_2_gram182_run0 := by decide +kernel

private theorem box12112_2_gram182_run : box12112_2_gram181_left.bind (run row12112Orientation.signs 24 0x82969286927686b376b3b873b387b873b832b387b27676b39283b873b3729362b832b376b27676837283863292712130) = box12112_2_gram182_run0 :=
  box12112_2_gram182_run0_eq

def box12112_2_gram182 : Tree 12 := .close 24 0x82969286927686b376b3b873b387b873b832b387b27676b39283b873b3729362b832b376b27676837283863292712130
private theorem box12112_2_gram182_checked : box12112_2_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram181_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram182_run (by decide +kernel)

private def box12112_2_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram181_right.bind (run row12112Orientation.signs 9 0x619464804031438191828632813261322130))).map Grid.toRows)
private def box12112_2_gram183_run0 : Option (Grid 12) := box12112_2_gram183_run0Rows.map Grid.ofRows
private theorem box12112_2_gram183_run0_eq : (box12112_2_gram181_right.bind (run row12112Orientation.signs 9 0x619464804031438191828632813261322130)) = box12112_2_gram183_run0 := by decide +kernel

private theorem box12112_2_gram183_run : box12112_2_gram181_right.bind (run row12112Orientation.signs 9 0x619464804031438191828632813261322130) = box12112_2_gram183_run0 :=
  box12112_2_gram183_run0_eq

def box12112_2_gram183 : Tree 12 := .close 9 0x619464804031438191828632813261322130
private theorem box12112_2_gram183_checked : box12112_2_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram181_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram183_run (by decide +kernel)

def box12112_2_gram181 : Tree 12 := .split 1 0x7283 2 3 (31372113246133) box12112_2_gram182 box12112_2_gram183
private theorem box12112_2_gram181_checked : box12112_2_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram180_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram181_run box12112_2_gram181_left_eq box12112_2_gram181_right_eq box12112_2_gram182_checked box12112_2_gram183_checked

private def box12112_2_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram180_right.bind (run row12112Orientation.signs 10 0x63b77683863263b7768363b7768363b776838632))).map Grid.toRows)
private def box12112_2_gram184_run0 : Option (Grid 12) := box12112_2_gram184_run0Rows.map Grid.ofRows
private theorem box12112_2_gram184_run0_eq : (box12112_2_gram180_right.bind (run row12112Orientation.signs 10 0x63b77683863263b7768363b7768363b776838632)) = box12112_2_gram184_run0 := by decide +kernel

private theorem box12112_2_gram184_run : box12112_2_gram180_right.bind (run row12112Orientation.signs 10 0x63b77683863263b7768363b7768363b776838632) = box12112_2_gram184_run0 :=
  box12112_2_gram184_run0_eq

def box12112_2_gram184 : Tree 12 := .close 10 0x63b77683863263b7768363b7768363b776838632
private theorem box12112_2_gram184_checked : box12112_2_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram180_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram184_run (by decide +kernel)

def box12112_2_gram180 : Tree 12 := .split 3 0x6130b2636032 2 8 (-85803722768117) box12112_2_gram181 box12112_2_gram184
private theorem box12112_2_gram180_checked : box12112_2_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram179_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram180_run box12112_2_gram180_left_eq box12112_2_gram180_right_eq box12112_2_gram181_checked box12112_2_gram184_checked

private def box12112_2_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram179_right.bind (run row12112Orientation.signs 7 0x9283936292867683863286526532))).map Grid.toRows)
private def box12112_2_gram185_run0 : Option (Grid 12) := box12112_2_gram185_run0Rows.map Grid.ofRows
private theorem box12112_2_gram185_run0_eq : (box12112_2_gram179_right.bind (run row12112Orientation.signs 7 0x9283936292867683863286526532)) = box12112_2_gram185_run0 := by decide +kernel

private theorem box12112_2_gram185_run : box12112_2_gram179_right.bind (run row12112Orientation.signs 7 0x9283936292867683863286526532) = box12112_2_gram185_run0 :=
  box12112_2_gram185_run0_eq

private def box12112_2_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram185_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram185_left : Option (Grid 12) := box12112_2_gram185_leftRows.map Grid.ofRows
private theorem box12112_2_gram185_left_eq : splitChild? row12112Orientation.signs box12112_2_gram185_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram185_left := by decide +kernel

private def box12112_2_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram185_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram185_right : Option (Grid 12) := box12112_2_gram185_rightRows.map Grid.ofRows
private theorem box12112_2_gram185_right_eq : splitChild? row12112Orientation.signs box12112_2_gram185_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram185_right := by decide +kernel

private def box12112_2_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram185_left.bind (run row12112Orientation.signs 28 0x9286927686b376b3b8737263b38776b3b873b863b387b873b863b387b873b863b387b873b832b387b873b832b387b832b873b372b2767283))).map Grid.toRows)
private def box12112_2_gram186_run0 : Option (Grid 12) := box12112_2_gram186_run0Rows.map Grid.ofRows
private theorem box12112_2_gram186_run0_eq : (box12112_2_gram185_left.bind (run row12112Orientation.signs 28 0x9286927686b376b3b8737263b38776b3b873b863b387b873b863b387b873b863b387b873b832b387b873b832b387b832b873b372b2767283)) = box12112_2_gram186_run0 := by decide +kernel

private theorem box12112_2_gram186_run : box12112_2_gram185_left.bind (run row12112Orientation.signs 28 0x9286927686b376b3b8737263b38776b3b873b863b387b873b863b387b873b863b387b873b832b387b873b832b387b832b873b372b2767283) = box12112_2_gram186_run0 :=
  box12112_2_gram186_run0_eq

def box12112_2_gram186 : Tree 12 := .close 28 0x9286927686b376b3b8737263b38776b3b873b863b387b873b863b387b873b863b387b873b832b387b873b832b387b832b873b372b2767283
private theorem box12112_2_gram186_checked : box12112_2_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram185_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram186_run (by decide +kernel)

private def box12112_2_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram185_right.bind (run row12112Orientation.signs 11 0x32b772b67683b273b263863263b7b376768372838632))).map Grid.toRows)
private def box12112_2_gram187_run0 : Option (Grid 12) := box12112_2_gram187_run0Rows.map Grid.ofRows
private theorem box12112_2_gram187_run0_eq : (box12112_2_gram185_right.bind (run row12112Orientation.signs 11 0x32b772b67683b273b263863263b7b376768372838632)) = box12112_2_gram187_run0 := by decide +kernel

private theorem box12112_2_gram187_run : box12112_2_gram185_right.bind (run row12112Orientation.signs 11 0x32b772b67683b273b263863263b7b376768372838632) = box12112_2_gram187_run0 :=
  box12112_2_gram187_run0_eq

def box12112_2_gram187 : Tree 12 := .close 11 0x32b772b67683b273b263863263b7b376768372838632
private theorem box12112_2_gram187_checked : box12112_2_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram185_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram187_run (by decide +kernel)

def box12112_2_gram185 : Tree 12 := .split 7 0x9283936292867683863286526532 2 8 (-85803722768117) box12112_2_gram186 box12112_2_gram187
private theorem box12112_2_gram185_checked : box12112_2_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram179_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram185_run box12112_2_gram185_left_eq box12112_2_gram185_right_eq box12112_2_gram186_checked box12112_2_gram187_checked

def box12112_2_gram179 : Tree 12 := .split 2 0x86526532 3 6 (-62523397284809) box12112_2_gram180 box12112_2_gram185
private theorem box12112_2_gram179_checked : box12112_2_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram178_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram179_run box12112_2_gram179_left_eq box12112_2_gram179_right_eq box12112_2_gram180_checked box12112_2_gram185_checked

private def box12112_2_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram178_right.bind (run row12112Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box12112_2_gram188_run0 : Option (Grid 12) := box12112_2_gram188_run0Rows.map Grid.ofRows
private theorem box12112_2_gram188_run0_eq : (box12112_2_gram178_right.bind (run row12112Orientation.signs 2 0x61202130)) = box12112_2_gram188_run0 := by decide +kernel

private theorem box12112_2_gram188_run : box12112_2_gram178_right.bind (run row12112Orientation.signs 2 0x61202130) = box12112_2_gram188_run0 :=
  box12112_2_gram188_run0_eq

private def box12112_2_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram188_run0 0 0 3 6 (-62523397284809) false).map Grid.toRows)
private def box12112_2_gram188_left : Option (Grid 12) := box12112_2_gram188_leftRows.map Grid.ofRows
private theorem box12112_2_gram188_left_eq : splitChild? row12112Orientation.signs box12112_2_gram188_run0 0 0 3 6 (-62523397284809) false = box12112_2_gram188_left := by decide +kernel

private def box12112_2_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram188_run0 0 0 3 6 (-62523397284809) true).map Grid.toRows)
private def box12112_2_gram188_right : Option (Grid 12) := box12112_2_gram188_rightRows.map Grid.ofRows
private theorem box12112_2_gram188_right_eq : splitChild? row12112Orientation.signs box12112_2_gram188_run0 0 0 3 6 (-62523397284809) true = box12112_2_gram188_right := by decide +kernel

private theorem box12112_2_gram189_run : box12112_2_gram188_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram188_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram188_left

private def box12112_2_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram188_left 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram189_left : Option (Grid 12) := box12112_2_gram189_leftRows.map Grid.ofRows
private theorem box12112_2_gram189_left_eq : splitChild? row12112Orientation.signs box12112_2_gram188_left 0 0 2 8 (-85803722768117) false = box12112_2_gram189_left := by decide +kernel

private def box12112_2_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram188_left 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram189_right : Option (Grid 12) := box12112_2_gram189_rightRows.map Grid.ofRows
private theorem box12112_2_gram189_right_eq : splitChild? row12112Orientation.signs box12112_2_gram188_left 0 0 2 8 (-85803722768117) true = box12112_2_gram189_right := by decide +kernel

private def box12112_2_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram189_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_2_gram190_run0 : Option (Grid 12) := box12112_2_gram190_run0Rows.map Grid.ofRows
private theorem box12112_2_gram190_run0_eq : (box12112_2_gram189_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_2_gram190_run0 := by decide +kernel

private theorem box12112_2_gram190_run : box12112_2_gram189_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_2_gram190_run0 :=
  box12112_2_gram190_run0_eq

private def box12112_2_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram190_run0 0 0 2 3 (64754871279119) false).map Grid.toRows)
private def box12112_2_gram190_left : Option (Grid 12) := box12112_2_gram190_leftRows.map Grid.ofRows
private theorem box12112_2_gram190_left_eq : splitChild? row12112Orientation.signs box12112_2_gram190_run0 0 0 2 3 (64754871279119) false = box12112_2_gram190_left := by decide +kernel

private def box12112_2_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram190_run0 0 0 2 3 (64754871279119) true).map Grid.toRows)
private def box12112_2_gram190_right : Option (Grid 12) := box12112_2_gram190_rightRows.map Grid.ofRows
private theorem box12112_2_gram190_right_eq : splitChild? row12112Orientation.signs box12112_2_gram190_run0 0 0 2 3 (64754871279119) true = box12112_2_gram190_right := by decide +kernel

private def box12112_2_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram190_left.bind (run row12112Orientation.signs 11 0x82969285865265989563538295629362863265329271))).map Grid.toRows)
private def box12112_2_gram191_run0 : Option (Grid 12) := box12112_2_gram191_run0Rows.map Grid.ofRows
private theorem box12112_2_gram191_run0_eq : (box12112_2_gram190_left.bind (run row12112Orientation.signs 11 0x82969285865265989563538295629362863265329271)) = box12112_2_gram191_run0 := by decide +kernel

private theorem box12112_2_gram191_run : box12112_2_gram190_left.bind (run row12112Orientation.signs 11 0x82969285865265989563538295629362863265329271) = box12112_2_gram191_run0 :=
  box12112_2_gram191_run0_eq

def box12112_2_gram191 : Tree 12 := .close 11 0x82969285865265989563538295629362863265329271
private theorem box12112_2_gram191_checked : box12112_2_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram190_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram191_run (by decide +kernel)

private def box12112_2_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram190_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130))).map Grid.toRows)
private def box12112_2_gram192_run0 : Option (Grid 12) := box12112_2_gram192_run0Rows.map Grid.ofRows
private theorem box12112_2_gram192_run0_eq : (box12112_2_gram190_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130)) = box12112_2_gram192_run0 := by decide +kernel

private theorem box12112_2_gram192_run : box12112_2_gram190_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130) = box12112_2_gram192_run0 :=
  box12112_2_gram192_run0_eq

def box12112_2_gram192 : Tree 12 := .close 8 0x82969285956395628632653292712130
private theorem box12112_2_gram192_checked : box12112_2_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram190_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram192_run (by decide +kernel)

def box12112_2_gram190 : Tree 12 := .split 1 0x7283 2 3 (64754871279119) box12112_2_gram191 box12112_2_gram192
private theorem box12112_2_gram190_checked : box12112_2_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram189_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram190_run box12112_2_gram190_left_eq box12112_2_gram190_right_eq box12112_2_gram191_checked box12112_2_gram192_checked

private def box12112_2_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram189_right.bind (run row12112Orientation.signs 8 0x50215132728142857283518391828132))).map Grid.toRows)
private def box12112_2_gram193_run0 : Option (Grid 12) := box12112_2_gram193_run0Rows.map Grid.ofRows
private theorem box12112_2_gram193_run0_eq : (box12112_2_gram189_right.bind (run row12112Orientation.signs 8 0x50215132728142857283518391828132)) = box12112_2_gram193_run0 := by decide +kernel

private theorem box12112_2_gram193_run : box12112_2_gram189_right.bind (run row12112Orientation.signs 8 0x50215132728142857283518391828132) = box12112_2_gram193_run0 :=
  box12112_2_gram193_run0_eq

private def box12112_2_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram193_run0 0 0 2 3 (64754871279119) false).map Grid.toRows)
private def box12112_2_gram193_left : Option (Grid 12) := box12112_2_gram193_leftRows.map Grid.ofRows
private theorem box12112_2_gram193_left_eq : splitChild? row12112Orientation.signs box12112_2_gram193_run0 0 0 2 3 (64754871279119) false = box12112_2_gram193_left := by decide +kernel

private def box12112_2_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram193_run0 0 0 2 3 (64754871279119) true).map Grid.toRows)
private def box12112_2_gram193_right : Option (Grid 12) := box12112_2_gram193_rightRows.map Grid.ofRows
private theorem box12112_2_gram193_right_eq : splitChild? row12112Orientation.signs box12112_2_gram193_run0 0 0 2 3 (64754871279119) true = box12112_2_gram193_right := by decide +kernel

private def box12112_2_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram193_left.bind (run row12112Orientation.signs 17 0x84314321846043104210807370814031863270324381728386526532813260322130))).map Grid.toRows)
private def box12112_2_gram194_run0 : Option (Grid 12) := box12112_2_gram194_run0Rows.map Grid.ofRows
private theorem box12112_2_gram194_run0_eq : (box12112_2_gram193_left.bind (run row12112Orientation.signs 17 0x84314321846043104210807370814031863270324381728386526532813260322130)) = box12112_2_gram194_run0 := by decide +kernel

private theorem box12112_2_gram194_run : box12112_2_gram193_left.bind (run row12112Orientation.signs 17 0x84314321846043104210807370814031863270324381728386526532813260322130) = box12112_2_gram194_run0 :=
  box12112_2_gram194_run0_eq

def box12112_2_gram194 : Tree 12 := .close 17 0x84314321846043104210807370814031863270324381728386526532813260322130
private theorem box12112_2_gram194_checked : box12112_2_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram193_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram194_run (by decide +kernel)

private def box12112_2_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram193_right.bind (run row12112Orientation.signs 32 0x84628452428142518690648084a9a98595639071a821a285a19465829182a82154969286a2518690a194918293629062928686329071865290526532703250329271728371839563538291825182956293626532813251328032603292712130))).map Grid.toRows)
private def box12112_2_gram195_run0 : Option (Grid 12) := box12112_2_gram195_run0Rows.map Grid.ofRows
private theorem box12112_2_gram195_run0_eq : (box12112_2_gram193_right.bind (run row12112Orientation.signs 32 0x84628452428142518690648084a9a98595639071a821a285a19465829182a82154969286a2518690a194918293629062928686329071865290526532703250329271728371839563538291825182956293626532813251328032603292712130)) = box12112_2_gram195_run0 := by decide +kernel

private def box12112_2_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram195_run0.bind (run row12112Orientation.signs 16 0x84628452428142518690648084a9a98595639071a821a285a19465829182a821))).map Grid.toRows)
private def box12112_2_gram195_run32 : Option (Grid 12) := box12112_2_gram195_run32Rows.map Grid.ofRows
private theorem box12112_2_gram195_run32_eq : (box12112_2_gram195_run0.bind (run row12112Orientation.signs 16 0x84628452428142518690648084a9a98595639071a821a285a19465829182a821)) = box12112_2_gram195_run32 := by decide +kernel

private theorem box12112_2_gram195_run : box12112_2_gram193_right.bind (run row12112Orientation.signs 48 0x84628452428142518690648084a9a98595639071a821a285a19465829182a82154969286a2518690a194918293629062928686329071865290526532703250329271728371839563538291825182956293626532813251328032603292712130) = box12112_2_gram195_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x84628452428142518690648084a9a98595639071a821a285a19465829182a82154969286a2518690a194918293629062928686329071865290526532703250329271728371839563538291825182956293626532813251328032603292712130 box12112_2_gram195_run0_eq (box12112_2_gram195_run32_eq)

def box12112_2_gram195 : Tree 12 := .close 48 0x84628452428142518690648084a9a98595639071a821a285a19465829182a82154969286a2518690a194918293629062928686329071865290526532703250329271728371839563538291825182956293626532813251328032603292712130
private theorem box12112_2_gram195_checked : box12112_2_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram193_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram195_run (by decide +kernel)

def box12112_2_gram193 : Tree 12 := .split 8 0x50215132728142857283518391828132 2 3 (64754871279119) box12112_2_gram194 box12112_2_gram195
private theorem box12112_2_gram193_checked : box12112_2_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram189_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram193_run box12112_2_gram193_left_eq box12112_2_gram193_right_eq box12112_2_gram194_checked box12112_2_gram195_checked

def box12112_2_gram189 : Tree 12 := .split 0 0x0 2 8 (-85803722768117) box12112_2_gram190 box12112_2_gram193
private theorem box12112_2_gram189_checked : box12112_2_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram188_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram189_run box12112_2_gram189_left_eq box12112_2_gram189_right_eq box12112_2_gram190_checked box12112_2_gram193_checked

private def box12112_2_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram188_right.bind (run row12112Orientation.signs 4 0x7263506365326032))).map Grid.toRows)
private def box12112_2_gram196_run0 : Option (Grid 12) := box12112_2_gram196_run0Rows.map Grid.ofRows
private theorem box12112_2_gram196_run0_eq : (box12112_2_gram188_right.bind (run row12112Orientation.signs 4 0x7263506365326032)) = box12112_2_gram196_run0 := by decide +kernel

private theorem box12112_2_gram196_run : box12112_2_gram188_right.bind (run row12112Orientation.signs 4 0x7263506365326032) = box12112_2_gram196_run0 :=
  box12112_2_gram196_run0_eq

private def box12112_2_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram196_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram196_left : Option (Grid 12) := box12112_2_gram196_leftRows.map Grid.ofRows
private theorem box12112_2_gram196_left_eq : splitChild? row12112Orientation.signs box12112_2_gram196_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram196_left := by decide +kernel

private def box12112_2_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram196_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram196_right : Option (Grid 12) := box12112_2_gram196_rightRows.map Grid.ofRows
private theorem box12112_2_gram196_right_eq : splitChild? row12112Orientation.signs box12112_2_gram196_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram196_right := by decide +kernel

private def box12112_2_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram196_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_2_gram197_run0 : Option (Grid 12) := box12112_2_gram197_run0Rows.map Grid.ofRows
private theorem box12112_2_gram197_run0_eq : (box12112_2_gram196_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_2_gram197_run0 := by decide +kernel

private theorem box12112_2_gram197_run : box12112_2_gram196_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_2_gram197_run0 :=
  box12112_2_gram197_run0_eq

private def box12112_2_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram197_run0 0 0 2 3 (64754871279119) false).map Grid.toRows)
private def box12112_2_gram197_left : Option (Grid 12) := box12112_2_gram197_leftRows.map Grid.ofRows
private theorem box12112_2_gram197_left_eq : splitChild? row12112Orientation.signs box12112_2_gram197_run0 0 0 2 3 (64754871279119) false = box12112_2_gram197_left := by decide +kernel

private def box12112_2_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram197_run0 0 0 2 3 (64754871279119) true).map Grid.toRows)
private def box12112_2_gram197_right : Option (Grid 12) := box12112_2_gram197_rightRows.map Grid.ofRows
private theorem box12112_2_gram197_right_eq : splitChild? row12112Orientation.signs box12112_2_gram197_run0 0 0 2 3 (64754871279119) true = box12112_2_gram197_right := by decide +kernel

private def box12112_2_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram197_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b27676838632927172839182865265328132))).map Grid.toRows)
private def box12112_2_gram198_run0 : Option (Grid 12) := box12112_2_gram198_run0Rows.map Grid.ofRows
private theorem box12112_2_gram198_run0_eq : (box12112_2_gram197_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b27676838632927172839182865265328132)) = box12112_2_gram198_run0 := by decide +kernel

private theorem box12112_2_gram198_run : box12112_2_gram197_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b27676838632927172839182865265328132) = box12112_2_gram198_run0 :=
  box12112_2_gram198_run0_eq

private def box12112_2_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram198_run0 0 0 3 6 (-50393150271913) false).map Grid.toRows)
private def box12112_2_gram198_left : Option (Grid 12) := box12112_2_gram198_leftRows.map Grid.ofRows
private theorem box12112_2_gram198_left_eq : splitChild? row12112Orientation.signs box12112_2_gram198_run0 0 0 3 6 (-50393150271913) false = box12112_2_gram198_left := by decide +kernel

private def box12112_2_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram198_run0 0 0 3 6 (-50393150271913) true).map Grid.toRows)
private def box12112_2_gram198_right : Option (Grid 12) := box12112_2_gram198_rightRows.map Grid.ofRows
private theorem box12112_2_gram198_right_eq : splitChild? row12112Orientation.signs box12112_2_gram198_run0 0 0 3 6 (-50393150271913) true = box12112_2_gram198_right := by decide +kernel

private def box12112_2_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram198_left.bind (run row12112Orientation.signs 32 0x98628632829692869276728386328296927676b3b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b3727683b2639263b37293628632))).map Grid.toRows)
private def box12112_2_gram199_run0 : Option (Grid 12) := box12112_2_gram199_run0Rows.map Grid.ofRows
private theorem box12112_2_gram199_run0_eq : (box12112_2_gram198_left.bind (run row12112Orientation.signs 32 0x98628632829692869276728386328296927676b3b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b3727683b2639263b37293628632)) = box12112_2_gram199_run0 := by decide +kernel

private def box12112_2_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram199_run0.bind (run row12112Orientation.signs 3 0x986286328296))).map Grid.toRows)
private def box12112_2_gram199_run32 : Option (Grid 12) := box12112_2_gram199_run32Rows.map Grid.ofRows
private theorem box12112_2_gram199_run32_eq : (box12112_2_gram199_run0.bind (run row12112Orientation.signs 3 0x986286328296)) = box12112_2_gram199_run32 := by decide +kernel

private theorem box12112_2_gram199_run : box12112_2_gram198_left.bind (run row12112Orientation.signs 35 0x98628632829692869276728386328296927676b3b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b3727683b2639263b37293628632) = box12112_2_gram199_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x98628632829692869276728386328296927676b3b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b3727683b2639263b37293628632 box12112_2_gram199_run0_eq (box12112_2_gram199_run32_eq)

def box12112_2_gram199 : Tree 12 := .close 35 0x98628632829692869276728386328296927676b3b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b3727683b2639263b37293628632
private theorem box12112_2_gram199_checked : box12112_2_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram198_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram199_run (by decide +kernel)

private def box12112_2_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram198_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032))).map Grid.toRows)
private def box12112_2_gram200_run0 : Option (Grid 12) := box12112_2_gram200_run0Rows.map Grid.ofRows
private theorem box12112_2_gram200_run0_eq : (box12112_2_gram198_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032)) = box12112_2_gram200_run0 := by decide +kernel

private theorem box12112_2_gram200_run : box12112_2_gram198_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032) = box12112_2_gram200_run0 :=
  box12112_2_gram200_run0_eq

def box12112_2_gram200 : Tree 12 := .close 9 0x619491848461619464808063863261326032
private theorem box12112_2_gram200_checked : box12112_2_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram198_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram200_run (by decide +kernel)

def box12112_2_gram198 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b27676838632927172839182865265328132 3 6 (-50393150271913) box12112_2_gram199 box12112_2_gram200
private theorem box12112_2_gram198_checked : box12112_2_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram197_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram198_run box12112_2_gram198_left_eq box12112_2_gram198_right_eq box12112_2_gram199_checked box12112_2_gram200_checked

private def box12112_2_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram197_right.bind (run row12112Orientation.signs 13 0x9271907171327032728391829062863281328032603292712130))).map Grid.toRows)
private def box12112_2_gram201_run0 : Option (Grid 12) := box12112_2_gram201_run0Rows.map Grid.ofRows
private theorem box12112_2_gram201_run0_eq : (box12112_2_gram197_right.bind (run row12112Orientation.signs 13 0x9271907171327032728391829062863281328032603292712130)) = box12112_2_gram201_run0 := by decide +kernel

private theorem box12112_2_gram201_run : box12112_2_gram197_right.bind (run row12112Orientation.signs 13 0x9271907171327032728391829062863281328032603292712130) = box12112_2_gram201_run0 :=
  box12112_2_gram201_run0_eq

private def box12112_2_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram201_run0 0 0 3 6 (-50393150271913) false).map Grid.toRows)
private def box12112_2_gram201_left : Option (Grid 12) := box12112_2_gram201_leftRows.map Grid.ofRows
private theorem box12112_2_gram201_left_eq : splitChild? row12112Orientation.signs box12112_2_gram201_run0 0 0 3 6 (-50393150271913) false = box12112_2_gram201_left := by decide +kernel

private def box12112_2_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram201_run0 0 0 3 6 (-50393150271913) true).map Grid.toRows)
private def box12112_2_gram201_right : Option (Grid 12) := box12112_2_gram201_rightRows.map Grid.ofRows
private theorem box12112_2_gram201_right_eq : splitChild? row12112Orientation.signs box12112_2_gram201_run0 0 0 3 6 (-50393150271913) true = box12112_2_gram201_right := by decide +kernel

private def box12112_2_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram201_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_2_gram202_run0 : Option (Grid 12) := box12112_2_gram202_run0Rows.map Grid.ofRows
private theorem box12112_2_gram202_run0_eq : (box12112_2_gram201_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_2_gram202_run0 := by decide +kernel

private theorem box12112_2_gram202_run : box12112_2_gram201_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_2_gram202_run0 :=
  box12112_2_gram202_run0_eq

def box12112_2_gram202 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_2_gram202_checked : box12112_2_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram201_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram202_run (by decide +kernel)

private def box12112_2_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram201_right.bind (run row12112Orientation.signs 26 0x81646483849184618690648061989086906391829082936290525032869095869286806386909063936286526532613260326130))).map Grid.toRows)
private def box12112_2_gram203_run0 : Option (Grid 12) := box12112_2_gram203_run0Rows.map Grid.ofRows
private theorem box12112_2_gram203_run0_eq : (box12112_2_gram201_right.bind (run row12112Orientation.signs 26 0x81646483849184618690648061989086906391829082936290525032869095869286806386909063936286526532613260326130)) = box12112_2_gram203_run0 := by decide +kernel

private theorem box12112_2_gram203_run : box12112_2_gram201_right.bind (run row12112Orientation.signs 26 0x81646483849184618690648061989086906391829082936290525032869095869286806386909063936286526532613260326130) = box12112_2_gram203_run0 :=
  box12112_2_gram203_run0_eq

def box12112_2_gram203 : Tree 12 := .close 26 0x81646483849184618690648061989086906391829082936290525032869095869286806386909063936286526532613260326130
private theorem box12112_2_gram203_checked : box12112_2_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram201_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram203_run (by decide +kernel)

def box12112_2_gram201 : Tree 12 := .split 13 0x9271907171327032728391829062863281328032603292712130 3 6 (-50393150271913) box12112_2_gram202 box12112_2_gram203
private theorem box12112_2_gram201_checked : box12112_2_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram197_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram201_run box12112_2_gram201_left_eq box12112_2_gram201_right_eq box12112_2_gram202_checked box12112_2_gram203_checked

def box12112_2_gram197 : Tree 12 := .split 1 0x7283 2 3 (64754871279119) box12112_2_gram198 box12112_2_gram201
private theorem box12112_2_gram197_checked : box12112_2_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram196_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram197_run box12112_2_gram197_left_eq box12112_2_gram197_right_eq box12112_2_gram198_checked box12112_2_gram201_checked

private def box12112_2_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram196_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_2_gram204_run0 : Option (Grid 12) := box12112_2_gram204_run0Rows.map Grid.ofRows
private theorem box12112_2_gram204_run0_eq : (box12112_2_gram196_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_2_gram204_run0 := by decide +kernel

private theorem box12112_2_gram204_run : box12112_2_gram196_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_2_gram204_run0 :=
  box12112_2_gram204_run0_eq

private def box12112_2_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram204_run0 0 0 2 3 (64754871279119) false).map Grid.toRows)
private def box12112_2_gram204_left : Option (Grid 12) := box12112_2_gram204_leftRows.map Grid.ofRows
private theorem box12112_2_gram204_left_eq : splitChild? row12112Orientation.signs box12112_2_gram204_run0 0 0 2 3 (64754871279119) false = box12112_2_gram204_left := by decide +kernel

private def box12112_2_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram204_run0 0 0 2 3 (64754871279119) true).map Grid.toRows)
private def box12112_2_gram204_right : Option (Grid 12) := box12112_2_gram204_rightRows.map Grid.ofRows
private theorem box12112_2_gram204_right_eq : splitChild? row12112Orientation.signs box12112_2_gram204_run0 0 0 2 3 (64754871279119) true = box12112_2_gram204_right := by decide +kernel

private def box12112_2_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram204_left.bind (run row12112Orientation.signs 11 0x61949184846161946480918286328132613280326032))).map Grid.toRows)
private def box12112_2_gram205_run0 : Option (Grid 12) := box12112_2_gram205_run0Rows.map Grid.ofRows
private theorem box12112_2_gram205_run0_eq : (box12112_2_gram204_left.bind (run row12112Orientation.signs 11 0x61949184846161946480918286328132613280326032)) = box12112_2_gram205_run0 := by decide +kernel

private theorem box12112_2_gram205_run : box12112_2_gram204_left.bind (run row12112Orientation.signs 11 0x61949184846161946480918286328132613280326032) = box12112_2_gram205_run0 :=
  box12112_2_gram205_run0_eq

def box12112_2_gram205 : Tree 12 := .close 11 0x61949184846161946480918286328132613280326032
private theorem box12112_2_gram205_checked : box12112_2_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram204_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram205_run (by decide +kernel)

private def box12112_2_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram204_right.bind (run row12112Orientation.signs 10 0x3261619464806130918286328132803260322130))).map Grid.toRows)
private def box12112_2_gram206_run0 : Option (Grid 12) := box12112_2_gram206_run0Rows.map Grid.ofRows
private theorem box12112_2_gram206_run0_eq : (box12112_2_gram204_right.bind (run row12112Orientation.signs 10 0x3261619464806130918286328132803260322130)) = box12112_2_gram206_run0 := by decide +kernel

private theorem box12112_2_gram206_run : box12112_2_gram204_right.bind (run row12112Orientation.signs 10 0x3261619464806130918286328132803260322130) = box12112_2_gram206_run0 :=
  box12112_2_gram206_run0_eq

def box12112_2_gram206 : Tree 12 := .close 10 0x3261619464806130918286328132803260322130
private theorem box12112_2_gram206_checked : box12112_2_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram204_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram206_run (by decide +kernel)

def box12112_2_gram204 : Tree 12 := .split 1 0x8652 2 3 (64754871279119) box12112_2_gram205 box12112_2_gram206
private theorem box12112_2_gram204_checked : box12112_2_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram196_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram204_run box12112_2_gram204_left_eq box12112_2_gram204_right_eq box12112_2_gram205_checked box12112_2_gram206_checked

def box12112_2_gram196 : Tree 12 := .split 4 0x7263506365326032 2 8 (-85803722768117) box12112_2_gram197 box12112_2_gram204
private theorem box12112_2_gram196_checked : box12112_2_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram188_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram196_run box12112_2_gram196_left_eq box12112_2_gram196_right_eq box12112_2_gram197_checked box12112_2_gram204_checked

def box12112_2_gram188 : Tree 12 := .split 2 0x61202130 3 6 (-62523397284809) box12112_2_gram189 box12112_2_gram196
private theorem box12112_2_gram188_checked : box12112_2_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram178_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram188_run box12112_2_gram188_left_eq box12112_2_gram188_right_eq box12112_2_gram189_checked box12112_2_gram196_checked

def box12112_2_gram178 : Tree 12 := .split 0 0x0 2 3 (48063492262626) box12112_2_gram179 box12112_2_gram188
private theorem box12112_2_gram178_checked : box12112_2_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram177_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram178_run box12112_2_gram178_left_eq box12112_2_gram178_right_eq box12112_2_gram179_checked box12112_2_gram188_checked

private def box12112_2_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram177_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_2_gram207_run0 : Option (Grid 12) := box12112_2_gram207_run0Rows.map Grid.ofRows
private theorem box12112_2_gram207_run0_eq : (box12112_2_gram177_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_2_gram207_run0 := by decide +kernel

private theorem box12112_2_gram207_run : box12112_2_gram177_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_2_gram207_run0 :=
  box12112_2_gram207_run0_eq

private def box12112_2_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram207_run0 0 0 2 3 (48063492262626) false).map Grid.toRows)
private def box12112_2_gram207_left : Option (Grid 12) := box12112_2_gram207_leftRows.map Grid.ofRows
private theorem box12112_2_gram207_left_eq : splitChild? row12112Orientation.signs box12112_2_gram207_run0 0 0 2 3 (48063492262626) false = box12112_2_gram207_left := by decide +kernel

private def box12112_2_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram207_run0 0 0 2 3 (48063492262626) true).map Grid.toRows)
private def box12112_2_gram207_right : Option (Grid 12) := box12112_2_gram207_rightRows.map Grid.ofRows
private theorem box12112_2_gram207_right_eq : splitChild? row12112Orientation.signs box12112_2_gram207_run0 0 0 2 3 (48063492262626) true = box12112_2_gram207_right := by decide +kernel

private def box12112_2_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram207_left.bind (run row12112Orientation.signs 17 0x80414031842121804298928380739362813270324381927121807283813272302130))).map Grid.toRows)
private def box12112_2_gram208_run0 : Option (Grid 12) := box12112_2_gram208_run0Rows.map Grid.ofRows
private theorem box12112_2_gram208_run0_eq : (box12112_2_gram207_left.bind (run row12112Orientation.signs 17 0x80414031842121804298928380739362813270324381927121807283813272302130)) = box12112_2_gram208_run0 := by decide +kernel

private theorem box12112_2_gram208_run : box12112_2_gram207_left.bind (run row12112Orientation.signs 17 0x80414031842121804298928380739362813270324381927121807283813272302130) = box12112_2_gram208_run0 :=
  box12112_2_gram208_run0_eq

def box12112_2_gram208 : Tree 12 := .close 17 0x80414031842121804298928380739362813270324381927121807283813272302130
private theorem box12112_2_gram208_checked : box12112_2_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram207_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram208_run (by decide +kernel)

private def box12112_2_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram207_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_2_gram209_run0 : Option (Grid 12) := box12112_2_gram209_run0Rows.map Grid.ofRows
private theorem box12112_2_gram209_run0_eq : (box12112_2_gram207_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_2_gram209_run0 := by decide +kernel

private theorem box12112_2_gram209_run : box12112_2_gram207_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_2_gram209_run0 :=
  box12112_2_gram209_run0_eq

def box12112_2_gram209 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_2_gram209_checked : box12112_2_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram207_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram209_run (by decide +kernel)

def box12112_2_gram207 : Tree 12 := .split 1 0x4285 2 3 (48063492262626) box12112_2_gram208 box12112_2_gram209
private theorem box12112_2_gram207_checked : box12112_2_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram177_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram207_run box12112_2_gram207_left_eq box12112_2_gram207_right_eq box12112_2_gram208_checked box12112_2_gram209_checked

def box12112_2_gram177 : Tree 12 := .split 2 0xb2637263 2 8 (-62096059921958) box12112_2_gram178 box12112_2_gram207
private theorem box12112_2_gram177_checked : box12112_2_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram176_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram177_run box12112_2_gram177_left_eq box12112_2_gram177_right_eq box12112_2_gram178_checked box12112_2_gram207_checked

private def box12112_2_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram176_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
private def box12112_2_gram210_run0 : Option (Grid 12) := box12112_2_gram210_run0Rows.map Grid.ofRows
private theorem box12112_2_gram210_run0_eq : (box12112_2_gram176_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_2_gram210_run0 := by decide +kernel

private theorem box12112_2_gram210_run : box12112_2_gram176_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_2_gram210_run0 :=
  box12112_2_gram210_run0_eq

private def box12112_2_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram210_run0 0 0 2 8 (-62096059921958) false).map Grid.toRows)
private def box12112_2_gram210_left : Option (Grid 12) := box12112_2_gram210_leftRows.map Grid.ofRows
private theorem box12112_2_gram210_left_eq : splitChild? row12112Orientation.signs box12112_2_gram210_run0 0 0 2 8 (-62096059921958) false = box12112_2_gram210_left := by decide +kernel

private def box12112_2_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram210_run0 0 0 2 8 (-62096059921958) true).map Grid.toRows)
private def box12112_2_gram210_right : Option (Grid 12) := box12112_2_gram210_rightRows.map Grid.ofRows
private theorem box12112_2_gram210_right_eq : splitChild? row12112Orientation.signs box12112_2_gram210_run0 0 0 2 8 (-62096059921958) true = box12112_2_gram210_right := by decide +kernel

private def box12112_2_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram210_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_2_gram211_run0 : Option (Grid 12) := box12112_2_gram211_run0Rows.map Grid.ofRows
private theorem box12112_2_gram211_run0_eq : (box12112_2_gram210_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_2_gram211_run0 := by decide +kernel

private theorem box12112_2_gram211_run : box12112_2_gram210_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_2_gram211_run0 :=
  box12112_2_gram211_run0_eq

private def box12112_2_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram211_run0 0 0 2 3 (48063492262626) false).map Grid.toRows)
private def box12112_2_gram211_left : Option (Grid 12) := box12112_2_gram211_leftRows.map Grid.ofRows
private theorem box12112_2_gram211_left_eq : splitChild? row12112Orientation.signs box12112_2_gram211_run0 0 0 2 3 (48063492262626) false = box12112_2_gram211_left := by decide +kernel

private def box12112_2_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram211_run0 0 0 2 3 (48063492262626) true).map Grid.toRows)
private def box12112_2_gram211_right : Option (Grid 12) := box12112_2_gram211_rightRows.map Grid.ofRows
private theorem box12112_2_gram211_right_eq : splitChild? row12112Orientation.signs box12112_2_gram211_run0 0 0 2 3 (48063492262626) true = box12112_2_gram211_right := by decide +kernel

private def box12112_2_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram211_left.bind (run row12112Orientation.signs 8 0x512053865086b2738632728386526532))).map Grid.toRows)
private def box12112_2_gram212_run0 : Option (Grid 12) := box12112_2_gram212_run0Rows.map Grid.ofRows
private theorem box12112_2_gram212_run0_eq : (box12112_2_gram211_left.bind (run row12112Orientation.signs 8 0x512053865086b2738632728386526532)) = box12112_2_gram212_run0 := by decide +kernel

private theorem box12112_2_gram212_run : box12112_2_gram211_left.bind (run row12112Orientation.signs 8 0x512053865086b2738632728386526532) = box12112_2_gram212_run0 :=
  box12112_2_gram212_run0_eq

private def box12112_2_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram212_run0 0 0 3 6 (-14002409233223) false).map Grid.toRows)
private def box12112_2_gram212_left : Option (Grid 12) := box12112_2_gram212_leftRows.map Grid.ofRows
private theorem box12112_2_gram212_left_eq : splitChild? row12112Orientation.signs box12112_2_gram212_run0 0 0 3 6 (-14002409233223) false = box12112_2_gram212_left := by decide +kernel

private def box12112_2_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram212_run0 0 0 3 6 (-14002409233223) true).map Grid.toRows)
private def box12112_2_gram212_right : Option (Grid 12) := box12112_2_gram212_rightRows.map Grid.ofRows
private theorem box12112_2_gram212_right_eq : splitChild? row12112Orientation.signs box12112_2_gram212_run0 0 0 3 6 (-14002409233223) true = box12112_2_gram212_right := by decide +kernel

private def box12112_2_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram212_left.bind (run row12112Orientation.signs 5 0x63b77683863263b77683))).map Grid.toRows)
private def box12112_2_gram213_run0 : Option (Grid 12) := box12112_2_gram213_run0Rows.map Grid.ofRows
private theorem box12112_2_gram213_run0_eq : (box12112_2_gram212_left.bind (run row12112Orientation.signs 5 0x63b77683863263b77683)) = box12112_2_gram213_run0 := by decide +kernel

private theorem box12112_2_gram213_run : box12112_2_gram212_left.bind (run row12112Orientation.signs 5 0x63b77683863263b77683) = box12112_2_gram213_run0 :=
  box12112_2_gram213_run0_eq

def box12112_2_gram213 : Tree 12 := .close 5 0x63b77683863263b77683
private theorem box12112_2_gram213_checked : box12112_2_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram212_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram213_run (by decide +kernel)

private def box12112_2_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram212_right.bind (run row12112Orientation.signs 27 0xb187b186b876b1a576b376837183b873b863b5638163b37286326532813261325132213063b753863286b27676837283826386326532))).map Grid.toRows)
private def box12112_2_gram214_run0 : Option (Grid 12) := box12112_2_gram214_run0Rows.map Grid.ofRows
private theorem box12112_2_gram214_run0_eq : (box12112_2_gram212_right.bind (run row12112Orientation.signs 27 0xb187b186b876b1a576b376837183b873b863b5638163b37286326532813261325132213063b753863286b27676837283826386326532)) = box12112_2_gram214_run0 := by decide +kernel

private theorem box12112_2_gram214_run : box12112_2_gram212_right.bind (run row12112Orientation.signs 27 0xb187b186b876b1a576b376837183b873b863b5638163b37286326532813261325132213063b753863286b27676837283826386326532) = box12112_2_gram214_run0 :=
  box12112_2_gram214_run0_eq

def box12112_2_gram214 : Tree 12 := .close 27 0xb187b186b876b1a576b376837183b873b863b5638163b37286326532813261325132213063b753863286b27676837283826386326532
private theorem box12112_2_gram214_checked : box12112_2_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram212_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram214_run (by decide +kernel)

def box12112_2_gram212 : Tree 12 := .split 8 0x512053865086b2738632728386526532 3 6 (-14002409233223) box12112_2_gram213 box12112_2_gram214
private theorem box12112_2_gram212_checked : box12112_2_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram211_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram212_run box12112_2_gram212_left_eq box12112_2_gram212_right_eq box12112_2_gram213_checked box12112_2_gram214_checked

private def box12112_2_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram211_right.bind (run row12112Orientation.signs 5 0x51204210506360322130))).map Grid.toRows)
private def box12112_2_gram215_run0 : Option (Grid 12) := box12112_2_gram215_run0Rows.map Grid.ofRows
private theorem box12112_2_gram215_run0_eq : (box12112_2_gram211_right.bind (run row12112Orientation.signs 5 0x51204210506360322130)) = box12112_2_gram215_run0 := by decide +kernel

private theorem box12112_2_gram215_run : box12112_2_gram211_right.bind (run row12112Orientation.signs 5 0x51204210506360322130) = box12112_2_gram215_run0 :=
  box12112_2_gram215_run0_eq

private def box12112_2_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram215_run0 0 0 3 6 (-14002409233223) false).map Grid.toRows)
private def box12112_2_gram215_left : Option (Grid 12) := box12112_2_gram215_leftRows.map Grid.ofRows
private theorem box12112_2_gram215_left_eq : splitChild? row12112Orientation.signs box12112_2_gram215_run0 0 0 3 6 (-14002409233223) false = box12112_2_gram215_left := by decide +kernel

private def box12112_2_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram215_run0 0 0 3 6 (-14002409233223) true).map Grid.toRows)
private def box12112_2_gram215_right : Option (Grid 12) := box12112_2_gram215_rightRows.map Grid.ofRows
private theorem box12112_2_gram215_right_eq : splitChild? row12112Orientation.signs box12112_2_gram215_run0 0 0 3 6 (-14002409233223) true = box12112_2_gram215_right := by decide +kernel

private def box12112_2_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram215_left.bind (run row12112Orientation.signs 2 0x72636032))).map Grid.toRows)
private def box12112_2_gram216_run0 : Option (Grid 12) := box12112_2_gram216_run0Rows.map Grid.ofRows
private theorem box12112_2_gram216_run0_eq : (box12112_2_gram215_left.bind (run row12112Orientation.signs 2 0x72636032)) = box12112_2_gram216_run0 := by decide +kernel

private theorem box12112_2_gram216_run : box12112_2_gram215_left.bind (run row12112Orientation.signs 2 0x72636032) = box12112_2_gram216_run0 :=
  box12112_2_gram216_run0_eq

private def box12112_2_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram216_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram216_left : Option (Grid 12) := box12112_2_gram216_leftRows.map Grid.ofRows
private theorem box12112_2_gram216_left_eq : splitChild? row12112Orientation.signs box12112_2_gram216_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram216_left := by decide +kernel

private def box12112_2_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram216_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram216_right : Option (Grid 12) := box12112_2_gram216_rightRows.map Grid.ofRows
private theorem box12112_2_gram216_right_eq : splitChild? row12112Orientation.signs box12112_2_gram216_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram216_right := by decide +kernel

private theorem box12112_2_gram217_run : box12112_2_gram216_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram216_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram216_left

private def box12112_2_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram216_left 0 0 2 3 (64754871279119) false).map Grid.toRows)
private def box12112_2_gram217_left : Option (Grid 12) := box12112_2_gram217_leftRows.map Grid.ofRows
private theorem box12112_2_gram217_left_eq : splitChild? row12112Orientation.signs box12112_2_gram216_left 0 0 2 3 (64754871279119) false = box12112_2_gram217_left := by decide +kernel

private def box12112_2_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram216_left 0 0 2 3 (64754871279119) true).map Grid.toRows)
private def box12112_2_gram217_right : Option (Grid 12) := box12112_2_gram217_rightRows.map Grid.ofRows
private theorem box12112_2_gram217_right_eq : splitChild? row12112Orientation.signs box12112_2_gram216_left 0 0 2 3 (64754871279119) true = box12112_2_gram217_right := by decide +kernel

private def box12112_2_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram217_left.bind (run row12112Orientation.signs 32 0xb231b321b387b1a5b873b563a182b832b132b387a8b5b873b563b263b832a251b387b873b863b263b387b873b863b372b276b165768386326532a1947283538291825182865265328132613251322130))).map Grid.toRows)
private def box12112_2_gram218_run0 : Option (Grid 12) := box12112_2_gram218_run0Rows.map Grid.ofRows
private theorem box12112_2_gram218_run0_eq : (box12112_2_gram217_left.bind (run row12112Orientation.signs 32 0xb231b321b387b1a5b873b563a182b832b132b387a8b5b873b563b263b832a251b387b873b863b263b387b873b863b372b276b165768386326532a1947283538291825182865265328132613251322130)) = box12112_2_gram218_run0 := by decide +kernel

private def box12112_2_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram218_run0.bind (run row12112Orientation.signs 8 0xb231b321b387b1a5b873b563a182b832))).map Grid.toRows)
private def box12112_2_gram218_run32 : Option (Grid 12) := box12112_2_gram218_run32Rows.map Grid.ofRows
private theorem box12112_2_gram218_run32_eq : (box12112_2_gram218_run0.bind (run row12112Orientation.signs 8 0xb231b321b387b1a5b873b563a182b832)) = box12112_2_gram218_run32 := by decide +kernel

private theorem box12112_2_gram218_run : box12112_2_gram217_left.bind (run row12112Orientation.signs 40 0xb231b321b387b1a5b873b563a182b832b132b387a8b5b873b563b263b832a251b387b873b863b263b387b873b863b372b276b165768386326532a1947283538291825182865265328132613251322130) = box12112_2_gram218_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb231b321b387b1a5b873b563a182b832b132b387a8b5b873b563b263b832a251b387b873b863b263b387b873b863b372b276b165768386326532a1947283538291825182865265328132613251322130 box12112_2_gram218_run0_eq (box12112_2_gram218_run32_eq)

def box12112_2_gram218 : Tree 12 := .close 40 0xb231b321b387b1a5b873b563a182b832b132b387a8b5b873b563b263b832a251b387b873b863b263b387b873b863b372b276b165768386326532a1947283538291825182865265328132613251322130
private theorem box12112_2_gram218_checked : box12112_2_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram217_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram218_run (by decide +kernel)

private def box12112_2_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram217_right.bind (run row12112Orientation.signs 17 0x86909071902186526532713270329271728372635382918290628132803260322130))).map Grid.toRows)
private def box12112_2_gram219_run0 : Option (Grid 12) := box12112_2_gram219_run0Rows.map Grid.ofRows
private theorem box12112_2_gram219_run0_eq : (box12112_2_gram217_right.bind (run row12112Orientation.signs 17 0x86909071902186526532713270329271728372635382918290628132803260322130)) = box12112_2_gram219_run0 := by decide +kernel

private theorem box12112_2_gram219_run : box12112_2_gram217_right.bind (run row12112Orientation.signs 17 0x86909071902186526532713270329271728372635382918290628132803260322130) = box12112_2_gram219_run0 :=
  box12112_2_gram219_run0_eq

private def box12112_2_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram219_run0 0 0 3 6 (-26132656246120) false).map Grid.toRows)
private def box12112_2_gram219_left : Option (Grid 12) := box12112_2_gram219_leftRows.map Grid.ofRows
private theorem box12112_2_gram219_left_eq : splitChild? row12112Orientation.signs box12112_2_gram219_run0 0 0 3 6 (-26132656246120) false = box12112_2_gram219_left := by decide +kernel

private def box12112_2_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram219_run0 0 0 3 6 (-26132656246120) true).map Grid.toRows)
private def box12112_2_gram219_right : Option (Grid 12) := box12112_2_gram219_rightRows.map Grid.ofRows
private theorem box12112_2_gram219_right_eq : splitChild? row12112Orientation.signs box12112_2_gram219_run0 0 0 3 6 (-26132656246120) true = box12112_2_gram219_right := by decide +kernel

private def box12112_2_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram219_left.bind (run row12112Orientation.signs 10 0x6321619464808063869090639362863261326032))).map Grid.toRows)
private def box12112_2_gram220_run0 : Option (Grid 12) := box12112_2_gram220_run0Rows.map Grid.ofRows
private theorem box12112_2_gram220_run0_eq : (box12112_2_gram219_left.bind (run row12112Orientation.signs 10 0x6321619464808063869090639362863261326032)) = box12112_2_gram220_run0 := by decide +kernel

private theorem box12112_2_gram220_run : box12112_2_gram219_left.bind (run row12112Orientation.signs 10 0x6321619464808063869090639362863261326032) = box12112_2_gram220_run0 :=
  box12112_2_gram220_run0_eq

def box12112_2_gram220 : Tree 12 := .close 10 0x6321619464808063869090639362863261326032
private theorem box12112_2_gram220_checked : box12112_2_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram219_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram220_run (by decide +kernel)

private def box12112_2_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram219_right.bind (run row12112Orientation.signs 12 0x619491848461869090626031619464808063863261326032))).map Grid.toRows)
private def box12112_2_gram221_run0 : Option (Grid 12) := box12112_2_gram221_run0Rows.map Grid.ofRows
private theorem box12112_2_gram221_run0_eq : (box12112_2_gram219_right.bind (run row12112Orientation.signs 12 0x619491848461869090626031619464808063863261326032)) = box12112_2_gram221_run0 := by decide +kernel

private theorem box12112_2_gram221_run : box12112_2_gram219_right.bind (run row12112Orientation.signs 12 0x619491848461869090626031619464808063863261326032) = box12112_2_gram221_run0 :=
  box12112_2_gram221_run0_eq

def box12112_2_gram221 : Tree 12 := .close 12 0x619491848461869090626031619464808063863261326032
private theorem box12112_2_gram221_checked : box12112_2_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram219_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram221_run (by decide +kernel)

def box12112_2_gram219 : Tree 12 := .split 17 0x86909071902186526532713270329271728372635382918290628132803260322130 3 6 (-26132656246120) box12112_2_gram220 box12112_2_gram221
private theorem box12112_2_gram219_checked : box12112_2_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram217_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram219_run box12112_2_gram219_left_eq box12112_2_gram219_right_eq box12112_2_gram220_checked box12112_2_gram221_checked

def box12112_2_gram217 : Tree 12 := .split 0 0x0 2 3 (64754871279119) box12112_2_gram218 box12112_2_gram219
private theorem box12112_2_gram217_checked : box12112_2_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram216_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram217_run box12112_2_gram217_left_eq box12112_2_gram217_right_eq box12112_2_gram218_checked box12112_2_gram219_checked

private def box12112_2_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram216_right.bind (run row12112Orientation.signs 32 0x643264814281843184214321648081702130429692863286619486b370b3b873b06380639182618260826480b387928686b3b873b863b387b873b863b387b873b863b387b873b863b860b387b8736082b860b387b06380636082b860b873b06380636082b3767683b07380638632708186528132))).map Grid.toRows)
private def box12112_2_gram222_run0 : Option (Grid 12) := box12112_2_gram222_run0Rows.map Grid.ofRows
private theorem box12112_2_gram222_run0_eq : (box12112_2_gram216_right.bind (run row12112Orientation.signs 32 0x643264814281843184214321648081702130429692863286619486b370b3b873b06380639182618260826480b387928686b3b873b863b387b873b863b387b873b863b387b873b863b860b387b8736082b860b387b06380636082b860b873b06380636082b3767683b07380638632708186528132)) = box12112_2_gram222_run0 := by decide +kernel

private def box12112_2_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram222_run0.bind (run row12112Orientation.signs 26 0x643264814281843184214321648081702130429692863286619486b370b3b873b06380639182618260826480b387928686b3b873))).map Grid.toRows)
private def box12112_2_gram222_run32 : Option (Grid 12) := box12112_2_gram222_run32Rows.map Grid.ofRows
private theorem box12112_2_gram222_run32_eq : (box12112_2_gram222_run0.bind (run row12112Orientation.signs 26 0x643264814281843184214321648081702130429692863286619486b370b3b873b06380639182618260826480b387928686b3b873)) = box12112_2_gram222_run32 := by decide +kernel

private theorem box12112_2_gram222_run : box12112_2_gram216_right.bind (run row12112Orientation.signs 58 0x643264814281843184214321648081702130429692863286619486b370b3b873b06380639182618260826480b387928686b3b873b863b387b873b863b387b873b863b387b873b863b860b387b8736082b860b387b06380636082b860b873b06380636082b3767683b07380638632708186528132) = box12112_2_gram222_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x643264814281843184214321648081702130429692863286619486b370b3b873b06380639182618260826480b387928686b3b873b863b387b873b863b387b873b863b387b873b863b860b387b8736082b860b387b06380636082b860b873b06380636082b3767683b07380638632708186528132 box12112_2_gram222_run0_eq (box12112_2_gram222_run32_eq)

def box12112_2_gram222 : Tree 12 := .close 58 0x643264814281843184214321648081702130429692863286619486b370b3b873b06380639182618260826480b387928686b3b873b863b387b873b863b387b873b863b387b873b863b860b387b8736082b860b387b06380636082b860b873b06380636082b3767683b07380638632708186528132
private theorem box12112_2_gram222_checked : box12112_2_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram216_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram222_run (by decide +kernel)

def box12112_2_gram216 : Tree 12 := .split 2 0x72636032 2 8 (-85803722768117) box12112_2_gram217 box12112_2_gram222
private theorem box12112_2_gram216_checked : box12112_2_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram215_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram216_run box12112_2_gram216_left_eq box12112_2_gram216_right_eq box12112_2_gram217_checked box12112_2_gram222_checked

private def box12112_2_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram215_right.bind (run row12112Orientation.signs 3 0x768386526532))).map Grid.toRows)
private def box12112_2_gram223_run0 : Option (Grid 12) := box12112_2_gram223_run0Rows.map Grid.ofRows
private theorem box12112_2_gram223_run0_eq : (box12112_2_gram215_right.bind (run row12112Orientation.signs 3 0x768386526532)) = box12112_2_gram223_run0 := by decide +kernel

private theorem box12112_2_gram223_run : box12112_2_gram215_right.bind (run row12112Orientation.signs 3 0x768386526532) = box12112_2_gram223_run0 :=
  box12112_2_gram223_run0_eq

private def box12112_2_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram223_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram223_left : Option (Grid 12) := box12112_2_gram223_leftRows.map Grid.ofRows
private theorem box12112_2_gram223_left_eq : splitChild? row12112Orientation.signs box12112_2_gram223_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram223_left := by decide +kernel

private def box12112_2_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram223_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram223_right : Option (Grid 12) := box12112_2_gram223_rightRows.map Grid.ofRows
private theorem box12112_2_gram223_right_eq : splitChild? row12112Orientation.signs box12112_2_gram223_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram223_right := by decide +kernel

private def box12112_2_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram223_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_2_gram224_run0 : Option (Grid 12) := box12112_2_gram224_run0Rows.map Grid.ofRows
private theorem box12112_2_gram224_run0_eq : (box12112_2_gram223_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_2_gram224_run0 := by decide +kernel

private theorem box12112_2_gram224_run : box12112_2_gram223_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_2_gram224_run0 :=
  box12112_2_gram224_run0_eq

private def box12112_2_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram224_run0 0 0 2 3 (64754871279119) false).map Grid.toRows)
private def box12112_2_gram224_left : Option (Grid 12) := box12112_2_gram224_leftRows.map Grid.ofRows
private theorem box12112_2_gram224_left_eq : splitChild? row12112Orientation.signs box12112_2_gram224_run0 0 0 2 3 (64754871279119) false = box12112_2_gram224_left := by decide +kernel

private def box12112_2_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram224_run0 0 0 2 3 (64754871279119) true).map Grid.toRows)
private def box12112_2_gram224_right : Option (Grid 12) := box12112_2_gram224_rightRows.map Grid.ofRows
private theorem box12112_2_gram224_right_eq : splitChild? row12112Orientation.signs box12112_2_gram224_run0 0 0 2 3 (64754871279119) true = box12112_2_gram224_right := by decide +kernel

private def box12112_2_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram224_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130))).map Grid.toRows)
private def box12112_2_gram225_run0 : Option (Grid 12) := box12112_2_gram225_run0Rows.map Grid.ofRows
private theorem box12112_2_gram225_run0_eq : (box12112_2_gram224_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130)) = box12112_2_gram225_run0 := by decide +kernel

private theorem box12112_2_gram225_run : box12112_2_gram224_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130) = box12112_2_gram225_run0 :=
  box12112_2_gram225_run0_eq

def box12112_2_gram225 : Tree 12 := .close 7 0x8194846191828632813261322130
private theorem box12112_2_gram225_checked : box12112_2_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram224_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram225_run (by decide +kernel)

private def box12112_2_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram224_right.bind (run row12112Orientation.signs 32 0xa1949183a1b2b1a2a982a1528152b132a2b1a251a82151bab387b1a5b873b563b263a152b132a2b1b821b387b1a5b873b563b263b132b821b387b1a5b873b563b263b372b821b1a5b563b263b372b263b372b263b3726532a251a1947283b26372635382918251829362b16281326132513292712130))).map Grid.toRows)
private def box12112_2_gram226_run0 : Option (Grid 12) := box12112_2_gram226_run0Rows.map Grid.ofRows
private theorem box12112_2_gram226_run0_eq : (box12112_2_gram224_right.bind (run row12112Orientation.signs 32 0xa1949183a1b2b1a2a982a1528152b132a2b1a251a82151bab387b1a5b873b563b263a152b132a2b1b821b387b1a5b873b563b263b132b821b387b1a5b873b563b263b372b821b1a5b563b263b372b263b372b263b3726532a251a1947283b26372635382918251829362b16281326132513292712130)) = box12112_2_gram226_run0 := by decide +kernel

private def box12112_2_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram226_run0.bind (run row12112Orientation.signs 27 0xa1949183a1b2b1a2a982a1528152b132a2b1a251a82151bab387b1a5b873b563b263a152b132a2b1b821b387b1a5b873b563b263b132))).map Grid.toRows)
private def box12112_2_gram226_run32 : Option (Grid 12) := box12112_2_gram226_run32Rows.map Grid.ofRows
private theorem box12112_2_gram226_run32_eq : (box12112_2_gram226_run0.bind (run row12112Orientation.signs 27 0xa1949183a1b2b1a2a982a1528152b132a2b1a251a82151bab387b1a5b873b563b263a152b132a2b1b821b387b1a5b873b563b263b132)) = box12112_2_gram226_run32 := by decide +kernel

private theorem box12112_2_gram226_run : box12112_2_gram224_right.bind (run row12112Orientation.signs 59 0xa1949183a1b2b1a2a982a1528152b132a2b1a251a82151bab387b1a5b873b563b263a152b132a2b1b821b387b1a5b873b563b263b132b821b387b1a5b873b563b263b372b821b1a5b563b263b372b263b372b263b3726532a251a1947283b26372635382918251829362b16281326132513292712130) = box12112_2_gram226_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xa1949183a1b2b1a2a982a1528152b132a2b1a251a82151bab387b1a5b873b563b263a152b132a2b1b821b387b1a5b873b563b263b132b821b387b1a5b873b563b263b372b821b1a5b563b263b372b263b372b263b3726532a251a1947283b26372635382918251829362b16281326132513292712130 box12112_2_gram226_run0_eq (box12112_2_gram226_run32_eq)

def box12112_2_gram226 : Tree 12 := .close 59 0xa1949183a1b2b1a2a982a1528152b132a2b1a251a82151bab387b1a5b873b563b263a152b132a2b1b821b387b1a5b873b563b263b132b821b387b1a5b873b563b263b372b821b1a5b563b263b372b263b372b263b3726532a251a1947283b26372635382918251829362b16281326132513292712130
private theorem box12112_2_gram226_checked : box12112_2_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram224_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram226_run (by decide +kernel)

def box12112_2_gram224 : Tree 12 := .split 1 0x7283 2 3 (64754871279119) box12112_2_gram225 box12112_2_gram226
private theorem box12112_2_gram224_checked : box12112_2_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram223_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram224_run box12112_2_gram224_left_eq box12112_2_gram224_right_eq box12112_2_gram225_checked box12112_2_gram226_checked

private def box12112_2_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram223_right.bind (run row12112Orientation.signs 21 0x619491849182846164806180928661948163806360826480806360828632806391826182608286528132))).map Grid.toRows)
private def box12112_2_gram227_run0 : Option (Grid 12) := box12112_2_gram227_run0Rows.map Grid.ofRows
private theorem box12112_2_gram227_run0_eq : (box12112_2_gram223_right.bind (run row12112Orientation.signs 21 0x619491849182846164806180928661948163806360826480806360828632806391826182608286528132)) = box12112_2_gram227_run0 := by decide +kernel

private theorem box12112_2_gram227_run : box12112_2_gram223_right.bind (run row12112Orientation.signs 21 0x619491849182846164806180928661948163806360826480806360828632806391826182608286528132) = box12112_2_gram227_run0 :=
  box12112_2_gram227_run0_eq

def box12112_2_gram227 : Tree 12 := .close 21 0x619491849182846164806180928661948163806360826480806360828632806391826182608286528132
private theorem box12112_2_gram227_checked : box12112_2_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram223_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram227_run (by decide +kernel)

def box12112_2_gram223 : Tree 12 := .split 3 0x768386526532 2 8 (-85803722768117) box12112_2_gram224 box12112_2_gram227
private theorem box12112_2_gram223_checked : box12112_2_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram215_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram223_run box12112_2_gram223_left_eq box12112_2_gram223_right_eq box12112_2_gram224_checked box12112_2_gram227_checked

def box12112_2_gram215 : Tree 12 := .split 5 0x51204210506360322130 3 6 (-14002409233223) box12112_2_gram216 box12112_2_gram223
private theorem box12112_2_gram215_checked : box12112_2_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram215_run box12112_2_gram215_left_eq box12112_2_gram215_right_eq box12112_2_gram216_checked box12112_2_gram223_checked

def box12112_2_gram211 : Tree 12 := .split 1 0x7285 2 3 (48063492262626) box12112_2_gram212 box12112_2_gram215
private theorem box12112_2_gram211_checked : box12112_2_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram210_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram211_run box12112_2_gram211_left_eq box12112_2_gram211_right_eq box12112_2_gram212_checked box12112_2_gram215_checked

private def box12112_2_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram210_right.bind (run row12112Orientation.signs 19 0x619491636182936281326480213063b792863286768382638063638260828632328663828652))).map Grid.toRows)
private def box12112_2_gram228_run0 : Option (Grid 12) := box12112_2_gram228_run0Rows.map Grid.ofRows
private theorem box12112_2_gram228_run0_eq : (box12112_2_gram210_right.bind (run row12112Orientation.signs 19 0x619491636182936281326480213063b792863286768382638063638260828632328663828652)) = box12112_2_gram228_run0 := by decide +kernel

private theorem box12112_2_gram228_run : box12112_2_gram210_right.bind (run row12112Orientation.signs 19 0x619491636182936281326480213063b792863286768382638063638260828632328663828652) = box12112_2_gram228_run0 :=
  box12112_2_gram228_run0_eq

def box12112_2_gram228 : Tree 12 := .close 19 0x619491636182936281326480213063b792863286768382638063638260828632328663828652
private theorem box12112_2_gram228_checked : box12112_2_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram210_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram228_run (by decide +kernel)

def box12112_2_gram210 : Tree 12 := .split 2 0x65326130 2 8 (-62096059921958) box12112_2_gram211 box12112_2_gram228
private theorem box12112_2_gram210_checked : box12112_2_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram176_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram210_run box12112_2_gram210_left_eq box12112_2_gram210_right_eq box12112_2_gram211_checked box12112_2_gram228_checked

def box12112_2_gram176 : Tree 12 := .split 1 0x6032 3 6 (-38262903259016) box12112_2_gram177 box12112_2_gram210
theorem box12112_2_gram176_checked : box12112_2_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram175_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram176_run box12112_2_gram176_left_eq box12112_2_gram176_right_eq box12112_2_gram177_checked box12112_2_gram210_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
