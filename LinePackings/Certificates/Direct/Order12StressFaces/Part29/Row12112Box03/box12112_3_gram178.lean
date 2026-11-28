module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_3_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram177_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_3_gram178_run0 : Option (Grid 12) := box12112_3_gram178_run0Rows.map Grid.ofRows
private theorem box12112_3_gram178_run0_eq : (box12112_3_gram177_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_3_gram178_run0 := by decide +kernel

private theorem box12112_3_gram178_run : box12112_3_gram177_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_3_gram178_run0 :=
  box12112_3_gram178_run0_eq

private def box12112_3_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram178_run0 0 0 3 6 (-37811385701198) false).map Grid.toRows)
private def box12112_3_gram178_left : Option (Grid 12) := box12112_3_gram178_leftRows.map Grid.ofRows
private theorem box12112_3_gram178_left_eq : splitChild? row12112Orientation.signs box12112_3_gram178_run0 0 0 3 6 (-37811385701198) false = box12112_3_gram178_left := by decide +kernel

private def box12112_3_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram178_run0 0 0 3 6 (-37811385701198) true).map Grid.toRows)
private def box12112_3_gram178_right : Option (Grid 12) := box12112_3_gram178_rightRows.map Grid.ofRows
private theorem box12112_3_gram178_right_eq : splitChild? row12112Orientation.signs box12112_3_gram178_run0 0 0 3 6 (-37811385701198) true = box12112_3_gram178_right := by decide +kernel

private def box12112_3_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram178_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
private def box12112_3_gram179_run0 : Option (Grid 12) := box12112_3_gram179_run0Rows.map Grid.ofRows
private theorem box12112_3_gram179_run0_eq : (box12112_3_gram178_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_3_gram179_run0 := by decide +kernel

private theorem box12112_3_gram179_run : box12112_3_gram178_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_3_gram179_run0 :=
  box12112_3_gram179_run0_eq

private def box12112_3_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram179_run0 0 0 2 8 (-62544355963931) false).map Grid.toRows)
private def box12112_3_gram179_left : Option (Grid 12) := box12112_3_gram179_leftRows.map Grid.ofRows
private theorem box12112_3_gram179_left_eq : splitChild? row12112Orientation.signs box12112_3_gram179_run0 0 0 2 8 (-62544355963931) false = box12112_3_gram179_left := by decide +kernel

private def box12112_3_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram179_run0 0 0 2 8 (-62544355963931) true).map Grid.toRows)
private def box12112_3_gram179_right : Option (Grid 12) := box12112_3_gram179_rightRows.map Grid.ofRows
private theorem box12112_3_gram179_right_eq : splitChild? row12112Orientation.signs box12112_3_gram179_run0 0 0 2 8 (-62544355963931) true = box12112_3_gram179_right := by decide +kernel

private theorem box12112_3_gram180_run : box12112_3_gram179_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram179_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram179_left

private def box12112_3_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram179_left 0 0 2 3 (48532658482714) false).map Grid.toRows)
private def box12112_3_gram180_left : Option (Grid 12) := box12112_3_gram180_leftRows.map Grid.ofRows
private theorem box12112_3_gram180_left_eq : splitChild? row12112Orientation.signs box12112_3_gram179_left 0 0 2 3 (48532658482714) false = box12112_3_gram180_left := by decide +kernel

private def box12112_3_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram179_left 0 0 2 3 (48532658482714) true).map Grid.toRows)
private def box12112_3_gram180_right : Option (Grid 12) := box12112_3_gram180_rightRows.map Grid.ofRows
private theorem box12112_3_gram180_right_eq : splitChild? row12112Orientation.signs box12112_3_gram179_left 0 0 2 3 (48532658482714) true = box12112_3_gram180_right := by decide +kernel

private def box12112_3_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram180_left.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_3_gram181_run0 : Option (Grid 12) := box12112_3_gram181_run0Rows.map Grid.ofRows
private theorem box12112_3_gram181_run0_eq : (box12112_3_gram180_left.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_3_gram181_run0 := by decide +kernel

private theorem box12112_3_gram181_run : box12112_3_gram180_left.bind (run row12112Orientation.signs 2 0x86526532) = box12112_3_gram181_run0 :=
  box12112_3_gram181_run0_eq

private def box12112_3_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram181_run0 0 0 3 6 (-62045199766556) false).map Grid.toRows)
private def box12112_3_gram181_left : Option (Grid 12) := box12112_3_gram181_leftRows.map Grid.ofRows
private theorem box12112_3_gram181_left_eq : splitChild? row12112Orientation.signs box12112_3_gram181_run0 0 0 3 6 (-62045199766556) false = box12112_3_gram181_left := by decide +kernel

private def box12112_3_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram181_run0 0 0 3 6 (-62045199766556) true).map Grid.toRows)
private def box12112_3_gram181_right : Option (Grid 12) := box12112_3_gram181_rightRows.map Grid.ofRows
private theorem box12112_3_gram181_right_eq : splitChild? row12112Orientation.signs box12112_3_gram181_run0 0 0 3 6 (-62045199766556) true = box12112_3_gram181_right := by decide +kernel

private def box12112_3_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram181_left.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_3_gram182_run0 : Option (Grid 12) := box12112_3_gram182_run0Rows.map Grid.ofRows
private theorem box12112_3_gram182_run0_eq : (box12112_3_gram181_left.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_3_gram182_run0 := by decide +kernel

private theorem box12112_3_gram182_run : box12112_3_gram181_left.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_3_gram182_run0 :=
  box12112_3_gram182_run0_eq

private def box12112_3_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram182_run0 0 0 2 8 (-86208089128673) false).map Grid.toRows)
private def box12112_3_gram182_left : Option (Grid 12) := box12112_3_gram182_leftRows.map Grid.ofRows
private theorem box12112_3_gram182_left_eq : splitChild? row12112Orientation.signs box12112_3_gram182_run0 0 0 2 8 (-86208089128673) false = box12112_3_gram182_left := by decide +kernel

private def box12112_3_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram182_run0 0 0 2 8 (-86208089128673) true).map Grid.toRows)
private def box12112_3_gram182_right : Option (Grid 12) := box12112_3_gram182_rightRows.map Grid.ofRows
private theorem box12112_3_gram182_right_eq : splitChild? row12112Orientation.signs box12112_3_gram182_run0 0 0 2 8 (-86208089128673) true = box12112_3_gram182_right := by decide +kernel

private def box12112_3_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram182_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_3_gram183_run0 : Option (Grid 12) := box12112_3_gram183_run0Rows.map Grid.ofRows
private theorem box12112_3_gram183_run0_eq : (box12112_3_gram182_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_3_gram183_run0 := by decide +kernel

private theorem box12112_3_gram183_run : box12112_3_gram182_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_3_gram183_run0 :=
  box12112_3_gram183_run0_eq

private def box12112_3_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram183_run0 0 0 2 3 (31874774058581) false).map Grid.toRows)
private def box12112_3_gram183_left : Option (Grid 12) := box12112_3_gram183_leftRows.map Grid.ofRows
private theorem box12112_3_gram183_left_eq : splitChild? row12112Orientation.signs box12112_3_gram183_run0 0 0 2 3 (31874774058581) false = box12112_3_gram183_left := by decide +kernel

private def box12112_3_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram183_run0 0 0 2 3 (31874774058581) true).map Grid.toRows)
private def box12112_3_gram183_right : Option (Grid 12) := box12112_3_gram183_rightRows.map Grid.ofRows
private theorem box12112_3_gram183_right_eq : splitChild? row12112Orientation.signs box12112_3_gram183_run0 0 0 2 3 (31874774058581) true = box12112_3_gram183_right := by decide +kernel

private def box12112_3_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram183_left.bind (run row12112Orientation.signs 32 0x43626432423164802130431032b772964296928686b376b3b873b26343814031b387b873b832813243812180b387b27676b39283b873b273b3729362b83281324210b376b2767683728381638632613292712130))).map Grid.toRows)
private def box12112_3_gram184_run0 : Option (Grid 12) := box12112_3_gram184_run0Rows.map Grid.ofRows
private theorem box12112_3_gram184_run0_eq : (box12112_3_gram183_left.bind (run row12112Orientation.signs 32 0x43626432423164802130431032b772964296928686b376b3b873b26343814031b387b873b832813243812180b387b27676b39283b873b273b3729362b83281324210b376b2767683728381638632613292712130)) = box12112_3_gram184_run0 := by decide +kernel

private def box12112_3_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram184_run0.bind (run row12112Orientation.signs 10 0x43626432423164802130431032b7729642969286))).map Grid.toRows)
private def box12112_3_gram184_run32 : Option (Grid 12) := box12112_3_gram184_run32Rows.map Grid.ofRows
private theorem box12112_3_gram184_run32_eq : (box12112_3_gram184_run0.bind (run row12112Orientation.signs 10 0x43626432423164802130431032b7729642969286)) = box12112_3_gram184_run32 := by decide +kernel

private theorem box12112_3_gram184_run : box12112_3_gram183_left.bind (run row12112Orientation.signs 42 0x43626432423164802130431032b772964296928686b376b3b873b26343814031b387b873b832813243812180b387b27676b39283b873b273b3729362b83281324210b376b2767683728381638632613292712130) = box12112_3_gram184_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x43626432423164802130431032b772964296928686b376b3b873b26343814031b387b873b832813243812180b387b27676b39283b873b273b3729362b83281324210b376b2767683728381638632613292712130 box12112_3_gram184_run0_eq (box12112_3_gram184_run32_eq)

def box12112_3_gram184 : Tree 12 := .close 42 0x43626432423164802130431032b772964296928686b376b3b873b26343814031b387b873b832813243812180b387b27676b39283b873b273b3729362b83281324210b376b2767683728381638632613292712130
private theorem box12112_3_gram184_checked : box12112_3_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram183_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram184_run (by decide +kernel)

private def box12112_3_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram183_right.bind (run row12112Orientation.signs 10 0x6194648040314381918286328132613260322130))).map Grid.toRows)
private def box12112_3_gram185_run0 : Option (Grid 12) := box12112_3_gram185_run0Rows.map Grid.ofRows
private theorem box12112_3_gram185_run0_eq : (box12112_3_gram183_right.bind (run row12112Orientation.signs 10 0x6194648040314381918286328132613260322130)) = box12112_3_gram185_run0 := by decide +kernel

private theorem box12112_3_gram185_run : box12112_3_gram183_right.bind (run row12112Orientation.signs 10 0x6194648040314381918286328132613260322130) = box12112_3_gram185_run0 :=
  box12112_3_gram185_run0_eq

def box12112_3_gram185 : Tree 12 := .close 10 0x6194648040314381918286328132613260322130
private theorem box12112_3_gram185_checked : box12112_3_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram183_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram185_run (by decide +kernel)

def box12112_3_gram183 : Tree 12 := .split 1 0x7283 2 3 (31874774058581) box12112_3_gram184 box12112_3_gram185
private theorem box12112_3_gram183_checked : box12112_3_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram182_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram183_run box12112_3_gram183_left_eq box12112_3_gram183_right_eq box12112_3_gram184_checked box12112_3_gram185_checked

private def box12112_3_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram182_right.bind (run row12112Orientation.signs 12 0x63b77683863263b77683863263b77683863263b776838632))).map Grid.toRows)
private def box12112_3_gram186_run0 : Option (Grid 12) := box12112_3_gram186_run0Rows.map Grid.ofRows
private theorem box12112_3_gram186_run0_eq : (box12112_3_gram182_right.bind (run row12112Orientation.signs 12 0x63b77683863263b77683863263b77683863263b776838632)) = box12112_3_gram186_run0 := by decide +kernel

private theorem box12112_3_gram186_run : box12112_3_gram182_right.bind (run row12112Orientation.signs 12 0x63b77683863263b77683863263b77683863263b776838632) = box12112_3_gram186_run0 :=
  box12112_3_gram186_run0_eq

def box12112_3_gram186 : Tree 12 := .close 12 0x63b77683863263b77683863263b77683863263b776838632
private theorem box12112_3_gram186_checked : box12112_3_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram182_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram186_run (by decide +kernel)

def box12112_3_gram182 : Tree 12 := .split 3 0x6130b2636032 2 8 (-86208089128673) box12112_3_gram183 box12112_3_gram186
private theorem box12112_3_gram182_checked : box12112_3_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram181_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram182_run box12112_3_gram182_left_eq box12112_3_gram182_right_eq box12112_3_gram183_checked box12112_3_gram186_checked

private def box12112_3_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram181_right.bind (run row12112Orientation.signs 9 0x926393629283936292867683863286526532))).map Grid.toRows)
private def box12112_3_gram187_run0 : Option (Grid 12) := box12112_3_gram187_run0Rows.map Grid.ofRows
private theorem box12112_3_gram187_run0_eq : (box12112_3_gram181_right.bind (run row12112Orientation.signs 9 0x926393629283936292867683863286526532)) = box12112_3_gram187_run0 := by decide +kernel

private theorem box12112_3_gram187_run : box12112_3_gram181_right.bind (run row12112Orientation.signs 9 0x926393629283936292867683863286526532) = box12112_3_gram187_run0 :=
  box12112_3_gram187_run0_eq

private def box12112_3_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram187_run0 0 0 2 8 (-86208089128673) false).map Grid.toRows)
private def box12112_3_gram187_left : Option (Grid 12) := box12112_3_gram187_leftRows.map Grid.ofRows
private theorem box12112_3_gram187_left_eq : splitChild? row12112Orientation.signs box12112_3_gram187_run0 0 0 2 8 (-86208089128673) false = box12112_3_gram187_left := by decide +kernel

private def box12112_3_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram187_run0 0 0 2 8 (-86208089128673) true).map Grid.toRows)
private def box12112_3_gram187_right : Option (Grid 12) := box12112_3_gram187_rightRows.map Grid.ofRows
private theorem box12112_3_gram187_right_eq : splitChild? row12112Orientation.signs box12112_3_gram187_run0 0 0 2 8 (-86208089128673) true = box12112_3_gram187_right := by decide +kernel

private def box12112_3_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram187_left.bind (run row12112Orientation.signs 32 0x9286927686b376b3b8737263b38776b3b873b863b387b873b863b387b873b863b387b873b832b387b873b263b832b387b873b832b387b873b832b387b873b832b387b832b873b372b2767283))).map Grid.toRows)
private def box12112_3_gram188_run0 : Option (Grid 12) := box12112_3_gram188_run0Rows.map Grid.ofRows
private theorem box12112_3_gram188_run0_eq : (box12112_3_gram187_left.bind (run row12112Orientation.signs 32 0x9286927686b376b3b8737263b38776b3b873b863b387b873b863b387b873b863b387b873b832b387b873b263b832b387b873b832b387b873b832b387b873b832b387b832b873b372b2767283)) = box12112_3_gram188_run0 := by decide +kernel

private def box12112_3_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram188_run0.bind (run row12112Orientation.signs 6 0x9286927686b376b3b8737263))).map Grid.toRows)
private def box12112_3_gram188_run32 : Option (Grid 12) := box12112_3_gram188_run32Rows.map Grid.ofRows
private theorem box12112_3_gram188_run32_eq : (box12112_3_gram188_run0.bind (run row12112Orientation.signs 6 0x9286927686b376b3b8737263)) = box12112_3_gram188_run32 := by decide +kernel

private theorem box12112_3_gram188_run : box12112_3_gram187_left.bind (run row12112Orientation.signs 38 0x9286927686b376b3b8737263b38776b3b873b863b387b873b863b387b873b863b387b873b832b387b873b263b832b387b873b832b387b873b832b387b873b832b387b832b873b372b2767283) = box12112_3_gram188_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x9286927686b376b3b8737263b38776b3b873b863b387b873b863b387b873b863b387b873b832b387b873b263b832b387b873b832b387b873b832b387b873b832b387b832b873b372b2767283 box12112_3_gram188_run0_eq (box12112_3_gram188_run32_eq)

def box12112_3_gram188 : Tree 12 := .close 38 0x9286927686b376b3b8737263b38776b3b873b863b387b873b863b387b873b863b387b873b832b387b873b263b832b387b873b832b387b873b832b387b873b832b387b832b873b372b2767283
private theorem box12112_3_gram188_checked : box12112_3_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram187_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram188_run (by decide +kernel)

private def box12112_3_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram187_right.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632))).map Grid.toRows)
private def box12112_3_gram189_run0 : Option (Grid 12) := box12112_3_gram189_run0Rows.map Grid.ofRows
private theorem box12112_3_gram189_run0_eq : (box12112_3_gram187_right.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632)) = box12112_3_gram189_run0 := by decide +kernel

private theorem box12112_3_gram189_run : box12112_3_gram187_right.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632) = box12112_3_gram189_run0 :=
  box12112_3_gram189_run0_eq

def box12112_3_gram189 : Tree 12 := .close 11 0x32b772b6b2767683b273863263b7b376768372838632
private theorem box12112_3_gram189_checked : box12112_3_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram187_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram189_run (by decide +kernel)

def box12112_3_gram187 : Tree 12 := .split 9 0x926393629283936292867683863286526532 2 8 (-86208089128673) box12112_3_gram188 box12112_3_gram189
private theorem box12112_3_gram187_checked : box12112_3_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram181_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram187_run box12112_3_gram187_left_eq box12112_3_gram187_right_eq box12112_3_gram188_checked box12112_3_gram189_checked

def box12112_3_gram181 : Tree 12 := .split 2 0x86526532 3 6 (-62045199766556) box12112_3_gram182 box12112_3_gram187
private theorem box12112_3_gram181_checked : box12112_3_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram180_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram181_run box12112_3_gram181_left_eq box12112_3_gram181_right_eq box12112_3_gram182_checked box12112_3_gram187_checked

private def box12112_3_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram180_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_3_gram190_run0 : Option (Grid 12) := box12112_3_gram190_run0Rows.map Grid.ofRows
private theorem box12112_3_gram190_run0_eq : (box12112_3_gram180_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_3_gram190_run0 := by decide +kernel

private theorem box12112_3_gram190_run : box12112_3_gram180_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_3_gram190_run0 :=
  box12112_3_gram190_run0_eq

private def box12112_3_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram190_run0 0 0 3 6 (-62045199766556) false).map Grid.toRows)
private def box12112_3_gram190_left : Option (Grid 12) := box12112_3_gram190_leftRows.map Grid.ofRows
private theorem box12112_3_gram190_left_eq : splitChild? row12112Orientation.signs box12112_3_gram190_run0 0 0 3 6 (-62045199766556) false = box12112_3_gram190_left := by decide +kernel

private def box12112_3_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram190_run0 0 0 3 6 (-62045199766556) true).map Grid.toRows)
private def box12112_3_gram190_right : Option (Grid 12) := box12112_3_gram190_rightRows.map Grid.ofRows
private theorem box12112_3_gram190_right_eq : splitChild? row12112Orientation.signs box12112_3_gram190_run0 0 0 3 6 (-62045199766556) true = box12112_3_gram190_right := by decide +kernel

private def box12112_3_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram190_left.bind (run row12112Orientation.signs 5 0x51207263506365326032))).map Grid.toRows)
private def box12112_3_gram191_run0 : Option (Grid 12) := box12112_3_gram191_run0Rows.map Grid.ofRows
private theorem box12112_3_gram191_run0_eq : (box12112_3_gram190_left.bind (run row12112Orientation.signs 5 0x51207263506365326032)) = box12112_3_gram191_run0 := by decide +kernel

private theorem box12112_3_gram191_run : box12112_3_gram190_left.bind (run row12112Orientation.signs 5 0x51207263506365326032) = box12112_3_gram191_run0 :=
  box12112_3_gram191_run0_eq

private def box12112_3_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram191_run0 0 0 2 8 (-86208089128673) false).map Grid.toRows)
private def box12112_3_gram191_left : Option (Grid 12) := box12112_3_gram191_leftRows.map Grid.ofRows
private theorem box12112_3_gram191_left_eq : splitChild? row12112Orientation.signs box12112_3_gram191_run0 0 0 2 8 (-86208089128673) false = box12112_3_gram191_left := by decide +kernel

private def box12112_3_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram191_run0 0 0 2 8 (-86208089128673) true).map Grid.toRows)
private def box12112_3_gram191_right : Option (Grid 12) := box12112_3_gram191_rightRows.map Grid.ofRows
private theorem box12112_3_gram191_right_eq : splitChild? row12112Orientation.signs box12112_3_gram191_run0 0 0 2 8 (-86208089128673) true = box12112_3_gram191_right := by decide +kernel

private def box12112_3_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram191_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_3_gram192_run0 : Option (Grid 12) := box12112_3_gram192_run0Rows.map Grid.ofRows
private theorem box12112_3_gram192_run0_eq : (box12112_3_gram191_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_3_gram192_run0 := by decide +kernel

private theorem box12112_3_gram192_run : box12112_3_gram191_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_3_gram192_run0 :=
  box12112_3_gram192_run0_eq

private def box12112_3_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram192_run0 0 0 2 3 (65190542906847) false).map Grid.toRows)
private def box12112_3_gram192_left : Option (Grid 12) := box12112_3_gram192_leftRows.map Grid.ofRows
private theorem box12112_3_gram192_left_eq : splitChild? row12112Orientation.signs box12112_3_gram192_run0 0 0 2 3 (65190542906847) false = box12112_3_gram192_left := by decide +kernel

private def box12112_3_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram192_run0 0 0 2 3 (65190542906847) true).map Grid.toRows)
private def box12112_3_gram192_right : Option (Grid 12) := box12112_3_gram192_rightRows.map Grid.ofRows
private theorem box12112_3_gram192_right_eq : splitChild? row12112Orientation.signs box12112_3_gram192_run0 0 0 2 3 (65190542906847) true = box12112_3_gram192_right := by decide +kernel

private def box12112_3_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram192_left.bind (run row12112Orientation.signs 16 0x8296928595639582863265988296928595635382956293628632653292712130))).map Grid.toRows)
private def box12112_3_gram193_run0 : Option (Grid 12) := box12112_3_gram193_run0Rows.map Grid.ofRows
private theorem box12112_3_gram193_run0_eq : (box12112_3_gram192_left.bind (run row12112Orientation.signs 16 0x8296928595639582863265988296928595635382956293628632653292712130)) = box12112_3_gram193_run0 := by decide +kernel

private theorem box12112_3_gram193_run : box12112_3_gram192_left.bind (run row12112Orientation.signs 16 0x8296928595639582863265988296928595635382956293628632653292712130) = box12112_3_gram193_run0 :=
  box12112_3_gram193_run0_eq

def box12112_3_gram193 : Tree 12 := .close 16 0x8296928595639582863265988296928595635382956293628632653292712130
private theorem box12112_3_gram193_checked : box12112_3_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram192_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram193_run (by decide +kernel)

private def box12112_3_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram192_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130))).map Grid.toRows)
private def box12112_3_gram194_run0 : Option (Grid 12) := box12112_3_gram194_run0Rows.map Grid.ofRows
private theorem box12112_3_gram194_run0_eq : (box12112_3_gram192_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130)) = box12112_3_gram194_run0 := by decide +kernel

private theorem box12112_3_gram194_run : box12112_3_gram192_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130) = box12112_3_gram194_run0 :=
  box12112_3_gram194_run0_eq

def box12112_3_gram194 : Tree 12 := .close 8 0x82969285956395628632653292712130
private theorem box12112_3_gram194_checked : box12112_3_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram192_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram194_run (by decide +kernel)

def box12112_3_gram192 : Tree 12 := .split 1 0x7283 2 3 (65190542906847) box12112_3_gram193 box12112_3_gram194
private theorem box12112_3_gram192_checked : box12112_3_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram191_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram192_run box12112_3_gram192_left_eq box12112_3_gram192_right_eq box12112_3_gram193_checked box12112_3_gram194_checked

private def box12112_3_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram191_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_3_gram195_run0 : Option (Grid 12) := box12112_3_gram195_run0Rows.map Grid.ofRows
private theorem box12112_3_gram195_run0_eq : (box12112_3_gram191_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_3_gram195_run0 := by decide +kernel

private theorem box12112_3_gram195_run : box12112_3_gram191_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_3_gram195_run0 :=
  box12112_3_gram195_run0_eq

private def box12112_3_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram195_run0 0 0 2 3 (65190542906847) false).map Grid.toRows)
private def box12112_3_gram195_left : Option (Grid 12) := box12112_3_gram195_leftRows.map Grid.ofRows
private theorem box12112_3_gram195_left_eq : splitChild? row12112Orientation.signs box12112_3_gram195_run0 0 0 2 3 (65190542906847) false = box12112_3_gram195_left := by decide +kernel

private def box12112_3_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram195_run0 0 0 2 3 (65190542906847) true).map Grid.toRows)
private def box12112_3_gram195_right : Option (Grid 12) := box12112_3_gram195_rightRows.map Grid.ofRows
private theorem box12112_3_gram195_right_eq : splitChild? row12112Orientation.signs box12112_3_gram195_run0 0 0 2 3 (65190542906847) true = box12112_3_gram195_right := by decide +kernel

private def box12112_3_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram195_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104031863243818652653281322130))).map Grid.toRows)
private def box12112_3_gram196_run0 : Option (Grid 12) := box12112_3_gram196_run0Rows.map Grid.ofRows
private theorem box12112_3_gram196_run0_eq : (box12112_3_gram195_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104031863243818652653281322130)) = box12112_3_gram196_run0 := by decide +kernel

private theorem box12112_3_gram196_run : box12112_3_gram195_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104031863243818652653281322130) = box12112_3_gram196_run0 :=
  box12112_3_gram196_run0_eq

def box12112_3_gram196 : Tree 12 := .close 13 0x8642428184314321431042104031863243818652653281322130
private theorem box12112_3_gram196_checked : box12112_3_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram195_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram196_run (by decide +kernel)

private def box12112_3_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram195_right.bind (run row12112Orientation.signs 32 0x8462845242814251648084a95496a985a8218690a285a194956365829382a18291829062a251a8219286a1829071a2518690a19491829362906290719286918290528632928695639562865265327032503292717283718353825182863281325132803260322130))).map Grid.toRows)
private def box12112_3_gram197_run0 : Option (Grid 12) := box12112_3_gram197_run0Rows.map Grid.ofRows
private theorem box12112_3_gram197_run0_eq : (box12112_3_gram195_right.bind (run row12112Orientation.signs 32 0x8462845242814251648084a95496a985a8218690a285a194956365829382a18291829062a251a8219286a1829071a2518690a19491829362906290719286918290528632928695639562865265327032503292717283718353825182863281325132803260322130)) = box12112_3_gram197_run0 := by decide +kernel

private def box12112_3_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram197_run0.bind (run row12112Orientation.signs 20 0x8462845242814251648084a95496a985a8218690a285a194956365829382a18291829062a251a821))).map Grid.toRows)
private def box12112_3_gram197_run32 : Option (Grid 12) := box12112_3_gram197_run32Rows.map Grid.ofRows
private theorem box12112_3_gram197_run32_eq : (box12112_3_gram197_run0.bind (run row12112Orientation.signs 20 0x8462845242814251648084a95496a985a8218690a285a194956365829382a18291829062a251a821)) = box12112_3_gram197_run32 := by decide +kernel

private theorem box12112_3_gram197_run : box12112_3_gram195_right.bind (run row12112Orientation.signs 52 0x8462845242814251648084a95496a985a8218690a285a194956365829382a18291829062a251a8219286a1829071a2518690a19491829362906290719286918290528632928695639562865265327032503292717283718353825182863281325132803260322130) = box12112_3_gram197_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x8462845242814251648084a95496a985a8218690a285a194956365829382a18291829062a251a8219286a1829071a2518690a19491829362906290719286918290528632928695639562865265327032503292717283718353825182863281325132803260322130 box12112_3_gram197_run0_eq (box12112_3_gram197_run32_eq)

def box12112_3_gram197 : Tree 12 := .close 52 0x8462845242814251648084a95496a985a8218690a285a194956365829382a18291829062a251a8219286a1829071a2518690a19491829362906290719286918290528632928695639562865265327032503292717283718353825182863281325132803260322130
private theorem box12112_3_gram197_checked : box12112_3_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram195_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram197_run (by decide +kernel)

def box12112_3_gram195 : Tree 12 := .split 1 0x4285 2 3 (65190542906847) box12112_3_gram196 box12112_3_gram197
private theorem box12112_3_gram195_checked : box12112_3_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram191_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram195_run box12112_3_gram195_left_eq box12112_3_gram195_right_eq box12112_3_gram196_checked box12112_3_gram197_checked

def box12112_3_gram191 : Tree 12 := .split 5 0x51207263506365326032 2 8 (-86208089128673) box12112_3_gram192 box12112_3_gram195
private theorem box12112_3_gram191_checked : box12112_3_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram190_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram191_run box12112_3_gram191_left_eq box12112_3_gram191_right_eq box12112_3_gram192_checked box12112_3_gram195_checked

private def box12112_3_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram190_right.bind (run row12112Orientation.signs 3 0x726350636532))).map Grid.toRows)
private def box12112_3_gram198_run0 : Option (Grid 12) := box12112_3_gram198_run0Rows.map Grid.ofRows
private theorem box12112_3_gram198_run0_eq : (box12112_3_gram190_right.bind (run row12112Orientation.signs 3 0x726350636532)) = box12112_3_gram198_run0 := by decide +kernel

private theorem box12112_3_gram198_run : box12112_3_gram190_right.bind (run row12112Orientation.signs 3 0x726350636532) = box12112_3_gram198_run0 :=
  box12112_3_gram198_run0_eq

private def box12112_3_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram198_run0 0 0 2 8 (-86208089128673) false).map Grid.toRows)
private def box12112_3_gram198_left : Option (Grid 12) := box12112_3_gram198_leftRows.map Grid.ofRows
private theorem box12112_3_gram198_left_eq : splitChild? row12112Orientation.signs box12112_3_gram198_run0 0 0 2 8 (-86208089128673) false = box12112_3_gram198_left := by decide +kernel

private def box12112_3_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram198_run0 0 0 2 8 (-86208089128673) true).map Grid.toRows)
private def box12112_3_gram198_right : Option (Grid 12) := box12112_3_gram198_rightRows.map Grid.ofRows
private theorem box12112_3_gram198_right_eq : splitChild? row12112Orientation.signs box12112_3_gram198_run0 0 0 2 8 (-86208089128673) true = box12112_3_gram198_right := by decide +kernel

private def box12112_3_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram198_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_3_gram199_run0 : Option (Grid 12) := box12112_3_gram199_run0Rows.map Grid.ofRows
private theorem box12112_3_gram199_run0_eq : (box12112_3_gram198_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_3_gram199_run0 := by decide +kernel

private theorem box12112_3_gram199_run : box12112_3_gram198_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_3_gram199_run0 :=
  box12112_3_gram199_run0_eq

private def box12112_3_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram199_run0 0 0 2 3 (65190542906847) false).map Grid.toRows)
private def box12112_3_gram199_left : Option (Grid 12) := box12112_3_gram199_leftRows.map Grid.ofRows
private theorem box12112_3_gram199_left_eq : splitChild? row12112Orientation.signs box12112_3_gram199_run0 0 0 2 3 (65190542906847) false = box12112_3_gram199_left := by decide +kernel

private def box12112_3_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram199_run0 0 0 2 3 (65190542906847) true).map Grid.toRows)
private def box12112_3_gram199_right : Option (Grid 12) := box12112_3_gram199_rightRows.map Grid.ofRows
private theorem box12112_3_gram199_right_eq : splitChild? row12112Orientation.signs box12112_3_gram199_run0 0 0 2 3 (65190542906847) true = box12112_3_gram199_right := by decide +kernel

private def box12112_3_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram199_left.bind (run row12112Orientation.signs 9 0xb27676838632728391828652653281322130))).map Grid.toRows)
private def box12112_3_gram200_run0 : Option (Grid 12) := box12112_3_gram200_run0Rows.map Grid.ofRows
private theorem box12112_3_gram200_run0_eq : (box12112_3_gram199_left.bind (run row12112Orientation.signs 9 0xb27676838632728391828652653281322130)) = box12112_3_gram200_run0 := by decide +kernel

private theorem box12112_3_gram200_run : box12112_3_gram199_left.bind (run row12112Orientation.signs 9 0xb27676838632728391828652653281322130) = box12112_3_gram200_run0 :=
  box12112_3_gram200_run0_eq

private def box12112_3_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram200_run0 0 0 3 6 (-49928292733877) false).map Grid.toRows)
private def box12112_3_gram200_left : Option (Grid 12) := box12112_3_gram200_leftRows.map Grid.ofRows
private theorem box12112_3_gram200_left_eq : splitChild? row12112Orientation.signs box12112_3_gram200_run0 0 0 3 6 (-49928292733877) false = box12112_3_gram200_left := by decide +kernel

private def box12112_3_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram200_run0 0 0 3 6 (-49928292733877) true).map Grid.toRows)
private def box12112_3_gram200_right : Option (Grid 12) := box12112_3_gram200_rightRows.map Grid.ofRows
private theorem box12112_3_gram200_right_eq : splitChild? row12112Orientation.signs box12112_3_gram200_run0 0 0 3 6 (-49928292733877) true = box12112_3_gram200_right := by decide +kernel

private def box12112_3_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram200_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263))).map Grid.toRows)
private def box12112_3_gram201_run0 : Option (Grid 12) := box12112_3_gram201_run0Rows.map Grid.ofRows
private theorem box12112_3_gram201_run0_eq : (box12112_3_gram200_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263)) = box12112_3_gram201_run0 := by decide +kernel

private theorem box12112_3_gram201_run : box12112_3_gram200_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263) = box12112_3_gram201_run0 :=
  box12112_3_gram201_run0_eq

private def box12112_3_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram201_run0 0 0 2 8 (-98039955711044) false).map Grid.toRows)
private def box12112_3_gram201_left : Option (Grid 12) := box12112_3_gram201_leftRows.map Grid.ofRows
private theorem box12112_3_gram201_left_eq : splitChild? row12112Orientation.signs box12112_3_gram201_run0 0 0 2 8 (-98039955711044) false = box12112_3_gram201_left := by decide +kernel

private def box12112_3_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram201_run0 0 0 2 8 (-98039955711044) true).map Grid.toRows)
private def box12112_3_gram201_right : Option (Grid 12) := box12112_3_gram201_rightRows.map Grid.ofRows
private theorem box12112_3_gram201_right_eq : splitChild? row12112Orientation.signs box12112_3_gram201_run0 0 0 2 8 (-98039955711044) true = box12112_3_gram201_right := by decide +kernel

private def box12112_3_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram201_left.bind (run row12112Orientation.signs 7 0x8296928692859563658253828632))).map Grid.toRows)
private def box12112_3_gram202_run0 : Option (Grid 12) := box12112_3_gram202_run0Rows.map Grid.ofRows
private theorem box12112_3_gram202_run0_eq : (box12112_3_gram201_left.bind (run row12112Orientation.signs 7 0x8296928692859563658253828632)) = box12112_3_gram202_run0 := by decide +kernel

private theorem box12112_3_gram202_run : box12112_3_gram201_left.bind (run row12112Orientation.signs 7 0x8296928692859563658253828632) = box12112_3_gram202_run0 :=
  box12112_3_gram202_run0_eq

def box12112_3_gram202 : Tree 12 := .close 7 0x8296928692859563658253828632
private theorem box12112_3_gram202_checked : box12112_3_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram201_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram202_run (by decide +kernel)

private def box12112_3_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram201_right.bind (run row12112Orientation.signs 13 0x829692869276928576b376837283956365825382b37286327281))).map Grid.toRows)
private def box12112_3_gram203_run0 : Option (Grid 12) := box12112_3_gram203_run0Rows.map Grid.ofRows
private theorem box12112_3_gram203_run0_eq : (box12112_3_gram201_right.bind (run row12112Orientation.signs 13 0x829692869276928576b376837283956365825382b37286327281)) = box12112_3_gram203_run0 := by decide +kernel

private theorem box12112_3_gram203_run : box12112_3_gram201_right.bind (run row12112Orientation.signs 13 0x829692869276928576b376837283956365825382b37286327281) = box12112_3_gram203_run0 :=
  box12112_3_gram203_run0_eq

def box12112_3_gram203 : Tree 12 := .close 13 0x829692869276928576b376837283956365825382b37286327281
private theorem box12112_3_gram203_checked : box12112_3_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram201_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram203_run (by decide +kernel)

def box12112_3_gram201 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263 2 8 (-98039955711044) box12112_3_gram202 box12112_3_gram203
private theorem box12112_3_gram201_checked : box12112_3_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram200_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram201_run box12112_3_gram201_left_eq box12112_3_gram201_right_eq box12112_3_gram202_checked box12112_3_gram203_checked

private def box12112_3_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram200_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032))).map Grid.toRows)
private def box12112_3_gram204_run0 : Option (Grid 12) := box12112_3_gram204_run0Rows.map Grid.ofRows
private theorem box12112_3_gram204_run0_eq : (box12112_3_gram200_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032)) = box12112_3_gram204_run0 := by decide +kernel

private theorem box12112_3_gram204_run : box12112_3_gram200_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032) = box12112_3_gram204_run0 :=
  box12112_3_gram204_run0_eq

def box12112_3_gram204 : Tree 12 := .close 9 0x619491848461619464808063863261326032
private theorem box12112_3_gram204_checked : box12112_3_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram200_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram204_run (by decide +kernel)

def box12112_3_gram200 : Tree 12 := .split 9 0xb27676838632728391828652653281322130 3 6 (-49928292733877) box12112_3_gram201 box12112_3_gram204
private theorem box12112_3_gram200_checked : box12112_3_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram199_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram200_run box12112_3_gram200_left_eq box12112_3_gram200_right_eq box12112_3_gram201_checked box12112_3_gram204_checked

private def box12112_3_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram199_right.bind (run row12112Orientation.signs 13 0x9271907171327032728391829062863281328032603292712130))).map Grid.toRows)
private def box12112_3_gram205_run0 : Option (Grid 12) := box12112_3_gram205_run0Rows.map Grid.ofRows
private theorem box12112_3_gram205_run0_eq : (box12112_3_gram199_right.bind (run row12112Orientation.signs 13 0x9271907171327032728391829062863281328032603292712130)) = box12112_3_gram205_run0 := by decide +kernel

private theorem box12112_3_gram205_run : box12112_3_gram199_right.bind (run row12112Orientation.signs 13 0x9271907171327032728391829062863281328032603292712130) = box12112_3_gram205_run0 :=
  box12112_3_gram205_run0_eq

private def box12112_3_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram205_run0 0 0 3 6 (-49928292733877) false).map Grid.toRows)
private def box12112_3_gram205_left : Option (Grid 12) := box12112_3_gram205_leftRows.map Grid.ofRows
private theorem box12112_3_gram205_left_eq : splitChild? row12112Orientation.signs box12112_3_gram205_run0 0 0 3 6 (-49928292733877) false = box12112_3_gram205_left := by decide +kernel

private def box12112_3_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram205_run0 0 0 3 6 (-49928292733877) true).map Grid.toRows)
private def box12112_3_gram205_right : Option (Grid 12) := box12112_3_gram205_rightRows.map Grid.ofRows
private theorem box12112_3_gram205_right_eq : splitChild? row12112Orientation.signs box12112_3_gram205_run0 0 0 3 6 (-49928292733877) true = box12112_3_gram205_right := by decide +kernel

private def box12112_3_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram205_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_3_gram206_run0 : Option (Grid 12) := box12112_3_gram206_run0Rows.map Grid.ofRows
private theorem box12112_3_gram206_run0_eq : (box12112_3_gram205_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_3_gram206_run0 := by decide +kernel

private theorem box12112_3_gram206_run : box12112_3_gram205_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_3_gram206_run0 :=
  box12112_3_gram206_run0_eq

def box12112_3_gram206 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_3_gram206_checked : box12112_3_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram205_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram206_run (by decide +kernel)

private def box12112_3_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram205_right.bind (run row12112Orientation.signs 25 0x8164648384918461869064806198908690638692918290829362905250329586928680638690907393628652653261326032))).map Grid.toRows)
private def box12112_3_gram207_run0 : Option (Grid 12) := box12112_3_gram207_run0Rows.map Grid.ofRows
private theorem box12112_3_gram207_run0_eq : (box12112_3_gram205_right.bind (run row12112Orientation.signs 25 0x8164648384918461869064806198908690638692918290829362905250329586928680638690907393628652653261326032)) = box12112_3_gram207_run0 := by decide +kernel

private theorem box12112_3_gram207_run : box12112_3_gram205_right.bind (run row12112Orientation.signs 25 0x8164648384918461869064806198908690638692918290829362905250329586928680638690907393628652653261326032) = box12112_3_gram207_run0 :=
  box12112_3_gram207_run0_eq

def box12112_3_gram207 : Tree 12 := .close 25 0x8164648384918461869064806198908690638692918290829362905250329586928680638690907393628652653261326032
private theorem box12112_3_gram207_checked : box12112_3_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram205_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram207_run (by decide +kernel)

def box12112_3_gram205 : Tree 12 := .split 13 0x9271907171327032728391829062863281328032603292712130 3 6 (-49928292733877) box12112_3_gram206 box12112_3_gram207
private theorem box12112_3_gram205_checked : box12112_3_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram199_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram205_run box12112_3_gram205_left_eq box12112_3_gram205_right_eq box12112_3_gram206_checked box12112_3_gram207_checked

def box12112_3_gram199 : Tree 12 := .split 1 0x7283 2 3 (65190542906847) box12112_3_gram200 box12112_3_gram205
private theorem box12112_3_gram199_checked : box12112_3_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram198_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram199_run box12112_3_gram199_left_eq box12112_3_gram199_right_eq box12112_3_gram200_checked box12112_3_gram205_checked

private def box12112_3_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram198_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_3_gram208_run0 : Option (Grid 12) := box12112_3_gram208_run0Rows.map Grid.ofRows
private theorem box12112_3_gram208_run0_eq : (box12112_3_gram198_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_3_gram208_run0 := by decide +kernel

private theorem box12112_3_gram208_run : box12112_3_gram198_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_3_gram208_run0 :=
  box12112_3_gram208_run0_eq

private def box12112_3_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram208_run0 0 0 2 3 (65190542906847) false).map Grid.toRows)
private def box12112_3_gram208_left : Option (Grid 12) := box12112_3_gram208_leftRows.map Grid.ofRows
private theorem box12112_3_gram208_left_eq : splitChild? row12112Orientation.signs box12112_3_gram208_run0 0 0 2 3 (65190542906847) false = box12112_3_gram208_left := by decide +kernel

private def box12112_3_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram208_run0 0 0 2 3 (65190542906847) true).map Grid.toRows)
private def box12112_3_gram208_right : Option (Grid 12) := box12112_3_gram208_rightRows.map Grid.ofRows
private theorem box12112_3_gram208_right_eq : splitChild? row12112Orientation.signs box12112_3_gram208_run0 0 0 2 3 (65190542906847) true = box12112_3_gram208_right := by decide +kernel

private def box12112_3_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram208_left.bind (run row12112Orientation.signs 12 0x619491848461619464809182863281326132803260322130))).map Grid.toRows)
private def box12112_3_gram209_run0 : Option (Grid 12) := box12112_3_gram209_run0Rows.map Grid.ofRows
private theorem box12112_3_gram209_run0_eq : (box12112_3_gram208_left.bind (run row12112Orientation.signs 12 0x619491848461619464809182863281326132803260322130)) = box12112_3_gram209_run0 := by decide +kernel

private theorem box12112_3_gram209_run : box12112_3_gram208_left.bind (run row12112Orientation.signs 12 0x619491848461619464809182863281326132803260322130) = box12112_3_gram209_run0 :=
  box12112_3_gram209_run0_eq

def box12112_3_gram209 : Tree 12 := .close 12 0x619491848461619464809182863281326132803260322130
private theorem box12112_3_gram209_checked : box12112_3_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram208_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram209_run (by decide +kernel)

private def box12112_3_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram208_right.bind (run row12112Orientation.signs 12 0x619491848461619464809182863281326132803260322130))).map Grid.toRows)
private def box12112_3_gram210_run0 : Option (Grid 12) := box12112_3_gram210_run0Rows.map Grid.ofRows
private theorem box12112_3_gram210_run0_eq : (box12112_3_gram208_right.bind (run row12112Orientation.signs 12 0x619491848461619464809182863281326132803260322130)) = box12112_3_gram210_run0 := by decide +kernel

private theorem box12112_3_gram210_run : box12112_3_gram208_right.bind (run row12112Orientation.signs 12 0x619491848461619464809182863281326132803260322130) = box12112_3_gram210_run0 :=
  box12112_3_gram210_run0_eq

def box12112_3_gram210 : Tree 12 := .close 12 0x619491848461619464809182863281326132803260322130
private theorem box12112_3_gram210_checked : box12112_3_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram208_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram210_run (by decide +kernel)

def box12112_3_gram208 : Tree 12 := .split 1 0x8652 2 3 (65190542906847) box12112_3_gram209 box12112_3_gram210
private theorem box12112_3_gram208_checked : box12112_3_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram198_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram208_run box12112_3_gram208_left_eq box12112_3_gram208_right_eq box12112_3_gram209_checked box12112_3_gram210_checked

def box12112_3_gram198 : Tree 12 := .split 3 0x726350636532 2 8 (-86208089128673) box12112_3_gram199 box12112_3_gram208
private theorem box12112_3_gram198_checked : box12112_3_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram190_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram198_run box12112_3_gram198_left_eq box12112_3_gram198_right_eq box12112_3_gram199_checked box12112_3_gram208_checked

def box12112_3_gram190 : Tree 12 := .split 2 0x61306032 3 6 (-62045199766556) box12112_3_gram191 box12112_3_gram198
private theorem box12112_3_gram190_checked : box12112_3_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram180_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram190_run box12112_3_gram190_left_eq box12112_3_gram190_right_eq box12112_3_gram191_checked box12112_3_gram198_checked

def box12112_3_gram180 : Tree 12 := .split 0 0x0 2 3 (48532658482714) box12112_3_gram181 box12112_3_gram190
private theorem box12112_3_gram180_checked : box12112_3_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram179_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram180_run box12112_3_gram180_left_eq box12112_3_gram180_right_eq box12112_3_gram181_checked box12112_3_gram190_checked

private def box12112_3_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram179_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_3_gram211_run0 : Option (Grid 12) := box12112_3_gram211_run0Rows.map Grid.ofRows
private theorem box12112_3_gram211_run0_eq : (box12112_3_gram179_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_3_gram211_run0 := by decide +kernel

private theorem box12112_3_gram211_run : box12112_3_gram179_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_3_gram211_run0 :=
  box12112_3_gram211_run0_eq

private def box12112_3_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram211_run0 0 0 2 3 (48532658482714) false).map Grid.toRows)
private def box12112_3_gram211_left : Option (Grid 12) := box12112_3_gram211_leftRows.map Grid.ofRows
private theorem box12112_3_gram211_left_eq : splitChild? row12112Orientation.signs box12112_3_gram211_run0 0 0 2 3 (48532658482714) false = box12112_3_gram211_left := by decide +kernel

private def box12112_3_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram211_run0 0 0 2 3 (48532658482714) true).map Grid.toRows)
private def box12112_3_gram211_right : Option (Grid 12) := box12112_3_gram211_rightRows.map Grid.ofRows
private theorem box12112_3_gram211_right_eq : splitChild? row12112Orientation.signs box12112_3_gram211_run0 0 0 2 3 (48532658482714) true = box12112_3_gram211_right := by decide +kernel

private def box12112_3_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram211_left.bind (run row12112Orientation.signs 22 0x8073703272818041403184212180429892839362813243819271218092867283826386526532813272302130))).map Grid.toRows)
private def box12112_3_gram212_run0 : Option (Grid 12) := box12112_3_gram212_run0Rows.map Grid.ofRows
private theorem box12112_3_gram212_run0_eq : (box12112_3_gram211_left.bind (run row12112Orientation.signs 22 0x8073703272818041403184212180429892839362813243819271218092867283826386526532813272302130)) = box12112_3_gram212_run0 := by decide +kernel

private theorem box12112_3_gram212_run : box12112_3_gram211_left.bind (run row12112Orientation.signs 22 0x8073703272818041403184212180429892839362813243819271218092867283826386526532813272302130) = box12112_3_gram212_run0 :=
  box12112_3_gram212_run0_eq

def box12112_3_gram212 : Tree 12 := .close 22 0x8073703272818041403184212180429892839362813243819271218092867283826386526532813272302130
private theorem box12112_3_gram212_checked : box12112_3_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram211_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram212_run (by decide +kernel)

private def box12112_3_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram211_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_3_gram213_run0 : Option (Grid 12) := box12112_3_gram213_run0Rows.map Grid.ofRows
private theorem box12112_3_gram213_run0_eq : (box12112_3_gram211_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_3_gram213_run0 := by decide +kernel

private theorem box12112_3_gram213_run : box12112_3_gram211_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_3_gram213_run0 :=
  box12112_3_gram213_run0_eq

def box12112_3_gram213 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_3_gram213_checked : box12112_3_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram211_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram213_run (by decide +kernel)

def box12112_3_gram211 : Tree 12 := .split 1 0x4285 2 3 (48532658482714) box12112_3_gram212 box12112_3_gram213
private theorem box12112_3_gram211_checked : box12112_3_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram179_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram211_run box12112_3_gram211_left_eq box12112_3_gram211_right_eq box12112_3_gram212_checked box12112_3_gram213_checked

def box12112_3_gram179 : Tree 12 := .split 2 0xb2637263 2 8 (-62544355963931) box12112_3_gram180 box12112_3_gram211
private theorem box12112_3_gram179_checked : box12112_3_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram178_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram179_run box12112_3_gram179_left_eq box12112_3_gram179_right_eq box12112_3_gram180_checked box12112_3_gram211_checked

private def box12112_3_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram178_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
private def box12112_3_gram214_run0 : Option (Grid 12) := box12112_3_gram214_run0Rows.map Grid.ofRows
private theorem box12112_3_gram214_run0_eq : (box12112_3_gram178_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_3_gram214_run0 := by decide +kernel

private theorem box12112_3_gram214_run : box12112_3_gram178_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_3_gram214_run0 :=
  box12112_3_gram214_run0_eq

private def box12112_3_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram214_run0 0 0 2 8 (-62544355963931) false).map Grid.toRows)
private def box12112_3_gram214_left : Option (Grid 12) := box12112_3_gram214_leftRows.map Grid.ofRows
private theorem box12112_3_gram214_left_eq : splitChild? row12112Orientation.signs box12112_3_gram214_run0 0 0 2 8 (-62544355963931) false = box12112_3_gram214_left := by decide +kernel

private def box12112_3_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram214_run0 0 0 2 8 (-62544355963931) true).map Grid.toRows)
private def box12112_3_gram214_right : Option (Grid 12) := box12112_3_gram214_rightRows.map Grid.ofRows
private theorem box12112_3_gram214_right_eq : splitChild? row12112Orientation.signs box12112_3_gram214_run0 0 0 2 8 (-62544355963931) true = box12112_3_gram214_right := by decide +kernel

private theorem box12112_3_gram215_run : box12112_3_gram214_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram214_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram214_left

private def box12112_3_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram214_left 0 0 2 3 (48532658482714) false).map Grid.toRows)
private def box12112_3_gram215_left : Option (Grid 12) := box12112_3_gram215_leftRows.map Grid.ofRows
private theorem box12112_3_gram215_left_eq : splitChild? row12112Orientation.signs box12112_3_gram214_left 0 0 2 3 (48532658482714) false = box12112_3_gram215_left := by decide +kernel

private def box12112_3_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram214_left 0 0 2 3 (48532658482714) true).map Grid.toRows)
private def box12112_3_gram215_right : Option (Grid 12) := box12112_3_gram215_rightRows.map Grid.ofRows
private theorem box12112_3_gram215_right_eq : splitChild? row12112Orientation.signs box12112_3_gram214_left 0 0 2 3 (48532658482714) true = box12112_3_gram215_right := by decide +kernel

private def box12112_3_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram215_left.bind (run row12112Orientation.signs 4 0x7263863286526532))).map Grid.toRows)
private def box12112_3_gram216_run0 : Option (Grid 12) := box12112_3_gram216_run0Rows.map Grid.ofRows
private theorem box12112_3_gram216_run0_eq : (box12112_3_gram215_left.bind (run row12112Orientation.signs 4 0x7263863286526532)) = box12112_3_gram216_run0 := by decide +kernel

private theorem box12112_3_gram216_run : box12112_3_gram215_left.bind (run row12112Orientation.signs 4 0x7263863286526532) = box12112_3_gram216_run0 :=
  box12112_3_gram216_run0_eq

private def box12112_3_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram216_run0 0 0 3 6 (-13577571635840) false).map Grid.toRows)
private def box12112_3_gram216_left : Option (Grid 12) := box12112_3_gram216_leftRows.map Grid.ofRows
private theorem box12112_3_gram216_left_eq : splitChild? row12112Orientation.signs box12112_3_gram216_run0 0 0 3 6 (-13577571635840) false = box12112_3_gram216_left := by decide +kernel

private def box12112_3_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram216_run0 0 0 3 6 (-13577571635840) true).map Grid.toRows)
private def box12112_3_gram216_right : Option (Grid 12) := box12112_3_gram216_rightRows.map Grid.ofRows
private theorem box12112_3_gram216_right_eq : splitChild? row12112Orientation.signs box12112_3_gram216_run0 0 0 3 6 (-13577571635840) true = box12112_3_gram216_right := by decide +kernel

private def box12112_3_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram216_left.bind (run row12112Orientation.signs 7 0x63b77683863263b7768363b77683))).map Grid.toRows)
private def box12112_3_gram217_run0 : Option (Grid 12) := box12112_3_gram217_run0Rows.map Grid.ofRows
private theorem box12112_3_gram217_run0_eq : (box12112_3_gram216_left.bind (run row12112Orientation.signs 7 0x63b77683863263b7768363b77683)) = box12112_3_gram217_run0 := by decide +kernel

private theorem box12112_3_gram217_run : box12112_3_gram216_left.bind (run row12112Orientation.signs 7 0x63b77683863263b7768363b77683) = box12112_3_gram217_run0 :=
  box12112_3_gram217_run0_eq

def box12112_3_gram217 : Tree 12 := .close 7 0x63b77683863263b7768363b77683
private theorem box12112_3_gram217_checked : box12112_3_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram216_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram217_run (by decide +kernel)

private def box12112_3_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram216_right.bind (run row12112Orientation.signs 15 0x32b772b6b27676837283b273b372863263b73286b2767683728382638632))).map Grid.toRows)
private def box12112_3_gram218_run0 : Option (Grid 12) := box12112_3_gram218_run0Rows.map Grid.ofRows
private theorem box12112_3_gram218_run0_eq : (box12112_3_gram216_right.bind (run row12112Orientation.signs 15 0x32b772b6b27676837283b273b372863263b73286b2767683728382638632)) = box12112_3_gram218_run0 := by decide +kernel

private theorem box12112_3_gram218_run : box12112_3_gram216_right.bind (run row12112Orientation.signs 15 0x32b772b6b27676837283b273b372863263b73286b2767683728382638632) = box12112_3_gram218_run0 :=
  box12112_3_gram218_run0_eq

def box12112_3_gram218 : Tree 12 := .close 15 0x32b772b6b27676837283b273b372863263b73286b2767683728382638632
private theorem box12112_3_gram218_checked : box12112_3_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram216_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram218_run (by decide +kernel)

def box12112_3_gram216 : Tree 12 := .split 4 0x7263863286526532 3 6 (-13577571635840) box12112_3_gram217 box12112_3_gram218
private theorem box12112_3_gram216_checked : box12112_3_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram215_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram216_run box12112_3_gram216_left_eq box12112_3_gram216_right_eq box12112_3_gram217_checked box12112_3_gram218_checked

private def box12112_3_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram215_right.bind (run row12112Orientation.signs 4 0x5120506360322130))).map Grid.toRows)
private def box12112_3_gram219_run0 : Option (Grid 12) := box12112_3_gram219_run0Rows.map Grid.ofRows
private theorem box12112_3_gram219_run0_eq : (box12112_3_gram215_right.bind (run row12112Orientation.signs 4 0x5120506360322130)) = box12112_3_gram219_run0 := by decide +kernel

private theorem box12112_3_gram219_run : box12112_3_gram215_right.bind (run row12112Orientation.signs 4 0x5120506360322130) = box12112_3_gram219_run0 :=
  box12112_3_gram219_run0_eq

private def box12112_3_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram219_run0 0 0 3 6 (-13577571635840) false).map Grid.toRows)
private def box12112_3_gram219_left : Option (Grid 12) := box12112_3_gram219_leftRows.map Grid.ofRows
private theorem box12112_3_gram219_left_eq : splitChild? row12112Orientation.signs box12112_3_gram219_run0 0 0 3 6 (-13577571635840) false = box12112_3_gram219_left := by decide +kernel

private def box12112_3_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram219_run0 0 0 3 6 (-13577571635840) true).map Grid.toRows)
private def box12112_3_gram219_right : Option (Grid 12) := box12112_3_gram219_rightRows.map Grid.ofRows
private theorem box12112_3_gram219_right_eq : splitChild? row12112Orientation.signs box12112_3_gram219_run0 0 0 3 6 (-13577571635840) true = box12112_3_gram219_right := by decide +kernel

private def box12112_3_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram219_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_3_gram220_run0 : Option (Grid 12) := box12112_3_gram220_run0Rows.map Grid.ofRows
private theorem box12112_3_gram220_run0_eq : (box12112_3_gram219_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_3_gram220_run0 := by decide +kernel

private theorem box12112_3_gram220_run : box12112_3_gram219_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_3_gram220_run0 :=
  box12112_3_gram220_run0_eq

private def box12112_3_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram220_run0 0 0 2 8 (-86208089128673) false).map Grid.toRows)
private def box12112_3_gram220_left : Option (Grid 12) := box12112_3_gram220_leftRows.map Grid.ofRows
private theorem box12112_3_gram220_left_eq : splitChild? row12112Orientation.signs box12112_3_gram220_run0 0 0 2 8 (-86208089128673) false = box12112_3_gram220_left := by decide +kernel

private def box12112_3_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram220_run0 0 0 2 8 (-86208089128673) true).map Grid.toRows)
private def box12112_3_gram220_right : Option (Grid 12) := box12112_3_gram220_rightRows.map Grid.ofRows
private theorem box12112_3_gram220_right_eq : splitChild? row12112Orientation.signs box12112_3_gram220_run0 0 0 2 8 (-86208089128673) true = box12112_3_gram220_right := by decide +kernel

private theorem box12112_3_gram221_run : box12112_3_gram220_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram220_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram220_left

private def box12112_3_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram220_left 0 0 2 3 (65190542906847) false).map Grid.toRows)
private def box12112_3_gram221_left : Option (Grid 12) := box12112_3_gram221_leftRows.map Grid.ofRows
private theorem box12112_3_gram221_left_eq : splitChild? row12112Orientation.signs box12112_3_gram220_left 0 0 2 3 (65190542906847) false = box12112_3_gram221_left := by decide +kernel

private def box12112_3_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram220_left 0 0 2 3 (65190542906847) true).map Grid.toRows)
private def box12112_3_gram221_right : Option (Grid 12) := box12112_3_gram221_rightRows.map Grid.ofRows
private theorem box12112_3_gram221_right_eq : splitChild? row12112Orientation.signs box12112_3_gram220_left 0 0 2 3 (65190542906847) true = box12112_3_gram221_right := by decide +kernel

private def box12112_3_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram221_left.bind (run row12112Orientation.signs 32 0xb28686b382b3b873b273b2637263b821b321b387b1a576b3b873b563b263a182b832b387a8b5b873b563b263b832b132b387b873b863b263b372b263b372b276b165768386326532a251a1947283538291825182865265328132613251322130))).map Grid.toRows)
private def box12112_3_gram222_run0 : Option (Grid 12) := box12112_3_gram222_run0Rows.map Grid.ofRows
private theorem box12112_3_gram222_run0_eq : (box12112_3_gram221_left.bind (run row12112Orientation.signs 32 0xb28686b382b3b873b273b2637263b821b321b387b1a576b3b873b563b263a182b832b387a8b5b873b563b263b832b132b387b873b863b263b372b263b372b276b165768386326532a251a1947283538291825182865265328132613251322130)) = box12112_3_gram222_run0 := by decide +kernel

private def box12112_3_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram222_run0.bind (run row12112Orientation.signs 16 0xb28686b382b3b873b273b2637263b821b321b387b1a576b3b873b563b263a182))).map Grid.toRows)
private def box12112_3_gram222_run32 : Option (Grid 12) := box12112_3_gram222_run32Rows.map Grid.ofRows
private theorem box12112_3_gram222_run32_eq : (box12112_3_gram222_run0.bind (run row12112Orientation.signs 16 0xb28686b382b3b873b273b2637263b821b321b387b1a576b3b873b563b263a182)) = box12112_3_gram222_run32 := by decide +kernel

private theorem box12112_3_gram222_run : box12112_3_gram221_left.bind (run row12112Orientation.signs 48 0xb28686b382b3b873b273b2637263b821b321b387b1a576b3b873b563b263a182b832b387a8b5b873b563b263b832b132b387b873b863b263b372b263b372b276b165768386326532a251a1947283538291825182865265328132613251322130) = box12112_3_gram222_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb28686b382b3b873b273b2637263b821b321b387b1a576b3b873b563b263a182b832b387a8b5b873b563b263b832b132b387b873b863b263b372b263b372b276b165768386326532a251a1947283538291825182865265328132613251322130 box12112_3_gram222_run0_eq (box12112_3_gram222_run32_eq)

def box12112_3_gram222 : Tree 12 := .close 48 0xb28686b382b3b873b273b2637263b821b321b387b1a576b3b873b563b263a182b832b387a8b5b873b563b263b832b132b387b873b863b263b372b263b372b276b165768386326532a251a1947283538291825182865265328132613251322130
private theorem box12112_3_gram222_checked : box12112_3_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram221_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram222_run (by decide +kernel)

private def box12112_3_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram221_right.bind (run row12112Orientation.signs 17 0x86909071902186737632713270329271728372639182906281328032603292712130))).map Grid.toRows)
private def box12112_3_gram223_run0 : Option (Grid 12) := box12112_3_gram223_run0Rows.map Grid.ofRows
private theorem box12112_3_gram223_run0_eq : (box12112_3_gram221_right.bind (run row12112Orientation.signs 17 0x86909071902186737632713270329271728372639182906281328032603292712130)) = box12112_3_gram223_run0 := by decide +kernel

private theorem box12112_3_gram223_run : box12112_3_gram221_right.bind (run row12112Orientation.signs 17 0x86909071902186737632713270329271728372639182906281328032603292712130) = box12112_3_gram223_run0 :=
  box12112_3_gram223_run0_eq

private def box12112_3_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram223_run0 0 0 3 6 (-25694478668519) false).map Grid.toRows)
private def box12112_3_gram223_left : Option (Grid 12) := box12112_3_gram223_leftRows.map Grid.ofRows
private theorem box12112_3_gram223_left_eq : splitChild? row12112Orientation.signs box12112_3_gram223_run0 0 0 3 6 (-25694478668519) false = box12112_3_gram223_left := by decide +kernel

private def box12112_3_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram223_run0 0 0 3 6 (-25694478668519) true).map Grid.toRows)
private def box12112_3_gram223_right : Option (Grid 12) := box12112_3_gram223_rightRows.map Grid.ofRows
private theorem box12112_3_gram223_right_eq : splitChild? row12112Orientation.signs box12112_3_gram223_run0 0 0 3 6 (-25694478668519) true = box12112_3_gram223_right := by decide +kernel

private def box12112_3_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram223_left.bind (run row12112Orientation.signs 14 0x10636032326163216194648080638690906380639362863261326032))).map Grid.toRows)
private def box12112_3_gram224_run0 : Option (Grid 12) := box12112_3_gram224_run0Rows.map Grid.ofRows
private theorem box12112_3_gram224_run0_eq : (box12112_3_gram223_left.bind (run row12112Orientation.signs 14 0x10636032326163216194648080638690906380639362863261326032)) = box12112_3_gram224_run0 := by decide +kernel

private theorem box12112_3_gram224_run : box12112_3_gram223_left.bind (run row12112Orientation.signs 14 0x10636032326163216194648080638690906380639362863261326032) = box12112_3_gram224_run0 :=
  box12112_3_gram224_run0_eq

def box12112_3_gram224 : Tree 12 := .close 14 0x10636032326163216194648080638690906380639362863261326032
private theorem box12112_3_gram224_checked : box12112_3_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram223_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram224_run (by decide +kernel)

private def box12112_3_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram223_right.bind (run row12112Orientation.signs 29 0x61949184846186906194816380638690648061949062603186906480619480636031869064806194806386906480906380639362863261326032))).map Grid.toRows)
private def box12112_3_gram225_run0 : Option (Grid 12) := box12112_3_gram225_run0Rows.map Grid.ofRows
private theorem box12112_3_gram225_run0_eq : (box12112_3_gram223_right.bind (run row12112Orientation.signs 29 0x61949184846186906194816380638690648061949062603186906480619480636031869064806194806386906480906380639362863261326032)) = box12112_3_gram225_run0 := by decide +kernel

private theorem box12112_3_gram225_run : box12112_3_gram223_right.bind (run row12112Orientation.signs 29 0x61949184846186906194816380638690648061949062603186906480619480636031869064806194806386906480906380639362863261326032) = box12112_3_gram225_run0 :=
  box12112_3_gram225_run0_eq

def box12112_3_gram225 : Tree 12 := .close 29 0x61949184846186906194816380638690648061949062603186906480619480636031869064806194806386906480906380639362863261326032
private theorem box12112_3_gram225_checked : box12112_3_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram223_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram225_run (by decide +kernel)

def box12112_3_gram223 : Tree 12 := .split 17 0x86909071902186737632713270329271728372639182906281328032603292712130 3 6 (-25694478668519) box12112_3_gram224 box12112_3_gram225
private theorem box12112_3_gram223_checked : box12112_3_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram221_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram223_run box12112_3_gram223_left_eq box12112_3_gram223_right_eq box12112_3_gram224_checked box12112_3_gram225_checked

def box12112_3_gram221 : Tree 12 := .split 0 0x0 2 3 (65190542906847) box12112_3_gram222 box12112_3_gram223
private theorem box12112_3_gram221_checked : box12112_3_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram220_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram221_run box12112_3_gram221_left_eq box12112_3_gram221_right_eq box12112_3_gram222_checked box12112_3_gram223_checked

private def box12112_3_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram220_right.bind (run row12112Orientation.signs 7 0x6082806360828063608286328652))).map Grid.toRows)
private def box12112_3_gram226_run0 : Option (Grid 12) := box12112_3_gram226_run0Rows.map Grid.ofRows
private theorem box12112_3_gram226_run0_eq : (box12112_3_gram220_right.bind (run row12112Orientation.signs 7 0x6082806360828063608286328652)) = box12112_3_gram226_run0 := by decide +kernel

private theorem box12112_3_gram226_run : box12112_3_gram220_right.bind (run row12112Orientation.signs 7 0x6082806360828063608286328652) = box12112_3_gram226_run0 :=
  box12112_3_gram226_run0_eq

private def box12112_3_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram226_run0 0 0 2 3 (65190542906847) false).map Grid.toRows)
private def box12112_3_gram226_left : Option (Grid 12) := box12112_3_gram226_leftRows.map Grid.ofRows
private theorem box12112_3_gram226_left_eq : splitChild? row12112Orientation.signs box12112_3_gram226_run0 0 0 2 3 (65190542906847) false = box12112_3_gram226_left := by decide +kernel

private def box12112_3_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram226_run0 0 0 2 3 (65190542906847) true).map Grid.toRows)
private def box12112_3_gram226_right : Option (Grid 12) := box12112_3_gram226_rightRows.map Grid.ofRows
private theorem box12112_3_gram226_right_eq : splitChild? row12112Orientation.signs box12112_3_gram226_run0 0 0 2 3 (65190542906847) true = box12112_3_gram226_right := by decide +kernel

private def box12112_3_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram226_left.bind (run row12112Orientation.signs 9 0x619491849182846164808632813261322130))).map Grid.toRows)
private def box12112_3_gram227_run0 : Option (Grid 12) := box12112_3_gram227_run0Rows.map Grid.ofRows
private theorem box12112_3_gram227_run0_eq : (box12112_3_gram226_left.bind (run row12112Orientation.signs 9 0x619491849182846164808632813261322130)) = box12112_3_gram227_run0 := by decide +kernel

private theorem box12112_3_gram227_run : box12112_3_gram226_left.bind (run row12112Orientation.signs 9 0x619491849182846164808632813261322130) = box12112_3_gram227_run0 :=
  box12112_3_gram227_run0_eq

def box12112_3_gram227 : Tree 12 := .close 9 0x619491849182846164808632813261322130
private theorem box12112_3_gram227_checked : box12112_3_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram226_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram227_run (by decide +kernel)

private def box12112_3_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram226_right.bind (run row12112Orientation.signs 11 0x61949184846164806194918281326132603264802130))).map Grid.toRows)
private def box12112_3_gram228_run0 : Option (Grid 12) := box12112_3_gram228_run0Rows.map Grid.ofRows
private theorem box12112_3_gram228_run0_eq : (box12112_3_gram226_right.bind (run row12112Orientation.signs 11 0x61949184846164806194918281326132603264802130)) = box12112_3_gram228_run0 := by decide +kernel

private theorem box12112_3_gram228_run : box12112_3_gram226_right.bind (run row12112Orientation.signs 11 0x61949184846164806194918281326132603264802130) = box12112_3_gram228_run0 :=
  box12112_3_gram228_run0_eq

def box12112_3_gram228 : Tree 12 := .close 11 0x61949184846164806194918281326132603264802130
private theorem box12112_3_gram228_checked : box12112_3_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram226_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram228_run (by decide +kernel)

def box12112_3_gram226 : Tree 12 := .split 7 0x6082806360828063608286328652 2 3 (65190542906847) box12112_3_gram227 box12112_3_gram228
private theorem box12112_3_gram226_checked : box12112_3_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram220_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram226_run box12112_3_gram226_left_eq box12112_3_gram226_right_eq box12112_3_gram227_checked box12112_3_gram228_checked

def box12112_3_gram220 : Tree 12 := .split 1 0x7263 2 8 (-86208089128673) box12112_3_gram221 box12112_3_gram226
private theorem box12112_3_gram220_checked : box12112_3_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram219_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram220_run box12112_3_gram220_left_eq box12112_3_gram220_right_eq box12112_3_gram221_checked box12112_3_gram226_checked

private def box12112_3_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram219_right.bind (run row12112Orientation.signs 3 0x768386526532))).map Grid.toRows)
private def box12112_3_gram229_run0 : Option (Grid 12) := box12112_3_gram229_run0Rows.map Grid.ofRows
private theorem box12112_3_gram229_run0_eq : (box12112_3_gram219_right.bind (run row12112Orientation.signs 3 0x768386526532)) = box12112_3_gram229_run0 := by decide +kernel

private theorem box12112_3_gram229_run : box12112_3_gram219_right.bind (run row12112Orientation.signs 3 0x768386526532) = box12112_3_gram229_run0 :=
  box12112_3_gram229_run0_eq

private def box12112_3_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram229_run0 0 0 2 8 (-86208089128673) false).map Grid.toRows)
private def box12112_3_gram229_left : Option (Grid 12) := box12112_3_gram229_leftRows.map Grid.ofRows
private theorem box12112_3_gram229_left_eq : splitChild? row12112Orientation.signs box12112_3_gram229_run0 0 0 2 8 (-86208089128673) false = box12112_3_gram229_left := by decide +kernel

private def box12112_3_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram229_run0 0 0 2 8 (-86208089128673) true).map Grid.toRows)
private def box12112_3_gram229_right : Option (Grid 12) := box12112_3_gram229_rightRows.map Grid.ofRows
private theorem box12112_3_gram229_right_eq : splitChild? row12112Orientation.signs box12112_3_gram229_run0 0 0 2 8 (-86208089128673) true = box12112_3_gram229_right := by decide +kernel

private theorem box12112_3_gram230_run : box12112_3_gram229_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram229_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram229_left

private def box12112_3_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram229_left 0 0 2 3 (65190542906847) false).map Grid.toRows)
private def box12112_3_gram230_left : Option (Grid 12) := box12112_3_gram230_leftRows.map Grid.ofRows
private theorem box12112_3_gram230_left_eq : splitChild? row12112Orientation.signs box12112_3_gram229_left 0 0 2 3 (65190542906847) false = box12112_3_gram230_left := by decide +kernel

private def box12112_3_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram229_left 0 0 2 3 (65190542906847) true).map Grid.toRows)
private def box12112_3_gram230_right : Option (Grid 12) := box12112_3_gram230_rightRows.map Grid.ofRows
private theorem box12112_3_gram230_right_eq : splitChild? row12112Orientation.signs box12112_3_gram229_left 0 0 2 3 (65190542906847) true = box12112_3_gram230_right := by decide +kernel

private def box12112_3_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram230_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130))).map Grid.toRows)
private def box12112_3_gram231_run0 : Option (Grid 12) := box12112_3_gram231_run0Rows.map Grid.ofRows
private theorem box12112_3_gram231_run0_eq : (box12112_3_gram230_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130)) = box12112_3_gram231_run0 := by decide +kernel

private theorem box12112_3_gram231_run : box12112_3_gram230_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130) = box12112_3_gram231_run0 :=
  box12112_3_gram231_run0_eq

def box12112_3_gram231 : Tree 12 := .close 7 0x8194846191828632813261322130
private theorem box12112_3_gram231_checked : box12112_3_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram230_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram231_run (by decide +kernel)

private def box12112_3_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram230_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372863292718673b263b3727632a251a1947283b2637263538291825182b16281326132513292712130))).map Grid.toRows)
private def box12112_3_gram232_run0 : Option (Grid 12) := box12112_3_gram232_run0Rows.map Grid.ofRows
private theorem box12112_3_gram232_run0_eq : (box12112_3_gram230_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372863292718673b263b3727632a251a1947283b2637263538291825182b16281326132513292712130)) = box12112_3_gram232_run0 := by decide +kernel

private theorem box12112_3_gram232_run : box12112_3_gram230_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372863292718673b263b3727632a251a1947283b2637263538291825182b16281326132513292712130) = box12112_3_gram232_run0 :=
  box12112_3_gram232_run0_eq

private def box12112_3_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram232_run0 0 0 3 6 (-1460664603161) false).map Grid.toRows)
private def box12112_3_gram232_left : Option (Grid 12) := box12112_3_gram232_leftRows.map Grid.ofRows
private theorem box12112_3_gram232_left_eq : splitChild? row12112Orientation.signs box12112_3_gram232_run0 0 0 3 6 (-1460664603161) false = box12112_3_gram232_left := by decide +kernel

private def box12112_3_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram232_run0 0 0 3 6 (-1460664603161) true).map Grid.toRows)
private def box12112_3_gram232_right : Option (Grid 12) := box12112_3_gram232_rightRows.map Grid.ofRows
private theorem box12112_3_gram232_right_eq : splitChild? row12112Orientation.signs box12112_3_gram232_run0 0 0 3 6 (-1460664603161) true = box12112_3_gram232_right := by decide +kernel

private def box12112_3_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram232_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a1525132a2b1a25151ba5386b1a586b3b873b563b263b372a1526532b132a2b1b3218690b3875386b1a5b8738673b863b563b26372638063b372a1526532b132a2b19071b3875386b1a576b3b8738673b863b563b26372637063a182b132b387a8b576b3b873b863b563b2639063b3729362906265326032))).map Grid.toRows)
private def box12112_3_gram233_run0 : Option (Grid 12) := box12112_3_gram233_run0Rows.map Grid.ofRows
private theorem box12112_3_gram233_run0_eq : (box12112_3_gram232_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a1525132a2b1a25151ba5386b1a586b3b873b563b263b372a1526532b132a2b1b3218690b3875386b1a5b8738673b863b563b26372638063b372a1526532b132a2b19071b3875386b1a576b3b8738673b863b563b26372637063a182b132b387a8b576b3b873b863b563b2639063b3729362906265326032)) = box12112_3_gram233_run0 := by decide +kernel

private def box12112_3_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram233_run0.bind (run row12112Orientation.signs 30 0xa1b2b1a2a1525132a2b1a25151ba5386b1a586b3b873b563b263b372a1526532b132a2b1b3218690b3875386b1a5b8738673b863b563b26372638063))).map Grid.toRows)
private def box12112_3_gram233_run32 : Option (Grid 12) := box12112_3_gram233_run32Rows.map Grid.ofRows
private theorem box12112_3_gram233_run32_eq : (box12112_3_gram233_run0.bind (run row12112Orientation.signs 30 0xa1b2b1a2a1525132a2b1a25151ba5386b1a586b3b873b563b263b372a1526532b132a2b1b3218690b3875386b1a5b8738673b863b563b26372638063)) = box12112_3_gram233_run32 := by decide +kernel

private theorem box12112_3_gram233_run : box12112_3_gram232_left.bind (run row12112Orientation.signs 62 0xa1b2b1a2a1525132a2b1a25151ba5386b1a586b3b873b563b263b372a1526532b132a2b1b3218690b3875386b1a5b8738673b863b563b26372638063b372a1526532b132a2b19071b3875386b1a576b3b8738673b863b563b26372637063a182b132b387a8b576b3b873b863b563b2639063b3729362906265326032) = box12112_3_gram233_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0xa1b2b1a2a1525132a2b1a25151ba5386b1a586b3b873b563b263b372a1526532b132a2b1b3218690b3875386b1a5b8738673b863b563b26372638063b372a1526532b132a2b19071b3875386b1a576b3b8738673b863b563b26372637063a182b132b387a8b576b3b873b863b563b2639063b3729362906265326032 box12112_3_gram233_run0_eq (box12112_3_gram233_run32_eq)

def box12112_3_gram233 : Tree 12 := .close 62 0xa1b2b1a2a1525132a2b1a25151ba5386b1a586b3b873b563b263b372a1526532b132a2b1b3218690b3875386b1a5b8738673b863b563b26372638063b372a1526532b132a2b19071b3875386b1a576b3b8738673b863b563b26372637063a182b132b387a8b576b3b873b863b563b2639063b3729362906265326032
private theorem box12112_3_gram233_checked : box12112_3_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram232_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram233_run (by decide +kernel)

private def box12112_3_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram232_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b273b563726365327132b321b3875386b1a576b3b873b863b563b26386326532))).map Grid.toRows)
private def box12112_3_gram234_run0 : Option (Grid 12) := box12112_3_gram234_run0Rows.map Grid.ofRows
private theorem box12112_3_gram234_run0_eq : (box12112_3_gram232_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b273b563726365327132b321b3875386b1a576b3b873b863b563b26386326532)) = box12112_3_gram234_run0 := by decide +kernel

private theorem box12112_3_gram234_run : box12112_3_gram232_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b273b563726365327132b321b3875386b1a576b3b873b863b563b26386326532) = box12112_3_gram234_run0 :=
  box12112_3_gram234_run0_eq

def box12112_3_gram234 : Tree 12 := .close 18 0x21b7b1a5b273b563726365327132b321b3875386b1a576b3b873b863b563b26386326532
private theorem box12112_3_gram234_checked : box12112_3_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram232_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram234_run (by decide +kernel)

def box12112_3_gram232 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b372863292718673b263b3727632a251a1947283b2637263538291825182b16281326132513292712130 3 6 (-1460664603161) box12112_3_gram233 box12112_3_gram234
private theorem box12112_3_gram232_checked : box12112_3_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram230_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram232_run box12112_3_gram232_left_eq box12112_3_gram232_right_eq box12112_3_gram233_checked box12112_3_gram234_checked

def box12112_3_gram230 : Tree 12 := .split 0 0x0 2 3 (65190542906847) box12112_3_gram231 box12112_3_gram232
private theorem box12112_3_gram230_checked : box12112_3_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram229_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram230_run box12112_3_gram230_left_eq box12112_3_gram230_right_eq box12112_3_gram231_checked box12112_3_gram232_checked

private def box12112_3_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram229_right.bind (run row12112Orientation.signs 23 0x81202186819461949184846164806180619480639182608264809286816380636182608286328063608286528132))).map Grid.toRows)
private def box12112_3_gram235_run0 : Option (Grid 12) := box12112_3_gram235_run0Rows.map Grid.ofRows
private theorem box12112_3_gram235_run0_eq : (box12112_3_gram229_right.bind (run row12112Orientation.signs 23 0x81202186819461949184846164806180619480639182608264809286816380636182608286328063608286528132)) = box12112_3_gram235_run0 := by decide +kernel

private theorem box12112_3_gram235_run : box12112_3_gram229_right.bind (run row12112Orientation.signs 23 0x81202186819461949184846164806180619480639182608264809286816380636182608286328063608286528132) = box12112_3_gram235_run0 :=
  box12112_3_gram235_run0_eq

def box12112_3_gram235 : Tree 12 := .close 23 0x81202186819461949184846164806180619480639182608264809286816380636182608286328063608286528132
private theorem box12112_3_gram235_checked : box12112_3_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram229_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram235_run (by decide +kernel)

def box12112_3_gram229 : Tree 12 := .split 3 0x768386526532 2 8 (-86208089128673) box12112_3_gram230 box12112_3_gram235
private theorem box12112_3_gram229_checked : box12112_3_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram219_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram229_run box12112_3_gram229_left_eq box12112_3_gram229_right_eq box12112_3_gram230_checked box12112_3_gram235_checked

def box12112_3_gram219 : Tree 12 := .split 4 0x5120506360322130 3 6 (-13577571635840) box12112_3_gram220 box12112_3_gram229
private theorem box12112_3_gram219_checked : box12112_3_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram215_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram219_run box12112_3_gram219_left_eq box12112_3_gram219_right_eq box12112_3_gram220_checked box12112_3_gram229_checked

def box12112_3_gram215 : Tree 12 := .split 0 0x0 2 3 (48532658482714) box12112_3_gram216 box12112_3_gram219
private theorem box12112_3_gram215_checked : box12112_3_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram214_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram215_run box12112_3_gram215_left_eq box12112_3_gram215_right_eq box12112_3_gram216_checked box12112_3_gram219_checked

private def box12112_3_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram214_right.bind (run row12112Orientation.signs 19 0x6194918491826182842164802130429892863286608286328132213032864285826363828652))).map Grid.toRows)
private def box12112_3_gram236_run0 : Option (Grid 12) := box12112_3_gram236_run0Rows.map Grid.ofRows
private theorem box12112_3_gram236_run0_eq : (box12112_3_gram214_right.bind (run row12112Orientation.signs 19 0x6194918491826182842164802130429892863286608286328132213032864285826363828652)) = box12112_3_gram236_run0 := by decide +kernel

private theorem box12112_3_gram236_run : box12112_3_gram214_right.bind (run row12112Orientation.signs 19 0x6194918491826182842164802130429892863286608286328132213032864285826363828652) = box12112_3_gram236_run0 :=
  box12112_3_gram236_run0_eq

def box12112_3_gram236 : Tree 12 := .close 19 0x6194918491826182842164802130429892863286608286328132213032864285826363828652
private theorem box12112_3_gram236_checked : box12112_3_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram214_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram236_run (by decide +kernel)

def box12112_3_gram214 : Tree 12 := .split 2 0x65326130 2 8 (-62544355963931) box12112_3_gram215 box12112_3_gram236
private theorem box12112_3_gram214_checked : box12112_3_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram178_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram214_run box12112_3_gram214_left_eq box12112_3_gram214_right_eq box12112_3_gram215_checked box12112_3_gram236_checked

def box12112_3_gram178 : Tree 12 := .split 1 0x6032 3 6 (-37811385701198) box12112_3_gram179 box12112_3_gram214
theorem box12112_3_gram178_checked : box12112_3_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram177_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram178_run box12112_3_gram178_left_eq box12112_3_gram178_right_eq box12112_3_gram179_checked box12112_3_gram214_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
