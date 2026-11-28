module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_26_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram70_left.bind (run row19941Orientation.signs 7 0xb07370817183817393b887b381b3))).map Grid.toRows)
private def box19941_26_gram71_run0 : Option (Grid 12) := box19941_26_gram71_run0Rows.map Grid.ofRows
private theorem box19941_26_gram71_run0_eq : (box19941_26_gram70_left.bind (run row19941Orientation.signs 7 0xb07370817183817393b887b381b3)) = box19941_26_gram71_run0 := by decide +kernel

private theorem box19941_26_gram71_run : box19941_26_gram70_left.bind (run row19941Orientation.signs 7 0xb07370817183817393b887b381b3) = box19941_26_gram71_run0 :=
  box19941_26_gram71_run0_eq

private def box19941_26_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram71_run0 0 0 1 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram71_left : Option (Grid 12) := box19941_26_gram71_leftRows.map Grid.ofRows
private theorem box19941_26_gram71_left_eq : splitChild? row19941Orientation.signs box19941_26_gram71_run0 0 0 1 11 (61637225061036) false = box19941_26_gram71_left := by decide +kernel

private def box19941_26_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram71_run0 0 0 1 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram71_right : Option (Grid 12) := box19941_26_gram71_rightRows.map Grid.ofRows
private theorem box19941_26_gram71_right_eq : splitChild? row19941Orientation.signs box19941_26_gram71_run0 0 0 1 11 (61637225061036) true = box19941_26_gram71_right := by decide +kernel

private def box19941_26_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram71_left.bind (run row19941Orientation.signs 21 0x653265716320612061b4605250b1b0737081b67164b0612087b3b652605250b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram72_run0 : Option (Grid 12) := box19941_26_gram72_run0Rows.map Grid.ofRows
private theorem box19941_26_gram72_run0_eq : (box19941_26_gram71_left.bind (run row19941Orientation.signs 21 0x653265716320612061b4605250b1b0737081b67164b0612087b3b652605250b140b1b671b251b731b031)) = box19941_26_gram72_run0 := by decide +kernel

private theorem box19941_26_gram72_run : box19941_26_gram71_left.bind (run row19941Orientation.signs 21 0x653265716320612061b4605250b1b0737081b67164b0612087b3b652605250b140b1b671b251b731b031) = box19941_26_gram72_run0 :=
  box19941_26_gram72_run0_eq

private def box19941_26_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram72_run0 0 0 4 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram72_left : Option (Grid 12) := box19941_26_gram72_leftRows.map Grid.ofRows
private theorem box19941_26_gram72_left_eq : splitChild? row19941Orientation.signs box19941_26_gram72_run0 0 0 4 11 (39000603088564) false = box19941_26_gram72_left := by decide +kernel

private def box19941_26_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram72_run0 0 0 4 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram72_right : Option (Grid 12) := box19941_26_gram72_rightRows.map Grid.ofRows
private theorem box19941_26_gram72_right_eq : splitChild? row19941Orientation.signs box19941_26_gram72_run0 0 0 4 11 (39000603088564) true = box19941_26_gram72_right := by decide +kernel

private theorem box19941_26_gram73_run : box19941_26_gram72_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram72_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram72_left

private def box19941_26_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram72_left 0 0 1 11 (55978069567918) false).map Grid.toRows)
private def box19941_26_gram73_left : Option (Grid 12) := box19941_26_gram73_leftRows.map Grid.ofRows
private theorem box19941_26_gram73_left_eq : splitChild? row19941Orientation.signs box19941_26_gram72_left 0 0 1 11 (55978069567918) false = box19941_26_gram73_left := by decide +kernel

private def box19941_26_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram72_left 0 0 1 11 (55978069567918) true).map Grid.toRows)
private def box19941_26_gram73_right : Option (Grid 12) := box19941_26_gram73_rightRows.map Grid.ofRows
private theorem box19941_26_gram73_right_eq : splitChild? row19941Orientation.signs box19941_26_gram72_left 0 0 1 11 (55978069567918) true = box19941_26_gram73_right := by decide +kernel

private def box19941_26_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram73_left.bind (run row19941Orientation.signs 23 0x605265326350654060b4b054506260b460526532b671635164b061b0b652605254b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram74_run0 : Option (Grid 12) := box19941_26_gram74_run0Rows.map Grid.ofRows
private theorem box19941_26_gram74_run0_eq : (box19941_26_gram73_left.bind (run row19941Orientation.signs 23 0x605265326350654060b4b054506260b460526532b671635164b061b0b652605254b150b140b1b671b251b731b031)) = box19941_26_gram74_run0 := by decide +kernel

private theorem box19941_26_gram74_run : box19941_26_gram73_left.bind (run row19941Orientation.signs 23 0x605265326350654060b4b054506260b460526532b671635164b061b0b652605254b150b140b1b671b251b731b031) = box19941_26_gram74_run0 :=
  box19941_26_gram74_run0_eq

def box19941_26_gram74 : Tree 12 := .close 23 0x605265326350654060b4b054506260b460526532b671635164b061b0b652605254b150b140b1b671b251b731b031
private theorem box19941_26_gram74_checked : box19941_26_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram73_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram74_run (by decide +kernel)

private def box19941_26_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram73_right.bind (run row19941Orientation.signs 5 0x84b0605254b150b1b731))).map Grid.toRows)
private def box19941_26_gram75_run0 : Option (Grid 12) := box19941_26_gram75_run0Rows.map Grid.ofRows
private theorem box19941_26_gram75_run0_eq : (box19941_26_gram73_right.bind (run row19941Orientation.signs 5 0x84b0605254b150b1b731)) = box19941_26_gram75_run0 := by decide +kernel

private theorem box19941_26_gram75_run : box19941_26_gram73_right.bind (run row19941Orientation.signs 5 0x84b0605254b150b1b731) = box19941_26_gram75_run0 :=
  box19941_26_gram75_run0_eq

private def box19941_26_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram75_run0 0 0 3 11 (-135206246471572) false).map Grid.toRows)
private def box19941_26_gram75_left : Option (Grid 12) := box19941_26_gram75_leftRows.map Grid.ofRows
private theorem box19941_26_gram75_left_eq : splitChild? row19941Orientation.signs box19941_26_gram75_run0 0 0 3 11 (-135206246471572) false = box19941_26_gram75_left := by decide +kernel

private def box19941_26_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram75_run0 0 0 3 11 (-135206246471572) true).map Grid.toRows)
private def box19941_26_gram75_right : Option (Grid 12) := box19941_26_gram75_rightRows.map Grid.ofRows
private theorem box19941_26_gram75_right_eq : splitChild? row19941Orientation.signs box19941_26_gram75_run0 0 0 3 11 (-135206246471572) true = box19941_26_gram75_right := by decide +kernel

private def box19941_26_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram75_left.bind (run row19941Orientation.signs 32 0x8094906292719761726121306120321061b460b491847183817321535362b652605250b140b19781b671b25184b064b021306120321060b4918487b381b3b073215353b1b671b731b031))).map Grid.toRows)
private def box19941_26_gram76_run0 : Option (Grid 12) := box19941_26_gram76_run0Rows.map Grid.ofRows
private theorem box19941_26_gram76_run0_eq : (box19941_26_gram75_left.bind (run row19941Orientation.signs 32 0x8094906292719761726121306120321061b460b491847183817321535362b652605250b140b19781b671b25184b064b021306120321060b4918487b381b3b073215353b1b671b731b031)) = box19941_26_gram76_run0 := by decide +kernel

private def box19941_26_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram76_run0.bind (run row19941Orientation.signs 5 0x80949062927197617261))).map Grid.toRows)
private def box19941_26_gram76_run32 : Option (Grid 12) := box19941_26_gram76_run32Rows.map Grid.ofRows
private theorem box19941_26_gram76_run32_eq : (box19941_26_gram76_run0.bind (run row19941Orientation.signs 5 0x80949062927197617261)) = box19941_26_gram76_run32 := by decide +kernel

private theorem box19941_26_gram76_run : box19941_26_gram75_left.bind (run row19941Orientation.signs 37 0x8094906292719761726121306120321061b460b491847183817321535362b652605250b140b19781b671b25184b064b021306120321060b4918487b381b3b073215353b1b671b731b031) = box19941_26_gram76_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x8094906292719761726121306120321061b460b491847183817321535362b652605250b140b19781b671b25184b064b021306120321060b4918487b381b3b073215353b1b671b731b031 box19941_26_gram76_run0_eq (box19941_26_gram76_run32_eq)

def box19941_26_gram76 : Tree 12 := .close 37 0x8094906292719761726121306120321061b460b491847183817321535362b652605250b140b19781b671b25184b064b021306120321060b4918487b381b3b073215353b1b671b731b031
private theorem box19941_26_gram76_checked : box19941_26_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram75_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram76_run (by decide +kernel)

private def box19941_26_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram75_right.bind (run row19941Orientation.signs 19 0x6540652060b4b654b0545062605264b0652060b4b652605250b140b1b671b251b03164b06120))).map Grid.toRows)
private def box19941_26_gram77_run0 : Option (Grid 12) := box19941_26_gram77_run0Rows.map Grid.ofRows
private theorem box19941_26_gram77_run0_eq : (box19941_26_gram75_right.bind (run row19941Orientation.signs 19 0x6540652060b4b654b0545062605264b0652060b4b652605250b140b1b671b251b03164b06120)) = box19941_26_gram77_run0 := by decide +kernel

private theorem box19941_26_gram77_run : box19941_26_gram75_right.bind (run row19941Orientation.signs 19 0x6540652060b4b654b0545062605264b0652060b4b652605250b140b1b671b251b03164b06120) = box19941_26_gram77_run0 :=
  box19941_26_gram77_run0_eq

def box19941_26_gram77 : Tree 12 := .close 19 0x6540652060b4b654b0545062605264b0652060b4b652605250b140b1b671b251b03164b06120
private theorem box19941_26_gram77_checked : box19941_26_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram75_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram77_run (by decide +kernel)

def box19941_26_gram75 : Tree 12 := .split 5 0x84b0605254b150b1b731 3 11 (-135206246471572) box19941_26_gram76 box19941_26_gram77
private theorem box19941_26_gram75_checked : box19941_26_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram73_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram75_run box19941_26_gram75_left_eq box19941_26_gram75_right_eq box19941_26_gram76_checked box19941_26_gram77_checked

def box19941_26_gram73 : Tree 12 := .split 0 0x0 1 11 (55978069567918) box19941_26_gram74 box19941_26_gram75
private theorem box19941_26_gram73_checked : box19941_26_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram72_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram73_run box19941_26_gram73_left_eq box19941_26_gram73_right_eq box19941_26_gram74_checked box19941_26_gram75_checked

private theorem box19941_26_gram78_run : box19941_26_gram72_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram72_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram72_right

private def box19941_26_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram72_right 0 0 1 11 (55978069567918) false).map Grid.toRows)
private def box19941_26_gram78_left : Option (Grid 12) := box19941_26_gram78_leftRows.map Grid.ofRows
private theorem box19941_26_gram78_left_eq : splitChild? row19941Orientation.signs box19941_26_gram72_right 0 0 1 11 (55978069567918) false = box19941_26_gram78_left := by decide +kernel

private def box19941_26_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram72_right 0 0 1 11 (55978069567918) true).map Grid.toRows)
private def box19941_26_gram78_right : Option (Grid 12) := box19941_26_gram78_rightRows.map Grid.ofRows
private theorem box19941_26_gram78_right_eq : splitChild? row19941Orientation.signs box19941_26_gram72_right 0 0 1 11 (55978069567918) true = box19941_26_gram78_right := by decide +kernel

private def box19941_26_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram78_left.bind (run row19941Orientation.signs 21 0x6052654060b45062b68060b4869460526532b671635184b064b061b0b652605254b150b140b1b251b031))).map Grid.toRows)
private def box19941_26_gram79_run0 : Option (Grid 12) := box19941_26_gram79_run0Rows.map Grid.ofRows
private theorem box19941_26_gram79_run0_eq : (box19941_26_gram78_left.bind (run row19941Orientation.signs 21 0x6052654060b45062b68060b4869460526532b671635184b064b061b0b652605254b150b140b1b251b031)) = box19941_26_gram79_run0 := by decide +kernel

private theorem box19941_26_gram79_run : box19941_26_gram78_left.bind (run row19941Orientation.signs 21 0x6052654060b45062b68060b4869460526532b671635184b064b061b0b652605254b150b140b1b251b031) = box19941_26_gram79_run0 :=
  box19941_26_gram79_run0_eq

def box19941_26_gram79 : Tree 12 := .close 21 0x6052654060b45062b68060b4869460526532b671635184b064b061b0b652605254b150b140b1b251b031
private theorem box19941_26_gram79_checked : box19941_26_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram78_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram79_run (by decide +kernel)

private def box19941_26_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram78_right.bind (run row19941Orientation.signs 21 0x64b1b671612061b460b4b671612060b47183605281b3b073b65254b170b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram80_run0 : Option (Grid 12) := box19941_26_gram80_run0Rows.map Grid.ofRows
private theorem box19941_26_gram80_run0_eq : (box19941_26_gram78_right.bind (run row19941Orientation.signs 21 0x64b1b671612061b460b4b671612060b47183605281b3b073b65254b170b150b140b1b671b251b731b031)) = box19941_26_gram80_run0 := by decide +kernel

private theorem box19941_26_gram80_run : box19941_26_gram78_right.bind (run row19941Orientation.signs 21 0x64b1b671612061b460b4b671612060b47183605281b3b073b65254b170b150b140b1b671b251b731b031) = box19941_26_gram80_run0 :=
  box19941_26_gram80_run0_eq

private def box19941_26_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram80_run0 0 0 3 11 (-135206246471572) false).map Grid.toRows)
private def box19941_26_gram80_left : Option (Grid 12) := box19941_26_gram80_leftRows.map Grid.ofRows
private theorem box19941_26_gram80_left_eq : splitChild? row19941Orientation.signs box19941_26_gram80_run0 0 0 3 11 (-135206246471572) false = box19941_26_gram80_left := by decide +kernel

private def box19941_26_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram80_run0 0 0 3 11 (-135206246471572) true).map Grid.toRows)
private def box19941_26_gram80_right : Option (Grid 12) := box19941_26_gram80_rightRows.map Grid.ofRows
private theorem box19941_26_gram80_right_eq : splitChild? row19941Orientation.signs box19941_26_gram80_run0 0 0 3 11 (-135206246471572) true = box19941_26_gram80_right := by decide +kernel

private def box19941_26_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram80_left.bind (run row19941Orientation.signs 26 0x80949062927197617261612061b460b49184605250b140b19781b67184b021306120321087b381b380b3b073215353b1b731b031))).map Grid.toRows)
private def box19941_26_gram81_run0 : Option (Grid 12) := box19941_26_gram81_run0Rows.map Grid.ofRows
private theorem box19941_26_gram81_run0_eq : (box19941_26_gram80_left.bind (run row19941Orientation.signs 26 0x80949062927197617261612061b460b49184605250b140b19781b67184b021306120321087b381b380b3b073215353b1b731b031)) = box19941_26_gram81_run0 := by decide +kernel

private theorem box19941_26_gram81_run : box19941_26_gram80_left.bind (run row19941Orientation.signs 26 0x80949062927197617261612061b460b49184605250b140b19781b67184b021306120321087b381b380b3b073215353b1b731b031) = box19941_26_gram81_run0 :=
  box19941_26_gram81_run0_eq

def box19941_26_gram81 : Tree 12 := .close 26 0x80949062927197617261612061b460b49184605250b140b19781b67184b021306120321087b381b380b3b073215353b1b731b031
private theorem box19941_26_gram81_checked : box19941_26_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram80_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram81_run (by decide +kernel)

private def box19941_26_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram80_right.bind (run row19941Orientation.signs 15 0x6540652060b4b0545062605264b1b67161b0652060b4605250b140b1b031))).map Grid.toRows)
private def box19941_26_gram82_run0 : Option (Grid 12) := box19941_26_gram82_run0Rows.map Grid.ofRows
private theorem box19941_26_gram82_run0_eq : (box19941_26_gram80_right.bind (run row19941Orientation.signs 15 0x6540652060b4b0545062605264b1b67161b0652060b4605250b140b1b031)) = box19941_26_gram82_run0 := by decide +kernel

private theorem box19941_26_gram82_run : box19941_26_gram80_right.bind (run row19941Orientation.signs 15 0x6540652060b4b0545062605264b1b67161b0652060b4605250b140b1b031) = box19941_26_gram82_run0 :=
  box19941_26_gram82_run0_eq

def box19941_26_gram82 : Tree 12 := .close 15 0x6540652060b4b0545062605264b1b67161b0652060b4605250b140b1b031
private theorem box19941_26_gram82_checked : box19941_26_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram80_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram82_run (by decide +kernel)

def box19941_26_gram80 : Tree 12 := .split 21 0x64b1b671612061b460b4b671612060b47183605281b3b073b65254b170b150b140b1b671b251b731b031 3 11 (-135206246471572) box19941_26_gram81 box19941_26_gram82
private theorem box19941_26_gram80_checked : box19941_26_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram78_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram80_run box19941_26_gram80_left_eq box19941_26_gram80_right_eq box19941_26_gram81_checked box19941_26_gram82_checked

def box19941_26_gram78 : Tree 12 := .split 0 0x0 1 11 (55978069567918) box19941_26_gram79 box19941_26_gram80
private theorem box19941_26_gram78_checked : box19941_26_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram72_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram78_run box19941_26_gram78_left_eq box19941_26_gram78_right_eq box19941_26_gram79_checked box19941_26_gram80_checked

def box19941_26_gram72 : Tree 12 := .split 21 0x653265716320612061b4605250b1b0737081b67164b0612087b3b652605250b140b1b671b251b731b031 4 11 (39000603088564) box19941_26_gram73 box19941_26_gram78
private theorem box19941_26_gram72_checked : box19941_26_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram71_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram72_run box19941_26_gram72_left_eq box19941_26_gram72_right_eq box19941_26_gram73_checked box19941_26_gram78_checked

private def box19941_26_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram71_right.bind (run row19941Orientation.signs 11 0x7183605281b3b07365b270b150b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram83_run0 : Option (Grid 12) := box19941_26_gram83_run0Rows.map Grid.ofRows
private theorem box19941_26_gram83_run0_eq : (box19941_26_gram71_right.bind (run row19941Orientation.signs 11 0x7183605281b3b07365b270b150b1b671b251b731b031)) = box19941_26_gram83_run0 := by decide +kernel

private theorem box19941_26_gram83_run : box19941_26_gram71_right.bind (run row19941Orientation.signs 11 0x7183605281b3b07365b270b150b1b671b251b731b031) = box19941_26_gram83_run0 :=
  box19941_26_gram83_run0_eq

private def box19941_26_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram83_run0 0 0 4 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram83_left : Option (Grid 12) := box19941_26_gram83_leftRows.map Grid.ofRows
private theorem box19941_26_gram83_left_eq : splitChild? row19941Orientation.signs box19941_26_gram83_run0 0 0 4 11 (39000603088564) false = box19941_26_gram83_left := by decide +kernel

private def box19941_26_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram83_run0 0 0 4 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram83_right : Option (Grid 12) := box19941_26_gram83_rightRows.map Grid.ofRows
private theorem box19941_26_gram83_right_eq : splitChild? row19941Orientation.signs box19941_26_gram83_run0 0 0 4 11 (39000603088564) true = box19941_26_gram83_right := by decide +kernel

private def box19941_26_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram83_left.bind (run row19941Orientation.signs 32 0x8094906292b1b2518490b980b940b26560b4918490626532b671923184b064b061806320869493849184908480a36052653250b1904184b064b0a0b460b4918480a3b073403184b064b02130321043bab6a7a0b4a8b3a0b3b7a32153a043b671a671a34153414031612043baa1b454b143b1))).map Grid.toRows)
private def box19941_26_gram84_run0 : Option (Grid 12) := box19941_26_gram84_run0Rows.map Grid.ofRows
private theorem box19941_26_gram84_run0_eq : (box19941_26_gram83_left.bind (run row19941Orientation.signs 32 0x8094906292b1b2518490b980b940b26560b4918490626532b671923184b064b061806320869493849184908480a36052653250b1904184b064b0a0b460b4918480a3b073403184b064b02130321043bab6a7a0b4a8b3a0b3b7a32153a043b671a671a34153414031612043baa1b454b143b1)) = box19941_26_gram84_run0 := by decide +kernel

private def box19941_26_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram84_run0.bind (run row19941Orientation.signs 25 0x8094906292b1b2518490b980b940b26560b4918490626532b671923184b064b061806320869493849184908480a360526532))).map Grid.toRows)
private def box19941_26_gram84_run32 : Option (Grid 12) := box19941_26_gram84_run32Rows.map Grid.ofRows
private theorem box19941_26_gram84_run32_eq : (box19941_26_gram84_run0.bind (run row19941Orientation.signs 25 0x8094906292b1b2518490b980b940b26560b4918490626532b671923184b064b061806320869493849184908480a360526532)) = box19941_26_gram84_run32 := by decide +kernel

private theorem box19941_26_gram84_run : box19941_26_gram83_left.bind (run row19941Orientation.signs 57 0x8094906292b1b2518490b980b940b26560b4918490626532b671923184b064b061806320869493849184908480a36052653250b1904184b064b0a0b460b4918480a3b073403184b064b02130321043bab6a7a0b4a8b3a0b3b7a32153a043b671a671a34153414031612043baa1b454b143b1) = box19941_26_gram84_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x8094906292b1b2518490b980b940b26560b4918490626532b671923184b064b061806320869493849184908480a36052653250b1904184b064b0a0b460b4918480a3b073403184b064b02130321043bab6a7a0b4a8b3a0b3b7a32153a043b671a671a34153414031612043baa1b454b143b1 box19941_26_gram84_run0_eq (box19941_26_gram84_run32_eq)

def box19941_26_gram84 : Tree 12 := .close 57 0x8094906292b1b2518490b980b940b26560b4918490626532b671923184b064b061806320869493849184908480a36052653250b1904184b064b0a0b460b4918480a3b073403184b064b02130321043bab6a7a0b4a8b3a0b3b7a32153a043b671a671a34153414031612043baa1b454b143b1
private theorem box19941_26_gram84_checked : box19941_26_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram83_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram84_run (by decide +kernel)

private def box19941_26_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram83_right.bind (run row19941Orientation.signs 5 0xa671a05184b06120a1b4))).map Grid.toRows)
private def box19941_26_gram85_run0 : Option (Grid 12) := box19941_26_gram85_run0Rows.map Grid.ofRows
private theorem box19941_26_gram85_run0_eq : (box19941_26_gram83_right.bind (run row19941Orientation.signs 5 0xa671a05184b06120a1b4)) = box19941_26_gram85_run0 := by decide +kernel

private theorem box19941_26_gram85_run : box19941_26_gram83_right.bind (run row19941Orientation.signs 5 0xa671a05184b06120a1b4) = box19941_26_gram85_run0 :=
  box19941_26_gram85_run0_eq

private def box19941_26_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram85_run0 0 0 1 11 (67296380554154) false).map Grid.toRows)
private def box19941_26_gram85_left : Option (Grid 12) := box19941_26_gram85_leftRows.map Grid.ofRows
private theorem box19941_26_gram85_left_eq : splitChild? row19941Orientation.signs box19941_26_gram85_run0 0 0 1 11 (67296380554154) false = box19941_26_gram85_left := by decide +kernel

private def box19941_26_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram85_run0 0 0 1 11 (67296380554154) true).map Grid.toRows)
private def box19941_26_gram85_right : Option (Grid 12) := box19941_26_gram85_rightRows.map Grid.ofRows
private theorem box19941_26_gram85_right_eq : splitChild? row19941Orientation.signs box19941_26_gram85_run0 0 0 1 11 (67296380554154) true = box19941_26_gram85_right := by decide +kernel

private def box19941_26_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram85_left.bind (run row19941Orientation.signs 32 0x81308094906292b1b251b980b94021303210b26560b4918421539062653263b192b1b671b251923184b0b940213061203210b6a79076b26560b49184908480a32153653264b19781b6716351a051904184b0a630213063206120321061b4a0b460b4918480a32153b65260526532a5b164b150b140b1b671b251a05184b0213061203210a5b4a1b4a0b460b4a8b387b3b0732153b652605254b1a3b153b1a0b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram86_run0 : Option (Grid 12) := box19941_26_gram86_run0Rows.map Grid.ofRows
private theorem box19941_26_gram86_run0_eq : (box19941_26_gram85_left.bind (run row19941Orientation.signs 32 0x81308094906292b1b251b980b94021303210b26560b4918421539062653263b192b1b671b251923184b0b940213061203210b6a79076b26560b49184908480a32153653264b19781b6716351a051904184b0a630213063206120321061b4a0b460b4918480a32153b65260526532a5b164b150b140b1b671b251a05184b0213061203210a5b4a1b4a0b460b4a8b387b3b0732153b652605254b1a3b153b1a0b150b140b1b671b251b731b031)) = box19941_26_gram86_run0 := by decide +kernel

private def box19941_26_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram86_run0.bind (run row19941Orientation.signs 32 0x81308094906292b1b251b980b94021303210b26560b4918421539062653263b192b1b671b251923184b0b940213061203210b6a79076b26560b49184908480a32153653264b19781b6716351a051904184b0a630213063206120321061b4a0b460b4918480a32153b6526052))).map Grid.toRows)
private def box19941_26_gram86_run32 : Option (Grid 12) := box19941_26_gram86_run32Rows.map Grid.ofRows
private theorem box19941_26_gram86_run32_eq : (box19941_26_gram86_run0.bind (run row19941Orientation.signs 32 0x81308094906292b1b251b980b94021303210b26560b4918421539062653263b192b1b671b251923184b0b940213061203210b6a79076b26560b49184908480a32153653264b19781b6716351a051904184b0a630213063206120321061b4a0b460b4918480a32153b6526052)) = box19941_26_gram86_run32 := by decide +kernel

private def box19941_26_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram86_run32.bind (run row19941Orientation.signs 22 0x81308094906292b1b251b980b94021303210b26560b4918421539062653263b192b1b671b251923184b0b940))).map Grid.toRows)
private def box19941_26_gram86_run64 : Option (Grid 12) := box19941_26_gram86_run64Rows.map Grid.ofRows
private theorem box19941_26_gram86_run64_eq : (box19941_26_gram86_run32.bind (run row19941Orientation.signs 22 0x81308094906292b1b251b980b94021303210b26560b4918421539062653263b192b1b671b251923184b0b940)) = box19941_26_gram86_run64 := by decide +kernel

private theorem box19941_26_gram86_run : box19941_26_gram85_left.bind (run row19941Orientation.signs 86 0x81308094906292b1b251b980b94021303210b26560b4918421539062653263b192b1b671b251923184b0b940213061203210b6a79076b26560b49184908480a32153653264b19781b6716351a051904184b0a630213063206120321061b4a0b460b4918480a32153b65260526532a5b164b150b140b1b671b251a05184b0213061203210a5b4a1b4a0b460b4a8b387b3b0732153b652605254b1a3b153b1a0b150b140b1b671b251b731b031) = box19941_26_gram86_run64 :=
  run_from_eq row19941Orientation.signs 32 54 0x81308094906292b1b251b980b94021303210b26560b4918421539062653263b192b1b671b251923184b0b940213061203210b6a79076b26560b49184908480a32153653264b19781b6716351a051904184b0a630213063206120321061b4a0b460b4918480a32153b65260526532a5b164b150b140b1b671b251a05184b0213061203210a5b4a1b4a0b460b4a8b387b3b0732153b652605254b1a3b153b1a0b150b140b1b671b251b731b031 box19941_26_gram86_run0_eq (run_from_eq row19941Orientation.signs 32 22 0x81308094906292b1b251b980b94021303210b26560b4918421539062653263b192b1b671b251923184b0b940213061203210b6a79076b26560b49184908480a32153653264b19781b6716351a051904184b0a630213063206120321061b4a0b460b4918480a32153b6526052 box19941_26_gram86_run32_eq (box19941_26_gram86_run64_eq))

def box19941_26_gram86 : Tree 12 := .close 86 0x81308094906292b1b251b980b94021303210b26560b4918421539062653263b192b1b671b251923184b0b940213061203210b6a79076b26560b49184908480a32153653264b19781b6716351a051904184b0a630213063206120321061b4a0b460b4918480a32153b65260526532a5b164b150b140b1b671b251a05184b0213061203210a5b4a1b4a0b460b4a8b387b3b0732153b652605254b1a3b153b1a0b150b140b1b671b251b731b031
private theorem box19941_26_gram86_checked : box19941_26_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram85_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram86_run (by decide +kernel)

private def box19941_26_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram85_right.bind (run row19941Orientation.signs 32 0x8094906292b184b0b9809076b26560b49184b97480736052653250b140b19781903184b064b0632074bab6a7918487b381b380b370b3b07340b1b671b341b731b031))).map Grid.toRows)
private def box19941_26_gram87_run0 : Option (Grid 12) := box19941_26_gram87_run0Rows.map Grid.ofRows
private theorem box19941_26_gram87_run0_eq : (box19941_26_gram85_right.bind (run row19941Orientation.signs 32 0x8094906292b184b0b9809076b26560b49184b97480736052653250b140b19781903184b064b0632074bab6a7918487b381b380b370b3b07340b1b671b341b731b031)) = box19941_26_gram87_run0 := by decide +kernel

private def box19941_26_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram87_run0.bind (run row19941Orientation.signs 1 0x8094))).map Grid.toRows)
private def box19941_26_gram87_run32 : Option (Grid 12) := box19941_26_gram87_run32Rows.map Grid.ofRows
private theorem box19941_26_gram87_run32_eq : (box19941_26_gram87_run0.bind (run row19941Orientation.signs 1 0x8094)) = box19941_26_gram87_run32 := by decide +kernel

private theorem box19941_26_gram87_run : box19941_26_gram85_right.bind (run row19941Orientation.signs 33 0x8094906292b184b0b9809076b26560b49184b97480736052653250b140b19781903184b064b0632074bab6a7918487b381b380b370b3b07340b1b671b341b731b031) = box19941_26_gram87_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x8094906292b184b0b9809076b26560b49184b97480736052653250b140b19781903184b064b0632074bab6a7918487b381b380b370b3b07340b1b671b341b731b031 box19941_26_gram87_run0_eq (box19941_26_gram87_run32_eq)

def box19941_26_gram87 : Tree 12 := .close 33 0x8094906292b184b0b9809076b26560b49184b97480736052653250b140b19781903184b064b0632074bab6a7918487b381b380b370b3b07340b1b671b341b731b031
private theorem box19941_26_gram87_checked : box19941_26_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram85_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram87_run (by decide +kernel)

def box19941_26_gram85 : Tree 12 := .split 5 0xa671a05184b06120a1b4 1 11 (67296380554154) box19941_26_gram86 box19941_26_gram87
private theorem box19941_26_gram85_checked : box19941_26_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram83_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram85_run box19941_26_gram85_left_eq box19941_26_gram85_right_eq box19941_26_gram86_checked box19941_26_gram87_checked

def box19941_26_gram83 : Tree 12 := .split 11 0x7183605281b3b07365b270b150b1b671b251b731b031 4 11 (39000603088564) box19941_26_gram84 box19941_26_gram85
private theorem box19941_26_gram83_checked : box19941_26_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram71_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram83_run box19941_26_gram83_left_eq box19941_26_gram83_right_eq box19941_26_gram84_checked box19941_26_gram85_checked

def box19941_26_gram71 : Tree 12 := .split 7 0xb07370817183817393b887b381b3 1 11 (61637225061036) box19941_26_gram72 box19941_26_gram83
theorem box19941_26_gram71_checked : box19941_26_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram70_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram71_run box19941_26_gram71_left_eq box19941_26_gram71_right_eq box19941_26_gram72_checked box19941_26_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
