module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_24_gram204_run : box19941_24_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram2_right

private def box19941_24_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram2_right 0 0 4 11 (162951414352494) false).map Grid.toRows)
private def box19941_24_gram204_left : Option (Grid 12) := box19941_24_gram204_leftRows.map Grid.ofRows
private theorem box19941_24_gram204_left_eq : splitChild? row19941Orientation.signs box19941_24_gram2_right 0 0 4 11 (162951414352494) false = box19941_24_gram204_left := by decide +kernel

private def box19941_24_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram2_right 0 0 4 11 (162951414352494) true).map Grid.toRows)
private def box19941_24_gram204_right : Option (Grid 12) := box19941_24_gram204_rightRows.map Grid.ofRows
private theorem box19941_24_gram204_right_eq : splitChild? row19941Orientation.signs box19941_24_gram2_right 0 0 4 11 (162951414352494) true = box19941_24_gram204_right := by decide +kernel

private theorem box19941_24_gram205_run : box19941_24_gram204_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram204_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram204_left

private def box19941_24_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram204_left 0 0 1 11 (72042579107136) false).map Grid.toRows)
private def box19941_24_gram205_left : Option (Grid 12) := box19941_24_gram205_leftRows.map Grid.ofRows
private theorem box19941_24_gram205_left_eq : splitChild? row19941Orientation.signs box19941_24_gram204_left 0 0 1 11 (72042579107136) false = box19941_24_gram205_left := by decide +kernel

private def box19941_24_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram204_left 0 0 1 11 (72042579107136) true).map Grid.toRows)
private def box19941_24_gram205_right : Option (Grid 12) := box19941_24_gram205_rightRows.map Grid.ofRows
private theorem box19941_24_gram205_right_eq : splitChild? row19941Orientation.signs box19941_24_gram204_left 0 0 1 11 (72042579107136) true = box19941_24_gram205_right := by decide +kernel

private def box19941_24_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram205_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731))).map Grid.toRows)
private def box19941_24_gram206_run0 : Option (Grid 12) := box19941_24_gram206_run0Rows.map Grid.ofRows
private theorem box19941_24_gram206_run0_eq : (box19941_24_gram205_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731)) = box19941_24_gram206_run0 := by decide +kernel

private theorem box19941_24_gram206_run : box19941_24_gram205_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731) = box19941_24_gram206_run0 :=
  box19941_24_gram206_run0_eq

private def box19941_24_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram206_run0 0 0 3 11 (-162951414352495) false).map Grid.toRows)
private def box19941_24_gram206_left : Option (Grid 12) := box19941_24_gram206_leftRows.map Grid.ofRows
private theorem box19941_24_gram206_left_eq : splitChild? row19941Orientation.signs box19941_24_gram206_run0 0 0 3 11 (-162951414352495) false = box19941_24_gram206_left := by decide +kernel

private def box19941_24_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram206_run0 0 0 3 11 (-162951414352495) true).map Grid.toRows)
private def box19941_24_gram206_right : Option (Grid 12) := box19941_24_gram206_rightRows.map Grid.ofRows
private theorem box19941_24_gram206_right_eq : splitChild? row19941Orientation.signs box19941_24_gram206_run0 0 0 3 11 (-162951414352495) true = box19941_24_gram206_right := by decide +kernel

private def box19941_24_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram206_left.bind (run row19941Orientation.signs 3 0xb031b1a7b731))).map Grid.toRows)
private def box19941_24_gram207_run0 : Option (Grid 12) := box19941_24_gram207_run0Rows.map Grid.ofRows
private theorem box19941_24_gram207_run0_eq : (box19941_24_gram206_left.bind (run row19941Orientation.signs 3 0xb031b1a7b731)) = box19941_24_gram207_run0 := by decide +kernel

private theorem box19941_24_gram207_run : box19941_24_gram206_left.bind (run row19941Orientation.signs 3 0xb031b1a7b731) = box19941_24_gram207_run0 :=
  box19941_24_gram207_run0_eq

def box19941_24_gram207 : Tree 12 := .close 3 0xb031b1a7b731
private theorem box19941_24_gram207_checked : box19941_24_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram206_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram207_run (by decide +kernel)

private theorem box19941_24_gram208_run : box19941_24_gram206_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram206_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram206_right

private def box19941_24_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram206_right 0 0 3 11 (-140224205541156) false).map Grid.toRows)
private def box19941_24_gram208_left : Option (Grid 12) := box19941_24_gram208_leftRows.map Grid.ofRows
private theorem box19941_24_gram208_left_eq : splitChild? row19941Orientation.signs box19941_24_gram206_right 0 0 3 11 (-140224205541156) false = box19941_24_gram208_left := by decide +kernel

private def box19941_24_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram206_right 0 0 3 11 (-140224205541156) true).map Grid.toRows)
private def box19941_24_gram208_right : Option (Grid 12) := box19941_24_gram208_rightRows.map Grid.ofRows
private theorem box19941_24_gram208_right_eq : splitChild? row19941Orientation.signs box19941_24_gram206_right 0 0 3 11 (-140224205541156) true = box19941_24_gram208_right := by decide +kernel

private def box19941_24_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram208_left.bind (run row19941Orientation.signs 7 0xb17474b1b471b74174ba71bab731))).map Grid.toRows)
private def box19941_24_gram209_run0 : Option (Grid 12) := box19941_24_gram209_run0Rows.map Grid.ofRows
private theorem box19941_24_gram209_run0_eq : (box19941_24_gram208_left.bind (run row19941Orientation.signs 7 0xb17474b1b471b74174ba71bab731)) = box19941_24_gram209_run0 := by decide +kernel

private theorem box19941_24_gram209_run : box19941_24_gram208_left.bind (run row19941Orientation.signs 7 0xb17474b1b471b74174ba71bab731) = box19941_24_gram209_run0 :=
  box19941_24_gram209_run0_eq

def box19941_24_gram209 : Tree 12 := .close 7 0xb17474b1b471b74174ba71bab731
private theorem box19941_24_gram209_checked : box19941_24_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram208_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram209_run (by decide +kernel)

private theorem box19941_24_gram210_run : box19941_24_gram208_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram208_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram208_right

private def box19941_24_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram208_right 0 0 4 11 (140224205541154) false).map Grid.toRows)
private def box19941_24_gram210_left : Option (Grid 12) := box19941_24_gram210_leftRows.map Grid.ofRows
private theorem box19941_24_gram210_left_eq : splitChild? row19941Orientation.signs box19941_24_gram208_right 0 0 4 11 (140224205541154) false = box19941_24_gram210_left := by decide +kernel

private def box19941_24_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram208_right 0 0 4 11 (140224205541154) true).map Grid.toRows)
private def box19941_24_gram210_right : Option (Grid 12) := box19941_24_gram210_rightRows.map Grid.ofRows
private theorem box19941_24_gram210_right_eq : splitChild? row19941Orientation.signs box19941_24_gram208_right 0 0 4 11 (140224205541154) true = box19941_24_gram210_right := by decide +kernel

private def box19941_24_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram210_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_24_gram211_run0 : Option (Grid 12) := box19941_24_gram211_run0Rows.map Grid.ofRows
private theorem box19941_24_gram211_run0_eq : (box19941_24_gram210_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_24_gram211_run0 := by decide +kernel

private theorem box19941_24_gram211_run : box19941_24_gram210_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_24_gram211_run0 :=
  box19941_24_gram211_run0_eq

private def box19941_24_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram211_run0 0 0 1 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram211_left : Option (Grid 12) := box19941_24_gram211_leftRows.map Grid.ofRows
private theorem box19941_24_gram211_left_eq : splitChild? row19941Orientation.signs box19941_24_gram211_run0 0 0 1 11 (49315370295797) false = box19941_24_gram211_left := by decide +kernel

private def box19941_24_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram211_run0 0 0 1 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram211_right : Option (Grid 12) := box19941_24_gram211_rightRows.map Grid.ofRows
private theorem box19941_24_gram211_right_eq : splitChild? row19941Orientation.signs box19941_24_gram211_run0 0 0 1 11 (49315370295797) true = box19941_24_gram211_right := by decide +kernel

private def box19941_24_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram211_left.bind (run row19941Orientation.signs 9 0x5471754174ba75b471b374b154b1b7a1b731))).map Grid.toRows)
private def box19941_24_gram212_run0 : Option (Grid 12) := box19941_24_gram212_run0Rows.map Grid.ofRows
private theorem box19941_24_gram212_run0_eq : (box19941_24_gram211_left.bind (run row19941Orientation.signs 9 0x5471754174ba75b471b374b154b1b7a1b731)) = box19941_24_gram212_run0 := by decide +kernel

private theorem box19941_24_gram212_run : box19941_24_gram211_left.bind (run row19941Orientation.signs 9 0x5471754174ba75b471b374b154b1b7a1b731) = box19941_24_gram212_run0 :=
  box19941_24_gram212_run0_eq

def box19941_24_gram212 : Tree 12 := .close 9 0x5471754174ba75b471b374b154b1b7a1b731
private theorem box19941_24_gram212_checked : box19941_24_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram211_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram212_run (by decide +kernel)

private def box19941_24_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram211_right.bind (run row19941Orientation.signs 3 0xb1a7a1b4b731))).map Grid.toRows)
private def box19941_24_gram213_run0 : Option (Grid 12) := box19941_24_gram213_run0Rows.map Grid.ofRows
private theorem box19941_24_gram213_run0_eq : (box19941_24_gram211_right.bind (run row19941Orientation.signs 3 0xb1a7a1b4b731)) = box19941_24_gram213_run0 := by decide +kernel

private theorem box19941_24_gram213_run : box19941_24_gram211_right.bind (run row19941Orientation.signs 3 0xb1a7a1b4b731) = box19941_24_gram213_run0 :=
  box19941_24_gram213_run0_eq

def box19941_24_gram213 : Tree 12 := .close 3 0xb1a7a1b4b731
private theorem box19941_24_gram213_checked : box19941_24_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram211_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram213_run (by decide +kernel)

def box19941_24_gram211 : Tree 12 := .split 1 0xa1b4 1 11 (49315370295797) box19941_24_gram212 box19941_24_gram213
private theorem box19941_24_gram211_checked : box19941_24_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram210_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram211_run box19941_24_gram211_left_eq box19941_24_gram211_right_eq box19941_24_gram212_checked box19941_24_gram213_checked

private def box19941_24_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram210_right.bind (run row19941Orientation.signs 32 0x6052653260326351325150315321502121306120321021535362605265326032502121303210215353622130321021535362213032102153536263756571754174ba54b1))).map Grid.toRows)
private def box19941_24_gram214_run0 : Option (Grid 12) := box19941_24_gram214_run0Rows.map Grid.ofRows
private theorem box19941_24_gram214_run0_eq : (box19941_24_gram210_right.bind (run row19941Orientation.signs 32 0x6052653260326351325150315321502121306120321021535362605265326032502121303210215353622130321021535362213032102153536263756571754174ba54b1)) = box19941_24_gram214_run0 := by decide +kernel

private def box19941_24_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram214_run0.bind (run row19941Orientation.signs 2 0x60526532))).map Grid.toRows)
private def box19941_24_gram214_run32 : Option (Grid 12) := box19941_24_gram214_run32Rows.map Grid.ofRows
private theorem box19941_24_gram214_run32_eq : (box19941_24_gram214_run0.bind (run row19941Orientation.signs 2 0x60526532)) = box19941_24_gram214_run32 := by decide +kernel

private theorem box19941_24_gram214_run : box19941_24_gram210_right.bind (run row19941Orientation.signs 34 0x6052653260326351325150315321502121306120321021535362605265326032502121303210215353622130321021535362213032102153536263756571754174ba54b1) = box19941_24_gram214_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x6052653260326351325150315321502121306120321021535362605265326032502121303210215353622130321021535362213032102153536263756571754174ba54b1 box19941_24_gram214_run0_eq (box19941_24_gram214_run32_eq)

def box19941_24_gram214 : Tree 12 := .close 34 0x6052653260326351325150315321502121306120321021535362605265326032502121303210215353622130321021535362213032102153536263756571754174ba54b1
private theorem box19941_24_gram214_checked : box19941_24_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram210_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram214_run (by decide +kernel)

def box19941_24_gram210 : Tree 12 := .split 0 0x0 4 11 (140224205541154) box19941_24_gram211 box19941_24_gram214
private theorem box19941_24_gram210_checked : box19941_24_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram208_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram210_run box19941_24_gram210_left_eq box19941_24_gram210_right_eq box19941_24_gram211_checked box19941_24_gram214_checked

def box19941_24_gram208 : Tree 12 := .split 0 0x0 3 11 (-140224205541156) box19941_24_gram209 box19941_24_gram210
private theorem box19941_24_gram208_checked : box19941_24_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram206_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram208_run box19941_24_gram208_left_eq box19941_24_gram208_right_eq box19941_24_gram209_checked box19941_24_gram210_checked

def box19941_24_gram206 : Tree 12 := .split 3 0x74baa1b4b731 3 11 (-162951414352495) box19941_24_gram207 box19941_24_gram208
private theorem box19941_24_gram206_checked : box19941_24_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram205_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram206_run box19941_24_gram206_left_eq box19941_24_gram206_right_eq box19941_24_gram207_checked box19941_24_gram208_checked

private def box19941_24_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram205_right.bind (run row19941Orientation.signs 32 0x729197619261726121306120321061b92196b974917460819761612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b18691b391708193719761b741874174ba86b984b964b961b9b6a7b265b7a487948194a674917464b1b6918491904197b481946194b9749174b74174ba84b9b6a764a797b4b7a491a4b974a974a674a17474bab74174bab051b731))).map Grid.toRows)
private def box19941_24_gram215_run0 : Option (Grid 12) := box19941_24_gram215_run0Rows.map Grid.ofRows
private theorem box19941_24_gram215_run0_eq : (box19941_24_gram205_right.bind (run row19941Orientation.signs 32 0x729197619261726121306120321061b92196b974917460819761612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b18691b391708193719761b741874174ba86b984b964b961b9b6a7b265b7a487948194a674917464b1b6918491904197b481946194b9749174b74174ba84b9b6a764a797b4b7a491a4b974a974a674a17474bab74174bab051b731)) = box19941_24_gram215_run0 := by decide +kernel

private def box19941_24_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram215_run0.bind (run row19941Orientation.signs 32 0x729197619261726121306120321061b92196b974917460819761612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b18691b391708193719761b741874174ba86b984b964b961b9b6a7))).map Grid.toRows)
private def box19941_24_gram215_run32 : Option (Grid 12) := box19941_24_gram215_run32Rows.map Grid.ofRows
private theorem box19941_24_gram215_run32_eq : (box19941_24_gram215_run0.bind (run row19941Orientation.signs 32 0x729197619261726121306120321061b92196b974917460819761612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b18691b391708193719761b741874174ba86b984b964b961b9b6a7)) = box19941_24_gram215_run32 := by decide +kernel

private def box19941_24_gram215_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram215_run32.bind (run row19941Orientation.signs 9 0x729197619261726121306120321061b92196))).map Grid.toRows)
private def box19941_24_gram215_run64 : Option (Grid 12) := box19941_24_gram215_run64Rows.map Grid.ofRows
private theorem box19941_24_gram215_run64_eq : (box19941_24_gram215_run32.bind (run row19941Orientation.signs 9 0x729197619261726121306120321061b92196)) = box19941_24_gram215_run64 := by decide +kernel

private theorem box19941_24_gram215_run : box19941_24_gram205_right.bind (run row19941Orientation.signs 73 0x729197619261726121306120321061b92196b974917460819761612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b18691b391708193719761b741874174ba86b984b964b961b9b6a7b265b7a487948194a674917464b1b6918491904197b481946194b9749174b74174ba84b9b6a764a797b4b7a491a4b974a974a674a17474bab74174bab051b731) = box19941_24_gram215_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0x729197619261726121306120321061b92196b974917460819761612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b18691b391708193719761b741874174ba86b984b964b961b9b6a7b265b7a487948194a674917464b1b6918491904197b481946194b9749174b74174ba84b9b6a764a797b4b7a491a4b974a974a674a17474bab74174bab051b731 box19941_24_gram215_run0_eq (run_from_eq row19941Orientation.signs 32 9 0x729197619261726121306120321061b92196b974917460819761612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b18691b391708193719761b741874174ba86b984b964b961b9b6a7 box19941_24_gram215_run32_eq (box19941_24_gram215_run64_eq))

def box19941_24_gram215 : Tree 12 := .close 73 0x729197619261726121306120321061b92196b974917460819761612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b18691b391708193719761b741874174ba86b984b964b961b9b6a7b265b7a487948194a674917464b1b6918491904197b481946194b9749174b74174ba84b9b6a764a797b4b7a491a4b974a974a674a17474bab74174bab051b731
private theorem box19941_24_gram215_checked : box19941_24_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram205_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram215_run (by decide +kernel)

def box19941_24_gram205 : Tree 12 := .split 0 0x0 1 11 (72042579107136) box19941_24_gram206 box19941_24_gram215
private theorem box19941_24_gram205_checked : box19941_24_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram204_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram205_run box19941_24_gram205_left_eq box19941_24_gram205_right_eq box19941_24_gram206_checked box19941_24_gram215_checked

private def box19941_24_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram204_right.bind (run row19941Orientation.signs 5 0x74bab731a9b491b4b1a4))).map Grid.toRows)
private def box19941_24_gram216_run0 : Option (Grid 12) := box19941_24_gram216_run0Rows.map Grid.ofRows
private theorem box19941_24_gram216_run0_eq : (box19941_24_gram204_right.bind (run row19941Orientation.signs 5 0x74bab731a9b491b4b1a4)) = box19941_24_gram216_run0 := by decide +kernel

private theorem box19941_24_gram216_run : box19941_24_gram204_right.bind (run row19941Orientation.signs 5 0x74bab731a9b491b4b1a4) = box19941_24_gram216_run0 :=
  box19941_24_gram216_run0_eq

private def box19941_24_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram216_run0 0 0 3 11 (-162951414352495) false).map Grid.toRows)
private def box19941_24_gram216_left : Option (Grid 12) := box19941_24_gram216_leftRows.map Grid.ofRows
private theorem box19941_24_gram216_left_eq : splitChild? row19941Orientation.signs box19941_24_gram216_run0 0 0 3 11 (-162951414352495) false = box19941_24_gram216_left := by decide +kernel

private def box19941_24_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram216_run0 0 0 3 11 (-162951414352495) true).map Grid.toRows)
private def box19941_24_gram216_right : Option (Grid 12) := box19941_24_gram216_rightRows.map Grid.ofRows
private theorem box19941_24_gram216_right_eq : splitChild? row19941Orientation.signs box19941_24_gram216_run0 0 0 3 11 (-162951414352495) true = box19941_24_gram216_right := by decide +kernel

private def box19941_24_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram216_left.bind (run row19941Orientation.signs 3 0x74ba74b9b731))).map Grid.toRows)
private def box19941_24_gram217_run0 : Option (Grid 12) := box19941_24_gram217_run0Rows.map Grid.ofRows
private theorem box19941_24_gram217_run0_eq : (box19941_24_gram216_left.bind (run row19941Orientation.signs 3 0x74ba74b9b731)) = box19941_24_gram217_run0 := by decide +kernel

private theorem box19941_24_gram217_run : box19941_24_gram216_left.bind (run row19941Orientation.signs 3 0x74ba74b9b731) = box19941_24_gram217_run0 :=
  box19941_24_gram217_run0_eq

def box19941_24_gram217 : Tree 12 := .close 3 0x74ba74b9b731
private theorem box19941_24_gram217_checked : box19941_24_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram216_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram217_run (by decide +kernel)

private theorem box19941_24_gram218_run : box19941_24_gram216_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram216_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram216_right

private def box19941_24_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram216_right 0 0 1 11 (74899989523705) false).map Grid.toRows)
private def box19941_24_gram218_left : Option (Grid 12) := box19941_24_gram218_leftRows.map Grid.ofRows
private theorem box19941_24_gram218_left_eq : splitChild? row19941Orientation.signs box19941_24_gram216_right 0 0 1 11 (74899989523705) false = box19941_24_gram218_left := by decide +kernel

private def box19941_24_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram216_right 0 0 1 11 (74899989523705) true).map Grid.toRows)
private def box19941_24_gram218_right : Option (Grid 12) := box19941_24_gram218_rightRows.map Grid.ofRows
private theorem box19941_24_gram218_right_eq : splitChild? row19941Orientation.signs box19941_24_gram216_right 0 0 1 11 (74899989523705) true = box19941_24_gram218_right := by decide +kernel

private def box19941_24_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram218_left.bind (run row19941Orientation.signs 28 0xb1a7a194a974b7839741874074ba74b9b7a4b783874074ba84b974b9b7947084b97487b3974174ba84b974b9b794b974974174ba91b4b731))).map Grid.toRows)
private def box19941_24_gram219_run0 : Option (Grid 12) := box19941_24_gram219_run0Rows.map Grid.ofRows
private theorem box19941_24_gram219_run0_eq : (box19941_24_gram218_left.bind (run row19941Orientation.signs 28 0xb1a7a194a974b7839741874074ba74b9b7a4b783874074ba84b974b9b7947084b97487b3974174ba84b974b9b794b974974174ba91b4b731)) = box19941_24_gram219_run0 := by decide +kernel

private theorem box19941_24_gram219_run : box19941_24_gram218_left.bind (run row19941Orientation.signs 28 0xb1a7a194a974b7839741874074ba74b9b7a4b783874074ba84b974b9b7947084b97487b3974174ba84b974b9b794b974974174ba91b4b731) = box19941_24_gram219_run0 :=
  box19941_24_gram219_run0_eq

def box19941_24_gram219 : Tree 12 := .close 28 0xb1a7a194a974b7839741874074ba74b9b7a4b783874074ba84b974b9b7947084b97487b3974174ba84b974b9b794b974974174ba91b4b731
private theorem box19941_24_gram219_checked : box19941_24_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram218_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram219_run (by decide +kernel)

private def box19941_24_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram218_right.bind (run row19941Orientation.signs 5 0x917474ba74b997b4b731))).map Grid.toRows)
private def box19941_24_gram220_run0 : Option (Grid 12) := box19941_24_gram220_run0Rows.map Grid.ofRows
private theorem box19941_24_gram220_run0_eq : (box19941_24_gram218_right.bind (run row19941Orientation.signs 5 0x917474ba74b997b4b731)) = box19941_24_gram220_run0 := by decide +kernel

private theorem box19941_24_gram220_run : box19941_24_gram218_right.bind (run row19941Orientation.signs 5 0x917474ba74b997b4b731) = box19941_24_gram220_run0 :=
  box19941_24_gram220_run0_eq

def box19941_24_gram220 : Tree 12 := .close 5 0x917474ba74b997b4b731
private theorem box19941_24_gram220_checked : box19941_24_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram218_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram220_run (by decide +kernel)

def box19941_24_gram218 : Tree 12 := .split 0 0x0 1 11 (74899989523705) box19941_24_gram219 box19941_24_gram220
private theorem box19941_24_gram218_checked : box19941_24_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram216_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram218_run box19941_24_gram218_left_eq box19941_24_gram218_right_eq box19941_24_gram219_checked box19941_24_gram220_checked

def box19941_24_gram216 : Tree 12 := .split 5 0x74bab731a9b491b4b1a4 3 11 (-162951414352495) box19941_24_gram217 box19941_24_gram218
private theorem box19941_24_gram216_checked : box19941_24_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram204_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram216_run box19941_24_gram216_left_eq box19941_24_gram216_right_eq box19941_24_gram217_checked box19941_24_gram218_checked

def box19941_24_gram204 : Tree 12 := .split 0 0x0 4 11 (162951414352494) box19941_24_gram205 box19941_24_gram216
theorem box19941_24_gram204_checked : box19941_24_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram204_run box19941_24_gram204_left_eq box19941_24_gram204_right_eq box19941_24_gram205_checked box19941_24_gram216_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
