module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_21_gram285_run : box19941_21_gram241_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram241_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram241_right

private def box19941_21_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram241_right 0 0 1 11 (93538505663265) false).map Grid.toRows)
private def box19941_21_gram285_left : Option (Grid 12) := box19941_21_gram285_leftRows.map Grid.ofRows
private theorem box19941_21_gram285_left_eq : splitChild? row19941Orientation.signs box19941_21_gram241_right 0 0 1 11 (93538505663265) false = box19941_21_gram285_left := by decide +kernel

private def box19941_21_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram241_right 0 0 1 11 (93538505663265) true).map Grid.toRows)
private def box19941_21_gram285_right : Option (Grid 12) := box19941_21_gram285_rightRows.map Grid.ofRows
private theorem box19941_21_gram285_right_eq : splitChild? row19941Orientation.signs box19941_21_gram241_right 0 0 1 11 (93538505663265) true = box19941_21_gram285_right := by decide +kernel

private def box19941_21_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram285_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_21_gram286_run0 : Option (Grid 12) := box19941_21_gram286_run0Rows.map Grid.ofRows
private theorem box19941_21_gram286_run0_eq : (box19941_21_gram285_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_21_gram286_run0 := by decide +kernel

private theorem box19941_21_gram286_run : box19941_21_gram285_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_21_gram286_run0 :=
  box19941_21_gram286_run0_eq

private def box19941_21_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram286_run0 0 0 4 11 (93538505663265) false).map Grid.toRows)
private def box19941_21_gram286_left : Option (Grid 12) := box19941_21_gram286_leftRows.map Grid.ofRows
private theorem box19941_21_gram286_left_eq : splitChild? row19941Orientation.signs box19941_21_gram286_run0 0 0 4 11 (93538505663265) false = box19941_21_gram286_left := by decide +kernel

private def box19941_21_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram286_run0 0 0 4 11 (93538505663265) true).map Grid.toRows)
private def box19941_21_gram286_right : Option (Grid 12) := box19941_21_gram286_rightRows.map Grid.ofRows
private theorem box19941_21_gram286_right_eq : splitChild? row19941Orientation.signs box19941_21_gram286_run0 0 0 4 11 (93538505663265) true = box19941_21_gram286_right := by decide +kernel

private def box19941_21_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram286_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_21_gram287_run0 : Option (Grid 12) := box19941_21_gram287_run0Rows.map Grid.ofRows
private theorem box19941_21_gram287_run0_eq : (box19941_21_gram286_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_21_gram287_run0 := by decide +kernel

private theorem box19941_21_gram287_run : box19941_21_gram286_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_21_gram287_run0 :=
  box19941_21_gram287_run0_eq

private def box19941_21_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram287_run0 0 0 3 11 (-93538505663266) false).map Grid.toRows)
private def box19941_21_gram287_left : Option (Grid 12) := box19941_21_gram287_leftRows.map Grid.ofRows
private theorem box19941_21_gram287_left_eq : splitChild? row19941Orientation.signs box19941_21_gram287_run0 0 0 3 11 (-93538505663266) false = box19941_21_gram287_left := by decide +kernel

private def box19941_21_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram287_run0 0 0 3 11 (-93538505663266) true).map Grid.toRows)
private def box19941_21_gram287_right : Option (Grid 12) := box19941_21_gram287_rightRows.map Grid.ofRows
private theorem box19941_21_gram287_right_eq : splitChild? row19941Orientation.signs box19941_21_gram287_run0 0 0 3 11 (-93538505663266) true = box19941_21_gram287_right := by decide +kernel

private theorem box19941_21_gram288_run : box19941_21_gram287_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram287_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram287_left

private def box19941_21_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram287_left 0 0 1 11 (82107188418114) false).map Grid.toRows)
private def box19941_21_gram288_left : Option (Grid 12) := box19941_21_gram288_leftRows.map Grid.ofRows
private theorem box19941_21_gram288_left_eq : splitChild? row19941Orientation.signs box19941_21_gram287_left 0 0 1 11 (82107188418114) false = box19941_21_gram288_left := by decide +kernel

private def box19941_21_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram287_left 0 0 1 11 (82107188418114) true).map Grid.toRows)
private def box19941_21_gram288_right : Option (Grid 12) := box19941_21_gram288_rightRows.map Grid.ofRows
private theorem box19941_21_gram288_right_eq : splitChild? row19941Orientation.signs box19941_21_gram287_left 0 0 1 11 (82107188418114) true = box19941_21_gram288_right := by decide +kernel

private def box19941_21_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram288_left.bind (run row19941Orientation.signs 20 0xba71b7a1b74174ba71bab74174ba71bab75474b175ba74bab754a5b175ba74baa5b4a1b454b1b731))).map Grid.toRows)
private def box19941_21_gram289_run0 : Option (Grid 12) := box19941_21_gram289_run0Rows.map Grid.ofRows
private theorem box19941_21_gram289_run0_eq : (box19941_21_gram288_left.bind (run row19941Orientation.signs 20 0xba71b7a1b74174ba71bab74174ba71bab75474b175ba74bab754a5b175ba74baa5b4a1b454b1b731)) = box19941_21_gram289_run0 := by decide +kernel

private theorem box19941_21_gram289_run : box19941_21_gram288_left.bind (run row19941Orientation.signs 20 0xba71b7a1b74174ba71bab74174ba71bab75474b175ba74bab754a5b175ba74baa5b4a1b454b1b731) = box19941_21_gram289_run0 :=
  box19941_21_gram289_run0_eq

def box19941_21_gram289 : Tree 12 := .close 20 0xba71b7a1b74174ba71bab74174ba71bab75474b175ba74bab754a5b175ba74baa5b4a1b454b1b731
private theorem box19941_21_gram289_checked : box19941_21_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram288_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram289_run (by decide +kernel)

private def box19941_21_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram288_right.bind (run row19941Orientation.signs 32 0xa2102196a09661b46094a97491749074a964a263b653a653a25390626152653264b192719761904163b06370612074baa3b7b6a7a276a07661b460b4a6749174b6717251b741754164b074bab6a797b491a4a974a67464b1b671b741612074ba6052653250b140b1b7a1a051b74174bab0736571b741703174ba71ba70b4b75475ba74baa5b4a1b4b652a5b154b1b051b731))).map Grid.toRows)
private def box19941_21_gram290_run0 : Option (Grid 12) := box19941_21_gram290_run0Rows.map Grid.ofRows
private theorem box19941_21_gram290_run0_eq : (box19941_21_gram288_right.bind (run row19941Orientation.signs 32 0xa2102196a09661b46094a97491749074a964a263b653a653a25390626152653264b192719761904163b06370612074baa3b7b6a7a276a07661b460b4a6749174b6717251b741754164b074bab6a797b491a4a974a67464b1b671b741612074ba6052653250b140b1b7a1a051b74174bab0736571b741703174ba71ba70b4b75475ba74baa5b4a1b4b652a5b154b1b051b731)) = box19941_21_gram290_run0 := by decide +kernel

private def box19941_21_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram290_run0.bind (run row19941Orientation.signs 32 0xa2102196a09661b46094a97491749074a964a263b653a653a25390626152653264b192719761904163b06370612074baa3b7b6a7a276a07661b460b4a6749174b6717251b741754164b074bab6a797b491a4))).map Grid.toRows)
private def box19941_21_gram290_run32 : Option (Grid 12) := box19941_21_gram290_run32Rows.map Grid.ofRows
private theorem box19941_21_gram290_run32_eq : (box19941_21_gram290_run0.bind (run row19941Orientation.signs 32 0xa2102196a09661b46094a97491749074a964a263b653a653a25390626152653264b192719761904163b06370612074baa3b7b6a7a276a07661b460b4a6749174b6717251b741754164b074bab6a797b491a4)) = box19941_21_gram290_run32 := by decide +kernel

private def box19941_21_gram290_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram290_run32.bind (run row19941Orientation.signs 9 0xa2102196a09661b46094a97491749074a964))).map Grid.toRows)
private def box19941_21_gram290_run64 : Option (Grid 12) := box19941_21_gram290_run64Rows.map Grid.ofRows
private theorem box19941_21_gram290_run64_eq : (box19941_21_gram290_run32.bind (run row19941Orientation.signs 9 0xa2102196a09661b46094a97491749074a964)) = box19941_21_gram290_run64 := by decide +kernel

private theorem box19941_21_gram290_run : box19941_21_gram288_right.bind (run row19941Orientation.signs 73 0xa2102196a09661b46094a97491749074a964a263b653a653a25390626152653264b192719761904163b06370612074baa3b7b6a7a276a07661b460b4a6749174b6717251b741754164b074bab6a797b491a4a974a67464b1b671b741612074ba6052653250b140b1b7a1a051b74174bab0736571b741703174ba71ba70b4b75475ba74baa5b4a1b4b652a5b154b1b051b731) = box19941_21_gram290_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0xa2102196a09661b46094a97491749074a964a263b653a653a25390626152653264b192719761904163b06370612074baa3b7b6a7a276a07661b460b4a6749174b6717251b741754164b074bab6a797b491a4a974a67464b1b671b741612074ba6052653250b140b1b7a1a051b74174bab0736571b741703174ba71ba70b4b75475ba74baa5b4a1b4b652a5b154b1b051b731 box19941_21_gram290_run0_eq (run_from_eq row19941Orientation.signs 32 9 0xa2102196a09661b46094a97491749074a964a263b653a653a25390626152653264b192719761904163b06370612074baa3b7b6a7a276a07661b460b4a6749174b6717251b741754164b074bab6a797b491a4 box19941_21_gram290_run32_eq (box19941_21_gram290_run64_eq))

def box19941_21_gram290 : Tree 12 := .close 73 0xa2102196a09661b46094a97491749074a964a263b653a653a25390626152653264b192719761904163b06370612074baa3b7b6a7a276a07661b460b4a6749174b6717251b741754164b074bab6a797b491a4a974a67464b1b671b741612074ba6052653250b140b1b7a1a051b74174bab0736571b741703174ba71ba70b4b75475ba74baa5b4a1b4b652a5b154b1b051b731
private theorem box19941_21_gram290_checked : box19941_21_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram288_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram290_run (by decide +kernel)

def box19941_21_gram288 : Tree 12 := .split 0 0x0 1 11 (82107188418114) box19941_21_gram289 box19941_21_gram290
private theorem box19941_21_gram288_checked : box19941_21_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram287_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram288_run box19941_21_gram288_left_eq box19941_21_gram288_right_eq box19941_21_gram289_checked box19941_21_gram290_checked

private def box19941_21_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram287_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1))).map Grid.toRows)
private def box19941_21_gram291_run0 : Option (Grid 12) := box19941_21_gram291_run0Rows.map Grid.ofRows
private theorem box19941_21_gram291_run0_eq : (box19941_21_gram287_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1)) = box19941_21_gram291_run0 := by decide +kernel

private theorem box19941_21_gram291_run : box19941_21_gram287_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1) = box19941_21_gram291_run0 :=
  box19941_21_gram291_run0_eq

def box19941_21_gram291 : Tree 12 := .close 5 0x312021b3b253215353b1
private theorem box19941_21_gram291_checked : box19941_21_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram287_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram291_run (by decide +kernel)

def box19941_21_gram287 : Tree 12 := .split 1 0xa1b4 3 11 (-93538505663266) box19941_21_gram288 box19941_21_gram291
private theorem box19941_21_gram287_checked : box19941_21_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram286_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram287_run box19941_21_gram287_left_eq box19941_21_gram287_right_eq box19941_21_gram288_checked box19941_21_gram291_checked

private def box19941_21_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram286_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_21_gram292_run0 : Option (Grid 12) := box19941_21_gram292_run0Rows.map Grid.ofRows
private theorem box19941_21_gram292_run0_eq : (box19941_21_gram286_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_21_gram292_run0 := by decide +kernel

private theorem box19941_21_gram292_run : box19941_21_gram286_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_21_gram292_run0 :=
  box19941_21_gram292_run0_eq

private def box19941_21_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram292_run0 0 0 3 11 (-93538505663266) false).map Grid.toRows)
private def box19941_21_gram292_left : Option (Grid 12) := box19941_21_gram292_leftRows.map Grid.ofRows
private theorem box19941_21_gram292_left_eq : splitChild? row19941Orientation.signs box19941_21_gram292_run0 0 0 3 11 (-93538505663266) false = box19941_21_gram292_left := by decide +kernel

private def box19941_21_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram292_run0 0 0 3 11 (-93538505663266) true).map Grid.toRows)
private def box19941_21_gram292_right : Option (Grid 12) := box19941_21_gram292_rightRows.map Grid.ofRows
private theorem box19941_21_gram292_right_eq : splitChild? row19941Orientation.signs box19941_21_gram292_run0 0 0 3 11 (-93538505663266) true = box19941_21_gram292_right := by decide +kernel

private def box19941_21_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram292_left.bind (run row19941Orientation.signs 10 0xb1a7b7a474b1b7a1b74174ba71bab74174bab731))).map Grid.toRows)
private def box19941_21_gram293_run0 : Option (Grid 12) := box19941_21_gram293_run0Rows.map Grid.ofRows
private theorem box19941_21_gram293_run0_eq : (box19941_21_gram292_left.bind (run row19941Orientation.signs 10 0xb1a7b7a474b1b7a1b74174ba71bab74174bab731)) = box19941_21_gram293_run0 := by decide +kernel

private theorem box19941_21_gram293_run : box19941_21_gram292_left.bind (run row19941Orientation.signs 10 0xb1a7b7a474b1b7a1b74174ba71bab74174bab731) = box19941_21_gram293_run0 :=
  box19941_21_gram293_run0_eq

def box19941_21_gram293 : Tree 12 := .close 10 0xb1a7b7a474b1b7a1b74174ba71bab74174bab731
private theorem box19941_21_gram293_checked : box19941_21_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram292_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram293_run (by decide +kernel)

private def box19941_21_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram292_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1))).map Grid.toRows)
private def box19941_21_gram294_run0 : Option (Grid 12) := box19941_21_gram294_run0Rows.map Grid.ofRows
private theorem box19941_21_gram294_run0_eq : (box19941_21_gram292_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1)) = box19941_21_gram294_run0 := by decide +kernel

private theorem box19941_21_gram294_run : box19941_21_gram292_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1) = box19941_21_gram294_run0 :=
  box19941_21_gram294_run0_eq

def box19941_21_gram294 : Tree 12 := .close 5 0x312021b3b253215353b1
private theorem box19941_21_gram294_checked : box19941_21_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram292_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram294_run (by decide +kernel)

def box19941_21_gram292 : Tree 12 := .split 1 0xa1b4 3 11 (-93538505663266) box19941_21_gram293 box19941_21_gram294
private theorem box19941_21_gram292_checked : box19941_21_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram286_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram292_run box19941_21_gram292_left_eq box19941_21_gram292_right_eq box19941_21_gram293_checked box19941_21_gram294_checked

def box19941_21_gram286 : Tree 12 := .split 1 0xb251 4 11 (93538505663265) box19941_21_gram287 box19941_21_gram292
private theorem box19941_21_gram286_checked : box19941_21_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram285_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram286_run box19941_21_gram286_left_eq box19941_21_gram286_right_eq box19941_21_gram287_checked box19941_21_gram292_checked

private def box19941_21_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram285_right.bind (run row19941Orientation.signs 3 0xb251b051b731))).map Grid.toRows)
private def box19941_21_gram295_run0 : Option (Grid 12) := box19941_21_gram295_run0Rows.map Grid.ofRows
private theorem box19941_21_gram295_run0_eq : (box19941_21_gram285_right.bind (run row19941Orientation.signs 3 0xb251b051b731)) = box19941_21_gram295_run0 := by decide +kernel

private theorem box19941_21_gram295_run : box19941_21_gram285_right.bind (run row19941Orientation.signs 3 0xb251b051b731) = box19941_21_gram295_run0 :=
  box19941_21_gram295_run0_eq

private def box19941_21_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram295_run0 0 0 4 11 (93538505663265) false).map Grid.toRows)
private def box19941_21_gram295_left : Option (Grid 12) := box19941_21_gram295_leftRows.map Grid.ofRows
private theorem box19941_21_gram295_left_eq : splitChild? row19941Orientation.signs box19941_21_gram295_run0 0 0 4 11 (93538505663265) false = box19941_21_gram295_left := by decide +kernel

private def box19941_21_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram295_run0 0 0 4 11 (93538505663265) true).map Grid.toRows)
private def box19941_21_gram295_right : Option (Grid 12) := box19941_21_gram295_rightRows.map Grid.ofRows
private theorem box19941_21_gram295_right_eq : splitChild? row19941Orientation.signs box19941_21_gram295_run0 0 0 4 11 (93538505663265) true = box19941_21_gram295_right := by decide +kernel

private def box19941_21_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram295_left.bind (run row19941Orientation.signs 6 0xa3544351a251a5b4a1b454b1))).map Grid.toRows)
private def box19941_21_gram296_run0 : Option (Grid 12) := box19941_21_gram296_run0Rows.map Grid.ofRows
private theorem box19941_21_gram296_run0_eq : (box19941_21_gram295_left.bind (run row19941Orientation.signs 6 0xa3544351a251a5b4a1b454b1)) = box19941_21_gram296_run0 := by decide +kernel

private theorem box19941_21_gram296_run : box19941_21_gram295_left.bind (run row19941Orientation.signs 6 0xa3544351a251a5b4a1b454b1) = box19941_21_gram296_run0 :=
  box19941_21_gram296_run0_eq

private def box19941_21_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram296_run0 0 0 3 11 (-93538505663266) false).map Grid.toRows)
private def box19941_21_gram296_left : Option (Grid 12) := box19941_21_gram296_leftRows.map Grid.ofRows
private theorem box19941_21_gram296_left_eq : splitChild? row19941Orientation.signs box19941_21_gram296_run0 0 0 3 11 (-93538505663266) false = box19941_21_gram296_left := by decide +kernel

private def box19941_21_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram296_run0 0 0 3 11 (-93538505663266) true).map Grid.toRows)
private def box19941_21_gram296_right : Option (Grid 12) := box19941_21_gram296_rightRows.map Grid.ofRows
private theorem box19941_21_gram296_right_eq : splitChild? row19941Orientation.signs box19941_21_gram296_run0 0 0 3 11 (-93538505663266) true = box19941_21_gram296_right := by decide +kernel

private def box19941_21_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram296_left.bind (run row19941Orientation.signs 8 0xb07375b470b4b073708174ba81b3b731))).map Grid.toRows)
private def box19941_21_gram297_run0 : Option (Grid 12) := box19941_21_gram297_run0Rows.map Grid.ofRows
private theorem box19941_21_gram297_run0_eq : (box19941_21_gram296_left.bind (run row19941Orientation.signs 8 0xb07375b470b4b073708174ba81b3b731)) = box19941_21_gram297_run0 := by decide +kernel

private theorem box19941_21_gram297_run : box19941_21_gram296_left.bind (run row19941Orientation.signs 8 0xb07375b470b4b073708174ba81b3b731) = box19941_21_gram297_run0 :=
  box19941_21_gram297_run0_eq

private def box19941_21_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram297_run0 0 0 1 11 (104969822908416) false).map Grid.toRows)
private def box19941_21_gram297_left : Option (Grid 12) := box19941_21_gram297_leftRows.map Grid.ofRows
private theorem box19941_21_gram297_left_eq : splitChild? row19941Orientation.signs box19941_21_gram297_run0 0 0 1 11 (104969822908416) false = box19941_21_gram297_left := by decide +kernel

private def box19941_21_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram297_run0 0 0 1 11 (104969822908416) true).map Grid.toRows)
private def box19941_21_gram297_right : Option (Grid 12) := box19941_21_gram297_rightRows.map Grid.ofRows
private theorem box19941_21_gram297_right_eq : splitChild? row19941Orientation.signs box19941_21_gram297_run0 0 0 1 11 (104969822908416) true = box19941_21_gram297_right := by decide +kernel

private def box19941_21_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram297_left.bind (run row19941Orientation.signs 32 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a76375b26575b461b4609491749074807390626152653264b192b19081b6719761b741903174bab6a76375b26575b461b460b4b974a674917487b36152653264b1b67193719761b741612074bab6a7637597b475b461b460b49174653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174bab74174bab6a7a653b74174bab74174baa375b74140316320612074ba617575b460526532a5b143714351b7417031632074ba71baa1b4b754605254b150b1b051))).map Grid.toRows)
private def box19941_21_gram298_run0 : Option (Grid 12) := box19941_21_gram298_run0Rows.map Grid.ofRows
private theorem box19941_21_gram298_run0_eq : (box19941_21_gram297_left.bind (run row19941Orientation.signs 32 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a76375b26575b461b4609491749074807390626152653264b192b19081b6719761b741903174bab6a76375b26575b461b460b4b974a674917487b36152653264b1b67193719761b741612074bab6a7637597b475b461b460b49174653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174bab74174bab6a7a653b74174bab74174baa375b74140316320612074ba617575b460526532a5b143714351b7417031632074ba71baa1b4b754605254b150b1b051)) = box19941_21_gram298_run0 := by decide +kernel

private def box19941_21_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram298_run0.bind (run row19941Orientation.signs 32 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a76375b26575b461b4609491749074807390626152653264b192b19081b6719761b741903174bab6a76375b26575b461b460b4b974a674917487b36152653264b1b67193719761b741612074bab6a7637597b475b461b460b49174653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174ba))).map Grid.toRows)
private def box19941_21_gram298_run32 : Option (Grid 12) := box19941_21_gram298_run32Rows.map Grid.ofRows
private theorem box19941_21_gram298_run32_eq : (box19941_21_gram298_run0.bind (run row19941Orientation.signs 32 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a76375b26575b461b4609491749074807390626152653264b192b19081b6719761b741903174bab6a76375b26575b461b460b4b974a674917487b36152653264b1b67193719761b741612074bab6a7637597b475b461b460b49174653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174ba)) = box19941_21_gram298_run32 := by decide +kernel

private def box19941_21_gram298_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram298_run32.bind (run row19941Orientation.signs 32 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a76375b26575b461b4609491749074807390626152653264b192b19081b6719761b741903174bab6a76375b26575b461b460b4b974a674917487b36152653264b1))).map Grid.toRows)
private def box19941_21_gram298_run64 : Option (Grid 12) := box19941_21_gram298_run64Rows.map Grid.ofRows
private theorem box19941_21_gram298_run64_eq : (box19941_21_gram298_run32.bind (run row19941Orientation.signs 32 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a76375b26575b461b4609491749074807390626152653264b192b19081b6719761b741903174bab6a76375b26575b461b460b4b974a674917487b36152653264b1)) = box19941_21_gram298_run64 := by decide +kernel

private def box19941_21_gram298_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram298_run64.bind (run row19941Orientation.signs 32 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a7))).map Grid.toRows)
private def box19941_21_gram298_run96 : Option (Grid 12) := box19941_21_gram298_run96Rows.map Grid.ofRows
private theorem box19941_21_gram298_run96_eq : (box19941_21_gram298_run64.bind (run row19941Orientation.signs 32 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a7)) = box19941_21_gram298_run96 := by decide +kernel

private def box19941_21_gram298_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram298_run96.bind (run row19941Orientation.signs 1 0x2196))).map Grid.toRows)
private def box19941_21_gram298_run128 : Option (Grid 12) := box19941_21_gram298_run128Rows.map Grid.ofRows
private theorem box19941_21_gram298_run128_eq : (box19941_21_gram298_run96.bind (run row19941Orientation.signs 1 0x2196)) = box19941_21_gram298_run128 := by decide +kernel

private theorem box19941_21_gram298_run : box19941_21_gram297_left.bind (run row19941Orientation.signs 129 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a76375b26575b461b4609491749074807390626152653264b192b19081b6719761b741903174bab6a76375b26575b461b460b4b974a674917487b36152653264b1b67193719761b741612074bab6a7637597b475b461b460b49174653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174bab74174bab6a7a653b74174bab74174baa375b74140316320612074ba617575b460526532a5b143714351b7417031632074ba71baa1b4b754605254b150b1b051) = box19941_21_gram298_run128 :=
  run_from_eq row19941Orientation.signs 32 97 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a76375b26575b461b4609491749074807390626152653264b192b19081b6719761b741903174bab6a76375b26575b461b460b4b974a674917487b36152653264b1b67193719761b741612074bab6a7637597b475b461b460b49174653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174bab74174bab6a7a653b74174bab74174baa375b74140316320612074ba617575b460526532a5b143714351b7417031632074ba71baa1b4b754605254b150b1b051 box19941_21_gram298_run0_eq (run_from_eq row19941Orientation.signs 32 65 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a76375b26575b461b4609491749074807390626152653264b192b19081b6719761b741903174bab6a76375b26575b461b460b4b974a674917487b36152653264b1b67193719761b741612074bab6a7637597b475b461b460b49174653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174ba box19941_21_gram298_run32_eq (run_from_eq row19941Orientation.signs 32 33 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a76375b26575b461b4609491749074807390626152653264b192b19081b6719761b741903174bab6a76375b26575b461b460b4b974a674917487b36152653264b1 box19941_21_gram298_run64_eq (run_from_eq row19941Orientation.signs 32 1 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a7 box19941_21_gram298_run96_eq (box19941_21_gram298_run128_eq))))

private def box19941_21_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram298_run128 0 0 4 11 (82107188418114) false).map Grid.toRows)
private def box19941_21_gram298_left : Option (Grid 12) := box19941_21_gram298_leftRows.map Grid.ofRows
private theorem box19941_21_gram298_left_eq : splitChild? row19941Orientation.signs box19941_21_gram298_run128 0 0 4 11 (82107188418114) false = box19941_21_gram298_left := by decide +kernel

private def box19941_21_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram298_run128 0 0 4 11 (82107188418114) true).map Grid.toRows)
private def box19941_21_gram298_right : Option (Grid 12) := box19941_21_gram298_rightRows.map Grid.ofRows
private theorem box19941_21_gram298_right_eq : splitChild? row19941Orientation.signs box19941_21_gram298_run128 0 0 4 11 (82107188418114) true = box19941_21_gram298_right := by decide +kernel

private def box19941_21_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram298_left.bind (run row19941Orientation.signs 1 0x3120))).map Grid.toRows)
private def box19941_21_gram299_run0 : Option (Grid 12) := box19941_21_gram299_run0Rows.map Grid.ofRows
private theorem box19941_21_gram299_run0_eq : (box19941_21_gram298_left.bind (run row19941Orientation.signs 1 0x3120)) = box19941_21_gram299_run0 := by decide +kernel

private theorem box19941_21_gram299_run : box19941_21_gram298_left.bind (run row19941Orientation.signs 1 0x3120) = box19941_21_gram299_run0 :=
  box19941_21_gram299_run0_eq

def box19941_21_gram299 : Tree 12 := .close 1 0x3120
private theorem box19941_21_gram299_checked : box19941_21_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram298_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram299_run (by decide +kernel)

private def box19941_21_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram298_right.bind (run row19941Orientation.signs 1 0x3120))).map Grid.toRows)
private def box19941_21_gram300_run0 : Option (Grid 12) := box19941_21_gram300_run0Rows.map Grid.ofRows
private theorem box19941_21_gram300_run0_eq : (box19941_21_gram298_right.bind (run row19941Orientation.signs 1 0x3120)) = box19941_21_gram300_run0 := by decide +kernel

private theorem box19941_21_gram300_run : box19941_21_gram298_right.bind (run row19941Orientation.signs 1 0x3120) = box19941_21_gram300_run0 :=
  box19941_21_gram300_run0_eq

def box19941_21_gram300 : Tree 12 := .close 1 0x3120
private theorem box19941_21_gram300_checked : box19941_21_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram298_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram300_run (by decide +kernel)

def box19941_21_gram298 : Tree 12 := .split 129 0x219661b561b49174b653653264b1b69163b0b98097406120321074bab6a764972196637561b460949174907490626152653264b192b1b6919761b741b98074bab6a76375b26575b461b4609491749074807390626152653264b192b19081b6719761b741903174bab6a76375b26575b461b460b4b974a674917487b36152653264b1b67193719761b741612074bab6a7637597b475b461b460b49174653264b1b671b74174bab6a7637597b475b461b491a4a974a6746152653264b1b671b74174bab74174bab6a7a653b74174bab74174baa375b74140316320612074ba617575b460526532a5b143714351b7417031632074ba71baa1b4b754605254b150b1b051 4 11 (82107188418114) box19941_21_gram299 box19941_21_gram300
private theorem box19941_21_gram298_checked : box19941_21_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram297_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram298_run box19941_21_gram298_left_eq box19941_21_gram298_right_eq box19941_21_gram299_checked box19941_21_gram300_checked

private def box19941_21_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram297_right.bind (run row19941Orientation.signs 32 0xb1a6a1b561b561b4a6b3b6a3a563b653a6536532b34164b063b060b3b632b68043bab6a763758073a653b2536052653250b18691637561b4917487b381b370b3b0736153615265329781b671b34164b06320612043bab6a786a775b491a4a974a354a8b387b381b3a6536052653250b1b6714351b3416320612074ba43baa3b7b0736052a5b154b143b150b1b051b341b731))).map Grid.toRows)
private def box19941_21_gram301_run0 : Option (Grid 12) := box19941_21_gram301_run0Rows.map Grid.ofRows
private theorem box19941_21_gram301_run0_eq : (box19941_21_gram297_right.bind (run row19941Orientation.signs 32 0xb1a6a1b561b561b4a6b3b6a3a563b653a6536532b34164b063b060b3b632b68043bab6a763758073a653b2536052653250b18691637561b4917487b381b370b3b0736153615265329781b671b34164b06320612043bab6a786a775b491a4a974a354a8b387b381b3a6536052653250b1b6714351b3416320612074ba43baa3b7b0736052a5b154b143b150b1b051b341b731)) = box19941_21_gram301_run0 := by decide +kernel

private def box19941_21_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram301_run0.bind (run row19941Orientation.signs 32 0xb1a6a1b561b561b4a6b3b6a3a563b653a6536532b34164b063b060b3b632b68043bab6a763758073a653b2536052653250b18691637561b4917487b381b370b3b0736153615265329781b671b34164b06320))).map Grid.toRows)
private def box19941_21_gram301_run32 : Option (Grid 12) := box19941_21_gram301_run32Rows.map Grid.ofRows
private theorem box19941_21_gram301_run32_eq : (box19941_21_gram301_run0.bind (run row19941Orientation.signs 32 0xb1a6a1b561b561b4a6b3b6a3a563b653a6536532b34164b063b060b3b632b68043bab6a763758073a653b2536052653250b18691637561b4917487b381b370b3b0736153615265329781b671b34164b06320)) = box19941_21_gram301_run32 := by decide +kernel

private def box19941_21_gram301_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram301_run32.bind (run row19941Orientation.signs 9 0xb1a6a1b561b561b4a6b3b6a3a563b653a653))).map Grid.toRows)
private def box19941_21_gram301_run64 : Option (Grid 12) := box19941_21_gram301_run64Rows.map Grid.ofRows
private theorem box19941_21_gram301_run64_eq : (box19941_21_gram301_run32.bind (run row19941Orientation.signs 9 0xb1a6a1b561b561b4a6b3b6a3a563b653a653)) = box19941_21_gram301_run64 := by decide +kernel

private theorem box19941_21_gram301_run : box19941_21_gram297_right.bind (run row19941Orientation.signs 73 0xb1a6a1b561b561b4a6b3b6a3a563b653a6536532b34164b063b060b3b632b68043bab6a763758073a653b2536052653250b18691637561b4917487b381b370b3b0736153615265329781b671b34164b06320612043bab6a786a775b491a4a974a354a8b387b381b3a6536052653250b1b6714351b3416320612074ba43baa3b7b0736052a5b154b143b150b1b051b341b731) = box19941_21_gram301_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0xb1a6a1b561b561b4a6b3b6a3a563b653a6536532b34164b063b060b3b632b68043bab6a763758073a653b2536052653250b18691637561b4917487b381b370b3b0736153615265329781b671b34164b06320612043bab6a786a775b491a4a974a354a8b387b381b3a6536052653250b1b6714351b3416320612074ba43baa3b7b0736052a5b154b143b150b1b051b341b731 box19941_21_gram301_run0_eq (run_from_eq row19941Orientation.signs 32 9 0xb1a6a1b561b561b4a6b3b6a3a563b653a6536532b34164b063b060b3b632b68043bab6a763758073a653b2536052653250b18691637561b4917487b381b370b3b0736153615265329781b671b34164b06320 box19941_21_gram301_run32_eq (box19941_21_gram301_run64_eq))

def box19941_21_gram301 : Tree 12 := .close 73 0xb1a6a1b561b561b4a6b3b6a3a563b653a6536532b34164b063b060b3b632b68043bab6a763758073a653b2536052653250b18691637561b4917487b381b370b3b0736153615265329781b671b34164b06320612043bab6a786a775b491a4a974a354a8b387b381b3a6536052653250b1b6714351b3416320612074ba43baa3b7b0736052a5b154b143b150b1b051b341b731
private theorem box19941_21_gram301_checked : box19941_21_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram297_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram301_run (by decide +kernel)

def box19941_21_gram297 : Tree 12 := .split 8 0xb07375b470b4b073708174ba81b3b731 1 11 (104969822908416) box19941_21_gram298 box19941_21_gram301
private theorem box19941_21_gram297_checked : box19941_21_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram296_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram297_run box19941_21_gram297_left_eq box19941_21_gram297_right_eq box19941_21_gram298_checked box19941_21_gram301_checked

private def box19941_21_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram296_right.bind (run row19941Orientation.signs 32 0xa362a632a35163203210a276a2b372b3b2537253215353626052a35150212130321021b5a5b3a653b2535362753121306320321021b5b253536260526532502121306320321021b5b253))).map Grid.toRows)
private def box19941_21_gram302_run0 : Option (Grid 12) := box19941_21_gram302_run0Rows.map Grid.ofRows
private theorem box19941_21_gram302_run0_eq : (box19941_21_gram296_right.bind (run row19941Orientation.signs 32 0xa362a632a35163203210a276a2b372b3b2537253215353626052a35150212130321021b5a5b3a653b2535362753121306320321021b5b253536260526532502121306320321021b5b253)) = box19941_21_gram302_run0 := by decide +kernel

private def box19941_21_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram302_run0.bind (run row19941Orientation.signs 5 0xa362a632a35163203210))).map Grid.toRows)
private def box19941_21_gram302_run32 : Option (Grid 12) := box19941_21_gram302_run32Rows.map Grid.ofRows
private theorem box19941_21_gram302_run32_eq : (box19941_21_gram302_run0.bind (run row19941Orientation.signs 5 0xa362a632a35163203210)) = box19941_21_gram302_run32 := by decide +kernel

private theorem box19941_21_gram302_run : box19941_21_gram296_right.bind (run row19941Orientation.signs 37 0xa362a632a35163203210a276a2b372b3b2537253215353626052a35150212130321021b5a5b3a653b2535362753121306320321021b5b253536260526532502121306320321021b5b253) = box19941_21_gram302_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xa362a632a35163203210a276a2b372b3b2537253215353626052a35150212130321021b5a5b3a653b2535362753121306320321021b5b253536260526532502121306320321021b5b253 box19941_21_gram302_run0_eq (box19941_21_gram302_run32_eq)

def box19941_21_gram302 : Tree 12 := .close 37 0xa362a632a35163203210a276a2b372b3b2537253215353626052a35150212130321021b5a5b3a653b2535362753121306320321021b5b253536260526532502121306320321021b5b253
private theorem box19941_21_gram302_checked : box19941_21_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram296_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram302_run (by decide +kernel)

def box19941_21_gram296 : Tree 12 := .split 6 0xa3544351a251a5b4a1b454b1 3 11 (-93538505663266) box19941_21_gram297 box19941_21_gram302
private theorem box19941_21_gram296_checked : box19941_21_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram295_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram296_run box19941_21_gram296_left_eq box19941_21_gram296_right_eq box19941_21_gram297_checked box19941_21_gram302_checked

private def box19941_21_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram295_right.bind (run row19941Orientation.signs 32 0x729197619261726121306120321061b960b9219661b4b9749174b074907461529052653295b164b192b1b6919761b741904174ba61b963b8b6a764a761b4b974b674a674957491746152653264b1b74174ba63b8b6a764a797b491a4a974a674b671b74174bab74174ba71bab74174ba70b4b74174bab75474bab75474bab75474ba95b4a1b454b1))).map Grid.toRows)
private def box19941_21_gram303_run0 : Option (Grid 12) := box19941_21_gram303_run0Rows.map Grid.ofRows
private theorem box19941_21_gram303_run0_eq : (box19941_21_gram295_right.bind (run row19941Orientation.signs 32 0x729197619261726121306120321061b960b9219661b4b9749174b074907461529052653295b164b192b1b6919761b741904174ba61b963b8b6a764a761b4b974b674a674957491746152653264b1b74174ba63b8b6a764a797b491a4a974a674b671b74174bab74174ba71bab74174ba70b4b74174bab75474bab75474bab75474ba95b4a1b454b1)) = box19941_21_gram303_run0 := by decide +kernel

private def box19941_21_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram303_run0.bind (run row19941Orientation.signs 32 0x729197619261726121306120321061b960b9219661b4b9749174b074907461529052653295b164b192b1b6919761b741904174ba61b963b8b6a764a761b4b974b674a67495749174))).map Grid.toRows)
private def box19941_21_gram303_run32 : Option (Grid 12) := box19941_21_gram303_run32Rows.map Grid.ofRows
private theorem box19941_21_gram303_run32_eq : (box19941_21_gram303_run0.bind (run row19941Orientation.signs 32 0x729197619261726121306120321061b960b9219661b4b9749174b074907461529052653295b164b192b1b6919761b741904174ba61b963b8b6a764a761b4b974b674a67495749174)) = box19941_21_gram303_run32 := by decide +kernel

private def box19941_21_gram303_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram303_run32.bind (run row19941Orientation.signs 4 0x7291976192617261))).map Grid.toRows)
private def box19941_21_gram303_run64 : Option (Grid 12) := box19941_21_gram303_run64Rows.map Grid.ofRows
private theorem box19941_21_gram303_run64_eq : (box19941_21_gram303_run32.bind (run row19941Orientation.signs 4 0x7291976192617261)) = box19941_21_gram303_run64 := by decide +kernel

private theorem box19941_21_gram303_run : box19941_21_gram295_right.bind (run row19941Orientation.signs 68 0x729197619261726121306120321061b960b9219661b4b9749174b074907461529052653295b164b192b1b6919761b741904174ba61b963b8b6a764a761b4b974b674a674957491746152653264b1b74174ba63b8b6a764a797b491a4a974a674b671b74174bab74174ba71bab74174ba70b4b74174bab75474bab75474bab75474ba95b4a1b454b1) = box19941_21_gram303_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0x729197619261726121306120321061b960b9219661b4b9749174b074907461529052653295b164b192b1b6919761b741904174ba61b963b8b6a764a761b4b974b674a674957491746152653264b1b74174ba63b8b6a764a797b491a4a974a674b671b74174bab74174ba71bab74174ba70b4b74174bab75474bab75474bab75474ba95b4a1b454b1 box19941_21_gram303_run0_eq (run_from_eq row19941Orientation.signs 32 4 0x729197619261726121306120321061b960b9219661b4b9749174b074907461529052653295b164b192b1b6919761b741904174ba61b963b8b6a764a761b4b974b674a67495749174 box19941_21_gram303_run32_eq (box19941_21_gram303_run64_eq))

def box19941_21_gram303 : Tree 12 := .close 68 0x729197619261726121306120321061b960b9219661b4b9749174b074907461529052653295b164b192b1b6919761b741904174ba61b963b8b6a764a761b4b974b674a674957491746152653264b1b74174ba63b8b6a764a797b491a4a974a674b671b74174bab74174ba71bab74174ba70b4b74174bab75474bab75474bab75474ba95b4a1b454b1
private theorem box19941_21_gram303_checked : box19941_21_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram295_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram303_run (by decide +kernel)

def box19941_21_gram295 : Tree 12 := .split 3 0xb251b051b731 4 11 (93538505663265) box19941_21_gram296 box19941_21_gram303
private theorem box19941_21_gram295_checked : box19941_21_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram285_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram295_run box19941_21_gram295_left_eq box19941_21_gram295_right_eq box19941_21_gram296_checked box19941_21_gram303_checked

def box19941_21_gram285 : Tree 12 := .split 0 0x0 1 11 (93538505663265) box19941_21_gram286 box19941_21_gram295
theorem box19941_21_gram285_checked : box19941_21_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram241_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram285_run box19941_21_gram285_left_eq box19941_21_gram285_right_eq box19941_21_gram286_checked box19941_21_gram295_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
