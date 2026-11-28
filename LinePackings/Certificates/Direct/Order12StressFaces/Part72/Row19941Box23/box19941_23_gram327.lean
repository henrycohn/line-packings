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
private theorem box19941_23_gram327_run : box19941_23_gram271_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram271_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram271_right

private def box19941_23_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram271_right 0 0 1 11 (94359057447178) false).map Grid.toRows)
private def box19941_23_gram327_left : Option (Grid 12) := box19941_23_gram327_leftRows.map Grid.ofRows
private theorem box19941_23_gram327_left_eq : splitChild? row19941Orientation.signs box19941_23_gram271_right 0 0 1 11 (94359057447178) false = box19941_23_gram327_left := by decide +kernel

private def box19941_23_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram271_right 0 0 1 11 (94359057447178) true).map Grid.toRows)
private def box19941_23_gram327_right : Option (Grid 12) := box19941_23_gram327_rightRows.map Grid.ofRows
private theorem box19941_23_gram327_right_eq : splitChild? row19941Orientation.signs box19941_23_gram271_right 0 0 1 11 (94359057447178) true = box19941_23_gram327_right := by decide +kernel

private def box19941_23_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram327_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_23_gram328_run0 : Option (Grid 12) := box19941_23_gram328_run0Rows.map Grid.ofRows
private theorem box19941_23_gram328_run0_eq : (box19941_23_gram327_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_23_gram328_run0 := by decide +kernel

private theorem box19941_23_gram328_run : box19941_23_gram327_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_23_gram328_run0 :=
  box19941_23_gram328_run0_eq

private def box19941_23_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram328_run0 0 0 3 11 (-94359057447180) false).map Grid.toRows)
private def box19941_23_gram328_left : Option (Grid 12) := box19941_23_gram328_leftRows.map Grid.ofRows
private theorem box19941_23_gram328_left_eq : splitChild? row19941Orientation.signs box19941_23_gram328_run0 0 0 3 11 (-94359057447180) false = box19941_23_gram328_left := by decide +kernel

private def box19941_23_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram328_run0 0 0 3 11 (-94359057447180) true).map Grid.toRows)
private def box19941_23_gram328_right : Option (Grid 12) := box19941_23_gram328_rightRows.map Grid.ofRows
private theorem box19941_23_gram328_right_eq : splitChild? row19941Orientation.signs box19941_23_gram328_run0 0 0 3 11 (-94359057447180) true = box19941_23_gram328_right := by decide +kernel

private def box19941_23_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram328_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_23_gram329_run0 : Option (Grid 12) := box19941_23_gram329_run0Rows.map Grid.ofRows
private theorem box19941_23_gram329_run0_eq : (box19941_23_gram328_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_23_gram329_run0 := by decide +kernel

private theorem box19941_23_gram329_run : box19941_23_gram328_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_23_gram329_run0 :=
  box19941_23_gram329_run0_eq

private def box19941_23_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram329_run0 0 0 4 11 (94359057447178) false).map Grid.toRows)
private def box19941_23_gram329_left : Option (Grid 12) := box19941_23_gram329_leftRows.map Grid.ofRows
private theorem box19941_23_gram329_left_eq : splitChild? row19941Orientation.signs box19941_23_gram329_run0 0 0 4 11 (94359057447178) false = box19941_23_gram329_left := by decide +kernel

private def box19941_23_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram329_run0 0 0 4 11 (94359057447178) true).map Grid.toRows)
private def box19941_23_gram329_right : Option (Grid 12) := box19941_23_gram329_rightRows.map Grid.ofRows
private theorem box19941_23_gram329_right_eq : splitChild? row19941Orientation.signs box19941_23_gram329_run0 0 0 4 11 (94359057447178) true = box19941_23_gram329_right := by decide +kernel

private def box19941_23_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram329_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_23_gram330_run0 : Option (Grid 12) := box19941_23_gram330_run0Rows.map Grid.ofRows
private theorem box19941_23_gram330_run0_eq : (box19941_23_gram329_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_23_gram330_run0 := by decide +kernel

private theorem box19941_23_gram330_run : box19941_23_gram329_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_23_gram330_run0 :=
  box19941_23_gram330_run0_eq

private def box19941_23_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram330_run0 0 0 1 11 (82972851789725) false).map Grid.toRows)
private def box19941_23_gram330_left : Option (Grid 12) := box19941_23_gram330_leftRows.map Grid.ofRows
private theorem box19941_23_gram330_left_eq : splitChild? row19941Orientation.signs box19941_23_gram330_run0 0 0 1 11 (82972851789725) false = box19941_23_gram330_left := by decide +kernel

private def box19941_23_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram330_run0 0 0 1 11 (82972851789725) true).map Grid.toRows)
private def box19941_23_gram330_right : Option (Grid 12) := box19941_23_gram330_rightRows.map Grid.ofRows
private theorem box19941_23_gram330_right_eq : splitChild? row19941Orientation.signs box19941_23_gram330_run0 0 0 1 11 (82972851789725) true = box19941_23_gram330_right := by decide +kernel

private def box19941_23_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram330_left.bind (run row19941Orientation.signs 24 0xba71b74174bab7a1b74174bab74174ba71bab75475ba74bab75475ba74bab754a5b174b175ba74baa5b4a1b454b1b731))).map Grid.toRows)
private def box19941_23_gram331_run0 : Option (Grid 12) := box19941_23_gram331_run0Rows.map Grid.ofRows
private theorem box19941_23_gram331_run0_eq : (box19941_23_gram330_left.bind (run row19941Orientation.signs 24 0xba71b74174bab7a1b74174bab74174ba71bab75475ba74bab75475ba74bab754a5b174b175ba74baa5b4a1b454b1b731)) = box19941_23_gram331_run0 := by decide +kernel

private theorem box19941_23_gram331_run : box19941_23_gram330_left.bind (run row19941Orientation.signs 24 0xba71b74174bab7a1b74174bab74174ba71bab75475ba74bab75475ba74bab754a5b174b175ba74baa5b4a1b454b1b731) = box19941_23_gram331_run0 :=
  box19941_23_gram331_run0_eq

def box19941_23_gram331 : Tree 12 := .close 24 0xba71b74174bab7a1b74174bab74174ba71bab75475ba74bab75475ba74bab754a5b174b175ba74baa5b4a1b454b1b731
private theorem box19941_23_gram331_checked : box19941_23_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram330_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram331_run (by decide +kernel)

private def box19941_23_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram330_right.bind (run row19941Orientation.signs 32 0xa210a1962196a09661b4a0b491749074a964a653a25353626152653240b1b691b091a97163b074906490b9806370974021306120321074baa3b7b6a76497a296219661b46094a674917490748073906292b19081b6719761b7419041612074bab6a761b460b4b9749174a6b164b1b671b741612074bab6a7b26597b461b460b491a4a974a67464b1b671b74174bab6a7a67487b364b1b671b74174baa051b741612074ba605250b140b16571b741612074ba6175b073605250b1b741703174ba71bab754b073708175ba74ba71baa5b4a1b487b381b3b652a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_23_gram332_run0 : Option (Grid 12) := box19941_23_gram332_run0Rows.map Grid.ofRows
private theorem box19941_23_gram332_run0_eq : (box19941_23_gram330_right.bind (run row19941Orientation.signs 32 0xa210a1962196a09661b4a0b491749074a964a653a25353626152653240b1b691b091a97163b074906490b9806370974021306120321074baa3b7b6a76497a296219661b46094a674917490748073906292b19081b6719761b7419041612074bab6a761b460b4b9749174a6b164b1b671b741612074bab6a7b26597b461b460b491a4a974a67464b1b671b74174bab6a7a67487b364b1b671b74174baa051b741612074ba605250b140b16571b741612074ba6175b073605250b1b741703174ba71bab754b073708175ba74ba71baa5b4a1b487b381b3b652a5b154b1b251b051b731)) = box19941_23_gram332_run0 := by decide +kernel

private def box19941_23_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram332_run0.bind (run row19941Orientation.signs 32 0xa210a1962196a09661b4a0b491749074a964a653a25353626152653240b1b691b091a97163b074906490b9806370974021306120321074baa3b7b6a76497a296219661b46094a674917490748073906292b19081b6719761b7419041612074bab6a761b460b4b9749174a6b164b1b671b741612074bab6a7b26597b461b460b491a4a974a67464b1b671b74174bab6a7a67487b364b1b671b74174baa051b7416120))).map Grid.toRows)
private def box19941_23_gram332_run32 : Option (Grid 12) := box19941_23_gram332_run32Rows.map Grid.ofRows
private theorem box19941_23_gram332_run32_eq : (box19941_23_gram332_run0.bind (run row19941Orientation.signs 32 0xa210a1962196a09661b4a0b491749074a964a653a25353626152653240b1b691b091a97163b074906490b9806370974021306120321074baa3b7b6a76497a296219661b46094a674917490748073906292b19081b6719761b7419041612074bab6a761b460b4b9749174a6b164b1b671b741612074bab6a7b26597b461b460b491a4a974a67464b1b671b74174bab6a7a67487b364b1b671b74174baa051b7416120)) = box19941_23_gram332_run32 := by decide +kernel

private def box19941_23_gram332_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram332_run32.bind (run row19941Orientation.signs 32 0xa210a1962196a09661b4a0b491749074a964a653a25353626152653240b1b691b091a97163b074906490b9806370974021306120321074baa3b7b6a76497a296219661b46094a674917490748073906292b19081b6719761b7419041612074bab6a7))).map Grid.toRows)
private def box19941_23_gram332_run64 : Option (Grid 12) := box19941_23_gram332_run64Rows.map Grid.ofRows
private theorem box19941_23_gram332_run64_eq : (box19941_23_gram332_run32.bind (run row19941Orientation.signs 32 0xa210a1962196a09661b4a0b491749074a964a653a25353626152653240b1b691b091a97163b074906490b9806370974021306120321074baa3b7b6a76497a296219661b46094a674917490748073906292b19081b6719761b7419041612074bab6a7)) = box19941_23_gram332_run64 := by decide +kernel

private def box19941_23_gram332_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram332_run64.bind (run row19941Orientation.signs 17 0xa210a1962196a09661b4a0b491749074a964a653a25353626152653240b1b691b091))).map Grid.toRows)
private def box19941_23_gram332_run96 : Option (Grid 12) := box19941_23_gram332_run96Rows.map Grid.ofRows
private theorem box19941_23_gram332_run96_eq : (box19941_23_gram332_run64.bind (run row19941Orientation.signs 17 0xa210a1962196a09661b4a0b491749074a964a653a25353626152653240b1b691b091)) = box19941_23_gram332_run96 := by decide +kernel

private theorem box19941_23_gram332_run : box19941_23_gram330_right.bind (run row19941Orientation.signs 113 0xa210a1962196a09661b4a0b491749074a964a653a25353626152653240b1b691b091a97163b074906490b9806370974021306120321074baa3b7b6a76497a296219661b46094a674917490748073906292b19081b6719761b7419041612074bab6a761b460b4b9749174a6b164b1b671b741612074bab6a7b26597b461b460b491a4a974a67464b1b671b74174bab6a7a67487b364b1b671b74174baa051b741612074ba605250b140b16571b741612074ba6175b073605250b1b741703174ba71bab754b073708175ba74ba71baa5b4a1b487b381b3b652a5b154b1b251b051b731) = box19941_23_gram332_run96 :=
  run_from_eq row19941Orientation.signs 32 81 0xa210a1962196a09661b4a0b491749074a964a653a25353626152653240b1b691b091a97163b074906490b9806370974021306120321074baa3b7b6a76497a296219661b46094a674917490748073906292b19081b6719761b7419041612074bab6a761b460b4b9749174a6b164b1b671b741612074bab6a7b26597b461b460b491a4a974a67464b1b671b74174bab6a7a67487b364b1b671b74174baa051b741612074ba605250b140b16571b741612074ba6175b073605250b1b741703174ba71bab754b073708175ba74ba71baa5b4a1b487b381b3b652a5b154b1b251b051b731 box19941_23_gram332_run0_eq (run_from_eq row19941Orientation.signs 32 49 0xa210a1962196a09661b4a0b491749074a964a653a25353626152653240b1b691b091a97163b074906490b9806370974021306120321074baa3b7b6a76497a296219661b46094a674917490748073906292b19081b6719761b7419041612074bab6a761b460b4b9749174a6b164b1b671b741612074bab6a7b26597b461b460b491a4a974a67464b1b671b74174bab6a7a67487b364b1b671b74174baa051b7416120 box19941_23_gram332_run32_eq (run_from_eq row19941Orientation.signs 32 17 0xa210a1962196a09661b4a0b491749074a964a653a25353626152653240b1b691b091a97163b074906490b9806370974021306120321074baa3b7b6a76497a296219661b46094a674917490748073906292b19081b6719761b7419041612074bab6a7 box19941_23_gram332_run64_eq (box19941_23_gram332_run96_eq)))

def box19941_23_gram332 : Tree 12 := .close 113 0xa210a1962196a09661b4a0b491749074a964a653a25353626152653240b1b691b091a97163b074906490b9806370974021306120321074baa3b7b6a76497a296219661b46094a674917490748073906292b19081b6719761b7419041612074bab6a761b460b4b9749174a6b164b1b671b741612074bab6a7b26597b461b460b491a4a974a67464b1b671b74174bab6a7a67487b364b1b671b74174baa051b741612074ba605250b140b16571b741612074ba6175b073605250b1b741703174ba71bab754b073708175ba74ba71baa5b4a1b487b381b3b652a5b154b1b251b051b731
private theorem box19941_23_gram332_checked : box19941_23_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram330_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram332_run (by decide +kernel)

def box19941_23_gram330 : Tree 12 := .split 1 0xa1b4 1 11 (82972851789725) box19941_23_gram331 box19941_23_gram332
private theorem box19941_23_gram330_checked : box19941_23_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram329_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram330_run box19941_23_gram330_left_eq box19941_23_gram330_right_eq box19941_23_gram331_checked box19941_23_gram332_checked

private def box19941_23_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram329_right.bind (run row19941Orientation.signs 10 0xb47174bab7a474b1b7a1b74174bab74174baa1b4))).map Grid.toRows)
private def box19941_23_gram333_run0 : Option (Grid 12) := box19941_23_gram333_run0Rows.map Grid.ofRows
private theorem box19941_23_gram333_run0_eq : (box19941_23_gram329_right.bind (run row19941Orientation.signs 10 0xb47174bab7a474b1b7a1b74174bab74174baa1b4)) = box19941_23_gram333_run0 := by decide +kernel

private theorem box19941_23_gram333_run : box19941_23_gram329_right.bind (run row19941Orientation.signs 10 0xb47174bab7a474b1b7a1b74174bab74174baa1b4) = box19941_23_gram333_run0 :=
  box19941_23_gram333_run0_eq

def box19941_23_gram333 : Tree 12 := .close 10 0xb47174bab7a474b1b7a1b74174bab74174baa1b4
private theorem box19941_23_gram333_checked : box19941_23_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram329_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram333_run (by decide +kernel)

def box19941_23_gram329 : Tree 12 := .split 1 0xb731 4 11 (94359057447178) box19941_23_gram330 box19941_23_gram333
private theorem box19941_23_gram329_checked : box19941_23_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram328_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram329_run box19941_23_gram329_left_eq box19941_23_gram329_right_eq box19941_23_gram330_checked box19941_23_gram333_checked

private def box19941_23_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram328_right.bind (run row19941Orientation.signs 6 0xb2312130321021b5b25353b1))).map Grid.toRows)
private def box19941_23_gram334_run0 : Option (Grid 12) := box19941_23_gram334_run0Rows.map Grid.ofRows
private theorem box19941_23_gram334_run0_eq : (box19941_23_gram328_right.bind (run row19941Orientation.signs 6 0xb2312130321021b5b25353b1)) = box19941_23_gram334_run0 := by decide +kernel

private theorem box19941_23_gram334_run : box19941_23_gram328_right.bind (run row19941Orientation.signs 6 0xb2312130321021b5b25353b1) = box19941_23_gram334_run0 :=
  box19941_23_gram334_run0_eq

def box19941_23_gram334 : Tree 12 := .close 6 0xb2312130321021b5b25353b1
private theorem box19941_23_gram334_checked : box19941_23_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram328_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram334_run (by decide +kernel)

def box19941_23_gram328 : Tree 12 := .split 1 0xb251 3 11 (-94359057447180) box19941_23_gram329 box19941_23_gram334
private theorem box19941_23_gram328_checked : box19941_23_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram327_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram328_run box19941_23_gram328_left_eq box19941_23_gram328_right_eq box19941_23_gram329_checked box19941_23_gram334_checked

private def box19941_23_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram327_right.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_23_gram335_run0 : Option (Grid 12) := box19941_23_gram335_run0Rows.map Grid.ofRows
private theorem box19941_23_gram335_run0_eq : (box19941_23_gram327_right.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_23_gram335_run0 := by decide +kernel

private theorem box19941_23_gram335_run : box19941_23_gram327_right.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_23_gram335_run0 :=
  box19941_23_gram335_run0_eq

private def box19941_23_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram335_run0 0 0 3 11 (-94359057447180) false).map Grid.toRows)
private def box19941_23_gram335_left : Option (Grid 12) := box19941_23_gram335_leftRows.map Grid.ofRows
private theorem box19941_23_gram335_left_eq : splitChild? row19941Orientation.signs box19941_23_gram335_run0 0 0 3 11 (-94359057447180) false = box19941_23_gram335_left := by decide +kernel

private def box19941_23_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram335_run0 0 0 3 11 (-94359057447180) true).map Grid.toRows)
private def box19941_23_gram335_right : Option (Grid 12) := box19941_23_gram335_rightRows.map Grid.ofRows
private theorem box19941_23_gram335_right_eq : splitChild? row19941Orientation.signs box19941_23_gram335_run0 0 0 3 11 (-94359057447180) true = box19941_23_gram335_right := by decide +kernel

private def box19941_23_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram335_left.bind (run row19941Orientation.signs 4 0xb07370b474bab731))).map Grid.toRows)
private def box19941_23_gram336_run0 : Option (Grid 12) := box19941_23_gram336_run0Rows.map Grid.ofRows
private theorem box19941_23_gram336_run0_eq : (box19941_23_gram335_left.bind (run row19941Orientation.signs 4 0xb07370b474bab731)) = box19941_23_gram336_run0 := by decide +kernel

private theorem box19941_23_gram336_run : box19941_23_gram335_left.bind (run row19941Orientation.signs 4 0xb07370b474bab731) = box19941_23_gram336_run0 :=
  box19941_23_gram336_run0_eq

private def box19941_23_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram336_run0 0 0 4 11 (94359057447178) false).map Grid.toRows)
private def box19941_23_gram336_left : Option (Grid 12) := box19941_23_gram336_leftRows.map Grid.ofRows
private theorem box19941_23_gram336_left_eq : splitChild? row19941Orientation.signs box19941_23_gram336_run0 0 0 4 11 (94359057447178) false = box19941_23_gram336_left := by decide +kernel

private def box19941_23_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram336_run0 0 0 4 11 (94359057447178) true).map Grid.toRows)
private def box19941_23_gram336_right : Option (Grid 12) := box19941_23_gram336_rightRows.map Grid.ofRows
private theorem box19941_23_gram336_right_eq : splitChild? row19941Orientation.signs box19941_23_gram336_run0 0 0 4 11 (94359057447178) true = box19941_23_gram336_right := by decide +kernel

private def box19941_23_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram336_left.bind (run row19941Orientation.signs 4 0xb073435170b454b1))).map Grid.toRows)
private def box19941_23_gram337_run0 : Option (Grid 12) := box19941_23_gram337_run0Rows.map Grid.ofRows
private theorem box19941_23_gram337_run0_eq : (box19941_23_gram336_left.bind (run row19941Orientation.signs 4 0xb073435170b454b1)) = box19941_23_gram337_run0 := by decide +kernel

private theorem box19941_23_gram337_run : box19941_23_gram336_left.bind (run row19941Orientation.signs 4 0xb073435170b454b1) = box19941_23_gram337_run0 :=
  box19941_23_gram337_run0_eq

private def box19941_23_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram337_run0 0 0 1 11 (105745263104631) false).map Grid.toRows)
private def box19941_23_gram337_left : Option (Grid 12) := box19941_23_gram337_leftRows.map Grid.ofRows
private theorem box19941_23_gram337_left_eq : splitChild? row19941Orientation.signs box19941_23_gram337_run0 0 0 1 11 (105745263104631) false = box19941_23_gram337_left := by decide +kernel

private def box19941_23_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram337_run0 0 0 1 11 (105745263104631) true).map Grid.toRows)
private def box19941_23_gram337_right : Option (Grid 12) := box19941_23_gram337_rightRows.map Grid.ofRows
private theorem box19941_23_gram337_right_eq : splitChild? row19941Orientation.signs box19941_23_gram337_run0 0 0 1 11 (105745263104631) true = box19941_23_gram337_right := by decide +kernel

private def box19941_23_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram337_left.bind (run row19941Orientation.signs 32 0x74bab74174bab6a761b4a67464b1b671b74174bab6a761b4a67464b1b671b74174bab6a7a67464b1b671b74174bab6a7b74174ba617575b4b74174bab74174bab74174bab74174baa6536532b74140316320612074ba60526532a5b1657143714351b741a341632074ba71baa1b4605254b150b1b251b051b731))).map Grid.toRows)
private def box19941_23_gram338_run0 : Option (Grid 12) := box19941_23_gram338_run0Rows.map Grid.ofRows
private theorem box19941_23_gram338_run0_eq : (box19941_23_gram337_left.bind (run row19941Orientation.signs 32 0x74bab74174bab6a761b4a67464b1b671b74174bab6a761b4a67464b1b671b74174bab6a7a67464b1b671b74174bab6a7b74174ba617575b4b74174bab74174bab74174bab74174baa6536532b74140316320612074ba60526532a5b1657143714351b741a341632074ba71baa1b4605254b150b1b251b051b731)) = box19941_23_gram338_run0 := by decide +kernel

private def box19941_23_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram338_run0.bind (run row19941Orientation.signs 29 0x74bab74174bab6a761b4a67464b1b671b74174bab6a761b4a67464b1b671b74174bab6a7a67464b1b671b74174bab6a7b74174ba617575b4b741))).map Grid.toRows)
private def box19941_23_gram338_run32 : Option (Grid 12) := box19941_23_gram338_run32Rows.map Grid.ofRows
private theorem box19941_23_gram338_run32_eq : (box19941_23_gram338_run0.bind (run row19941Orientation.signs 29 0x74bab74174bab6a761b4a67464b1b671b74174bab6a761b4a67464b1b671b74174bab6a7a67464b1b671b74174bab6a7b74174ba617575b4b741)) = box19941_23_gram338_run32 := by decide +kernel

private theorem box19941_23_gram338_run : box19941_23_gram337_left.bind (run row19941Orientation.signs 61 0x74bab74174bab6a761b4a67464b1b671b74174bab6a761b4a67464b1b671b74174bab6a7a67464b1b671b74174bab6a7b74174ba617575b4b74174bab74174bab74174bab74174baa6536532b74140316320612074ba60526532a5b1657143714351b741a341632074ba71baa1b4605254b150b1b251b051b731) = box19941_23_gram338_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x74bab74174bab6a761b4a67464b1b671b74174bab6a761b4a67464b1b671b74174bab6a7a67464b1b671b74174bab6a7b74174ba617575b4b74174bab74174bab74174bab74174baa6536532b74140316320612074ba60526532a5b1657143714351b741a341632074ba71baa1b4605254b150b1b251b051b731 box19941_23_gram338_run0_eq (box19941_23_gram338_run32_eq)

private def box19941_23_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram338_run32 0 0 3 11 (-105745263104633) false).map Grid.toRows)
private def box19941_23_gram338_left : Option (Grid 12) := box19941_23_gram338_leftRows.map Grid.ofRows
private theorem box19941_23_gram338_left_eq : splitChild? row19941Orientation.signs box19941_23_gram338_run32 0 0 3 11 (-105745263104633) false = box19941_23_gram338_left := by decide +kernel

private def box19941_23_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram338_run32 0 0 3 11 (-105745263104633) true).map Grid.toRows)
private def box19941_23_gram338_right : Option (Grid 12) := box19941_23_gram338_rightRows.map Grid.ofRows
private theorem box19941_23_gram338_right_eq : splitChild? row19941Orientation.signs box19941_23_gram338_run32 0 0 3 11 (-105745263104633) true = box19941_23_gram338_right := by decide +kernel

private def box19941_23_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram338_left.bind (run row19941Orientation.signs 32 0x2041423140314321213043103210409774964296219661b561b4709491749062653264b192b1b69163b0b690b98061809740b26561b46094917490749062653264b163b192b186919081b671976190416180b6a761b460b4b974a674917481738073605264b150b19781b6714031612074bab6a786a761b460b491a4a974a674a8b387b381b370b3b073605264b143b150b1b671b731b031))).map Grid.toRows)
private def box19941_23_gram339_run0 : Option (Grid 12) := box19941_23_gram339_run0Rows.map Grid.ofRows
private theorem box19941_23_gram339_run0_eq : (box19941_23_gram338_left.bind (run row19941Orientation.signs 32 0x2041423140314321213043103210409774964296219661b561b4709491749062653264b192b1b69163b0b690b98061809740b26561b46094917490749062653264b163b192b186919081b671976190416180b6a761b460b4b974a674917481738073605264b150b19781b6714031612074bab6a786a761b460b491a4a974a674a8b387b381b370b3b073605264b143b150b1b671b731b031)) = box19941_23_gram339_run0 := by decide +kernel

private def box19941_23_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram339_run0.bind (run row19941Orientation.signs 32 0x2041423140314321213043103210409774964296219661b561b4709491749062653264b192b1b69163b0b690b98061809740b26561b46094917490749062653264b163b192b186919081b671976190416180b6a761b460b4))).map Grid.toRows)
private def box19941_23_gram339_run32 : Option (Grid 12) := box19941_23_gram339_run32Rows.map Grid.ofRows
private theorem box19941_23_gram339_run32_eq : (box19941_23_gram339_run0.bind (run row19941Orientation.signs 32 0x2041423140314321213043103210409774964296219661b561b4709491749062653264b192b1b69163b0b690b98061809740b26561b46094917490749062653264b163b192b186919081b671976190416180b6a761b460b4)) = box19941_23_gram339_run32 := by decide +kernel

private def box19941_23_gram339_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram339_run32.bind (run row19941Orientation.signs 12 0x2041423140314321213043103210409774964296219661b5))).map Grid.toRows)
private def box19941_23_gram339_run64 : Option (Grid 12) := box19941_23_gram339_run64Rows.map Grid.ofRows
private theorem box19941_23_gram339_run64_eq : (box19941_23_gram339_run32.bind (run row19941Orientation.signs 12 0x2041423140314321213043103210409774964296219661b5)) = box19941_23_gram339_run64 := by decide +kernel

private theorem box19941_23_gram339_run : box19941_23_gram338_left.bind (run row19941Orientation.signs 76 0x2041423140314321213043103210409774964296219661b561b4709491749062653264b192b1b69163b0b690b98061809740b26561b46094917490749062653264b163b192b186919081b671976190416180b6a761b460b4b974a674917481738073605264b150b19781b6714031612074bab6a786a761b460b491a4a974a674a8b387b381b370b3b073605264b143b150b1b671b731b031) = box19941_23_gram339_run64 :=
  run_from_eq row19941Orientation.signs 32 44 0x2041423140314321213043103210409774964296219661b561b4709491749062653264b192b1b69163b0b690b98061809740b26561b46094917490749062653264b163b192b186919081b671976190416180b6a761b460b4b974a674917481738073605264b150b19781b6714031612074bab6a786a761b460b491a4a974a674a8b387b381b370b3b073605264b143b150b1b671b731b031 box19941_23_gram339_run0_eq (run_from_eq row19941Orientation.signs 32 12 0x2041423140314321213043103210409774964296219661b561b4709491749062653264b192b1b69163b0b690b98061809740b26561b46094917490749062653264b163b192b186919081b671976190416180b6a761b460b4 box19941_23_gram339_run32_eq (box19941_23_gram339_run64_eq))

def box19941_23_gram339 : Tree 12 := .close 76 0x2041423140314321213043103210409774964296219661b561b4709491749062653264b192b1b69163b0b690b98061809740b26561b46094917490749062653264b163b192b186919081b671976190416180b6a761b460b4b974a674917481738073605264b150b19781b6714031612074bab6a786a761b460b491a4a974a674a8b387b381b370b3b073605264b143b150b1b671b731b031
private theorem box19941_23_gram339_checked : box19941_23_gram339.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram338_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram339_run (by decide +kernel)

private def box19941_23_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram338_right.bind (run row19941Orientation.signs 32 0xb3a7a365a6b3a563b65353626532b74163b0321074baa3b7b6a721b560b4a674b2535362b632b74164b021306320321074bab6a721b5b253605250b140b1b671b74121306120321074ba21b5b073b253b741))).map Grid.toRows)
private def box19941_23_gram340_run0 : Option (Grid 12) := box19941_23_gram340_run0Rows.map Grid.ofRows
private theorem box19941_23_gram340_run0_eq : (box19941_23_gram338_right.bind (run row19941Orientation.signs 32 0xb3a7a365a6b3a563b65353626532b74163b0321074baa3b7b6a721b560b4a674b2535362b632b74164b021306320321074bab6a721b5b253605250b140b1b671b74121306120321074ba21b5b073b253b741)) = box19941_23_gram340_run0 := by decide +kernel

private def box19941_23_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram340_run0.bind (run row19941Orientation.signs 9 0xb3a7a365a6b3a563b65353626532b74163b0))).map Grid.toRows)
private def box19941_23_gram340_run32 : Option (Grid 12) := box19941_23_gram340_run32Rows.map Grid.ofRows
private theorem box19941_23_gram340_run32_eq : (box19941_23_gram340_run0.bind (run row19941Orientation.signs 9 0xb3a7a365a6b3a563b65353626532b74163b0)) = box19941_23_gram340_run32 := by decide +kernel

private theorem box19941_23_gram340_run : box19941_23_gram338_right.bind (run row19941Orientation.signs 41 0xb3a7a365a6b3a563b65353626532b74163b0321074baa3b7b6a721b560b4a674b2535362b632b74164b021306320321074bab6a721b5b253605250b140b1b671b74121306120321074ba21b5b073b253b741) = box19941_23_gram340_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xb3a7a365a6b3a563b65353626532b74163b0321074baa3b7b6a721b560b4a674b2535362b632b74164b021306320321074bab6a721b5b253605250b140b1b671b74121306120321074ba21b5b073b253b741 box19941_23_gram340_run0_eq (box19941_23_gram340_run32_eq)

def box19941_23_gram340 : Tree 12 := .close 41 0xb3a7a365a6b3a563b65353626532b74163b0321074baa3b7b6a721b560b4a674b2535362b632b74164b021306320321074bab6a721b5b253605250b140b1b671b74121306120321074ba21b5b073b253b741
private theorem box19941_23_gram340_checked : box19941_23_gram340.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram338_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram340_run (by decide +kernel)

def box19941_23_gram338 : Tree 12 := .split 61 0x74bab74174bab6a761b4a67464b1b671b74174bab6a761b4a67464b1b671b74174bab6a7a67464b1b671b74174bab6a7b74174ba617575b4b74174bab74174bab74174bab74174baa6536532b74140316320612074ba60526532a5b1657143714351b741a341632074ba71baa1b4605254b150b1b251b051b731 3 11 (-105745263104633) box19941_23_gram339 box19941_23_gram340
private theorem box19941_23_gram338_checked : box19941_23_gram338.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram337_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram338_run box19941_23_gram338_left_eq box19941_23_gram338_right_eq box19941_23_gram339_checked box19941_23_gram340_checked

private def box19941_23_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram337_right.bind (run row19941Orientation.signs 32 0xb1a6a1b561b561a4a6b3b6a3a563b653a653653263b0b630b6a760b4a653b63265326381b671b341403164b06180b6a786a7a8b381b38073a653b253615360526532a5b143b150b1b03163b8a3b7a1b487b3b671b051b341b731))).map Grid.toRows)
private def box19941_23_gram341_run0 : Option (Grid 12) := box19941_23_gram341_run0Rows.map Grid.ofRows
private theorem box19941_23_gram341_run0_eq : (box19941_23_gram337_right.bind (run row19941Orientation.signs 32 0xb1a6a1b561b561a4a6b3b6a3a563b653a653653263b0b630b6a760b4a653b63265326381b671b341403164b06180b6a786a7a8b381b38073a653b253615360526532a5b143b150b1b03163b8a3b7a1b487b3b671b051b341b731)) = box19941_23_gram341_run0 := by decide +kernel

private def box19941_23_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram341_run0.bind (run row19941Orientation.signs 13 0xb1a6a1b561b561a4a6b3b6a3a563b653a653653263b0b630b6a7))).map Grid.toRows)
private def box19941_23_gram341_run32 : Option (Grid 12) := box19941_23_gram341_run32Rows.map Grid.ofRows
private theorem box19941_23_gram341_run32_eq : (box19941_23_gram341_run0.bind (run row19941Orientation.signs 13 0xb1a6a1b561b561a4a6b3b6a3a563b653a653653263b0b630b6a7)) = box19941_23_gram341_run32 := by decide +kernel

private theorem box19941_23_gram341_run : box19941_23_gram337_right.bind (run row19941Orientation.signs 45 0xb1a6a1b561b561a4a6b3b6a3a563b653a653653263b0b630b6a760b4a653b63265326381b671b341403164b06180b6a786a7a8b381b38073a653b253615360526532a5b143b150b1b03163b8a3b7a1b487b3b671b051b341b731) = box19941_23_gram341_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xb1a6a1b561b561a4a6b3b6a3a563b653a653653263b0b630b6a760b4a653b63265326381b671b341403164b06180b6a786a7a8b381b38073a653b253615360526532a5b143b150b1b03163b8a3b7a1b487b3b671b051b341b731 box19941_23_gram341_run0_eq (box19941_23_gram341_run32_eq)

def box19941_23_gram341 : Tree 12 := .close 45 0xb1a6a1b561b561a4a6b3b6a3a563b653a653653263b0b630b6a760b4a653b63265326381b671b341403164b06180b6a786a7a8b381b38073a653b253615360526532a5b143b150b1b03163b8a3b7a1b487b3b671b051b341b731
private theorem box19941_23_gram341_checked : box19941_23_gram341.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram337_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram341_run (by decide +kernel)

def box19941_23_gram337 : Tree 12 := .split 4 0xb073435170b454b1 1 11 (105745263104631) box19941_23_gram338 box19941_23_gram341
private theorem box19941_23_gram337_checked : box19941_23_gram337.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram336_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram337_run box19941_23_gram337_left_eq box19941_23_gram337_right_eq box19941_23_gram338_checked box19941_23_gram341_checked

private def box19941_23_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram336_right.bind (run row19941Orientation.signs 32 0x9621213061203210219661b460949174906261526052653264b1b691639197619261502121306120321074ba60b993b8b6a764a7219661b4b9749174907490626152653264b192b1b6919761b741904174ba61b963b8b6a764a7b26561b4b974b674a67491746152653264b1b671b74174ba63b8b6a764a7617597b475b491a4a67464b1b671b74174bab6a76175a974a674b073b74174ba71ba75b4a1b470b454b1b741))).map Grid.toRows)
private def box19941_23_gram342_run0 : Option (Grid 12) := box19941_23_gram342_run0Rows.map Grid.ofRows
private theorem box19941_23_gram342_run0_eq : (box19941_23_gram336_right.bind (run row19941Orientation.signs 32 0x9621213061203210219661b460949174906261526052653264b1b691639197619261502121306120321074ba60b993b8b6a764a7219661b4b9749174907490626152653264b192b1b6919761b741904174ba61b963b8b6a764a7b26561b4b974b674a67491746152653264b1b671b74174ba63b8b6a764a7617597b475b491a4a67464b1b671b74174bab6a76175a974a674b073b74174ba71ba75b4a1b470b454b1b741)) = box19941_23_gram342_run0 := by decide +kernel

private def box19941_23_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram342_run0.bind (run row19941Orientation.signs 32 0x9621213061203210219661b460949174906261526052653264b1b691639197619261502121306120321074ba60b993b8b6a764a7219661b4b9749174907490626152653264b192b1b6919761b741904174ba61b963b8b6a764a7b26561b4b974b674a674))).map Grid.toRows)
private def box19941_23_gram342_run32 : Option (Grid 12) := box19941_23_gram342_run32Rows.map Grid.ofRows
private theorem box19941_23_gram342_run32_eq : (box19941_23_gram342_run0.bind (run row19941Orientation.signs 32 0x9621213061203210219661b460949174906261526052653264b1b691639197619261502121306120321074ba60b993b8b6a764a7219661b4b9749174907490626152653264b192b1b6919761b741904174ba61b963b8b6a764a7b26561b4b974b674a674)) = box19941_23_gram342_run32 := by decide +kernel

private def box19941_23_gram342_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram342_run32.bind (run row19941Orientation.signs 18 0x9621213061203210219661b460949174906261526052653264b1b6916391976192615021))).map Grid.toRows)
private def box19941_23_gram342_run64 : Option (Grid 12) := box19941_23_gram342_run64Rows.map Grid.ofRows
private theorem box19941_23_gram342_run64_eq : (box19941_23_gram342_run32.bind (run row19941Orientation.signs 18 0x9621213061203210219661b460949174906261526052653264b1b6916391976192615021)) = box19941_23_gram342_run64 := by decide +kernel

private theorem box19941_23_gram342_run : box19941_23_gram336_right.bind (run row19941Orientation.signs 82 0x9621213061203210219661b460949174906261526052653264b1b691639197619261502121306120321074ba60b993b8b6a764a7219661b4b9749174907490626152653264b192b1b6919761b741904174ba61b963b8b6a764a7b26561b4b974b674a67491746152653264b1b671b74174ba63b8b6a764a7617597b475b491a4a67464b1b671b74174bab6a76175a974a674b073b74174ba71ba75b4a1b470b454b1b741) = box19941_23_gram342_run64 :=
  run_from_eq row19941Orientation.signs 32 50 0x9621213061203210219661b460949174906261526052653264b1b691639197619261502121306120321074ba60b993b8b6a764a7219661b4b9749174907490626152653264b192b1b6919761b741904174ba61b963b8b6a764a7b26561b4b974b674a67491746152653264b1b671b74174ba63b8b6a764a7617597b475b491a4a67464b1b671b74174bab6a76175a974a674b073b74174ba71ba75b4a1b470b454b1b741 box19941_23_gram342_run0_eq (run_from_eq row19941Orientation.signs 32 18 0x9621213061203210219661b460949174906261526052653264b1b691639197619261502121306120321074ba60b993b8b6a764a7219661b4b9749174907490626152653264b192b1b6919761b741904174ba61b963b8b6a764a7b26561b4b974b674a674 box19941_23_gram342_run32_eq (box19941_23_gram342_run64_eq))

def box19941_23_gram342 : Tree 12 := .close 82 0x9621213061203210219661b460949174906261526052653264b1b691639197619261502121306120321074ba60b993b8b6a764a7219661b4b9749174907490626152653264b192b1b6919761b741904174ba61b963b8b6a764a7b26561b4b974b674a67491746152653264b1b671b74174ba63b8b6a764a7617597b475b491a4a67464b1b671b74174bab6a76175a974a674b073b74174ba71ba75b4a1b470b454b1b741
private theorem box19941_23_gram342_checked : box19941_23_gram342.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram336_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram342_run (by decide +kernel)

def box19941_23_gram336 : Tree 12 := .split 4 0xb07370b474bab731 4 11 (94359057447178) box19941_23_gram337 box19941_23_gram342
private theorem box19941_23_gram336_checked : box19941_23_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram335_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram336_run box19941_23_gram336_left_eq box19941_23_gram336_right_eq box19941_23_gram337_checked box19941_23_gram342_checked

private def box19941_23_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram335_right.bind (run row19941Orientation.signs 32 0x2153536221303210215353622130321021b5b25353622130321021b5b2535362321021b5b25353622130321021b5b25365326571213063206120321021b5b253))).map Grid.toRows)
private def box19941_23_gram343_run0 : Option (Grid 12) := box19941_23_gram343_run0Rows.map Grid.ofRows
private theorem box19941_23_gram343_run0_eq : (box19941_23_gram335_right.bind (run row19941Orientation.signs 32 0x2153536221303210215353622130321021b5b25353622130321021b5b2535362321021b5b25353622130321021b5b25365326571213063206120321021b5b253)) = box19941_23_gram343_run0 := by decide +kernel

private theorem box19941_23_gram343_run : box19941_23_gram335_right.bind (run row19941Orientation.signs 32 0x2153536221303210215353622130321021b5b25353622130321021b5b2535362321021b5b25353622130321021b5b25365326571213063206120321021b5b253) = box19941_23_gram343_run0 :=
  box19941_23_gram343_run0_eq

def box19941_23_gram343 : Tree 12 := .close 32 0x2153536221303210215353622130321021b5b25353622130321021b5b2535362321021b5b25353622130321021b5b25365326571213063206120321021b5b253
private theorem box19941_23_gram343_checked : box19941_23_gram343.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram335_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram343_run (by decide +kernel)

def box19941_23_gram335 : Tree 12 := .split 2 0xb251b051 3 11 (-94359057447180) box19941_23_gram336 box19941_23_gram343
private theorem box19941_23_gram335_checked : box19941_23_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram327_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram335_run box19941_23_gram335_left_eq box19941_23_gram335_right_eq box19941_23_gram336_checked box19941_23_gram343_checked

def box19941_23_gram327 : Tree 12 := .split 0 0x0 1 11 (94359057447178) box19941_23_gram328 box19941_23_gram335
theorem box19941_23_gram327_checked : box19941_23_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram271_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram327_run box19941_23_gram327_left_eq box19941_23_gram327_right_eq box19941_23_gram328_checked box19941_23_gram335_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
