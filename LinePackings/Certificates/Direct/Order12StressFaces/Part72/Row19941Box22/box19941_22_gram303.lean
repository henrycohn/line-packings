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
private theorem box19941_22_gram303_run : box19941_22_gram255_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram255_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram255_right

private def box19941_22_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram255_right 0 0 1 11 (93948630028776) false).map Grid.toRows)
private def box19941_22_gram303_left : Option (Grid 12) := box19941_22_gram303_leftRows.map Grid.ofRows
private theorem box19941_22_gram303_left_eq : splitChild? row19941Orientation.signs box19941_22_gram255_right 0 0 1 11 (93948630028776) false = box19941_22_gram303_left := by decide +kernel

private def box19941_22_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram255_right 0 0 1 11 (93948630028776) true).map Grid.toRows)
private def box19941_22_gram303_right : Option (Grid 12) := box19941_22_gram303_rightRows.map Grid.ofRows
private theorem box19941_22_gram303_right_eq : splitChild? row19941Orientation.signs box19941_22_gram255_right 0 0 1 11 (93948630028776) true = box19941_22_gram303_right := by decide +kernel

private def box19941_22_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram303_left.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_22_gram304_run0 : Option (Grid 12) := box19941_22_gram304_run0Rows.map Grid.ofRows
private theorem box19941_22_gram304_run0_eq : (box19941_22_gram303_left.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_22_gram304_run0 := by decide +kernel

private theorem box19941_22_gram304_run : box19941_22_gram303_left.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_22_gram304_run0 :=
  box19941_22_gram304_run0_eq

private def box19941_22_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram304_run0 0 0 4 11 (93948630028776) false).map Grid.toRows)
private def box19941_22_gram304_left : Option (Grid 12) := box19941_22_gram304_leftRows.map Grid.ofRows
private theorem box19941_22_gram304_left_eq : splitChild? row19941Orientation.signs box19941_22_gram304_run0 0 0 4 11 (93948630028776) false = box19941_22_gram304_left := by decide +kernel

private def box19941_22_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram304_run0 0 0 4 11 (93948630028776) true).map Grid.toRows)
private def box19941_22_gram304_right : Option (Grid 12) := box19941_22_gram304_rightRows.map Grid.ofRows
private theorem box19941_22_gram304_right_eq : splitChild? row19941Orientation.signs box19941_22_gram304_run0 0 0 4 11 (93948630028776) true = box19941_22_gram304_right := by decide +kernel

private theorem box19941_22_gram305_run : box19941_22_gram304_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram304_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram304_left

private def box19941_22_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram304_left 0 0 3 11 (-93948630028777) false).map Grid.toRows)
private def box19941_22_gram305_left : Option (Grid 12) := box19941_22_gram305_leftRows.map Grid.ofRows
private theorem box19941_22_gram305_left_eq : splitChild? row19941Orientation.signs box19941_22_gram304_left 0 0 3 11 (-93948630028777) false = box19941_22_gram305_left := by decide +kernel

private def box19941_22_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram304_left 0 0 3 11 (-93948630028777) true).map Grid.toRows)
private def box19941_22_gram305_right : Option (Grid 12) := box19941_22_gram305_rightRows.map Grid.ofRows
private theorem box19941_22_gram305_right_eq : splitChild? row19941Orientation.signs box19941_22_gram304_left 0 0 3 11 (-93948630028777) true = box19941_22_gram305_right := by decide +kernel

private theorem box19941_22_gram306_run : box19941_22_gram305_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram305_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram305_left

private def box19941_22_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram305_left 0 0 1 11 (82539853424829) false).map Grid.toRows)
private def box19941_22_gram306_left : Option (Grid 12) := box19941_22_gram306_leftRows.map Grid.ofRows
private theorem box19941_22_gram306_left_eq : splitChild? row19941Orientation.signs box19941_22_gram305_left 0 0 1 11 (82539853424829) false = box19941_22_gram306_left := by decide +kernel

private def box19941_22_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram305_left 0 0 1 11 (82539853424829) true).map Grid.toRows)
private def box19941_22_gram306_right : Option (Grid 12) := box19941_22_gram306_rightRows.map Grid.ofRows
private theorem box19941_22_gram306_right_eq : splitChild? row19941Orientation.signs box19941_22_gram305_left 0 0 1 11 (82539853424829) true = box19941_22_gram306_right := by decide +kernel

private def box19941_22_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram306_left.bind (run row19941Orientation.signs 20 0xba71b74174bab7a1b74174ba71bab74174bab75475ba74bab75475ba74baa5b174b1a1b454b1b731))).map Grid.toRows)
private def box19941_22_gram307_run0 : Option (Grid 12) := box19941_22_gram307_run0Rows.map Grid.ofRows
private theorem box19941_22_gram307_run0_eq : (box19941_22_gram306_left.bind (run row19941Orientation.signs 20 0xba71b74174bab7a1b74174ba71bab74174bab75475ba74bab75475ba74baa5b174b1a1b454b1b731)) = box19941_22_gram307_run0 := by decide +kernel

private theorem box19941_22_gram307_run : box19941_22_gram306_left.bind (run row19941Orientation.signs 20 0xba71b74174bab7a1b74174ba71bab74174bab75475ba74bab75475ba74baa5b174b1a1b454b1b731) = box19941_22_gram307_run0 :=
  box19941_22_gram307_run0_eq

def box19941_22_gram307 : Tree 12 := .close 20 0xba71b74174bab7a1b74174ba71bab74174bab75475ba74bab75475ba74baa5b174b1a1b454b1b731
private theorem box19941_22_gram307_checked : box19941_22_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram306_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram307_run (by decide +kernel)

private def box19941_22_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram306_right.bind (run row19941Orientation.signs 32 0xa971a96191a0a1907190a940974061202196a096a07661b46094a974b674a67491749074a964906264b192b1b6719761b251b741904121306120321074bab6a721b561b460b4b974a6749174b253b671b74164b0612074bab6a7b26597b460b491a4a974a674b671b74164b074bab6a7a67464b1b7a1b671a051b741612074ba6052653250b140b1b74174ba6175b0736571b741703174ba71ba70b4b75475ba74baa5b4a1b4b65254b1b051b731))).map Grid.toRows)
private def box19941_22_gram308_run0 : Option (Grid 12) := box19941_22_gram308_run0Rows.map Grid.ofRows
private theorem box19941_22_gram308_run0_eq : (box19941_22_gram306_right.bind (run row19941Orientation.signs 32 0xa971a96191a0a1907190a940974061202196a096a07661b46094a974b674a67491749074a964906264b192b1b6719761b251b741904121306120321074bab6a721b561b460b4b974a6749174b253b671b74164b0612074bab6a7b26597b460b491a4a974a674b671b74164b074bab6a7a67464b1b7a1b671a051b741612074ba6052653250b140b1b74174ba6175b0736571b741703174ba71ba70b4b75475ba74baa5b4a1b4b65254b1b051b731)) = box19941_22_gram308_run0 := by decide +kernel

private def box19941_22_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram308_run0.bind (run row19941Orientation.signs 32 0xa971a96191a0a1907190a940974061202196a096a07661b46094a974b674a67491749074a964906264b192b1b6719761b251b741904121306120321074bab6a721b561b460b4b974a6749174b253b671b74164b0612074bab6a7b26597b460b491a4a974a674b671b74164b074ba))).map Grid.toRows)
private def box19941_22_gram308_run32 : Option (Grid 12) := box19941_22_gram308_run32Rows.map Grid.ofRows
private theorem box19941_22_gram308_run32_eq : (box19941_22_gram308_run0.bind (run row19941Orientation.signs 32 0xa971a96191a0a1907190a940974061202196a096a07661b46094a974b674a67491749074a964906264b192b1b6719761b251b741904121306120321074bab6a721b561b460b4b974a6749174b253b671b74164b0612074bab6a7b26597b460b491a4a974a674b671b74164b074ba)) = box19941_22_gram308_run32 := by decide +kernel

private def box19941_22_gram308_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram308_run32.bind (run row19941Orientation.signs 23 0xa971a96191a0a1907190a940974061202196a096a07661b46094a974b674a67491749074a964906264b192b1b671))).map Grid.toRows)
private def box19941_22_gram308_run64 : Option (Grid 12) := box19941_22_gram308_run64Rows.map Grid.ofRows
private theorem box19941_22_gram308_run64_eq : (box19941_22_gram308_run32.bind (run row19941Orientation.signs 23 0xa971a96191a0a1907190a940974061202196a096a07661b46094a974b674a67491749074a964906264b192b1b671)) = box19941_22_gram308_run64 := by decide +kernel

private theorem box19941_22_gram308_run : box19941_22_gram306_right.bind (run row19941Orientation.signs 87 0xa971a96191a0a1907190a940974061202196a096a07661b46094a974b674a67491749074a964906264b192b1b6719761b251b741904121306120321074bab6a721b561b460b4b974a6749174b253b671b74164b0612074bab6a7b26597b460b491a4a974a674b671b74164b074bab6a7a67464b1b7a1b671a051b741612074ba6052653250b140b1b74174ba6175b0736571b741703174ba71ba70b4b75475ba74baa5b4a1b4b65254b1b051b731) = box19941_22_gram308_run64 :=
  run_from_eq row19941Orientation.signs 32 55 0xa971a96191a0a1907190a940974061202196a096a07661b46094a974b674a67491749074a964906264b192b1b6719761b251b741904121306120321074bab6a721b561b460b4b974a6749174b253b671b74164b0612074bab6a7b26597b460b491a4a974a674b671b74164b074bab6a7a67464b1b7a1b671a051b741612074ba6052653250b140b1b74174ba6175b0736571b741703174ba71ba70b4b75475ba74baa5b4a1b4b65254b1b051b731 box19941_22_gram308_run0_eq (run_from_eq row19941Orientation.signs 32 23 0xa971a96191a0a1907190a940974061202196a096a07661b46094a974b674a67491749074a964906264b192b1b6719761b251b741904121306120321074bab6a721b561b460b4b974a6749174b253b671b74164b0612074bab6a7b26597b460b491a4a974a674b671b74164b074ba box19941_22_gram308_run32_eq (box19941_22_gram308_run64_eq))

def box19941_22_gram308 : Tree 12 := .close 87 0xa971a96191a0a1907190a940974061202196a096a07661b46094a974b674a67491749074a964906264b192b1b6719761b251b741904121306120321074bab6a721b561b460b4b974a6749174b253b671b74164b0612074bab6a7b26597b460b491a4a974a674b671b74164b074bab6a7a67464b1b7a1b671a051b741612074ba6052653250b140b1b74174ba6175b0736571b741703174ba71ba70b4b75475ba74baa5b4a1b4b65254b1b051b731
private theorem box19941_22_gram308_checked : box19941_22_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram306_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram308_run (by decide +kernel)

def box19941_22_gram306 : Tree 12 := .split 0 0x0 1 11 (82539853424829) box19941_22_gram307 box19941_22_gram308
private theorem box19941_22_gram306_checked : box19941_22_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram305_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram306_run box19941_22_gram306_left_eq box19941_22_gram306_right_eq box19941_22_gram307_checked box19941_22_gram308_checked

private def box19941_22_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram305_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031))).map Grid.toRows)
private def box19941_22_gram309_run0 : Option (Grid 12) := box19941_22_gram309_run0Rows.map Grid.ofRows
private theorem box19941_22_gram309_run0_eq : (box19941_22_gram305_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031)) = box19941_22_gram309_run0 := by decide +kernel

private theorem box19941_22_gram309_run : box19941_22_gram305_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031) = box19941_22_gram309_run0 :=
  box19941_22_gram309_run0_eq

def box19941_22_gram309 : Tree 12 := .close 10 0x21b0b1302130321021b5b083b25353b1b231b031
private theorem box19941_22_gram309_checked : box19941_22_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram305_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram309_run (by decide +kernel)

def box19941_22_gram305 : Tree 12 := .split 0 0x0 3 11 (-93948630028777) box19941_22_gram306 box19941_22_gram309
private theorem box19941_22_gram305_checked : box19941_22_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram304_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram305_run box19941_22_gram305_left_eq box19941_22_gram305_right_eq box19941_22_gram306_checked box19941_22_gram309_checked

private def box19941_22_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram304_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_22_gram310_run0 : Option (Grid 12) := box19941_22_gram310_run0Rows.map Grid.ofRows
private theorem box19941_22_gram310_run0_eq : (box19941_22_gram304_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_22_gram310_run0 := by decide +kernel

private theorem box19941_22_gram310_run : box19941_22_gram304_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_22_gram310_run0 :=
  box19941_22_gram310_run0_eq

private def box19941_22_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram310_run0 0 0 3 11 (-93948630028777) false).map Grid.toRows)
private def box19941_22_gram310_left : Option (Grid 12) := box19941_22_gram310_leftRows.map Grid.ofRows
private theorem box19941_22_gram310_left_eq : splitChild? row19941Orientation.signs box19941_22_gram310_run0 0 0 3 11 (-93948630028777) false = box19941_22_gram310_left := by decide +kernel

private def box19941_22_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram310_run0 0 0 3 11 (-93948630028777) true).map Grid.toRows)
private def box19941_22_gram310_right : Option (Grid 12) := box19941_22_gram310_rightRows.map Grid.ofRows
private theorem box19941_22_gram310_right_eq : splitChild? row19941Orientation.signs box19941_22_gram310_run0 0 0 3 11 (-93948630028777) true = box19941_22_gram310_right := by decide +kernel

private def box19941_22_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram310_left.bind (run row19941Orientation.signs 11 0x71baa1b7b7a474b1b7a1b74174ba71bab74174bab731))).map Grid.toRows)
private def box19941_22_gram311_run0 : Option (Grid 12) := box19941_22_gram311_run0Rows.map Grid.ofRows
private theorem box19941_22_gram311_run0_eq : (box19941_22_gram310_left.bind (run row19941Orientation.signs 11 0x71baa1b7b7a474b1b7a1b74174ba71bab74174bab731)) = box19941_22_gram311_run0 := by decide +kernel

private theorem box19941_22_gram311_run : box19941_22_gram310_left.bind (run row19941Orientation.signs 11 0x71baa1b7b7a474b1b7a1b74174ba71bab74174bab731) = box19941_22_gram311_run0 :=
  box19941_22_gram311_run0_eq

def box19941_22_gram311 : Tree 12 := .close 11 0x71baa1b7b7a474b1b7a1b74174ba71bab74174bab731
private theorem box19941_22_gram311_checked : box19941_22_gram311.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram310_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram311_run (by decide +kernel)

private def box19941_22_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram310_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031))).map Grid.toRows)
private def box19941_22_gram312_run0 : Option (Grid 12) := box19941_22_gram312_run0Rows.map Grid.ofRows
private theorem box19941_22_gram312_run0_eq : (box19941_22_gram310_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031)) = box19941_22_gram312_run0 := by decide +kernel

private theorem box19941_22_gram312_run : box19941_22_gram310_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031) = box19941_22_gram312_run0 :=
  box19941_22_gram312_run0_eq

def box19941_22_gram312 : Tree 12 := .close 10 0x21b0b1302130321021b5b083b25353b1b231b031
private theorem box19941_22_gram312_checked : box19941_22_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram310_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram312_run (by decide +kernel)

def box19941_22_gram310 : Tree 12 := .split 1 0xa1b4 3 11 (-93948630028777) box19941_22_gram311 box19941_22_gram312
private theorem box19941_22_gram310_checked : box19941_22_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram304_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram310_run box19941_22_gram310_left_eq box19941_22_gram310_right_eq box19941_22_gram311_checked box19941_22_gram312_checked

def box19941_22_gram304 : Tree 12 := .split 2 0xb251b051 4 11 (93948630028776) box19941_22_gram305 box19941_22_gram310
private theorem box19941_22_gram304_checked : box19941_22_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram303_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram304_run box19941_22_gram304_left_eq box19941_22_gram304_right_eq box19941_22_gram305_checked box19941_22_gram310_checked

private def box19941_22_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram303_right.bind (run row19941Orientation.signs 3 0xb251b051b731))).map Grid.toRows)
private def box19941_22_gram313_run0 : Option (Grid 12) := box19941_22_gram313_run0Rows.map Grid.ofRows
private theorem box19941_22_gram313_run0_eq : (box19941_22_gram303_right.bind (run row19941Orientation.signs 3 0xb251b051b731)) = box19941_22_gram313_run0 := by decide +kernel

private theorem box19941_22_gram313_run : box19941_22_gram303_right.bind (run row19941Orientation.signs 3 0xb251b051b731) = box19941_22_gram313_run0 :=
  box19941_22_gram313_run0_eq

private def box19941_22_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram313_run0 0 0 4 11 (93948630028776) false).map Grid.toRows)
private def box19941_22_gram313_left : Option (Grid 12) := box19941_22_gram313_leftRows.map Grid.ofRows
private theorem box19941_22_gram313_left_eq : splitChild? row19941Orientation.signs box19941_22_gram313_run0 0 0 4 11 (93948630028776) false = box19941_22_gram313_left := by decide +kernel

private def box19941_22_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram313_run0 0 0 4 11 (93948630028776) true).map Grid.toRows)
private def box19941_22_gram313_right : Option (Grid 12) := box19941_22_gram313_rightRows.map Grid.ofRows
private theorem box19941_22_gram313_right_eq : splitChild? row19941Orientation.signs box19941_22_gram313_run0 0 0 4 11 (93948630028776) true = box19941_22_gram313_right := by decide +kernel

private def box19941_22_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram313_left.bind (run row19941Orientation.signs 6 0xa3414351a251a5b4a1b454b1))).map Grid.toRows)
private def box19941_22_gram314_run0 : Option (Grid 12) := box19941_22_gram314_run0Rows.map Grid.ofRows
private theorem box19941_22_gram314_run0_eq : (box19941_22_gram313_left.bind (run row19941Orientation.signs 6 0xa3414351a251a5b4a1b454b1)) = box19941_22_gram314_run0 := by decide +kernel

private theorem box19941_22_gram314_run : box19941_22_gram313_left.bind (run row19941Orientation.signs 6 0xa3414351a251a5b4a1b454b1) = box19941_22_gram314_run0 :=
  box19941_22_gram314_run0_eq

private def box19941_22_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram314_run0 0 0 3 11 (-93948630028777) false).map Grid.toRows)
private def box19941_22_gram314_left : Option (Grid 12) := box19941_22_gram314_leftRows.map Grid.ofRows
private theorem box19941_22_gram314_left_eq : splitChild? row19941Orientation.signs box19941_22_gram314_run0 0 0 3 11 (-93948630028777) false = box19941_22_gram314_left := by decide +kernel

private def box19941_22_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram314_run0 0 0 3 11 (-93948630028777) true).map Grid.toRows)
private def box19941_22_gram314_right : Option (Grid 12) := box19941_22_gram314_rightRows.map Grid.ofRows
private theorem box19941_22_gram314_right_eq : splitChild? row19941Orientation.signs box19941_22_gram314_run0 0 0 3 11 (-93948630028777) true = box19941_22_gram314_right := by decide +kernel

private def box19941_22_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram314_left.bind (run row19941Orientation.signs 7 0xb07370b4b073708174ba81b3b731))).map Grid.toRows)
private def box19941_22_gram315_run0 : Option (Grid 12) := box19941_22_gram315_run0Rows.map Grid.ofRows
private theorem box19941_22_gram315_run0_eq : (box19941_22_gram314_left.bind (run row19941Orientation.signs 7 0xb07370b4b073708174ba81b3b731)) = box19941_22_gram315_run0 := by decide +kernel

private theorem box19941_22_gram315_run : box19941_22_gram314_left.bind (run row19941Orientation.signs 7 0xb07370b4b073708174ba81b3b731) = box19941_22_gram315_run0 :=
  box19941_22_gram315_run0_eq

private def box19941_22_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram315_run0 0 0 1 11 (105357406632722) false).map Grid.toRows)
private def box19941_22_gram315_left : Option (Grid 12) := box19941_22_gram315_leftRows.map Grid.ofRows
private theorem box19941_22_gram315_left_eq : splitChild? row19941Orientation.signs box19941_22_gram315_run0 0 0 1 11 (105357406632722) false = box19941_22_gram315_left := by decide +kernel

private def box19941_22_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram315_run0 0 0 1 11 (105357406632722) true).map Grid.toRows)
private def box19941_22_gram315_right : Option (Grid 12) := box19941_22_gram315_rightRows.map Grid.ofRows
private theorem box19941_22_gram315_right_eq : splitChild? row19941Orientation.signs box19941_22_gram315_run0 0 0 1 11 (105357406632722) true = box19941_22_gram315_right := by decide +kernel

private def box19941_22_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram315_left.bind (run row19941Orientation.signs 32 0x74ba637597b475b461b46532b741903174ba9371b74174bab6a7a674917464b1b671b74174bab6a797b491a4a974a674b74174bab74174bab74174bab74174bab74174bab74174bab74140316320612074ba6153605265324351b7416520632074ba605254b150b1b051b741))).map Grid.toRows)
private def box19941_22_gram316_run0 : Option (Grid 12) := box19941_22_gram316_run0Rows.map Grid.ofRows
private theorem box19941_22_gram316_run0_eq : (box19941_22_gram315_left.bind (run row19941Orientation.signs 32 0x74ba637597b475b461b46532b741903174ba9371b74174bab6a7a674917464b1b671b74174bab6a797b491a4a974a674b74174bab74174bab74174bab74174bab74174bab74174bab74140316320612074ba6153605265324351b7416520632074ba605254b150b1b051b741)) = box19941_22_gram316_run0 := by decide +kernel

private def box19941_22_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram316_run0.bind (run row19941Orientation.signs 22 0x74ba637597b475b461b46532b741903174ba9371b74174bab6a7a674917464b1b671b74174bab6a797b491a4))).map Grid.toRows)
private def box19941_22_gram316_run32 : Option (Grid 12) := box19941_22_gram316_run32Rows.map Grid.ofRows
private theorem box19941_22_gram316_run32_eq : (box19941_22_gram316_run0.bind (run row19941Orientation.signs 22 0x74ba637597b475b461b46532b741903174ba9371b74174bab6a7a674917464b1b671b74174bab6a797b491a4)) = box19941_22_gram316_run32 := by decide +kernel

private theorem box19941_22_gram316_run : box19941_22_gram315_left.bind (run row19941Orientation.signs 54 0x74ba637597b475b461b46532b741903174ba9371b74174bab6a7a674917464b1b671b74174bab6a797b491a4a974a674b74174bab74174bab74174bab74174bab74174bab74174bab74140316320612074ba6153605265324351b7416520632074ba605254b150b1b051b741) = box19941_22_gram316_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x74ba637597b475b461b46532b741903174ba9371b74174bab6a7a674917464b1b671b74174bab6a797b491a4a974a674b74174bab74174bab74174bab74174bab74174bab74174bab74140316320612074ba6153605265324351b7416520632074ba605254b150b1b051b741 box19941_22_gram316_run0_eq (box19941_22_gram316_run32_eq)

private def box19941_22_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram316_run32 0 0 4 11 (82539853424829) false).map Grid.toRows)
private def box19941_22_gram316_left : Option (Grid 12) := box19941_22_gram316_leftRows.map Grid.ofRows
private theorem box19941_22_gram316_left_eq : splitChild? row19941Orientation.signs box19941_22_gram316_run32 0 0 4 11 (82539853424829) false = box19941_22_gram316_left := by decide +kernel

private def box19941_22_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram316_run32 0 0 4 11 (82539853424829) true).map Grid.toRows)
private def box19941_22_gram316_right : Option (Grid 12) := box19941_22_gram316_rightRows.map Grid.ofRows
private theorem box19941_22_gram316_right_eq : splitChild? row19941Orientation.signs box19941_22_gram316_run32 0 0 4 11 (82539853424829) true = box19941_22_gram316_right := by decide +kernel

private def box19941_22_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram316_left.bind (run row19941Orientation.signs 32 0xb3a7a365653263b0b6a7a675637575b460b4a6746052653264b150b1b671b7414031612074ba43ba71ba6375a5b475b4a1b460b4b674b073653264b154b1b671b741b341))).map Grid.toRows)
private def box19941_22_gram317_run0 : Option (Grid 12) := box19941_22_gram317_run0Rows.map Grid.ofRows
private theorem box19941_22_gram317_run0_eq : (box19941_22_gram316_left.bind (run row19941Orientation.signs 32 0xb3a7a365653263b0b6a7a675637575b460b4a6746052653264b150b1b671b7414031612074ba43ba71ba6375a5b475b4a1b460b4b674b073653264b154b1b671b741b341)) = box19941_22_gram317_run0 := by decide +kernel

private def box19941_22_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram317_run0.bind (run row19941Orientation.signs 2 0xb3a7a365))).map Grid.toRows)
private def box19941_22_gram317_run32 : Option (Grid 12) := box19941_22_gram317_run32Rows.map Grid.ofRows
private theorem box19941_22_gram317_run32_eq : (box19941_22_gram317_run0.bind (run row19941Orientation.signs 2 0xb3a7a365)) = box19941_22_gram317_run32 := by decide +kernel

private theorem box19941_22_gram317_run : box19941_22_gram316_left.bind (run row19941Orientation.signs 34 0xb3a7a365653263b0b6a7a675637575b460b4a6746052653264b150b1b671b7414031612074ba43ba71ba6375a5b475b4a1b460b4b674b073653264b154b1b671b741b341) = box19941_22_gram317_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0xb3a7a365653263b0b6a7a675637575b460b4a6746052653264b150b1b671b7414031612074ba43ba71ba6375a5b475b4a1b460b4b674b073653264b154b1b671b741b341 box19941_22_gram317_run0_eq (box19941_22_gram317_run32_eq)

def box19941_22_gram317 : Tree 12 := .close 34 0xb3a7a365653263b0b6a7a675637575b460b4a6746052653264b150b1b671b7414031612074ba43ba71ba6375a5b475b4a1b460b4b674b073653264b154b1b671b741b341
private theorem box19941_22_gram317_checked : box19941_22_gram317.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram316_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram317_run (by decide +kernel)

private def box19941_22_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram316_right.bind (run row19941Orientation.signs 32 0xa096a076a67575b46094a97490749062605265329081927197617251a051754170314031612074ba43ba71ba65a76375a5b475b4a1b461b460b4b674a6749174653264b154b1b671b741))).map Grid.toRows)
private def box19941_22_gram318_run0 : Option (Grid 12) := box19941_22_gram318_run0Rows.map Grid.ofRows
private theorem box19941_22_gram318_run0_eq : (box19941_22_gram316_right.bind (run row19941Orientation.signs 32 0xa096a076a67575b46094a97490749062605265329081927197617251a051754170314031612074ba43ba71ba65a76375a5b475b4a1b461b460b4b674a6749174653264b154b1b671b741)) = box19941_22_gram318_run0 := by decide +kernel

private def box19941_22_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram318_run0.bind (run row19941Orientation.signs 5 0xa096a076a67575b46094))).map Grid.toRows)
private def box19941_22_gram318_run32 : Option (Grid 12) := box19941_22_gram318_run32Rows.map Grid.ofRows
private theorem box19941_22_gram318_run32_eq : (box19941_22_gram318_run0.bind (run row19941Orientation.signs 5 0xa096a076a67575b46094)) = box19941_22_gram318_run32 := by decide +kernel

private theorem box19941_22_gram318_run : box19941_22_gram316_right.bind (run row19941Orientation.signs 37 0xa096a076a67575b46094a97490749062605265329081927197617251a051754170314031612074ba43ba71ba65a76375a5b475b4a1b461b460b4b674a6749174653264b154b1b671b741) = box19941_22_gram318_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xa096a076a67575b46094a97490749062605265329081927197617251a051754170314031612074ba43ba71ba65a76375a5b475b4a1b461b460b4b674a6749174653264b154b1b671b741 box19941_22_gram318_run0_eq (box19941_22_gram318_run32_eq)

def box19941_22_gram318 : Tree 12 := .close 37 0xa096a076a67575b46094a97490749062605265329081927197617251a051754170314031612074ba43ba71ba65a76375a5b475b4a1b461b460b4b674a6749174653264b154b1b671b741
private theorem box19941_22_gram318_checked : box19941_22_gram318.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram316_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram318_run (by decide +kernel)

def box19941_22_gram316 : Tree 12 := .split 54 0x74ba637597b475b461b46532b741903174ba9371b74174bab6a7a674917464b1b671b74174bab6a797b491a4a974a674b74174bab74174bab74174bab74174bab74174bab74174bab74140316320612074ba6153605265324351b7416520632074ba605254b150b1b051b741 4 11 (82539853424829) box19941_22_gram317 box19941_22_gram318
private theorem box19941_22_gram316_checked : box19941_22_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram315_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram316_run box19941_22_gram316_left_eq box19941_22_gram316_right_eq box19941_22_gram317_checked box19941_22_gram318_checked

private def box19941_22_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram315_right.bind (run row19941Orientation.signs 32 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b0b630b6a760b4a6746052b63264b150b16381b6716180b6a786a761b487b381b3b0738073a653b253605253b150b16381b671b341a341403164b0618043bab6a786a7a8b387b3b0738073a65360526532a5b150b14351b3416520632074ba87b381b370b3b073605254b1a3b143b150b1b671b051b341b731))).map Grid.toRows)
private def box19941_22_gram319_run0 : Option (Grid 12) := box19941_22_gram319_run0Rows.map Grid.ofRows
private theorem box19941_22_gram319_run0_eq : (box19941_22_gram315_right.bind (run row19941Orientation.signs 32 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b0b630b6a760b4a6746052b63264b150b16381b6716180b6a786a761b487b381b3b0738073a653b253605253b150b16381b671b341a341403164b0618043bab6a786a7a8b387b3b0738073a65360526532a5b150b14351b3416520632074ba87b381b370b3b073605254b1a3b143b150b1b671b051b341b731)) = box19941_22_gram319_run0 := by decide +kernel

private def box19941_22_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram319_run0.bind (run row19941Orientation.signs 32 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b0b630b6a760b4a6746052b63264b150b16381b6716180b6a786a761b487b381b3b0738073a653b253605253b150b16381b671b341a3414031))).map Grid.toRows)
private def box19941_22_gram319_run32 : Option (Grid 12) := box19941_22_gram319_run32Rows.map Grid.ofRows
private theorem box19941_22_gram319_run32_eq : (box19941_22_gram319_run0.bind (run row19941Orientation.signs 32 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b0b630b6a760b4a6746052b63264b150b16381b6716180b6a786a761b487b381b3b0738073a653b253605253b150b16381b671b341a3414031)) = box19941_22_gram319_run32 := by decide +kernel

private def box19941_22_gram319_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram319_run32.bind (run row19941Orientation.signs 7 0xb1a6a1b561b561b4a6b3a563b653))).map Grid.toRows)
private def box19941_22_gram319_run64 : Option (Grid 12) := box19941_22_gram319_run64Rows.map Grid.ofRows
private theorem box19941_22_gram319_run64_eq : (box19941_22_gram319_run32.bind (run row19941Orientation.signs 7 0xb1a6a1b561b561b4a6b3a563b653)) = box19941_22_gram319_run64 := by decide +kernel

private theorem box19941_22_gram319_run : box19941_22_gram315_right.bind (run row19941Orientation.signs 71 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b0b630b6a760b4a6746052b63264b150b16381b6716180b6a786a761b487b381b3b0738073a653b253605253b150b16381b671b341a341403164b0618043bab6a786a7a8b387b3b0738073a65360526532a5b150b14351b3416520632074ba87b381b370b3b073605254b1a3b143b150b1b671b051b341b731) = box19941_22_gram319_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b0b630b6a760b4a6746052b63264b150b16381b6716180b6a786a761b487b381b3b0738073a653b253605253b150b16381b671b341a341403164b0618043bab6a786a7a8b387b3b0738073a65360526532a5b150b14351b3416520632074ba87b381b370b3b073605254b1a3b143b150b1b671b051b341b731 box19941_22_gram319_run0_eq (run_from_eq row19941Orientation.signs 32 7 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b0b630b6a760b4a6746052b63264b150b16381b6716180b6a786a761b487b381b3b0738073a653b253605253b150b16381b671b341a3414031 box19941_22_gram319_run32_eq (box19941_22_gram319_run64_eq))

def box19941_22_gram319 : Tree 12 := .close 71 0xb1a6a1b561b561b4a6b3a563b653a653653264b063b0b630b6a760b4a6746052b63264b150b16381b6716180b6a786a761b487b381b3b0738073a653b253605253b150b16381b671b341a341403164b0618043bab6a786a7a8b387b3b0738073a65360526532a5b150b14351b3416520632074ba87b381b370b3b073605254b1a3b143b150b1b671b051b341b731
private theorem box19941_22_gram319_checked : box19941_22_gram319.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram315_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram319_run (by decide +kernel)

def box19941_22_gram315 : Tree 12 := .split 7 0xb07370b4b073708174ba81b3b731 1 11 (105357406632722) box19941_22_gram316 box19941_22_gram319
private theorem box19941_22_gram315_checked : box19941_22_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram314_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram315_run box19941_22_gram315_left_eq box19941_22_gram315_right_eq box19941_22_gram316_checked box19941_22_gram319_checked

private def box19941_22_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram314_right.bind (run row19941Orientation.signs 32 0xa632a35163b0b62063203210b6a7a276b754a5b3a2b372b3b2537253215353626052a6326032a351b051753150315021213063203210a27621b574a5a5b3a2b372b3a653b2537253536260526532a3417531502121306320321075ba21b5b754a5b3b253536260524351753150212130321074ba21b5b754b2535362653221306320321075ba74ba21b5a5b3b253))).map Grid.toRows)
private def box19941_22_gram320_run0 : Option (Grid 12) := box19941_22_gram320_run0Rows.map Grid.ofRows
private theorem box19941_22_gram320_run0_eq : (box19941_22_gram314_right.bind (run row19941Orientation.signs 32 0xa632a35163b0b62063203210b6a7a276b754a5b3a2b372b3b2537253215353626052a6326032a351b051753150315021213063203210a27621b574a5a5b3a2b372b3a653b2537253536260526532a3417531502121306320321075ba21b5b754a5b3b253536260524351753150212130321074ba21b5b754b2535362653221306320321075ba74ba21b5a5b3b253)) = box19941_22_gram320_run0 := by decide +kernel

private def box19941_22_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram320_run0.bind (run row19941Orientation.signs 32 0xa632a35163b0b62063203210b6a7a276b754a5b3a2b372b3b2537253215353626052a6326032a351b051753150315021213063203210a27621b574a5a5b3a2b372b3a653b2537253536260526532))).map Grid.toRows)
private def box19941_22_gram320_run32 : Option (Grid 12) := box19941_22_gram320_run32Rows.map Grid.ofRows
private theorem box19941_22_gram320_run32_eq : (box19941_22_gram320_run0.bind (run row19941Orientation.signs 32 0xa632a35163b0b62063203210b6a7a276b754a5b3a2b372b3b2537253215353626052a6326032a351b051753150315021213063203210a27621b574a5a5b3a2b372b3a653b2537253536260526532)) = box19941_22_gram320_run32 := by decide +kernel

private def box19941_22_gram320_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram320_run32.bind (run row19941Orientation.signs 7 0xa632a35163b0b62063203210b6a7))).map Grid.toRows)
private def box19941_22_gram320_run64 : Option (Grid 12) := box19941_22_gram320_run64Rows.map Grid.ofRows
private theorem box19941_22_gram320_run64_eq : (box19941_22_gram320_run32.bind (run row19941Orientation.signs 7 0xa632a35163b0b62063203210b6a7)) = box19941_22_gram320_run64 := by decide +kernel

private theorem box19941_22_gram320_run : box19941_22_gram314_right.bind (run row19941Orientation.signs 71 0xa632a35163b0b62063203210b6a7a276b754a5b3a2b372b3b2537253215353626052a6326032a351b051753150315021213063203210a27621b574a5a5b3a2b372b3a653b2537253536260526532a3417531502121306320321075ba21b5b754a5b3b253536260524351753150212130321074ba21b5b754b2535362653221306320321075ba74ba21b5a5b3b253) = box19941_22_gram320_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0xa632a35163b0b62063203210b6a7a276b754a5b3a2b372b3b2537253215353626052a6326032a351b051753150315021213063203210a27621b574a5a5b3a2b372b3a653b2537253536260526532a3417531502121306320321075ba21b5b754a5b3b253536260524351753150212130321074ba21b5b754b2535362653221306320321075ba74ba21b5a5b3b253 box19941_22_gram320_run0_eq (run_from_eq row19941Orientation.signs 32 7 0xa632a35163b0b62063203210b6a7a276b754a5b3a2b372b3b2537253215353626052a6326032a351b051753150315021213063203210a27621b574a5a5b3a2b372b3a653b2537253536260526532 box19941_22_gram320_run32_eq (box19941_22_gram320_run64_eq))

def box19941_22_gram320 : Tree 12 := .close 71 0xa632a35163b0b62063203210b6a7a276b754a5b3a2b372b3b2537253215353626052a6326032a351b051753150315021213063203210a27621b574a5a5b3a2b372b3a653b2537253536260526532a3417531502121306320321075ba21b5b754a5b3b253536260524351753150212130321074ba21b5b754b2535362653221306320321075ba74ba21b5a5b3b253
private theorem box19941_22_gram320_checked : box19941_22_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram314_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram320_run (by decide +kernel)

def box19941_22_gram314 : Tree 12 := .split 6 0xa3414351a251a5b4a1b454b1 3 11 (-93948630028777) box19941_22_gram315 box19941_22_gram320
private theorem box19941_22_gram314_checked : box19941_22_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram313_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram314_run box19941_22_gram314_left_eq box19941_22_gram314_right_eq box19941_22_gram315_checked box19941_22_gram320_checked

private def box19941_22_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram313_right.bind (run row19941Orientation.signs 32 0x964264b142b1b691b291b9619261b25121306120321060b9b6a764a74296219661b460b4b9749174b07490746152653264b192b1b6919761b741903174ba61b963b8b6a764a761b4b974b674a674917490626152653264b1b67193719271b74174ba63b8b6a764a7617597b475b4a6749174b671b74174ba97b491a4a974b74174ba71bab74174ba71ba70b4b74174bab74174bab75474bab75474bab75474baa1b454b1))).map Grid.toRows)
private def box19941_22_gram321_run0 : Option (Grid 12) := box19941_22_gram321_run0Rows.map Grid.ofRows
private theorem box19941_22_gram321_run0_eq : (box19941_22_gram313_right.bind (run row19941Orientation.signs 32 0x964264b142b1b691b291b9619261b25121306120321060b9b6a764a74296219661b460b4b9749174b07490746152653264b192b1b6919761b741903174ba61b963b8b6a764a761b4b974b674a674917490626152653264b1b67193719271b74174ba63b8b6a764a7617597b475b4a6749174b671b74174ba97b491a4a974b74174ba71bab74174ba71ba70b4b74174bab74174bab75474bab75474bab75474baa1b454b1)) = box19941_22_gram321_run0 := by decide +kernel

private def box19941_22_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram321_run0.bind (run row19941Orientation.signs 32 0x964264b142b1b691b291b9619261b25121306120321060b9b6a764a74296219661b460b4b9749174b07490746152653264b192b1b6919761b741903174ba61b963b8b6a764a761b4b974b674a674917490626152653264b1b67193719271b74174ba63b8))).map Grid.toRows)
private def box19941_22_gram321_run32 : Option (Grid 12) := box19941_22_gram321_run32Rows.map Grid.ofRows
private theorem box19941_22_gram321_run32_eq : (box19941_22_gram321_run0.bind (run row19941Orientation.signs 32 0x964264b142b1b691b291b9619261b25121306120321060b9b6a764a74296219661b460b4b9749174b07490746152653264b192b1b6919761b741903174ba61b963b8b6a764a761b4b974b674a674917490626152653264b1b67193719271b74174ba63b8)) = box19941_22_gram321_run32 := by decide +kernel

private def box19941_22_gram321_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram321_run32.bind (run row19941Orientation.signs 18 0x964264b142b1b691b291b9619261b25121306120321060b9b6a764a74296219661b460b4))).map Grid.toRows)
private def box19941_22_gram321_run64 : Option (Grid 12) := box19941_22_gram321_run64Rows.map Grid.ofRows
private theorem box19941_22_gram321_run64_eq : (box19941_22_gram321_run32.bind (run row19941Orientation.signs 18 0x964264b142b1b691b291b9619261b25121306120321060b9b6a764a74296219661b460b4)) = box19941_22_gram321_run64 := by decide +kernel

private theorem box19941_22_gram321_run : box19941_22_gram313_right.bind (run row19941Orientation.signs 82 0x964264b142b1b691b291b9619261b25121306120321060b9b6a764a74296219661b460b4b9749174b07490746152653264b192b1b6919761b741903174ba61b963b8b6a764a761b4b974b674a674917490626152653264b1b67193719271b74174ba63b8b6a764a7617597b475b4a6749174b671b74174ba97b491a4a974b74174ba71bab74174ba71ba70b4b74174bab74174bab75474bab75474bab75474baa1b454b1) = box19941_22_gram321_run64 :=
  run_from_eq row19941Orientation.signs 32 50 0x964264b142b1b691b291b9619261b25121306120321060b9b6a764a74296219661b460b4b9749174b07490746152653264b192b1b6919761b741903174ba61b963b8b6a764a761b4b974b674a674917490626152653264b1b67193719271b74174ba63b8b6a764a7617597b475b4a6749174b671b74174ba97b491a4a974b74174ba71bab74174ba71ba70b4b74174bab74174bab75474bab75474bab75474baa1b454b1 box19941_22_gram321_run0_eq (run_from_eq row19941Orientation.signs 32 18 0x964264b142b1b691b291b9619261b25121306120321060b9b6a764a74296219661b460b4b9749174b07490746152653264b192b1b6919761b741903174ba61b963b8b6a764a761b4b974b674a674917490626152653264b1b67193719271b74174ba63b8 box19941_22_gram321_run32_eq (box19941_22_gram321_run64_eq))

def box19941_22_gram321 : Tree 12 := .close 82 0x964264b142b1b691b291b9619261b25121306120321060b9b6a764a74296219661b460b4b9749174b07490746152653264b192b1b6919761b741903174ba61b963b8b6a764a761b4b974b674a674917490626152653264b1b67193719271b74174ba63b8b6a764a7617597b475b4a6749174b671b74174ba97b491a4a974b74174ba71bab74174ba71ba70b4b74174bab74174bab75474bab75474bab75474baa1b454b1
private theorem box19941_22_gram321_checked : box19941_22_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram313_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram321_run (by decide +kernel)

def box19941_22_gram313 : Tree 12 := .split 3 0xb251b051b731 4 11 (93948630028776) box19941_22_gram314 box19941_22_gram321
private theorem box19941_22_gram313_checked : box19941_22_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram303_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram313_run box19941_22_gram313_left_eq box19941_22_gram313_right_eq box19941_22_gram314_checked box19941_22_gram321_checked

def box19941_22_gram303 : Tree 12 := .split 0 0x0 1 11 (93948630028776) box19941_22_gram304 box19941_22_gram313
theorem box19941_22_gram303_checked : box19941_22_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram255_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram303_run box19941_22_gram303_left_eq box19941_22_gram303_right_eq box19941_22_gram304_checked box19941_22_gram313_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
