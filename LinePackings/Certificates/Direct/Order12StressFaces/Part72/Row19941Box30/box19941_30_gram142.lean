module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_30_gram142_run : box19941_30_gram6_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram6_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram6_right

private def box19941_30_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram6_right 0 0 3 11 (-142149976792584) false).map Grid.toRows)
private def box19941_30_gram142_left : Option (Grid 12) := box19941_30_gram142_leftRows.map Grid.ofRows
private theorem box19941_30_gram142_left_eq : splitChild? row19941Orientation.signs box19941_30_gram6_right 0 0 3 11 (-142149976792584) false = box19941_30_gram142_left := by decide +kernel

private def box19941_30_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram6_right 0 0 3 11 (-142149976792584) true).map Grid.toRows)
private def box19941_30_gram142_right : Option (Grid 12) := box19941_30_gram142_rightRows.map Grid.ofRows
private theorem box19941_30_gram142_right_eq : splitChild? row19941Orientation.signs box19941_30_gram6_right 0 0 3 11 (-142149976792584) true = box19941_30_gram142_right := by decide +kernel

private def box19941_30_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram142_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_30_gram143_run0 : Option (Grid 12) := box19941_30_gram143_run0Rows.map Grid.ofRows
private theorem box19941_30_gram143_run0_eq : (box19941_30_gram142_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_30_gram143_run0 := by decide +kernel

private theorem box19941_30_gram143_run : box19941_30_gram142_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_30_gram143_run0 :=
  box19941_30_gram143_run0_eq

private def box19941_30_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram143_run0 0 0 4 11 (97240534856990) false).map Grid.toRows)
private def box19941_30_gram143_left : Option (Grid 12) := box19941_30_gram143_leftRows.map Grid.ofRows
private theorem box19941_30_gram143_left_eq : splitChild? row19941Orientation.signs box19941_30_gram143_run0 0 0 4 11 (97240534856990) false = box19941_30_gram143_left := by decide +kernel

private def box19941_30_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram143_run0 0 0 4 11 (97240534856990) true).map Grid.toRows)
private def box19941_30_gram143_right : Option (Grid 12) := box19941_30_gram143_rightRows.map Grid.ofRows
private theorem box19941_30_gram143_right_eq : splitChild? row19941Orientation.signs box19941_30_gram143_run0 0 0 4 11 (97240534856990) true = box19941_30_gram143_right := by decide +kernel

private def box19941_30_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram143_left.bind (run row19941Orientation.signs 26 0xb031b1a7a1b471b4b174b47174bab74174bab74174bab1a7b7a1b74174bab74174bab74174bab74174bab74174ba71baa1b4b741))).map Grid.toRows)
private def box19941_30_gram144_run0 : Option (Grid 12) := box19941_30_gram144_run0Rows.map Grid.ofRows
private theorem box19941_30_gram144_run0_eq : (box19941_30_gram143_left.bind (run row19941Orientation.signs 26 0xb031b1a7a1b471b4b174b47174bab74174bab74174bab1a7b7a1b74174bab74174bab74174bab74174bab74174ba71baa1b4b741)) = box19941_30_gram144_run0 := by decide +kernel

private theorem box19941_30_gram144_run : box19941_30_gram143_left.bind (run row19941Orientation.signs 26 0xb031b1a7a1b471b4b174b47174bab74174bab74174bab1a7b7a1b74174bab74174bab74174bab74174bab74174ba71baa1b4b741) = box19941_30_gram144_run0 :=
  box19941_30_gram144_run0_eq

def box19941_30_gram144 : Tree 12 := .close 26 0xb031b1a7a1b471b4b174b47174bab74174bab74174bab1a7b7a1b74174bab74174bab74174bab74174bab74174ba71baa1b4b741
private theorem box19941_30_gram144_checked : box19941_30_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram143_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram144_run (by decide +kernel)

private def box19941_30_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram143_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b471b74174ba71baa1b4))).map Grid.toRows)
private def box19941_30_gram145_run0 : Option (Grid 12) := box19941_30_gram145_run0Rows.map Grid.ofRows
private theorem box19941_30_gram145_run0_eq : (box19941_30_gram143_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b471b74174ba71baa1b4)) = box19941_30_gram145_run0 := by decide +kernel

private theorem box19941_30_gram145_run : box19941_30_gram143_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b471b74174ba71baa1b4) = box19941_30_gram145_run0 :=
  box19941_30_gram145_run0_eq

def box19941_30_gram145 : Tree 12 := .close 8 0xb7a474b1b7a1b471b74174ba71baa1b4
private theorem box19941_30_gram145_checked : box19941_30_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram143_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram145_run (by decide +kernel)

def box19941_30_gram143 : Tree 12 := .split 2 0x74bab731 4 11 (97240534856990) box19941_30_gram144 box19941_30_gram145
private theorem box19941_30_gram143_checked : box19941_30_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram142_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram143_run box19941_30_gram143_left_eq box19941_30_gram143_right_eq box19941_30_gram144_checked box19941_30_gram145_checked

private theorem box19941_30_gram146_run : box19941_30_gram142_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram142_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram142_right

private def box19941_30_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram142_right 0 0 4 11 (97240534856990) false).map Grid.toRows)
private def box19941_30_gram146_left : Option (Grid 12) := box19941_30_gram146_leftRows.map Grid.ofRows
private theorem box19941_30_gram146_left_eq : splitChild? row19941Orientation.signs box19941_30_gram142_right 0 0 4 11 (97240534856990) false = box19941_30_gram146_left := by decide +kernel

private def box19941_30_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram142_right 0 0 4 11 (97240534856990) true).map Grid.toRows)
private def box19941_30_gram146_right : Option (Grid 12) := box19941_30_gram146_rightRows.map Grid.ofRows
private theorem box19941_30_gram146_right_eq : splitChild? row19941Orientation.signs box19941_30_gram142_right 0 0 4 11 (97240534856990) true = box19941_30_gram146_right := by decide +kernel

private theorem box19941_30_gram147_run : box19941_30_gram146_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram146_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram146_left

private def box19941_30_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram146_left 0 0 1 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram147_left : Option (Grid 12) := box19941_30_gram147_leftRows.map Grid.ofRows
private theorem box19941_30_gram147_left_eq : splitChild? row19941Orientation.signs box19941_30_gram146_left 0 0 1 11 (52331092921398) false = box19941_30_gram147_left := by decide +kernel

private def box19941_30_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram146_left 0 0 1 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram147_right : Option (Grid 12) := box19941_30_gram147_rightRows.map Grid.ofRows
private theorem box19941_30_gram147_right_eq : splitChild? row19941Orientation.signs box19941_30_gram146_left 0 0 1 11 (52331092921398) true = box19941_30_gram147_right := by decide +kernel

private def box19941_30_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram147_left.bind (run row19941Orientation.signs 3 0xa1b4b052b251))).map Grid.toRows)
private def box19941_30_gram148_run0 : Option (Grid 12) := box19941_30_gram148_run0Rows.map Grid.ofRows
private theorem box19941_30_gram148_run0_eq : (box19941_30_gram147_left.bind (run row19941Orientation.signs 3 0xa1b4b052b251)) = box19941_30_gram148_run0 := by decide +kernel

private theorem box19941_30_gram148_run : box19941_30_gram147_left.bind (run row19941Orientation.signs 3 0xa1b4b052b251) = box19941_30_gram148_run0 :=
  box19941_30_gram148_run0_eq

private def box19941_30_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram148_run0 0 0 3 11 (-130922616308686) false).map Grid.toRows)
private def box19941_30_gram148_left : Option (Grid 12) := box19941_30_gram148_leftRows.map Grid.ofRows
private theorem box19941_30_gram148_left_eq : splitChild? row19941Orientation.signs box19941_30_gram148_run0 0 0 3 11 (-130922616308686) false = box19941_30_gram148_left := by decide +kernel

private def box19941_30_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram148_run0 0 0 3 11 (-130922616308686) true).map Grid.toRows)
private def box19941_30_gram148_right : Option (Grid 12) := box19941_30_gram148_rightRows.map Grid.ofRows
private theorem box19941_30_gram148_right_eq : splitChild? row19941Orientation.signs box19941_30_gram148_run0 0 0 3 11 (-130922616308686) true = box19941_30_gram148_right := by decide +kernel

private def box19941_30_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram148_left.bind (run row19941Orientation.signs 3 0x74ba71bab731))).map Grid.toRows)
private def box19941_30_gram149_run0 : Option (Grid 12) := box19941_30_gram149_run0Rows.map Grid.ofRows
private theorem box19941_30_gram149_run0_eq : (box19941_30_gram148_left.bind (run row19941Orientation.signs 3 0x74ba71bab731)) = box19941_30_gram149_run0 := by decide +kernel

private theorem box19941_30_gram149_run : box19941_30_gram148_left.bind (run row19941Orientation.signs 3 0x74ba71bab731) = box19941_30_gram149_run0 :=
  box19941_30_gram149_run0_eq

private def box19941_30_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram149_run0 0 0 1 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram149_left : Option (Grid 12) := box19941_30_gram149_leftRows.map Grid.ofRows
private theorem box19941_30_gram149_left_eq : splitChild? row19941Orientation.signs box19941_30_gram149_run0 0 0 1 11 (41103732437500) false = box19941_30_gram149_left := by decide +kernel

private def box19941_30_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram149_run0 0 0 1 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram149_right : Option (Grid 12) := box19941_30_gram149_rightRows.map Grid.ofRows
private theorem box19941_30_gram149_right_eq : splitChild? row19941Orientation.signs box19941_30_gram149_run0 0 0 1 11 (41103732437500) true = box19941_30_gram149_right := by decide +kernel

private def box19941_30_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram149_left.bind (run row19941Orientation.signs 4 0xb47174bab7a1b731))).map Grid.toRows)
private def box19941_30_gram150_run0 : Option (Grid 12) := box19941_30_gram150_run0Rows.map Grid.ofRows
private theorem box19941_30_gram150_run0_eq : (box19941_30_gram149_left.bind (run row19941Orientation.signs 4 0xb47174bab7a1b731)) = box19941_30_gram150_run0 := by decide +kernel

private theorem box19941_30_gram150_run : box19941_30_gram149_left.bind (run row19941Orientation.signs 4 0xb47174bab7a1b731) = box19941_30_gram150_run0 :=
  box19941_30_gram150_run0_eq

def box19941_30_gram150 : Tree 12 := .close 4 0xb47174bab7a1b731
private theorem box19941_30_gram150_checked : box19941_30_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram149_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram150_run (by decide +kernel)

private def box19941_30_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram149_right.bind (run row19941Orientation.signs 5 0x71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_30_gram151_run0 : Option (Grid 12) := box19941_30_gram151_run0Rows.map Grid.ofRows
private theorem box19941_30_gram151_run0_eq : (box19941_30_gram149_right.bind (run row19941Orientation.signs 5 0x71baa1b4b7a474b1b731)) = box19941_30_gram151_run0 := by decide +kernel

private theorem box19941_30_gram151_run : box19941_30_gram149_right.bind (run row19941Orientation.signs 5 0x71baa1b4b7a474b1b731) = box19941_30_gram151_run0 :=
  box19941_30_gram151_run0_eq

def box19941_30_gram151 : Tree 12 := .close 5 0x71baa1b4b7a474b1b731
private theorem box19941_30_gram151_checked : box19941_30_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram149_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram151_run (by decide +kernel)

def box19941_30_gram149 : Tree 12 := .split 3 0x74ba71bab731 1 11 (41103732437500) box19941_30_gram150 box19941_30_gram151
private theorem box19941_30_gram149_checked : box19941_30_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram148_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram149_run box19941_30_gram149_left_eq box19941_30_gram149_right_eq box19941_30_gram150_checked box19941_30_gram151_checked

private theorem box19941_30_gram152_run : box19941_30_gram148_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram148_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram148_right

private def box19941_30_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram148_right 0 0 1 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram152_left : Option (Grid 12) := box19941_30_gram152_leftRows.map Grid.ofRows
private theorem box19941_30_gram152_left_eq : splitChild? row19941Orientation.signs box19941_30_gram148_right 0 0 1 11 (41103732437500) false = box19941_30_gram152_left := by decide +kernel

private def box19941_30_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram148_right 0 0 1 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram152_right : Option (Grid 12) := box19941_30_gram152_rightRows.map Grid.ofRows
private theorem box19941_30_gram152_right_eq : splitChild? row19941Orientation.signs box19941_30_gram148_right 0 0 1 11 (41103732437500) true = box19941_30_gram152_right := by decide +kernel

private def box19941_30_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram152_left.bind (run row19941Orientation.signs 16 0x3240425342b163b143b1657143b061b042b5b65254b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_30_gram153_run0 : Option (Grid 12) := box19941_30_gram153_run0Rows.map Grid.ofRows
private theorem box19941_30_gram153_run0_eq : (box19941_30_gram152_left.bind (run row19941Orientation.signs 16 0x3240425342b163b143b1657143b061b042b5b65254b140b1b671b251b731b031)) = box19941_30_gram153_run0 := by decide +kernel

private theorem box19941_30_gram153_run : box19941_30_gram152_left.bind (run row19941Orientation.signs 16 0x3240425342b163b143b1657143b061b042b5b65254b140b1b671b251b731b031) = box19941_30_gram153_run0 :=
  box19941_30_gram153_run0_eq

private def box19941_30_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram153_run0 0 0 4 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram153_left : Option (Grid 12) := box19941_30_gram153_leftRows.map Grid.ofRows
private theorem box19941_30_gram153_left_eq : splitChild? row19941Orientation.signs box19941_30_gram153_run0 0 0 4 11 (86013174373092) false = box19941_30_gram153_left := by decide +kernel

private def box19941_30_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram153_run0 0 0 4 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram153_right : Option (Grid 12) := box19941_30_gram153_rightRows.map Grid.ofRows
private theorem box19941_30_gram153_right_eq : splitChild? row19941Orientation.signs box19941_30_gram153_run0 0 0 4 11 (86013174373092) true = box19941_30_gram153_right := by decide +kernel

private def box19941_30_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram153_left.bind (run row19941Orientation.signs 32 0x31202153536232102153536221303210215353622130321021535362324021304253536242b140b132402130b210b073425321535362653270b1b7a13240a1b4425343b142b140b1))).map Grid.toRows)
private def box19941_30_gram154_run0 : Option (Grid 12) := box19941_30_gram154_run0Rows.map Grid.ofRows
private theorem box19941_30_gram154_run0_eq : (box19941_30_gram153_left.bind (run row19941Orientation.signs 32 0x31202153536232102153536221303210215353622130321021535362324021304253536242b140b132402130b210b073425321535362653270b1b7a13240a1b4425343b142b140b1)) = box19941_30_gram154_run0 := by decide +kernel

private def box19941_30_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram154_run0.bind (run row19941Orientation.signs 4 0x3120215353623210))).map Grid.toRows)
private def box19941_30_gram154_run32 : Option (Grid 12) := box19941_30_gram154_run32Rows.map Grid.ofRows
private theorem box19941_30_gram154_run32_eq : (box19941_30_gram154_run0.bind (run row19941Orientation.signs 4 0x3120215353623210)) = box19941_30_gram154_run32 := by decide +kernel

private theorem box19941_30_gram154_run : box19941_30_gram153_left.bind (run row19941Orientation.signs 36 0x31202153536232102153536221303210215353622130321021535362324021304253536242b140b132402130b210b073425321535362653270b1b7a13240a1b4425343b142b140b1) = box19941_30_gram154_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x31202153536232102153536221303210215353622130321021535362324021304253536242b140b132402130b210b073425321535362653270b1b7a13240a1b4425343b142b140b1 box19941_30_gram154_run0_eq (box19941_30_gram154_run32_eq)

def box19941_30_gram154 : Tree 12 := .close 36 0x31202153536232102153536221303210215353622130321021535362324021304253536242b140b132402130b210b073425321535362653270b1b7a13240a1b4425343b142b140b1
private theorem box19941_30_gram154_checked : box19941_30_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram153_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram154_run (by decide +kernel)

private def box19941_30_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram153_right.bind (run row19941Orientation.signs 32 0x60526532603263513251503153215021213032106375215353626152653275312130321063752153536265322130321075ba6375215353626532b7a121303210637571b3215353623240213075ba425353626532a5b1b7a13240a1b4425354b143b140b1))).map Grid.toRows)
private def box19941_30_gram155_run0 : Option (Grid 12) := box19941_30_gram155_run0Rows.map Grid.ofRows
private theorem box19941_30_gram155_run0_eq : (box19941_30_gram153_right.bind (run row19941Orientation.signs 32 0x60526532603263513251503153215021213032106375215353626152653275312130321063752153536265322130321075ba6375215353626532b7a121303210637571b3215353623240213075ba425353626532a5b1b7a13240a1b4425354b143b140b1)) = box19941_30_gram155_run0 := by decide +kernel

private def box19941_30_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram155_run0.bind (run row19941Orientation.signs 18 0x605265326032635132515031532150212130321063752153536261526532753121303210))).map Grid.toRows)
private def box19941_30_gram155_run32 : Option (Grid 12) := box19941_30_gram155_run32Rows.map Grid.ofRows
private theorem box19941_30_gram155_run32_eq : (box19941_30_gram155_run0.bind (run row19941Orientation.signs 18 0x605265326032635132515031532150212130321063752153536261526532753121303210)) = box19941_30_gram155_run32 := by decide +kernel

private theorem box19941_30_gram155_run : box19941_30_gram153_right.bind (run row19941Orientation.signs 50 0x60526532603263513251503153215021213032106375215353626152653275312130321063752153536265322130321075ba6375215353626532b7a121303210637571b3215353623240213075ba425353626532a5b1b7a13240a1b4425354b143b140b1) = box19941_30_gram155_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x60526532603263513251503153215021213032106375215353626152653275312130321063752153536265322130321075ba6375215353626532b7a121303210637571b3215353623240213075ba425353626532a5b1b7a13240a1b4425354b143b140b1 box19941_30_gram155_run0_eq (box19941_30_gram155_run32_eq)

def box19941_30_gram155 : Tree 12 := .close 50 0x60526532603263513251503153215021213032106375215353626152653275312130321063752153536265322130321075ba6375215353626532b7a121303210637571b3215353623240213075ba425353626532a5b1b7a13240a1b4425354b143b140b1
private theorem box19941_30_gram155_checked : box19941_30_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram153_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram155_run (by decide +kernel)

def box19941_30_gram153 : Tree 12 := .split 16 0x3240425342b163b143b1657143b061b042b5b65254b140b1b671b251b731b031 4 11 (86013174373092) box19941_30_gram154 box19941_30_gram155
private theorem box19941_30_gram153_checked : box19941_30_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram152_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram153_run box19941_30_gram153_left_eq box19941_30_gram153_right_eq box19941_30_gram154_checked box19941_30_gram155_checked

private def box19941_30_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram152_right.bind (run row19941Orientation.signs 32 0x809690768695609497b395439043653290b195319031b98093b8918790b69076b675867563759765936591a4b974a974957497646052653270b160b143518541b631803184b061b064305310b6756375617581736052653275b174b160b150b140b1b7a1b6716375617575b471b450b487b3b073653274b1b7a1635161b0b7a475a46052743043b1b67165719541703143b061b074ba71baa1b450b481b3b65254b170b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_30_gram156_run0 : Option (Grid 12) := box19941_30_gram156_run0Rows.map Grid.ofRows
private theorem box19941_30_gram156_run0_eq : (box19941_30_gram152_right.bind (run row19941Orientation.signs 32 0x809690768695609497b395439043653290b195319031b98093b8918790b69076b675867563759765936591a4b974a974957497646052653270b160b143518541b631803184b061b064305310b6756375617581736052653275b174b160b150b140b1b7a1b6716375617575b471b450b487b3b073653274b1b7a1635161b0b7a475a46052743043b1b67165719541703143b061b074ba71baa1b450b481b3b65254b170b140b1b671b051b731b031)) = box19941_30_gram156_run0 := by decide +kernel

private def box19941_30_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram156_run0.bind (run row19941Orientation.signs 32 0x809690768695609497b395439043653290b195319031b98093b8918790b69076b675867563759765936591a4b974a974957497646052653270b160b143518541b631803184b061b064305310b6756375617581736052653275b174b160b150b140b1b7a1b6716375617575b471b4))).map Grid.toRows)
private def box19941_30_gram156_run32 : Option (Grid 12) := box19941_30_gram156_run32Rows.map Grid.ofRows
private theorem box19941_30_gram156_run32_eq : (box19941_30_gram156_run0.bind (run row19941Orientation.signs 32 0x809690768695609497b395439043653290b195319031b98093b8918790b69076b675867563759765936591a4b974a974957497646052653270b160b143518541b631803184b061b064305310b6756375617581736052653275b174b160b150b140b1b7a1b6716375617575b471b4)) = box19941_30_gram156_run32 := by decide +kernel

private def box19941_30_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram156_run32.bind (run row19941Orientation.signs 23 0x809690768695609497b395439043653290b195319031b98093b8918790b69076b675867563759765936591a4b974))).map Grid.toRows)
private def box19941_30_gram156_run64 : Option (Grid 12) := box19941_30_gram156_run64Rows.map Grid.ofRows
private theorem box19941_30_gram156_run64_eq : (box19941_30_gram156_run32.bind (run row19941Orientation.signs 23 0x809690768695609497b395439043653290b195319031b98093b8918790b69076b675867563759765936591a4b974)) = box19941_30_gram156_run64 := by decide +kernel

private theorem box19941_30_gram156_run : box19941_30_gram152_right.bind (run row19941Orientation.signs 87 0x809690768695609497b395439043653290b195319031b98093b8918790b69076b675867563759765936591a4b974a974957497646052653270b160b143518541b631803184b061b064305310b6756375617581736052653275b174b160b150b140b1b7a1b6716375617575b471b450b487b3b073653274b1b7a1635161b0b7a475a46052743043b1b67165719541703143b061b074ba71baa1b450b481b3b65254b170b140b1b671b051b731b031) = box19941_30_gram156_run64 :=
  run_from_eq row19941Orientation.signs 32 55 0x809690768695609497b395439043653290b195319031b98093b8918790b69076b675867563759765936591a4b974a974957497646052653270b160b143518541b631803184b061b064305310b6756375617581736052653275b174b160b150b140b1b7a1b6716375617575b471b450b487b3b073653274b1b7a1635161b0b7a475a46052743043b1b67165719541703143b061b074ba71baa1b450b481b3b65254b170b140b1b671b051b731b031 box19941_30_gram156_run0_eq (run_from_eq row19941Orientation.signs 32 23 0x809690768695609497b395439043653290b195319031b98093b8918790b69076b675867563759765936591a4b974a974957497646052653270b160b143518541b631803184b061b064305310b6756375617581736052653275b174b160b150b140b1b7a1b6716375617575b471b4 box19941_30_gram156_run32_eq (box19941_30_gram156_run64_eq))

def box19941_30_gram156 : Tree 12 := .close 87 0x809690768695609497b395439043653290b195319031b98093b8918790b69076b675867563759765936591a4b974a974957497646052653270b160b143518541b631803184b061b064305310b6756375617581736052653275b174b160b150b140b1b7a1b6716375617575b471b450b487b3b073653274b1b7a1635161b0b7a475a46052743043b1b67165719541703143b061b074ba71baa1b450b481b3b65254b170b140b1b671b051b731b031
private theorem box19941_30_gram156_checked : box19941_30_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram152_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram156_run (by decide +kernel)

def box19941_30_gram152 : Tree 12 := .split 0 0x0 1 11 (41103732437500) box19941_30_gram153 box19941_30_gram156
private theorem box19941_30_gram152_checked : box19941_30_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram148_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram152_run box19941_30_gram152_left_eq box19941_30_gram152_right_eq box19941_30_gram153_checked box19941_30_gram156_checked

def box19941_30_gram148 : Tree 12 := .split 3 0xa1b4b052b251 3 11 (-130922616308686) box19941_30_gram149 box19941_30_gram152
private theorem box19941_30_gram148_checked : box19941_30_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram147_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram148_run box19941_30_gram148_left_eq box19941_30_gram148_right_eq box19941_30_gram149_checked box19941_30_gram152_checked

private def box19941_30_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram147_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_30_gram157_run0 : Option (Grid 12) := box19941_30_gram157_run0Rows.map Grid.ofRows
private theorem box19941_30_gram157_run0_eq : (box19941_30_gram147_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_30_gram157_run0 := by decide +kernel

private theorem box19941_30_gram157_run : box19941_30_gram147_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_30_gram157_run0 :=
  box19941_30_gram157_run0_eq

private def box19941_30_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram157_run0 0 0 3 11 (-130922616308686) false).map Grid.toRows)
private def box19941_30_gram157_left : Option (Grid 12) := box19941_30_gram157_leftRows.map Grid.ofRows
private theorem box19941_30_gram157_left_eq : splitChild? row19941Orientation.signs box19941_30_gram157_run0 0 0 3 11 (-130922616308686) false = box19941_30_gram157_left := by decide +kernel

private def box19941_30_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram157_run0 0 0 3 11 (-130922616308686) true).map Grid.toRows)
private def box19941_30_gram157_right : Option (Grid 12) := box19941_30_gram157_rightRows.map Grid.ofRows
private theorem box19941_30_gram157_right_eq : splitChild? row19941Orientation.signs box19941_30_gram157_run0 0 0 3 11 (-130922616308686) true = box19941_30_gram157_right := by decide +kernel

private def box19941_30_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram157_left.bind (run row19941Orientation.signs 15 0xba71b74174ba71bab1a7a1b474b1b471b74174bab7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_30_gram158_run0 : Option (Grid 12) := box19941_30_gram158_run0Rows.map Grid.ofRows
private theorem box19941_30_gram158_run0_eq : (box19941_30_gram157_left.bind (run row19941Orientation.signs 15 0xba71b74174ba71bab1a7a1b474b1b471b74174bab7a1b74174ba71bab731)) = box19941_30_gram158_run0 := by decide +kernel

private theorem box19941_30_gram158_run : box19941_30_gram157_left.bind (run row19941Orientation.signs 15 0xba71b74174ba71bab1a7a1b474b1b471b74174bab7a1b74174ba71bab731) = box19941_30_gram158_run0 :=
  box19941_30_gram158_run0_eq

def box19941_30_gram158 : Tree 12 := .close 15 0xba71b74174ba71bab1a7a1b474b1b471b74174bab7a1b74174ba71bab731
private theorem box19941_30_gram158_checked : box19941_30_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram157_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram158_run (by decide +kernel)

private theorem box19941_30_gram159_run : box19941_30_gram157_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram157_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram157_right

private def box19941_30_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram157_right 0 0 1 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram159_left : Option (Grid 12) := box19941_30_gram159_leftRows.map Grid.ofRows
private theorem box19941_30_gram159_left_eq : splitChild? row19941Orientation.signs box19941_30_gram157_right 0 0 1 11 (63558453405296) false = box19941_30_gram159_left := by decide +kernel

private def box19941_30_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram157_right 0 0 1 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram159_right : Option (Grid 12) := box19941_30_gram159_rightRows.map Grid.ofRows
private theorem box19941_30_gram159_right_eq : splitChild? row19941Orientation.signs box19941_30_gram157_right 0 0 1 11 (63558453405296) true = box19941_30_gram159_right := by decide +kernel

private def box19941_30_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram159_left.bind (run row19941Orientation.signs 7 0xb1a7b74174ba71baa1b474b1b731))).map Grid.toRows)
private def box19941_30_gram160_run0 : Option (Grid 12) := box19941_30_gram160_run0Rows.map Grid.ofRows
private theorem box19941_30_gram160_run0_eq : (box19941_30_gram159_left.bind (run row19941Orientation.signs 7 0xb1a7b74174ba71baa1b474b1b731)) = box19941_30_gram160_run0 := by decide +kernel

private theorem box19941_30_gram160_run : box19941_30_gram159_left.bind (run row19941Orientation.signs 7 0xb1a7b74174ba71baa1b474b1b731) = box19941_30_gram160_run0 :=
  box19941_30_gram160_run0_eq

def box19941_30_gram160 : Tree 12 := .close 7 0xb1a7b74174ba71baa1b474b1b731
private theorem box19941_30_gram160_checked : box19941_30_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram159_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram160_run (by decide +kernel)

private def box19941_30_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram159_right.bind (run row19941Orientation.signs 9 0xba71b74174bab7a1b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_30_gram161_run0 : Option (Grid 12) := box19941_30_gram161_run0Rows.map Grid.ofRows
private theorem box19941_30_gram161_run0_eq : (box19941_30_gram159_right.bind (run row19941Orientation.signs 9 0xba71b74174bab7a1b74174ba71baa1b4b731)) = box19941_30_gram161_run0 := by decide +kernel

private theorem box19941_30_gram161_run : box19941_30_gram159_right.bind (run row19941Orientation.signs 9 0xba71b74174bab7a1b74174ba71baa1b4b731) = box19941_30_gram161_run0 :=
  box19941_30_gram161_run0_eq

def box19941_30_gram161 : Tree 12 := .close 9 0xba71b74174bab7a1b74174ba71baa1b4b731
private theorem box19941_30_gram161_checked : box19941_30_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram159_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram161_run (by decide +kernel)

def box19941_30_gram159 : Tree 12 := .split 0 0x0 1 11 (63558453405296) box19941_30_gram160 box19941_30_gram161
private theorem box19941_30_gram159_checked : box19941_30_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram157_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram159_run box19941_30_gram159_left_eq box19941_30_gram159_right_eq box19941_30_gram160_checked box19941_30_gram161_checked

def box19941_30_gram157 : Tree 12 := .split 1 0xa1b4 3 11 (-130922616308686) box19941_30_gram158 box19941_30_gram159
private theorem box19941_30_gram157_checked : box19941_30_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram147_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram157_run box19941_30_gram157_left_eq box19941_30_gram157_right_eq box19941_30_gram158_checked box19941_30_gram159_checked

def box19941_30_gram147 : Tree 12 := .split 0 0x0 1 11 (52331092921398) box19941_30_gram148 box19941_30_gram157
private theorem box19941_30_gram147_checked : box19941_30_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram146_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram147_run box19941_30_gram147_left_eq box19941_30_gram147_right_eq box19941_30_gram148_checked box19941_30_gram157_checked

private theorem box19941_30_gram162_run : box19941_30_gram146_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram146_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram146_right

private def box19941_30_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram146_right 0 0 1 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram162_left : Option (Grid 12) := box19941_30_gram162_leftRows.map Grid.ofRows
private theorem box19941_30_gram162_left_eq : splitChild? row19941Orientation.signs box19941_30_gram146_right 0 0 1 11 (52331092921398) false = box19941_30_gram162_left := by decide +kernel

private def box19941_30_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram146_right 0 0 1 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram162_right : Option (Grid 12) := box19941_30_gram162_rightRows.map Grid.ofRows
private theorem box19941_30_gram162_right_eq : splitChild? row19941Orientation.signs box19941_30_gram146_right 0 0 1 11 (52331092921398) true = box19941_30_gram162_right := by decide +kernel

private def box19941_30_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram162_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731))).map Grid.toRows)
private def box19941_30_gram163_run0 : Option (Grid 12) := box19941_30_gram163_run0Rows.map Grid.ofRows
private theorem box19941_30_gram163_run0_eq : (box19941_30_gram162_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731)) = box19941_30_gram163_run0 := by decide +kernel

private theorem box19941_30_gram163_run : box19941_30_gram162_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731) = box19941_30_gram163_run0 :=
  box19941_30_gram163_run0_eq

private def box19941_30_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram163_run0 0 0 3 11 (-130922616308686) false).map Grid.toRows)
private def box19941_30_gram163_left : Option (Grid 12) := box19941_30_gram163_leftRows.map Grid.ofRows
private theorem box19941_30_gram163_left_eq : splitChild? row19941Orientation.signs box19941_30_gram163_run0 0 0 3 11 (-130922616308686) false = box19941_30_gram163_left := by decide +kernel

private def box19941_30_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram163_run0 0 0 3 11 (-130922616308686) true).map Grid.toRows)
private def box19941_30_gram163_right : Option (Grid 12) := box19941_30_gram163_rightRows.map Grid.ofRows
private theorem box19941_30_gram163_right_eq : splitChild? row19941Orientation.signs box19941_30_gram163_run0 0 0 3 11 (-130922616308686) true = box19941_30_gram163_right := by decide +kernel

private def box19941_30_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram163_left.bind (run row19941Orientation.signs 7 0xb47174ba71bab1a7b7a474b1b731))).map Grid.toRows)
private def box19941_30_gram164_run0 : Option (Grid 12) := box19941_30_gram164_run0Rows.map Grid.ofRows
private theorem box19941_30_gram164_run0_eq : (box19941_30_gram163_left.bind (run row19941Orientation.signs 7 0xb47174ba71bab1a7b7a474b1b731)) = box19941_30_gram164_run0 := by decide +kernel

private theorem box19941_30_gram164_run : box19941_30_gram163_left.bind (run row19941Orientation.signs 7 0xb47174ba71bab1a7b7a474b1b731) = box19941_30_gram164_run0 :=
  box19941_30_gram164_run0_eq

def box19941_30_gram164 : Tree 12 := .close 7 0xb47174ba71bab1a7b7a474b1b731
private theorem box19941_30_gram164_checked : box19941_30_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram163_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram164_run (by decide +kernel)

private theorem box19941_30_gram165_run : box19941_30_gram163_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram163_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram163_right

private def box19941_30_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram163_right 0 0 4 11 (108467895340888) false).map Grid.toRows)
private def box19941_30_gram165_left : Option (Grid 12) := box19941_30_gram165_leftRows.map Grid.ofRows
private theorem box19941_30_gram165_left_eq : splitChild? row19941Orientation.signs box19941_30_gram163_right 0 0 4 11 (108467895340888) false = box19941_30_gram165_left := by decide +kernel

private def box19941_30_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram163_right 0 0 4 11 (108467895340888) true).map Grid.toRows)
private def box19941_30_gram165_right : Option (Grid 12) := box19941_30_gram165_rightRows.map Grid.ofRows
private theorem box19941_30_gram165_right_eq : splitChild? row19941Orientation.signs box19941_30_gram163_right 0 0 4 11 (108467895340888) true = box19941_30_gram165_right := by decide +kernel

private def box19941_30_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram165_left.bind (run row19941Orientation.signs 21 0xb12021b5b173b07370b1b371b741b731b03174ba71b3b173b073b7a1b731a1b471b3b173b7a171baa1b4))).map Grid.toRows)
private def box19941_30_gram166_run0 : Option (Grid 12) := box19941_30_gram166_run0Rows.map Grid.ofRows
private theorem box19941_30_gram166_run0_eq : (box19941_30_gram165_left.bind (run row19941Orientation.signs 21 0xb12021b5b173b07370b1b371b741b731b03174ba71b3b173b073b7a1b731a1b471b3b173b7a171baa1b4)) = box19941_30_gram166_run0 := by decide +kernel

private theorem box19941_30_gram166_run : box19941_30_gram165_left.bind (run row19941Orientation.signs 21 0xb12021b5b173b07370b1b371b741b731b03174ba71b3b173b073b7a1b731a1b471b3b173b7a171baa1b4) = box19941_30_gram166_run0 :=
  box19941_30_gram166_run0_eq

def box19941_30_gram166 : Tree 12 := .close 21 0xb12021b5b173b07370b1b371b741b731b03174ba71b3b173b073b7a1b731a1b471b3b173b7a171baa1b4
private theorem box19941_30_gram166_checked : box19941_30_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram165_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram166_run (by decide +kernel)

private def box19941_30_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram165_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4))).map Grid.toRows)
private def box19941_30_gram167_run0 : Option (Grid 12) := box19941_30_gram167_run0Rows.map Grid.ofRows
private theorem box19941_30_gram167_run0_eq : (box19941_30_gram165_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4)) = box19941_30_gram167_run0 := by decide +kernel

private theorem box19941_30_gram167_run : box19941_30_gram165_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4) = box19941_30_gram167_run0 :=
  box19941_30_gram167_run0_eq

def box19941_30_gram167 : Tree 12 := .close 4 0xb7a1b74174baa1b4
private theorem box19941_30_gram167_checked : box19941_30_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram165_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram167_run (by decide +kernel)

def box19941_30_gram165 : Tree 12 := .split 0 0x0 4 11 (108467895340888) box19941_30_gram166 box19941_30_gram167
private theorem box19941_30_gram165_checked : box19941_30_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram163_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram165_run box19941_30_gram165_left_eq box19941_30_gram165_right_eq box19941_30_gram166_checked box19941_30_gram167_checked

def box19941_30_gram163 : Tree 12 := .split 3 0x74baa1b4b731 3 11 (-130922616308686) box19941_30_gram164 box19941_30_gram165
private theorem box19941_30_gram163_checked : box19941_30_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram162_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram163_run box19941_30_gram163_left_eq box19941_30_gram163_right_eq box19941_30_gram164_checked box19941_30_gram165_checked

private def box19941_30_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram162_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731))).map Grid.toRows)
private def box19941_30_gram168_run0 : Option (Grid 12) := box19941_30_gram168_run0Rows.map Grid.ofRows
private theorem box19941_30_gram168_run0_eq : (box19941_30_gram162_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731)) = box19941_30_gram168_run0 := by decide +kernel

private theorem box19941_30_gram168_run : box19941_30_gram162_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731) = box19941_30_gram168_run0 :=
  box19941_30_gram168_run0_eq

def box19941_30_gram168 : Tree 12 := .close 7 0xb7a474b1b7a1b74174baa1b4b731
private theorem box19941_30_gram168_checked : box19941_30_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram162_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram168_run (by decide +kernel)

def box19941_30_gram162 : Tree 12 := .split 0 0x0 1 11 (52331092921398) box19941_30_gram163 box19941_30_gram168
private theorem box19941_30_gram162_checked : box19941_30_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram146_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram162_run box19941_30_gram162_left_eq box19941_30_gram162_right_eq box19941_30_gram163_checked box19941_30_gram168_checked

def box19941_30_gram146 : Tree 12 := .split 0 0x0 4 11 (97240534856990) box19941_30_gram147 box19941_30_gram162
private theorem box19941_30_gram146_checked : box19941_30_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram142_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram146_run box19941_30_gram146_left_eq box19941_30_gram146_right_eq box19941_30_gram147_checked box19941_30_gram162_checked

def box19941_30_gram142 : Tree 12 := .split 0 0x0 3 11 (-142149976792584) box19941_30_gram143 box19941_30_gram146
theorem box19941_30_gram142_checked : box19941_30_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram6_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram142_run box19941_30_gram142_left_eq box19941_30_gram142_right_eq box19941_30_gram143_checked box19941_30_gram146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
