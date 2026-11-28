module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_31_gram148_run : box19941_31_gram6_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram6_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram6_right

private def box19941_31_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram6_right 0 0 1 11 (52835198318171) false).map Grid.toRows)
private def box19941_31_gram148_left : Option (Grid 12) := box19941_31_gram148_leftRows.map Grid.ofRows
private theorem box19941_31_gram148_left_eq : splitChild? row19941Orientation.signs box19941_31_gram6_right 0 0 1 11 (52835198318171) false = box19941_31_gram148_left := by decide +kernel

private def box19941_31_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram6_right 0 0 1 11 (52835198318171) true).map Grid.toRows)
private def box19941_31_gram148_right : Option (Grid 12) := box19941_31_gram148_rightRows.map Grid.ofRows
private theorem box19941_31_gram148_right_eq : splitChild? row19941Orientation.signs box19941_31_gram6_right 0 0 1 11 (52835198318171) true = box19941_31_gram148_right := by decide +kernel

private def box19941_31_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram148_left.bind (run row19941Orientation.signs 4 0xa1b4b052b251b731))).map Grid.toRows)
private def box19941_31_gram149_run0 : Option (Grid 12) := box19941_31_gram149_run0Rows.map Grid.ofRows
private theorem box19941_31_gram149_run0_eq : (box19941_31_gram148_left.bind (run row19941Orientation.signs 4 0xa1b4b052b251b731)) = box19941_31_gram149_run0 := by decide +kernel

private theorem box19941_31_gram149_run : box19941_31_gram148_left.bind (run row19941Orientation.signs 4 0xa1b4b052b251b731) = box19941_31_gram149_run0 :=
  box19941_31_gram149_run0_eq

private def box19941_31_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram149_run0 0 0 3 11 (-142471575078896) false).map Grid.toRows)
private def box19941_31_gram149_left : Option (Grid 12) := box19941_31_gram149_leftRows.map Grid.ofRows
private theorem box19941_31_gram149_left_eq : splitChild? row19941Orientation.signs box19941_31_gram149_run0 0 0 3 11 (-142471575078896) false = box19941_31_gram149_left := by decide +kernel

private def box19941_31_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram149_run0 0 0 3 11 (-142471575078896) true).map Grid.toRows)
private def box19941_31_gram149_right : Option (Grid 12) := box19941_31_gram149_rightRows.map Grid.ofRows
private theorem box19941_31_gram149_right_eq : splitChild? row19941Orientation.signs box19941_31_gram149_run0 0 0 3 11 (-142471575078896) true = box19941_31_gram149_right := by decide +kernel

private def box19941_31_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram149_left.bind (run row19941Orientation.signs 12 0xb1a7a1b4b7a474b1b471b74174ba74b1b74174ba71bab731))).map Grid.toRows)
private def box19941_31_gram150_run0 : Option (Grid 12) := box19941_31_gram150_run0Rows.map Grid.ofRows
private theorem box19941_31_gram150_run0_eq : (box19941_31_gram149_left.bind (run row19941Orientation.signs 12 0xb1a7a1b4b7a474b1b471b74174ba74b1b74174ba71bab731)) = box19941_31_gram150_run0 := by decide +kernel

private theorem box19941_31_gram150_run : box19941_31_gram149_left.bind (run row19941Orientation.signs 12 0xb1a7a1b4b7a474b1b471b74174ba74b1b74174ba71bab731) = box19941_31_gram150_run0 :=
  box19941_31_gram150_run0_eq

def box19941_31_gram150 : Tree 12 := .close 12 0xb1a7a1b4b7a474b1b471b74174ba74b1b74174ba71bab731
private theorem box19941_31_gram150_checked : box19941_31_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram149_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram150_run (by decide +kernel)

private theorem box19941_31_gram151_run : box19941_31_gram149_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram149_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram149_right

private def box19941_31_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram149_right 0 0 4 11 (97653386698533) false).map Grid.toRows)
private def box19941_31_gram151_left : Option (Grid 12) := box19941_31_gram151_leftRows.map Grid.ofRows
private theorem box19941_31_gram151_left_eq : splitChild? row19941Orientation.signs box19941_31_gram149_right 0 0 4 11 (97653386698533) false = box19941_31_gram151_left := by decide +kernel

private def box19941_31_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram149_right 0 0 4 11 (97653386698533) true).map Grid.toRows)
private def box19941_31_gram151_right : Option (Grid 12) := box19941_31_gram151_rightRows.map Grid.ofRows
private theorem box19941_31_gram151_right_eq : splitChild? row19941Orientation.signs box19941_31_gram149_right 0 0 4 11 (97653386698533) true = box19941_31_gram151_right := by decide +kernel

private def box19941_31_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram151_left.bind (run row19941Orientation.signs 1 0x91b4))).map Grid.toRows)
private def box19941_31_gram152_run0 : Option (Grid 12) := box19941_31_gram152_run0Rows.map Grid.ofRows
private theorem box19941_31_gram152_run0_eq : (box19941_31_gram151_left.bind (run row19941Orientation.signs 1 0x91b4)) = box19941_31_gram152_run0 := by decide +kernel

private theorem box19941_31_gram152_run : box19941_31_gram151_left.bind (run row19941Orientation.signs 1 0x91b4) = box19941_31_gram152_run0 :=
  box19941_31_gram152_run0_eq

private def box19941_31_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram152_run0 0 0 1 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram152_left : Option (Grid 12) := box19941_31_gram152_leftRows.map Grid.ofRows
private theorem box19941_31_gram152_left_eq : splitChild? row19941Orientation.signs box19941_31_gram152_run0 0 0 1 11 (41630651223080) false = box19941_31_gram152_left := by decide +kernel

private def box19941_31_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram152_run0 0 0 1 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram152_right : Option (Grid 12) := box19941_31_gram152_rightRows.map Grid.ofRows
private theorem box19941_31_gram152_right_eq : splitChild? row19941Orientation.signs box19941_31_gram152_run0 0 0 1 11 (41630651223080) true = box19941_31_gram152_right := by decide +kernel

private def box19941_31_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram152_left.bind (run row19941Orientation.signs 8 0xb67143b042b5a1b4b65240b1b731b031))).map Grid.toRows)
private def box19941_31_gram153_run0 : Option (Grid 12) := box19941_31_gram153_run0Rows.map Grid.ofRows
private theorem box19941_31_gram153_run0_eq : (box19941_31_gram152_left.bind (run row19941Orientation.signs 8 0xb67143b042b5a1b4b65240b1b731b031)) = box19941_31_gram153_run0 := by decide +kernel

private theorem box19941_31_gram153_run : box19941_31_gram152_left.bind (run row19941Orientation.signs 8 0xb67143b042b5a1b4b65240b1b731b031) = box19941_31_gram153_run0 :=
  box19941_31_gram153_run0_eq

private def box19941_31_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram153_run0 0 0 3 11 (-131267027983806) false).map Grid.toRows)
private def box19941_31_gram153_left : Option (Grid 12) := box19941_31_gram153_leftRows.map Grid.ofRows
private theorem box19941_31_gram153_left_eq : splitChild? row19941Orientation.signs box19941_31_gram153_run0 0 0 3 11 (-131267027983806) false = box19941_31_gram153_left := by decide +kernel

private def box19941_31_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram153_run0 0 0 3 11 (-131267027983806) true).map Grid.toRows)
private def box19941_31_gram153_right : Option (Grid 12) := box19941_31_gram153_rightRows.map Grid.ofRows
private theorem box19941_31_gram153_right_eq : splitChild? row19941Orientation.signs box19941_31_gram153_run0 0 0 3 11 (-131267027983806) true = box19941_31_gram153_right := by decide +kernel

private def box19941_31_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram153_left.bind (run row19941Orientation.signs 7 0xb17474b1b7a1b73174ba71bab731))).map Grid.toRows)
private def box19941_31_gram154_run0 : Option (Grid 12) := box19941_31_gram154_run0Rows.map Grid.ofRows
private theorem box19941_31_gram154_run0_eq : (box19941_31_gram153_left.bind (run row19941Orientation.signs 7 0xb17474b1b7a1b73174ba71bab731)) = box19941_31_gram154_run0 := by decide +kernel

private theorem box19941_31_gram154_run : box19941_31_gram153_left.bind (run row19941Orientation.signs 7 0xb17474b1b7a1b73174ba71bab731) = box19941_31_gram154_run0 :=
  box19941_31_gram154_run0_eq

def box19941_31_gram154 : Tree 12 := .close 7 0xb17474b1b7a1b73174ba71bab731
private theorem box19941_31_gram154_checked : box19941_31_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram153_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram154_run (by decide +kernel)

private def box19941_31_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram153_right.bind (run row19941Orientation.signs 7 0x63b142b1b652b251657161b0b031))).map Grid.toRows)
private def box19941_31_gram155_run0 : Option (Grid 12) := box19941_31_gram155_run0Rows.map Grid.ofRows
private theorem box19941_31_gram155_run0_eq : (box19941_31_gram153_right.bind (run row19941Orientation.signs 7 0x63b142b1b652b251657161b0b031)) = box19941_31_gram155_run0 := by decide +kernel

private theorem box19941_31_gram155_run : box19941_31_gram153_right.bind (run row19941Orientation.signs 7 0x63b142b1b652b251657161b0b031) = box19941_31_gram155_run0 :=
  box19941_31_gram155_run0_eq

private def box19941_31_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram155_run0 0 0 4 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram155_left : Option (Grid 12) := box19941_31_gram155_leftRows.map Grid.ofRows
private theorem box19941_31_gram155_left_eq : splitChild? row19941Orientation.signs box19941_31_gram155_run0 0 0 4 11 (86448839603442) false = box19941_31_gram155_left := by decide +kernel

private def box19941_31_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram155_run0 0 0 4 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram155_right : Option (Grid 12) := box19941_31_gram155_rightRows.map Grid.ofRows
private theorem box19941_31_gram155_right_eq : splitChild? row19941Orientation.signs box19941_31_gram155_run0 0 0 4 11 (86448839603442) true = box19941_31_gram155_right := by decide +kernel

private def box19941_31_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram155_left.bind (run row19941Orientation.signs 32 0x31202153536232102153536221303210215353622130321021535362324021304253536242b140b132402130b210b073425321535362653270b1b7a13240a1b4425354b143b142b140b1))).map Grid.toRows)
private def box19941_31_gram156_run0 : Option (Grid 12) := box19941_31_gram156_run0Rows.map Grid.ofRows
private theorem box19941_31_gram156_run0_eq : (box19941_31_gram155_left.bind (run row19941Orientation.signs 32 0x31202153536232102153536221303210215353622130321021535362324021304253536242b140b132402130b210b073425321535362653270b1b7a13240a1b4425354b143b142b140b1)) = box19941_31_gram156_run0 := by decide +kernel

private def box19941_31_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram156_run0.bind (run row19941Orientation.signs 5 0x31202153536232102153))).map Grid.toRows)
private def box19941_31_gram156_run32 : Option (Grid 12) := box19941_31_gram156_run32Rows.map Grid.ofRows
private theorem box19941_31_gram156_run32_eq : (box19941_31_gram156_run0.bind (run row19941Orientation.signs 5 0x31202153536232102153)) = box19941_31_gram156_run32 := by decide +kernel

private theorem box19941_31_gram156_run : box19941_31_gram155_left.bind (run row19941Orientation.signs 37 0x31202153536232102153536221303210215353622130321021535362324021304253536242b140b132402130b210b073425321535362653270b1b7a13240a1b4425354b143b142b140b1) = box19941_31_gram156_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x31202153536232102153536221303210215353622130321021535362324021304253536242b140b132402130b210b073425321535362653270b1b7a13240a1b4425354b143b142b140b1 box19941_31_gram156_run0_eq (box19941_31_gram156_run32_eq)

def box19941_31_gram156 : Tree 12 := .close 37 0x31202153536232102153536221303210215353622130321021535362324021304253536242b140b132402130b210b073425321535362653270b1b7a13240a1b4425354b143b142b140b1
private theorem box19941_31_gram156_checked : box19941_31_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram155_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram156_run (by decide +kernel)

private def box19941_31_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram155_right.bind (run row19941Orientation.signs 25 0x105353625021213032102153536221303210215353622130321021535362324021304253536265323240425354b143b140b1))).map Grid.toRows)
private def box19941_31_gram157_run0 : Option (Grid 12) := box19941_31_gram157_run0Rows.map Grid.ofRows
private theorem box19941_31_gram157_run0_eq : (box19941_31_gram155_right.bind (run row19941Orientation.signs 25 0x105353625021213032102153536221303210215353622130321021535362324021304253536265323240425354b143b140b1)) = box19941_31_gram157_run0 := by decide +kernel

private theorem box19941_31_gram157_run : box19941_31_gram155_right.bind (run row19941Orientation.signs 25 0x105353625021213032102153536221303210215353622130321021535362324021304253536265323240425354b143b140b1) = box19941_31_gram157_run0 :=
  box19941_31_gram157_run0_eq

def box19941_31_gram157 : Tree 12 := .close 25 0x105353625021213032102153536221303210215353622130321021535362324021304253536265323240425354b143b140b1
private theorem box19941_31_gram157_checked : box19941_31_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram155_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram157_run (by decide +kernel)

def box19941_31_gram155 : Tree 12 := .split 7 0x63b142b1b652b251657161b0b031 4 11 (86448839603442) box19941_31_gram156 box19941_31_gram157
private theorem box19941_31_gram155_checked : box19941_31_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram153_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram155_run box19941_31_gram155_left_eq box19941_31_gram155_right_eq box19941_31_gram156_checked box19941_31_gram157_checked

def box19941_31_gram153 : Tree 12 := .split 8 0xb67143b042b5a1b4b65240b1b731b031 3 11 (-131267027983806) box19941_31_gram154 box19941_31_gram155
private theorem box19941_31_gram153_checked : box19941_31_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram152_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram153_run box19941_31_gram153_left_eq box19941_31_gram153_right_eq box19941_31_gram154_checked box19941_31_gram155_checked

private def box19941_31_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram152_right.bind (run row19941Orientation.signs 11 0x4051954174ba71baa1b4b65254b1b671b051b941b731))).map Grid.toRows)
private def box19941_31_gram158_run0 : Option (Grid 12) := box19941_31_gram158_run0Rows.map Grid.ofRows
private theorem box19941_31_gram158_run0_eq : (box19941_31_gram152_right.bind (run row19941Orientation.signs 11 0x4051954174ba71baa1b4b65254b1b671b051b941b731)) = box19941_31_gram158_run0 := by decide +kernel

private theorem box19941_31_gram158_run : box19941_31_gram152_right.bind (run row19941Orientation.signs 11 0x4051954174ba71baa1b4b65254b1b671b051b941b731) = box19941_31_gram158_run0 :=
  box19941_31_gram158_run0_eq

private def box19941_31_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram158_run0 0 0 3 11 (-131267027983806) false).map Grid.toRows)
private def box19941_31_gram158_left : Option (Grid 12) := box19941_31_gram158_leftRows.map Grid.ofRows
private theorem box19941_31_gram158_left_eq : splitChild? row19941Orientation.signs box19941_31_gram158_run0 0 0 3 11 (-131267027983806) false = box19941_31_gram158_left := by decide +kernel

private def box19941_31_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram158_run0 0 0 3 11 (-131267027983806) true).map Grid.toRows)
private def box19941_31_gram158_right : Option (Grid 12) := box19941_31_gram158_rightRows.map Grid.ofRows
private theorem box19941_31_gram158_right_eq : splitChild? row19941Orientation.signs box19941_31_gram158_run0 0 0 3 11 (-131267027983806) true = box19941_31_gram158_right := by decide +kernel

private def box19941_31_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram158_left.bind (run row19941Orientation.signs 7 0xb7a1b741b73174ba71bab1a7b731))).map Grid.toRows)
private def box19941_31_gram159_run0 : Option (Grid 12) := box19941_31_gram159_run0Rows.map Grid.ofRows
private theorem box19941_31_gram159_run0_eq : (box19941_31_gram158_left.bind (run row19941Orientation.signs 7 0xb7a1b741b73174ba71bab1a7b731)) = box19941_31_gram159_run0 := by decide +kernel

private theorem box19941_31_gram159_run : box19941_31_gram158_left.bind (run row19941Orientation.signs 7 0xb7a1b741b73174ba71bab1a7b731) = box19941_31_gram159_run0 :=
  box19941_31_gram159_run0_eq

def box19941_31_gram159 : Tree 12 := .close 7 0xb7a1b741b73174ba71bab1a7b731
private theorem box19941_31_gram159_checked : box19941_31_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram158_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram159_run (by decide +kernel)

private def box19941_31_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram158_right.bind (run row19941Orientation.signs 32 0x5431439093b890b8b987908790b690769765b9749543653275b170b1b7a1635143519541803161b0321093b891879765936571b491a4b974a974957487b3817321536052653274b160b150b1b67161b053103210b675637561759765b073215395436052653275b160b150b1b7a1b67161b0213032106375617575b471b450b4b674957497b387b3b0732153653274b160b1b7a1b671635161b021303210617575b4b7a42153b67175614351534161b07430605243b1b6716571703143b061b093b850b481b370b1b031))).map Grid.toRows)
private def box19941_31_gram160_run0 : Option (Grid 12) := box19941_31_gram160_run0Rows.map Grid.ofRows
private theorem box19941_31_gram160_run0_eq : (box19941_31_gram158_right.bind (run row19941Orientation.signs 32 0x5431439093b890b8b987908790b690769765b9749543653275b170b1b7a1635143519541803161b0321093b891879765936571b491a4b974a974957487b3817321536052653274b160b150b1b67161b053103210b675637561759765b073215395436052653275b160b150b1b7a1b67161b0213032106375617575b471b450b4b674957497b387b3b0732153653274b160b1b7a1b671635161b021303210617575b4b7a42153b67175614351534161b07430605243b1b6716571703143b061b093b850b481b370b1b031)) = box19941_31_gram160_run0 := by decide +kernel

private def box19941_31_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram160_run0.bind (run row19941Orientation.signs 32 0x5431439093b890b8b987908790b690769765b9749543653275b170b1b7a1635143519541803161b0321093b891879765936571b491a4b974a974957487b3817321536052653274b160b150b1b67161b053103210b675637561759765b073215395436052653275b160b150b1b7a1b67161b0213032106375617575b471b450b4b674957497b387b3b073))).map Grid.toRows)
private def box19941_31_gram160_run32 : Option (Grid 12) := box19941_31_gram160_run32Rows.map Grid.ofRows
private theorem box19941_31_gram160_run32_eq : (box19941_31_gram160_run0.bind (run row19941Orientation.signs 32 0x5431439093b890b8b987908790b690769765b9749543653275b170b1b7a1635143519541803161b0321093b891879765936571b491a4b974a974957487b3817321536052653274b160b150b1b67161b053103210b675637561759765b073215395436052653275b160b150b1b7a1b67161b0213032106375617575b471b450b4b674957497b387b3b073)) = box19941_31_gram160_run32 := by decide +kernel

private def box19941_31_gram160_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram160_run32.bind (run row19941Orientation.signs 32 0x5431439093b890b8b987908790b690769765b9749543653275b170b1b7a1635143519541803161b0321093b891879765936571b491a4b974a974957487b3817321536052653274b160b1))).map Grid.toRows)
private def box19941_31_gram160_run64 : Option (Grid 12) := box19941_31_gram160_run64Rows.map Grid.ofRows
private theorem box19941_31_gram160_run64_eq : (box19941_31_gram160_run32.bind (run row19941Orientation.signs 32 0x5431439093b890b8b987908790b690769765b9749543653275b170b1b7a1635143519541803161b0321093b891879765936571b491a4b974a974957487b3817321536052653274b160b1)) = box19941_31_gram160_run64 := by decide +kernel

private def box19941_31_gram160_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram160_run64.bind (run row19941Orientation.signs 5 0x5431439093b890b8b987))).map Grid.toRows)
private def box19941_31_gram160_run96 : Option (Grid 12) := box19941_31_gram160_run96Rows.map Grid.ofRows
private theorem box19941_31_gram160_run96_eq : (box19941_31_gram160_run64.bind (run row19941Orientation.signs 5 0x5431439093b890b8b987)) = box19941_31_gram160_run96 := by decide +kernel

private theorem box19941_31_gram160_run : box19941_31_gram158_right.bind (run row19941Orientation.signs 101 0x5431439093b890b8b987908790b690769765b9749543653275b170b1b7a1635143519541803161b0321093b891879765936571b491a4b974a974957487b3817321536052653274b160b150b1b67161b053103210b675637561759765b073215395436052653275b160b150b1b7a1b67161b0213032106375617575b471b450b4b674957497b387b3b0732153653274b160b1b7a1b671635161b021303210617575b4b7a42153b67175614351534161b07430605243b1b6716571703143b061b093b850b481b370b1b031) = box19941_31_gram160_run96 :=
  run_from_eq row19941Orientation.signs 32 69 0x5431439093b890b8b987908790b690769765b9749543653275b170b1b7a1635143519541803161b0321093b891879765936571b491a4b974a974957487b3817321536052653274b160b150b1b67161b053103210b675637561759765b073215395436052653275b160b150b1b7a1b67161b0213032106375617575b471b450b4b674957497b387b3b0732153653274b160b1b7a1b671635161b021303210617575b4b7a42153b67175614351534161b07430605243b1b6716571703143b061b093b850b481b370b1b031 box19941_31_gram160_run0_eq (run_from_eq row19941Orientation.signs 32 37 0x5431439093b890b8b987908790b690769765b9749543653275b170b1b7a1635143519541803161b0321093b891879765936571b491a4b974a974957487b3817321536052653274b160b150b1b67161b053103210b675637561759765b073215395436052653275b160b150b1b7a1b67161b0213032106375617575b471b450b4b674957497b387b3b073 box19941_31_gram160_run32_eq (run_from_eq row19941Orientation.signs 32 5 0x5431439093b890b8b987908790b690769765b9749543653275b170b1b7a1635143519541803161b0321093b891879765936571b491a4b974a974957487b3817321536052653274b160b1 box19941_31_gram160_run64_eq (box19941_31_gram160_run96_eq)))

def box19941_31_gram160 : Tree 12 := .close 101 0x5431439093b890b8b987908790b690769765b9749543653275b170b1b7a1635143519541803161b0321093b891879765936571b491a4b974a974957487b3817321536052653274b160b150b1b67161b053103210b675637561759765b073215395436052653275b160b150b1b7a1b67161b0213032106375617575b471b450b4b674957497b387b3b0732153653274b160b1b7a1b671635161b021303210617575b4b7a42153b67175614351534161b07430605243b1b6716571703143b061b093b850b481b370b1b031
private theorem box19941_31_gram160_checked : box19941_31_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram158_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram160_run (by decide +kernel)

def box19941_31_gram158 : Tree 12 := .split 11 0x4051954174ba71baa1b4b65254b1b671b051b941b731 3 11 (-131267027983806) box19941_31_gram159 box19941_31_gram160
private theorem box19941_31_gram158_checked : box19941_31_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram152_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram158_run box19941_31_gram158_left_eq box19941_31_gram158_right_eq box19941_31_gram159_checked box19941_31_gram160_checked

def box19941_31_gram152 : Tree 12 := .split 1 0x91b4 1 11 (41630651223080) box19941_31_gram153 box19941_31_gram158
private theorem box19941_31_gram152_checked : box19941_31_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram151_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram152_run box19941_31_gram152_left_eq box19941_31_gram152_right_eq box19941_31_gram153_checked box19941_31_gram158_checked

private def box19941_31_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram151_right.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_31_gram161_run0 : Option (Grid 12) := box19941_31_gram161_run0Rows.map Grid.ofRows
private theorem box19941_31_gram161_run0_eq : (box19941_31_gram151_right.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_31_gram161_run0 := by decide +kernel

private theorem box19941_31_gram161_run : box19941_31_gram151_right.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_31_gram161_run0 :=
  box19941_31_gram161_run0_eq

private def box19941_31_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram161_run0 0 0 1 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram161_left : Option (Grid 12) := box19941_31_gram161_leftRows.map Grid.ofRows
private theorem box19941_31_gram161_left_eq : splitChild? row19941Orientation.signs box19941_31_gram161_run0 0 0 1 11 (41630651223080) false = box19941_31_gram161_left := by decide +kernel

private def box19941_31_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram161_run0 0 0 1 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram161_right : Option (Grid 12) := box19941_31_gram161_rightRows.map Grid.ofRows
private theorem box19941_31_gram161_right_eq : splitChild? row19941Orientation.signs box19941_31_gram161_run0 0 0 1 11 (41630651223080) true = box19941_31_gram161_right := by decide +kernel

private def box19941_31_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram161_left.bind (run row19941Orientation.signs 14 0xa74174ba71baa1b7a17471b374b1b471b74174ba71b474b1b7a1b731))).map Grid.toRows)
private def box19941_31_gram162_run0 : Option (Grid 12) := box19941_31_gram162_run0Rows.map Grid.ofRows
private theorem box19941_31_gram162_run0_eq : (box19941_31_gram161_left.bind (run row19941Orientation.signs 14 0xa74174ba71baa1b7a17471b374b1b471b74174ba71b474b1b7a1b731)) = box19941_31_gram162_run0 := by decide +kernel

private theorem box19941_31_gram162_run : box19941_31_gram161_left.bind (run row19941Orientation.signs 14 0xa74174ba71baa1b7a17471b374b1b471b74174ba71b474b1b7a1b731) = box19941_31_gram162_run0 :=
  box19941_31_gram162_run0_eq

def box19941_31_gram162 : Tree 12 := .close 14 0xa74174ba71baa1b7a17471b374b1b471b74174ba71b474b1b7a1b731
private theorem box19941_31_gram162_checked : box19941_31_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram161_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram162_run (by decide +kernel)

private def box19941_31_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram161_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71bab7a474b1b731))).map Grid.toRows)
private def box19941_31_gram163_run0 : Option (Grid 12) := box19941_31_gram163_run0Rows.map Grid.ofRows
private theorem box19941_31_gram163_run0_eq : (box19941_31_gram161_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71bab7a474b1b731)) = box19941_31_gram163_run0 := by decide +kernel

private theorem box19941_31_gram163_run : box19941_31_gram161_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71bab7a474b1b731) = box19941_31_gram163_run0 :=
  box19941_31_gram163_run0_eq

def box19941_31_gram163 : Tree 12 := .close 7 0xba71b74174ba71bab7a474b1b731
private theorem box19941_31_gram163_checked : box19941_31_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram161_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram163_run (by decide +kernel)

def box19941_31_gram161 : Tree 12 := .split 2 0x74baa1b4 1 11 (41630651223080) box19941_31_gram162 box19941_31_gram163
private theorem box19941_31_gram161_checked : box19941_31_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram151_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram161_run box19941_31_gram161_left_eq box19941_31_gram161_right_eq box19941_31_gram162_checked box19941_31_gram163_checked

def box19941_31_gram151 : Tree 12 := .split 0 0x0 4 11 (97653386698533) box19941_31_gram152 box19941_31_gram161
private theorem box19941_31_gram151_checked : box19941_31_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram149_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram151_run box19941_31_gram151_left_eq box19941_31_gram151_right_eq box19941_31_gram152_checked box19941_31_gram161_checked

def box19941_31_gram149 : Tree 12 := .split 4 0xa1b4b052b251b731 3 11 (-142471575078896) box19941_31_gram150 box19941_31_gram151
private theorem box19941_31_gram149_checked : box19941_31_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram148_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram149_run box19941_31_gram149_left_eq box19941_31_gram149_right_eq box19941_31_gram150_checked box19941_31_gram151_checked

private def box19941_31_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram148_right.bind (run row19941Orientation.signs 3 0x74ba54b1b731))).map Grid.toRows)
private def box19941_31_gram164_run0 : Option (Grid 12) := box19941_31_gram164_run0Rows.map Grid.ofRows
private theorem box19941_31_gram164_run0_eq : (box19941_31_gram148_right.bind (run row19941Orientation.signs 3 0x74ba54b1b731)) = box19941_31_gram164_run0 := by decide +kernel

private theorem box19941_31_gram164_run : box19941_31_gram148_right.bind (run row19941Orientation.signs 3 0x74ba54b1b731) = box19941_31_gram164_run0 :=
  box19941_31_gram164_run0_eq

private def box19941_31_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram164_run0 0 0 3 11 (-142471575078896) false).map Grid.toRows)
private def box19941_31_gram164_left : Option (Grid 12) := box19941_31_gram164_leftRows.map Grid.ofRows
private theorem box19941_31_gram164_left_eq : splitChild? row19941Orientation.signs box19941_31_gram164_run0 0 0 3 11 (-142471575078896) false = box19941_31_gram164_left := by decide +kernel

private def box19941_31_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram164_run0 0 0 3 11 (-142471575078896) true).map Grid.toRows)
private def box19941_31_gram164_right : Option (Grid 12) := box19941_31_gram164_rightRows.map Grid.ofRows
private theorem box19941_31_gram164_right_eq : splitChild? row19941Orientation.signs box19941_31_gram164_run0 0 0 3 11 (-142471575078896) true = box19941_31_gram164_right := by decide +kernel

private def box19941_31_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram164_left.bind (run row19941Orientation.signs 17 0x105353625021213032106375215353626532754121306320321074ba215353b1b731))).map Grid.toRows)
private def box19941_31_gram165_run0 : Option (Grid 12) := box19941_31_gram165_run0Rows.map Grid.ofRows
private theorem box19941_31_gram165_run0_eq : (box19941_31_gram164_left.bind (run row19941Orientation.signs 17 0x105353625021213032106375215353626532754121306320321074ba215353b1b731)) = box19941_31_gram165_run0 := by decide +kernel

private theorem box19941_31_gram165_run : box19941_31_gram164_left.bind (run row19941Orientation.signs 17 0x105353625021213032106375215353626532754121306320321074ba215353b1b731) = box19941_31_gram165_run0 :=
  box19941_31_gram165_run0_eq

def box19941_31_gram165 : Tree 12 := .close 17 0x105353625021213032106375215353626532754121306320321074ba215353b1b731
private theorem box19941_31_gram165_checked : box19941_31_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram164_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram165_run (by decide +kernel)

private theorem box19941_31_gram166_run : box19941_31_gram164_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram164_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram164_right

private def box19941_31_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram164_right 0 0 4 11 (97653386698533) false).map Grid.toRows)
private def box19941_31_gram166_left : Option (Grid 12) := box19941_31_gram166_leftRows.map Grid.ofRows
private theorem box19941_31_gram166_left_eq : splitChild? row19941Orientation.signs box19941_31_gram164_right 0 0 4 11 (97653386698533) false = box19941_31_gram166_left := by decide +kernel

private def box19941_31_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram164_right 0 0 4 11 (97653386698533) true).map Grid.toRows)
private def box19941_31_gram166_right : Option (Grid 12) := box19941_31_gram166_rightRows.map Grid.ofRows
private theorem box19941_31_gram166_right_eq : splitChild? row19941Orientation.signs box19941_31_gram164_right 0 0 4 11 (97653386698533) true = box19941_31_gram166_right := by decide +kernel

private def box19941_31_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram166_left.bind (run row19941Orientation.signs 2 0x71baa1b4))).map Grid.toRows)
private def box19941_31_gram167_run0 : Option (Grid 12) := box19941_31_gram167_run0Rows.map Grid.ofRows
private theorem box19941_31_gram167_run0_eq : (box19941_31_gram166_left.bind (run row19941Orientation.signs 2 0x71baa1b4)) = box19941_31_gram167_run0 := by decide +kernel

private theorem box19941_31_gram167_run : box19941_31_gram166_left.bind (run row19941Orientation.signs 2 0x71baa1b4) = box19941_31_gram167_run0 :=
  box19941_31_gram167_run0_eq

private def box19941_31_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram167_run0 0 0 1 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram167_left : Option (Grid 12) := box19941_31_gram167_leftRows.map Grid.ofRows
private theorem box19941_31_gram167_left_eq : splitChild? row19941Orientation.signs box19941_31_gram167_run0 0 0 1 11 (64039745413261) false = box19941_31_gram167_left := by decide +kernel

private def box19941_31_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram167_run0 0 0 1 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram167_right : Option (Grid 12) := box19941_31_gram167_rightRows.map Grid.ofRows
private theorem box19941_31_gram167_right_eq : splitChild? row19941Orientation.signs box19941_31_gram167_run0 0 0 1 11 (64039745413261) true = box19941_31_gram167_right := by decide +kernel

private def box19941_31_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram167_left.bind (run row19941Orientation.signs 11 0xb7a474b1b7a174bab1a7b74174ba71baa1b474b1b741))).map Grid.toRows)
private def box19941_31_gram168_run0 : Option (Grid 12) := box19941_31_gram168_run0Rows.map Grid.ofRows
private theorem box19941_31_gram168_run0_eq : (box19941_31_gram167_left.bind (run row19941Orientation.signs 11 0xb7a474b1b7a174bab1a7b74174ba71baa1b474b1b741)) = box19941_31_gram168_run0 := by decide +kernel

private theorem box19941_31_gram168_run : box19941_31_gram167_left.bind (run row19941Orientation.signs 11 0xb7a474b1b7a174bab1a7b74174ba71baa1b474b1b741) = box19941_31_gram168_run0 :=
  box19941_31_gram168_run0_eq

def box19941_31_gram168 : Tree 12 := .close 11 0xb7a474b1b7a174bab1a7b74174ba71baa1b474b1b741
private theorem box19941_31_gram168_checked : box19941_31_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram167_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram168_run (by decide +kernel)

private def box19941_31_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram167_right.bind (run row19941Orientation.signs 12 0xba71b74174ba71baa1b4b74174ba74b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_31_gram169_run0 : Option (Grid 12) := box19941_31_gram169_run0Rows.map Grid.ofRows
private theorem box19941_31_gram169_run0_eq : (box19941_31_gram167_right.bind (run row19941Orientation.signs 12 0xba71b74174ba71baa1b4b74174ba74b1b7a1b74174bab731)) = box19941_31_gram169_run0 := by decide +kernel

private theorem box19941_31_gram169_run : box19941_31_gram167_right.bind (run row19941Orientation.signs 12 0xba71b74174ba71baa1b4b74174ba74b1b7a1b74174bab731) = box19941_31_gram169_run0 :=
  box19941_31_gram169_run0_eq

def box19941_31_gram169 : Tree 12 := .close 12 0xba71b74174ba71baa1b4b74174ba74b1b7a1b74174bab731
private theorem box19941_31_gram169_checked : box19941_31_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram167_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram169_run (by decide +kernel)

def box19941_31_gram167 : Tree 12 := .split 2 0x71baa1b4 1 11 (64039745413261) box19941_31_gram168 box19941_31_gram169
private theorem box19941_31_gram167_checked : box19941_31_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram166_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram167_run box19941_31_gram167_left_eq box19941_31_gram167_right_eq box19941_31_gram168_checked box19941_31_gram169_checked

private def box19941_31_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram166_right.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174baa1b4))).map Grid.toRows)
private def box19941_31_gram170_run0 : Option (Grid 12) := box19941_31_gram170_run0Rows.map Grid.ofRows
private theorem box19941_31_gram170_run0_eq : (box19941_31_gram166_right.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174baa1b4)) = box19941_31_gram170_run0 := by decide +kernel

private theorem box19941_31_gram170_run : box19941_31_gram166_right.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174baa1b4) = box19941_31_gram170_run0 :=
  box19941_31_gram170_run0_eq

def box19941_31_gram170 : Tree 12 := .close 6 0xb7a474b1b7a1b74174baa1b4
private theorem box19941_31_gram170_checked : box19941_31_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram166_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram170_run (by decide +kernel)

def box19941_31_gram166 : Tree 12 := .split 0 0x0 4 11 (97653386698533) box19941_31_gram167 box19941_31_gram170
private theorem box19941_31_gram166_checked : box19941_31_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram164_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram166_run box19941_31_gram166_left_eq box19941_31_gram166_right_eq box19941_31_gram167_checked box19941_31_gram170_checked

def box19941_31_gram164 : Tree 12 := .split 3 0x74ba54b1b731 3 11 (-142471575078896) box19941_31_gram165 box19941_31_gram166
private theorem box19941_31_gram164_checked : box19941_31_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram148_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram164_run box19941_31_gram164_left_eq box19941_31_gram164_right_eq box19941_31_gram165_checked box19941_31_gram166_checked

def box19941_31_gram148 : Tree 12 := .split 0 0x0 1 11 (52835198318171) box19941_31_gram149 box19941_31_gram164
theorem box19941_31_gram148_checked : box19941_31_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram6_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram148_run box19941_31_gram148_left_eq box19941_31_gram148_right_eq box19941_31_gram149_checked box19941_31_gram164_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
