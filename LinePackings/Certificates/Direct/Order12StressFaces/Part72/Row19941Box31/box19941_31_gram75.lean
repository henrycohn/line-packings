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
private def box19941_31_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram74_left.bind (run row19941Orientation.signs 5 0xb652b671b251b051b731))).map Grid.toRows)
private def box19941_31_gram75_run0 : Option (Grid 12) := box19941_31_gram75_run0Rows.map Grid.ofRows
private theorem box19941_31_gram75_run0_eq : (box19941_31_gram74_left.bind (run row19941Orientation.signs 5 0xb652b671b251b051b731)) = box19941_31_gram75_run0 := by decide +kernel

private theorem box19941_31_gram75_run : box19941_31_gram74_left.bind (run row19941Orientation.signs 5 0xb652b671b251b051b731) = box19941_31_gram75_run0 :=
  box19941_31_gram75_run0_eq

private def box19941_31_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram75_run0 0 0 3 11 (-131267027983806) false).map Grid.toRows)
private def box19941_31_gram75_left : Option (Grid 12) := box19941_31_gram75_leftRows.map Grid.ofRows
private theorem box19941_31_gram75_left_eq : splitChild? row19941Orientation.signs box19941_31_gram75_run0 0 0 3 11 (-131267027983806) false = box19941_31_gram75_left := by decide +kernel

private def box19941_31_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram75_run0 0 0 3 11 (-131267027983806) true).map Grid.toRows)
private def box19941_31_gram75_right : Option (Grid 12) := box19941_31_gram75_rightRows.map Grid.ofRows
private theorem box19941_31_gram75_right_eq : splitChild? row19941Orientation.signs box19941_31_gram75_run0 0 0 3 11 (-131267027983806) true = box19941_31_gram75_right := by decide +kernel

private def box19941_31_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram75_left.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_31_gram76_run0 : Option (Grid 12) := box19941_31_gram76_run0Rows.map Grid.ofRows
private theorem box19941_31_gram76_run0_eq : (box19941_31_gram75_left.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_31_gram76_run0 := by decide +kernel

private theorem box19941_31_gram76_run : box19941_31_gram75_left.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_31_gram76_run0 :=
  box19941_31_gram76_run0_eq

private def box19941_31_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram76_run0 0 0 4 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram76_left : Option (Grid 12) := box19941_31_gram76_leftRows.map Grid.ofRows
private theorem box19941_31_gram76_left_eq : splitChild? row19941Orientation.signs box19941_31_gram76_run0 0 0 4 11 (41630651223080) false = box19941_31_gram76_left := by decide +kernel

private def box19941_31_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram76_run0 0 0 4 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram76_right : Option (Grid 12) := box19941_31_gram76_rightRows.map Grid.ofRows
private theorem box19941_31_gram76_right_eq : splitChild? row19941Orientation.signs box19941_31_gram76_run0 0 0 4 11 (41630651223080) true = box19941_31_gram76_right := by decide +kernel

private def box19941_31_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram76_left.bind (run row19941Orientation.signs 16 0x2153213032102153213032102153213032102153534143baa341a1b454b143b1))).map Grid.toRows)
private def box19941_31_gram77_run0 : Option (Grid 12) := box19941_31_gram77_run0Rows.map Grid.ofRows
private theorem box19941_31_gram77_run0_eq : (box19941_31_gram76_left.bind (run row19941Orientation.signs 16 0x2153213032102153213032102153213032102153534143baa341a1b454b143b1)) = box19941_31_gram77_run0 := by decide +kernel

private theorem box19941_31_gram77_run : box19941_31_gram76_left.bind (run row19941Orientation.signs 16 0x2153213032102153213032102153213032102153534143baa341a1b454b143b1) = box19941_31_gram77_run0 :=
  box19941_31_gram77_run0_eq

private def box19941_31_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram77_run0 0 0 1 11 (58437471865716) false).map Grid.toRows)
private def box19941_31_gram77_left : Option (Grid 12) := box19941_31_gram77_leftRows.map Grid.ofRows
private theorem box19941_31_gram77_left_eq : splitChild? row19941Orientation.signs box19941_31_gram77_run0 0 0 1 11 (58437471865716) false = box19941_31_gram77_left := by decide +kernel

private def box19941_31_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram77_run0 0 0 1 11 (58437471865716) true).map Grid.toRows)
private def box19941_31_gram77_right : Option (Grid 12) := box19941_31_gram77_rightRows.map Grid.ofRows
private theorem box19941_31_gram77_right_eq : splitChild? row19941Orientation.signs box19941_31_gram77_run0 0 0 1 11 (58437471865716) true = box19941_31_gram77_right := by decide +kernel

private def box19941_31_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram77_left.bind (run row19941Orientation.signs 32 0x215353622130321021535362213032102153536221303210215353622130321021535362653263b121306120321060b42153b671534121306120321043ba2153b65254b1a3b153b140b1b251b73121303210))).map Grid.toRows)
private def box19941_31_gram78_run0 : Option (Grid 12) := box19941_31_gram78_run0Rows.map Grid.ofRows
private theorem box19941_31_gram78_run0_eq : (box19941_31_gram77_left.bind (run row19941Orientation.signs 32 0x215353622130321021535362213032102153536221303210215353622130321021535362653263b121306120321060b42153b671534121306120321043ba2153b65254b1a3b153b140b1b251b73121303210)) = box19941_31_gram78_run0 := by decide +kernel

private def box19941_31_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram78_run0.bind (run row19941Orientation.signs 9 0x215353622130321021535362213032102153))).map Grid.toRows)
private def box19941_31_gram78_run32 : Option (Grid 12) := box19941_31_gram78_run32Rows.map Grid.ofRows
private theorem box19941_31_gram78_run32_eq : (box19941_31_gram78_run0.bind (run row19941Orientation.signs 9 0x215353622130321021535362213032102153)) = box19941_31_gram78_run32 := by decide +kernel

private theorem box19941_31_gram78_run : box19941_31_gram77_left.bind (run row19941Orientation.signs 41 0x215353622130321021535362213032102153536221303210215353622130321021535362653263b121306120321060b42153b671534121306120321043ba2153b65254b1a3b153b140b1b251b73121303210) = box19941_31_gram78_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x215353622130321021535362213032102153536221303210215353622130321021535362653263b121306120321060b42153b671534121306120321043ba2153b65254b1a3b153b140b1b251b73121303210 box19941_31_gram78_run0_eq (box19941_31_gram78_run32_eq)

def box19941_31_gram78 : Tree 12 := .close 41 0x215353622130321021535362213032102153536221303210215353622130321021535362653263b121306120321060b42153b671534121306120321043ba2153b65254b1a3b153b140b1b251b73121303210
private theorem box19941_31_gram78_checked : box19941_31_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram77_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram78_run (by decide +kernel)

private def box19941_31_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram77_right.bind (run row19941Orientation.signs 32 0x21535362213032106375215353626532534121306320321075ba43bab7a3215353626052653250b1a341534121306320321043baa5b4a1b4215354b1a3b153b143b1b341))).map Grid.toRows)
private def box19941_31_gram79_run0 : Option (Grid 12) := box19941_31_gram79_run0Rows.map Grid.ofRows
private theorem box19941_31_gram79_run0_eq : (box19941_31_gram77_right.bind (run row19941Orientation.signs 32 0x21535362213032106375215353626532534121306320321075ba43bab7a3215353626052653250b1a341534121306320321043baa5b4a1b4215354b1a3b153b143b1b341)) = box19941_31_gram79_run0 := by decide +kernel

private def box19941_31_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram79_run0.bind (run row19941Orientation.signs 2 0x21535362))).map Grid.toRows)
private def box19941_31_gram79_run32 : Option (Grid 12) := box19941_31_gram79_run32Rows.map Grid.ofRows
private theorem box19941_31_gram79_run32_eq : (box19941_31_gram79_run0.bind (run row19941Orientation.signs 2 0x21535362)) = box19941_31_gram79_run32 := by decide +kernel

private theorem box19941_31_gram79_run : box19941_31_gram77_right.bind (run row19941Orientation.signs 34 0x21535362213032106375215353626532534121306320321075ba43bab7a3215353626052653250b1a341534121306320321043baa5b4a1b4215354b1a3b153b143b1b341) = box19941_31_gram79_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x21535362213032106375215353626532534121306320321075ba43bab7a3215353626052653250b1a341534121306320321043baa5b4a1b4215354b1a3b153b143b1b341 box19941_31_gram79_run0_eq (box19941_31_gram79_run32_eq)

def box19941_31_gram79 : Tree 12 := .close 34 0x21535362213032106375215353626532534121306320321075ba43bab7a3215353626052653250b1a341534121306320321043baa5b4a1b4215354b1a3b153b143b1b341
private theorem box19941_31_gram79_checked : box19941_31_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram77_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram79_run (by decide +kernel)

def box19941_31_gram77 : Tree 12 := .split 16 0x2153213032102153213032102153213032102153534143baa341a1b454b143b1 1 11 (58437471865716) box19941_31_gram78 box19941_31_gram79
private theorem box19941_31_gram77_checked : box19941_31_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram76_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram77_run box19941_31_gram77_left_eq box19941_31_gram77_right_eq box19941_31_gram78_checked box19941_31_gram79_checked

private theorem box19941_31_gram80_run : box19941_31_gram76_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram76_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram76_right

private def box19941_31_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram76_right 0 0 4 11 (47232924770625) false).map Grid.toRows)
private def box19941_31_gram80_left : Option (Grid 12) := box19941_31_gram80_leftRows.map Grid.ofRows
private theorem box19941_31_gram80_left_eq : splitChild? row19941Orientation.signs box19941_31_gram76_right 0 0 4 11 (47232924770625) false = box19941_31_gram80_left := by decide +kernel

private def box19941_31_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram76_right 0 0 4 11 (47232924770625) true).map Grid.toRows)
private def box19941_31_gram80_right : Option (Grid 12) := box19941_31_gram80_rightRows.map Grid.ofRows
private theorem box19941_31_gram80_right_eq : splitChild? row19941Orientation.signs box19941_31_gram76_right 0 0 4 11 (47232924770625) true = box19941_31_gram80_right := by decide +kernel

private def box19941_31_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram80_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_31_gram81_run0 : Option (Grid 12) := box19941_31_gram81_run0Rows.map Grid.ofRows
private theorem box19941_31_gram81_run0_eq : (box19941_31_gram80_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_31_gram81_run0 := by decide +kernel

private theorem box19941_31_gram81_run : box19941_31_gram80_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_31_gram81_run0 :=
  box19941_31_gram81_run0_eq

private def box19941_31_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram81_run0 0 0 1 11 (58437471865716) false).map Grid.toRows)
private def box19941_31_gram81_left : Option (Grid 12) := box19941_31_gram81_leftRows.map Grid.ofRows
private theorem box19941_31_gram81_left_eq : splitChild? row19941Orientation.signs box19941_31_gram81_run0 0 0 1 11 (58437471865716) false = box19941_31_gram81_left := by decide +kernel

private def box19941_31_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram81_run0 0 0 1 11 (58437471865716) true).map Grid.toRows)
private def box19941_31_gram81_right : Option (Grid 12) := box19941_31_gram81_rightRows.map Grid.ofRows
private theorem box19941_31_gram81_right_eq : splitChild? row19941Orientation.signs box19941_31_gram81_run0 0 0 1 11 (58437471865716) true = box19941_31_gram81_right := by decide +kernel

private def box19941_31_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram81_left.bind (run row19941Orientation.signs 32 0x5031502121303210215353622130321021535362213032102153536221303210215353622130321021535362653263b121306120321060b42153213032102153b652b25153412130321043ba215354b1a3b153b140b1b671b731))).map Grid.toRows)
private def box19941_31_gram82_run0 : Option (Grid 12) := box19941_31_gram82_run0Rows.map Grid.ofRows
private theorem box19941_31_gram82_run0_eq : (box19941_31_gram81_left.bind (run row19941Orientation.signs 32 0x5031502121303210215353622130321021535362213032102153536221303210215353622130321021535362653263b121306120321060b42153213032102153b652b25153412130321043ba215354b1a3b153b140b1b671b731)) = box19941_31_gram82_run0 := by decide +kernel

private def box19941_31_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram82_run0.bind (run row19941Orientation.signs 13 0x5031502121303210215353622130321021535362213032102153))).map Grid.toRows)
private def box19941_31_gram82_run32 : Option (Grid 12) := box19941_31_gram82_run32Rows.map Grid.ofRows
private theorem box19941_31_gram82_run32_eq : (box19941_31_gram82_run0.bind (run row19941Orientation.signs 13 0x5031502121303210215353622130321021535362213032102153)) = box19941_31_gram82_run32 := by decide +kernel

private theorem box19941_31_gram82_run : box19941_31_gram81_left.bind (run row19941Orientation.signs 45 0x5031502121303210215353622130321021535362213032102153536221303210215353622130321021535362653263b121306120321060b42153213032102153b652b25153412130321043ba215354b1a3b153b140b1b671b731) = box19941_31_gram82_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x5031502121303210215353622130321021535362213032102153536221303210215353622130321021535362653263b121306120321060b42153213032102153b652b25153412130321043ba215354b1a3b153b140b1b671b731 box19941_31_gram82_run0_eq (box19941_31_gram82_run32_eq)

def box19941_31_gram82 : Tree 12 := .close 45 0x5031502121303210215353622130321021535362213032102153536221303210215353622130321021535362653263b121306120321060b42153213032102153b652b25153412130321043ba215354b1a3b153b140b1b671b731
private theorem box19941_31_gram82_checked : box19941_31_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram81_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram82_run (by decide +kernel)

private def box19941_31_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram81_right.bind (run row19941Orientation.signs 32 0x809480a39062927197617261a051503121306120321061b460b4918421535362b652605264b150b140b19781b671b251534184b021306120321060b49184a8b387b381b380a371838173b07321535362b6526052653250b140b143a1b6716351b251a051b341a3415341503184b021306120321043baa5b4a1b461b460b4a8b381b3b0732153605254b1a3b153b143b170b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_31_gram83_run0 : Option (Grid 12) := box19941_31_gram83_run0Rows.map Grid.ofRows
private theorem box19941_31_gram83_run0_eq : (box19941_31_gram81_right.bind (run row19941Orientation.signs 32 0x809480a39062927197617261a051503121306120321061b460b4918421535362b652605264b150b140b19781b671b251534184b021306120321060b49184a8b387b381b380a371838173b07321535362b6526052653250b140b143a1b6716351b251a051b341a3415341503184b021306120321043baa5b4a1b461b460b4a8b381b3b0732153605254b1a3b153b143b170b150b140b1b671b731b031)) = box19941_31_gram83_run0 := by decide +kernel

private def box19941_31_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram83_run0.bind (run row19941Orientation.signs 32 0x809480a39062927197617261a051503121306120321061b460b4918421535362b652605264b150b140b19781b671b251534184b021306120321060b49184a8b387b381b380a371838173b07321535362b6526052653250b140b143a1))).map Grid.toRows)
private def box19941_31_gram83_run32 : Option (Grid 12) := box19941_31_gram83_run32Rows.map Grid.ofRows
private theorem box19941_31_gram83_run32_eq : (box19941_31_gram83_run0.bind (run row19941Orientation.signs 32 0x809480a39062927197617261a051503121306120321061b460b4918421535362b652605264b150b140b19781b671b251534184b021306120321060b49184a8b387b381b380a371838173b07321535362b6526052653250b140b143a1)) = box19941_31_gram83_run32 := by decide +kernel

private def box19941_31_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram83_run32.bind (run row19941Orientation.signs 14 0x809480a39062927197617261a051503121306120321061b460b49184))).map Grid.toRows)
private def box19941_31_gram83_run64 : Option (Grid 12) := box19941_31_gram83_run64Rows.map Grid.ofRows
private theorem box19941_31_gram83_run64_eq : (box19941_31_gram83_run32.bind (run row19941Orientation.signs 14 0x809480a39062927197617261a051503121306120321061b460b49184)) = box19941_31_gram83_run64 := by decide +kernel

private theorem box19941_31_gram83_run : box19941_31_gram81_right.bind (run row19941Orientation.signs 78 0x809480a39062927197617261a051503121306120321061b460b4918421535362b652605264b150b140b19781b671b251534184b021306120321060b49184a8b387b381b380a371838173b07321535362b6526052653250b140b143a1b6716351b251a051b341a3415341503184b021306120321043baa5b4a1b461b460b4a8b381b3b0732153605254b1a3b153b143b170b150b140b1b671b731b031) = box19941_31_gram83_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0x809480a39062927197617261a051503121306120321061b460b4918421535362b652605264b150b140b19781b671b251534184b021306120321060b49184a8b387b381b380a371838173b07321535362b6526052653250b140b143a1b6716351b251a051b341a3415341503184b021306120321043baa5b4a1b461b460b4a8b381b3b0732153605254b1a3b153b143b170b150b140b1b671b731b031 box19941_31_gram83_run0_eq (run_from_eq row19941Orientation.signs 32 14 0x809480a39062927197617261a051503121306120321061b460b4918421535362b652605264b150b140b19781b671b251534184b021306120321060b49184a8b387b381b380a371838173b07321535362b6526052653250b140b143a1 box19941_31_gram83_run32_eq (box19941_31_gram83_run64_eq))

def box19941_31_gram83 : Tree 12 := .close 78 0x809480a39062927197617261a051503121306120321061b460b4918421535362b652605264b150b140b19781b671b251534184b021306120321060b49184a8b387b381b380a371838173b07321535362b6526052653250b140b143a1b6716351b251a051b341a3415341503184b021306120321043baa5b4a1b461b460b4a8b381b3b0732153605254b1a3b153b143b170b150b140b1b671b731b031
private theorem box19941_31_gram83_checked : box19941_31_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram81_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram83_run (by decide +kernel)

def box19941_31_gram81 : Tree 12 := .split 1 0xa1b4 1 11 (58437471865716) box19941_31_gram82 box19941_31_gram83
private theorem box19941_31_gram81_checked : box19941_31_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram80_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram81_run box19941_31_gram81_left_eq box19941_31_gram81_right_eq box19941_31_gram82_checked box19941_31_gram83_checked

private theorem box19941_31_gram84_run : box19941_31_gram80_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram80_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram80_right

private def box19941_31_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram80_right 0 0 1 11 (58437471865716) false).map Grid.toRows)
private def box19941_31_gram84_left : Option (Grid 12) := box19941_31_gram84_leftRows.map Grid.ofRows
private theorem box19941_31_gram84_left_eq : splitChild? row19941Orientation.signs box19941_31_gram80_right 0 0 1 11 (58437471865716) false = box19941_31_gram84_left := by decide +kernel

private def box19941_31_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram80_right 0 0 1 11 (58437471865716) true).map Grid.toRows)
private def box19941_31_gram84_right : Option (Grid 12) := box19941_31_gram84_rightRows.map Grid.ofRows
private theorem box19941_31_gram84_right_eq : splitChild? row19941Orientation.signs box19941_31_gram80_right 0 0 1 11 (58437471865716) true = box19941_31_gram84_right := by decide +kernel

private def box19941_31_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram84_left.bind (run row19941Orientation.signs 32 0x536253212130321021535362213032102153536221303210215353622130321021535362321021535362653221303210215321306320321021536052503121303210215353b150b1))).map Grid.toRows)
private def box19941_31_gram85_run0 : Option (Grid 12) := box19941_31_gram85_run0Rows.map Grid.ofRows
private theorem box19941_31_gram85_run0_eq : (box19941_31_gram84_left.bind (run row19941Orientation.signs 32 0x536253212130321021535362213032102153536221303210215353622130321021535362321021535362653221303210215321306320321021536052503121303210215353b150b1)) = box19941_31_gram85_run0 := by decide +kernel

private def box19941_31_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram85_run0.bind (run row19941Orientation.signs 4 0x5362532121303210))).map Grid.toRows)
private def box19941_31_gram85_run32 : Option (Grid 12) := box19941_31_gram85_run32Rows.map Grid.ofRows
private theorem box19941_31_gram85_run32_eq : (box19941_31_gram85_run0.bind (run row19941Orientation.signs 4 0x5362532121303210)) = box19941_31_gram85_run32 := by decide +kernel

private theorem box19941_31_gram85_run : box19941_31_gram84_left.bind (run row19941Orientation.signs 36 0x536253212130321021535362213032102153536221303210215353622130321021535362321021535362653221303210215321306320321021536052503121303210215353b150b1) = box19941_31_gram85_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x536253212130321021535362213032102153536221303210215353622130321021535362321021535362653221303210215321306320321021536052503121303210215353b150b1 box19941_31_gram85_run0_eq (box19941_31_gram85_run32_eq)

def box19941_31_gram85 : Tree 12 := .close 36 0x536253212130321021535362213032102153536221303210215353622130321021535362321021535362653221303210215321306320321021536052503121303210215353b150b1
private theorem box19941_31_gram85_checked : box19941_31_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram84_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram85_run (by decide +kernel)

private def box19941_31_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram84_right.bind (run row19941Orientation.signs 17 0x536232102153536221303210215353626532213063203210215321303210215353b1))).map Grid.toRows)
private def box19941_31_gram86_run0 : Option (Grid 12) := box19941_31_gram86_run0Rows.map Grid.ofRows
private theorem box19941_31_gram86_run0_eq : (box19941_31_gram84_right.bind (run row19941Orientation.signs 17 0x536232102153536221303210215353626532213063203210215321303210215353b1)) = box19941_31_gram86_run0 := by decide +kernel

private theorem box19941_31_gram86_run : box19941_31_gram84_right.bind (run row19941Orientation.signs 17 0x536232102153536221303210215353626532213063203210215321303210215353b1) = box19941_31_gram86_run0 :=
  box19941_31_gram86_run0_eq

def box19941_31_gram86 : Tree 12 := .close 17 0x536232102153536221303210215353626532213063203210215321303210215353b1
private theorem box19941_31_gram86_checked : box19941_31_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram84_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram86_run (by decide +kernel)

def box19941_31_gram84 : Tree 12 := .split 0 0x0 1 11 (58437471865716) box19941_31_gram85 box19941_31_gram86
private theorem box19941_31_gram84_checked : box19941_31_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram80_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram84_run box19941_31_gram84_left_eq box19941_31_gram84_right_eq box19941_31_gram85_checked box19941_31_gram86_checked

def box19941_31_gram80 : Tree 12 := .split 0 0x0 4 11 (47232924770625) box19941_31_gram81 box19941_31_gram84
private theorem box19941_31_gram80_checked : box19941_31_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram76_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram80_run box19941_31_gram80_left_eq box19941_31_gram80_right_eq box19941_31_gram81_checked box19941_31_gram84_checked

def box19941_31_gram76 : Tree 12 := .split 4 0xb073708187b381b3 4 11 (41630651223080) box19941_31_gram77 box19941_31_gram80
private theorem box19941_31_gram76_checked : box19941_31_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram75_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram76_run box19941_31_gram76_left_eq box19941_31_gram76_right_eq box19941_31_gram77_checked box19941_31_gram80_checked

private def box19941_31_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram75_right.bind (run row19941Orientation.signs 5 0xb0737081657187b381b3))).map Grid.toRows)
private def box19941_31_gram87_run0 : Option (Grid 12) := box19941_31_gram87_run0Rows.map Grid.ofRows
private theorem box19941_31_gram87_run0_eq : (box19941_31_gram75_right.bind (run row19941Orientation.signs 5 0xb0737081657187b381b3)) = box19941_31_gram87_run0 := by decide +kernel

private theorem box19941_31_gram87_run : box19941_31_gram75_right.bind (run row19941Orientation.signs 5 0xb0737081657187b381b3) = box19941_31_gram87_run0 :=
  box19941_31_gram87_run0_eq

private def box19941_31_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram87_run0 0 0 4 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram87_left : Option (Grid 12) := box19941_31_gram87_leftRows.map Grid.ofRows
private theorem box19941_31_gram87_left_eq : splitChild? row19941Orientation.signs box19941_31_gram87_run0 0 0 4 11 (41630651223080) false = box19941_31_gram87_left := by decide +kernel

private def box19941_31_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram87_run0 0 0 4 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram87_right : Option (Grid 12) := box19941_31_gram87_rightRows.map Grid.ofRows
private theorem box19941_31_gram87_right_eq : splitChild? row19941Orientation.signs box19941_31_gram87_run0 0 0 4 11 (41630651223080) true = box19941_31_gram87_right := by decide +kernel

private def box19941_31_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram87_left.bind (run row19941Orientation.signs 32 0x2153b65260526532b6716351b25161b0213032102153b65260526532b671b25161b021306320321021536052653284b06520b7a350b140b15341b031b043a3b143b1435143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_31_gram88_run0 : Option (Grid 12) := box19941_31_gram88_run0Rows.map Grid.ofRows
private theorem box19941_31_gram88_run0_eq : (box19941_31_gram87_left.bind (run row19941Orientation.signs 32 0x2153b65260526532b6716351b25161b0213032102153b65260526532b671b25161b021306320321021536052653284b06520b7a350b140b15341b031b043a3b143b1435143baa5b4a1b454b1)) = box19941_31_gram88_run0 := by decide +kernel

private def box19941_31_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram88_run0.bind (run row19941Orientation.signs 6 0x2153b65260526532b6716351))).map Grid.toRows)
private def box19941_31_gram88_run32 : Option (Grid 12) := box19941_31_gram88_run32Rows.map Grid.ofRows
private theorem box19941_31_gram88_run32_eq : (box19941_31_gram88_run0.bind (run row19941Orientation.signs 6 0x2153b65260526532b6716351)) = box19941_31_gram88_run32 := by decide +kernel

private theorem box19941_31_gram88_run : box19941_31_gram87_left.bind (run row19941Orientation.signs 38 0x2153b65260526532b6716351b25161b0213032102153b65260526532b671b25161b021306320321021536052653284b06520b7a350b140b15341b031b043a3b143b1435143baa5b4a1b454b1) = box19941_31_gram88_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x2153b65260526532b6716351b25161b0213032102153b65260526532b671b25161b021306320321021536052653284b06520b7a350b140b15341b031b043a3b143b1435143baa5b4a1b454b1 box19941_31_gram88_run0_eq (box19941_31_gram88_run32_eq)

private def box19941_31_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram88_run32 0 0 3 11 (-125664754436261) false).map Grid.toRows)
private def box19941_31_gram88_left : Option (Grid 12) := box19941_31_gram88_leftRows.map Grid.ofRows
private theorem box19941_31_gram88_left_eq : splitChild? row19941Orientation.signs box19941_31_gram88_run32 0 0 3 11 (-125664754436261) false = box19941_31_gram88_left := by decide +kernel

private def box19941_31_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram88_run32 0 0 3 11 (-125664754436261) true).map Grid.toRows)
private def box19941_31_gram88_right : Option (Grid 12) := box19941_31_gram88_rightRows.map Grid.ofRows
private theorem box19941_31_gram88_right_eq : splitChild? row19941Orientation.signs box19941_31_gram88_run32 0 0 3 11 (-125664754436261) true = box19941_31_gram88_right := by decide +kernel

private def box19941_31_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram88_left.bind (run row19941Orientation.signs 32 0x809480b3906260526532b051923193b860b4918484b081b0b6806350b940908480b390625062605265326351b051928660b4869482a3506284b064b061b0b680a2b5b26560b4869480b3605265326351b05164b061b0b6808694506260526532635184b064b061b0b68060b4869480b360526532b6716351b05164b061b05062b65260526532635160b4b671b25164b061b0213032107183a2532153b65260526532b6716351b251904184b061b0213032109184a8b387b384b381b380b3b7a32153b65260526532a3b143b1b6716351b251b731b03161b021303210))).map Grid.toRows)
private def box19941_31_gram89_run0 : Option (Grid 12) := box19941_31_gram89_run0Rows.map Grid.ofRows
private theorem box19941_31_gram89_run0_eq : (box19941_31_gram88_left.bind (run row19941Orientation.signs 32 0x809480b3906260526532b051923193b860b4918484b081b0b6806350b940908480b390625062605265326351b051928660b4869482a3506284b064b061b0b680a2b5b26560b4869480b3605265326351b05164b061b0b6808694506260526532635184b064b061b0b68060b4869480b360526532b6716351b05164b061b05062b65260526532635160b4b671b25164b061b0213032107183a2532153b65260526532b6716351b251904184b061b0213032109184a8b387b384b381b380b3b7a32153b65260526532a3b143b1b6716351b251b731b03161b021303210)) = box19941_31_gram89_run0 := by decide +kernel

private def box19941_31_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram89_run0.bind (run row19941Orientation.signs 32 0x809480b3906260526532b051923193b860b4918484b081b0b6806350b940908480b390625062605265326351b051928660b4869482a3506284b064b061b0b680a2b5b26560b4869480b3605265326351b05164b061b0b6808694506260526532635184b064b061b0b68060b4869480b360526532b6716351b05164b061b05062b65260526532635160b4b671b25164b061b0213032107183a2532153))).map Grid.toRows)
private def box19941_31_gram89_run32 : Option (Grid 12) := box19941_31_gram89_run32Rows.map Grid.ofRows
private theorem box19941_31_gram89_run32_eq : (box19941_31_gram89_run0.bind (run row19941Orientation.signs 32 0x809480b3906260526532b051923193b860b4918484b081b0b6806350b940908480b390625062605265326351b051928660b4869482a3506284b064b061b0b680a2b5b26560b4869480b3605265326351b05164b061b0b6808694506260526532635184b064b061b0b68060b4869480b360526532b6716351b05164b061b05062b65260526532635160b4b671b25164b061b0213032107183a2532153)) = box19941_31_gram89_run32 := by decide +kernel

private def box19941_31_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram89_run32.bind (run row19941Orientation.signs 32 0x809480b3906260526532b051923193b860b4918484b081b0b6806350b940908480b390625062605265326351b051928660b4869482a3506284b064b061b0b680a2b5b26560b4869480b3605265326351b05164b061b0b68086945062))).map Grid.toRows)
private def box19941_31_gram89_run64 : Option (Grid 12) := box19941_31_gram89_run64Rows.map Grid.ofRows
private theorem box19941_31_gram89_run64_eq : (box19941_31_gram89_run32.bind (run row19941Orientation.signs 32 0x809480b3906260526532b051923193b860b4918484b081b0b6806350b940908480b390625062605265326351b051928660b4869482a3506284b064b061b0b680a2b5b26560b4869480b3605265326351b05164b061b0b68086945062)) = box19941_31_gram89_run64 := by decide +kernel

private def box19941_31_gram89_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram89_run64.bind (run row19941Orientation.signs 14 0x809480b3906260526532b051923193b860b4918484b081b0b6806350))).map Grid.toRows)
private def box19941_31_gram89_run96 : Option (Grid 12) := box19941_31_gram89_run96Rows.map Grid.ofRows
private theorem box19941_31_gram89_run96_eq : (box19941_31_gram89_run64.bind (run row19941Orientation.signs 14 0x809480b3906260526532b051923193b860b4918484b081b0b6806350)) = box19941_31_gram89_run96 := by decide +kernel

private theorem box19941_31_gram89_run : box19941_31_gram88_left.bind (run row19941Orientation.signs 110 0x809480b3906260526532b051923193b860b4918484b081b0b6806350b940908480b390625062605265326351b051928660b4869482a3506284b064b061b0b680a2b5b26560b4869480b3605265326351b05164b061b0b6808694506260526532635184b064b061b0b68060b4869480b360526532b6716351b05164b061b05062b65260526532635160b4b671b25164b061b0213032107183a2532153b65260526532b6716351b251904184b061b0213032109184a8b387b384b381b380b3b7a32153b65260526532a3b143b1b6716351b251b731b03161b021303210) = box19941_31_gram89_run96 :=
  run_from_eq row19941Orientation.signs 32 78 0x809480b3906260526532b051923193b860b4918484b081b0b6806350b940908480b390625062605265326351b051928660b4869482a3506284b064b061b0b680a2b5b26560b4869480b3605265326351b05164b061b0b6808694506260526532635184b064b061b0b68060b4869480b360526532b6716351b05164b061b05062b65260526532635160b4b671b25164b061b0213032107183a2532153b65260526532b6716351b251904184b061b0213032109184a8b387b384b381b380b3b7a32153b65260526532a3b143b1b6716351b251b731b03161b021303210 box19941_31_gram89_run0_eq (run_from_eq row19941Orientation.signs 32 46 0x809480b3906260526532b051923193b860b4918484b081b0b6806350b940908480b390625062605265326351b051928660b4869482a3506284b064b061b0b680a2b5b26560b4869480b3605265326351b05164b061b0b6808694506260526532635184b064b061b0b68060b4869480b360526532b6716351b05164b061b05062b65260526532635160b4b671b25164b061b0213032107183a2532153 box19941_31_gram89_run32_eq (run_from_eq row19941Orientation.signs 32 14 0x809480b3906260526532b051923193b860b4918484b081b0b6806350b940908480b390625062605265326351b051928660b4869482a3506284b064b061b0b680a2b5b26560b4869480b3605265326351b05164b061b0b68086945062 box19941_31_gram89_run64_eq (box19941_31_gram89_run96_eq)))

def box19941_31_gram89 : Tree 12 := .close 110 0x809480b3906260526532b051923193b860b4918484b081b0b6806350b940908480b390625062605265326351b051928660b4869482a3506284b064b061b0b680a2b5b26560b4869480b3605265326351b05164b061b0b6808694506260526532635184b064b061b0b68060b4869480b360526532b6716351b05164b061b05062b65260526532635160b4b671b25164b061b0213032107183a2532153b65260526532b6716351b251904184b061b0213032109184a8b387b384b381b380b3b7a32153b65260526532a3b143b1b6716351b251b731b03161b021303210
private theorem box19941_31_gram89_checked : box19941_31_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram88_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram89_run (by decide +kernel)

private def box19941_31_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram88_right.bind (run row19941Orientation.signs 30 0xb651b6406540b630613061b460b460526532635164b061b0b68060b4869484b380b3b6526052653243b150b140b16351b251b03164b061b021303210))).map Grid.toRows)
private def box19941_31_gram90_run0 : Option (Grid 12) := box19941_31_gram90_run0Rows.map Grid.ofRows
private theorem box19941_31_gram90_run0_eq : (box19941_31_gram88_right.bind (run row19941Orientation.signs 30 0xb651b6406540b630613061b460b460526532635164b061b0b68060b4869484b380b3b6526052653243b150b140b16351b251b03164b061b021303210)) = box19941_31_gram90_run0 := by decide +kernel

private theorem box19941_31_gram90_run : box19941_31_gram88_right.bind (run row19941Orientation.signs 30 0xb651b6406540b630613061b460b460526532635164b061b0b68060b4869484b380b3b6526052653243b150b140b16351b251b03164b061b021303210) = box19941_31_gram90_run0 :=
  box19941_31_gram90_run0_eq

def box19941_31_gram90 : Tree 12 := .close 30 0xb651b6406540b630613061b460b460526532635164b061b0b68060b4869484b380b3b6526052653243b150b140b16351b251b03164b061b021303210
private theorem box19941_31_gram90_checked : box19941_31_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram88_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram90_run (by decide +kernel)

def box19941_31_gram88 : Tree 12 := .split 38 0x2153b65260526532b6716351b25161b0213032102153b65260526532b671b25161b021306320321021536052653284b06520b7a350b140b15341b031b043a3b143b1435143baa5b4a1b454b1 3 11 (-125664754436261) box19941_31_gram89 box19941_31_gram90
private theorem box19941_31_gram88_checked : box19941_31_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram87_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram88_run box19941_31_gram88_left_eq box19941_31_gram88_right_eq box19941_31_gram89_checked box19941_31_gram90_checked

private def box19941_31_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram87_right.bind (run row19941Orientation.signs 5 0x4351a05143baa1b454b1))).map Grid.toRows)
private def box19941_31_gram91_run0 : Option (Grid 12) := box19941_31_gram91_run0Rows.map Grid.ofRows
private theorem box19941_31_gram91_run0_eq : (box19941_31_gram87_right.bind (run row19941Orientation.signs 5 0x4351a05143baa1b454b1)) = box19941_31_gram91_run0 := by decide +kernel

private theorem box19941_31_gram91_run : box19941_31_gram87_right.bind (run row19941Orientation.signs 5 0x4351a05143baa1b454b1) = box19941_31_gram91_run0 :=
  box19941_31_gram91_run0_eq

private def box19941_31_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram91_run0 0 0 3 11 (-125664754436261) false).map Grid.toRows)
private def box19941_31_gram91_left : Option (Grid 12) := box19941_31_gram91_leftRows.map Grid.ofRows
private theorem box19941_31_gram91_left_eq : splitChild? row19941Orientation.signs box19941_31_gram91_run0 0 0 3 11 (-125664754436261) false = box19941_31_gram91_left := by decide +kernel

private def box19941_31_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram91_run0 0 0 3 11 (-125664754436261) true).map Grid.toRows)
private def box19941_31_gram91_right : Option (Grid 12) := box19941_31_gram91_rightRows.map Grid.ofRows
private theorem box19941_31_gram91_right_eq : splitChild? row19941Orientation.signs box19941_31_gram91_run0 0 0 3 11 (-125664754436261) true = box19941_31_gram91_right := by decide +kernel

private def box19941_31_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram91_left.bind (run row19941Orientation.signs 32 0x2153b65260526532b6716351b25161b02130321021536052653242b55341904163b8918484b343b1b67161b0431080b3718381736052a0b150b140b1b031a8b387b381b3b073a3b1b731))).map Grid.toRows)
private def box19941_31_gram92_run0 : Option (Grid 12) := box19941_31_gram92_run0Rows.map Grid.ofRows
private theorem box19941_31_gram92_run0_eq : (box19941_31_gram91_left.bind (run row19941Orientation.signs 32 0x2153b65260526532b6716351b25161b02130321021536052653242b55341904163b8918484b343b1b67161b0431080b3718381736052a0b150b140b1b031a8b387b381b3b073a3b1b731)) = box19941_31_gram92_run0 := by decide +kernel

private def box19941_31_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram92_run0.bind (run row19941Orientation.signs 5 0x2153b65260526532b671))).map Grid.toRows)
private def box19941_31_gram92_run32 : Option (Grid 12) := box19941_31_gram92_run32Rows.map Grid.ofRows
private theorem box19941_31_gram92_run32_eq : (box19941_31_gram92_run0.bind (run row19941Orientation.signs 5 0x2153b65260526532b671)) = box19941_31_gram92_run32 := by decide +kernel

private theorem box19941_31_gram92_run : box19941_31_gram91_left.bind (run row19941Orientation.signs 37 0x2153b65260526532b6716351b25161b02130321021536052653242b55341904163b8918484b343b1b67161b0431080b3718381736052a0b150b140b1b031a8b387b381b3b073a3b1b731) = box19941_31_gram92_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x2153b65260526532b6716351b25161b02130321021536052653242b55341904163b8918484b343b1b67161b0431080b3718381736052a0b150b140b1b031a8b387b381b3b073a3b1b731 box19941_31_gram92_run0_eq (box19941_31_gram92_run32_eq)

private def box19941_31_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram92_run32 0 0 4 11 (47232924770625) false).map Grid.toRows)
private def box19941_31_gram92_left : Option (Grid 12) := box19941_31_gram92_leftRows.map Grid.ofRows
private theorem box19941_31_gram92_left_eq : splitChild? row19941Orientation.signs box19941_31_gram92_run32 0 0 4 11 (47232924770625) false = box19941_31_gram92_left := by decide +kernel

private def box19941_31_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram92_run32 0 0 4 11 (47232924770625) true).map Grid.toRows)
private def box19941_31_gram92_right : Option (Grid 12) := box19941_31_gram92_rightRows.map Grid.ofRows
private theorem box19941_31_gram92_right_eq : splitChild? row19941Orientation.signs box19941_31_gram92_run32 0 0 4 11 (47232924770625) true = box19941_31_gram92_right := by decide +kernel

private def box19941_31_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram92_left.bind (run row19941Orientation.signs 32 0x809490626052653292a06350a9406520a0b460b49084b05480a39062506284b0b680928660b48694a8b382a380a3a25364b16351534184b061b0b6803210a2b5a5b4a3b461b4a0b4869484b32153b6526052653254b143b140b1b6716351b25184b064b061b021303210))).map Grid.toRows)
private def box19941_31_gram93_run0 : Option (Grid 12) := box19941_31_gram93_run0Rows.map Grid.ofRows
private theorem box19941_31_gram93_run0_eq : (box19941_31_gram92_left.bind (run row19941Orientation.signs 32 0x809490626052653292a06350a9406520a0b460b49084b05480a39062506284b0b680928660b48694a8b382a380a3a25364b16351534184b061b0b6803210a2b5a5b4a3b461b4a0b4869484b32153b6526052653254b143b140b1b6716351b25184b064b061b021303210)) = box19941_31_gram93_run0 := by decide +kernel

private def box19941_31_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram93_run0.bind (run row19941Orientation.signs 21 0x809490626052653292a06350a9406520a0b460b49084b05480a39062506284b0b680928660b48694a8b3))).map Grid.toRows)
private def box19941_31_gram93_run32 : Option (Grid 12) := box19941_31_gram93_run32Rows.map Grid.ofRows
private theorem box19941_31_gram93_run32_eq : (box19941_31_gram93_run0.bind (run row19941Orientation.signs 21 0x809490626052653292a06350a9406520a0b460b49084b05480a39062506284b0b680928660b48694a8b3)) = box19941_31_gram93_run32 := by decide +kernel

private theorem box19941_31_gram93_run : box19941_31_gram92_left.bind (run row19941Orientation.signs 53 0x809490626052653292a06350a9406520a0b460b49084b05480a39062506284b0b680928660b48694a8b382a380a3a25364b16351534184b061b0b6803210a2b5a5b4a3b461b4a0b4869484b32153b6526052653254b143b140b1b6716351b25184b064b061b021303210) = box19941_31_gram93_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x809490626052653292a06350a9406520a0b460b49084b05480a39062506284b0b680928660b48694a8b382a380a3a25364b16351534184b061b0b6803210a2b5a5b4a3b461b4a0b4869484b32153b6526052653254b143b140b1b6716351b25184b064b061b021303210 box19941_31_gram93_run0_eq (box19941_31_gram93_run32_eq)

def box19941_31_gram93 : Tree 12 := .close 53 0x809490626052653292a06350a9406520a0b460b49084b05480a39062506284b0b680928660b48694a8b382a380a3a25364b16351534184b061b0b6803210a2b5a5b4a3b461b4a0b4869484b32153b6526052653254b143b140b1b6716351b25184b064b061b021303210
private theorem box19941_31_gram93_checked : box19941_31_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram92_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram93_run (by decide +kernel)

private def box19941_31_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram92_right.bind (run row19941Orientation.signs 27 0x814084308130809480a390626052653263519243321042b5b265a3b4a0b460b4938484b34253215364b154b143b184b061b021303210))).map Grid.toRows)
private def box19941_31_gram94_run0 : Option (Grid 12) := box19941_31_gram94_run0Rows.map Grid.ofRows
private theorem box19941_31_gram94_run0_eq : (box19941_31_gram92_right.bind (run row19941Orientation.signs 27 0x814084308130809480a390626052653263519243321042b5b265a3b4a0b460b4938484b34253215364b154b143b184b061b021303210)) = box19941_31_gram94_run0 := by decide +kernel

private theorem box19941_31_gram94_run : box19941_31_gram92_right.bind (run row19941Orientation.signs 27 0x814084308130809480a390626052653263519243321042b5b265a3b4a0b460b4938484b34253215364b154b143b184b061b021303210) = box19941_31_gram94_run0 :=
  box19941_31_gram94_run0_eq

def box19941_31_gram94 : Tree 12 := .close 27 0x814084308130809480a390626052653263519243321042b5b265a3b4a0b460b4938484b34253215364b154b143b184b061b021303210
private theorem box19941_31_gram94_checked : box19941_31_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram92_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram94_run (by decide +kernel)

def box19941_31_gram92 : Tree 12 := .split 37 0x2153b65260526532b6716351b25161b02130321021536052653242b55341904163b8918484b343b1b67161b0431080b3718381736052a0b150b140b1b031a8b387b381b3b073a3b1b731 4 11 (47232924770625) box19941_31_gram93 box19941_31_gram94
private theorem box19941_31_gram92_checked : box19941_31_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram91_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram92_run box19941_31_gram92_left_eq box19941_31_gram92_right_eq box19941_31_gram93_checked box19941_31_gram94_checked

private def box19941_31_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram91_right.bind (run row19941Orientation.signs 32 0x60526532635065406094908490626052653260b1b671635192318031503161b02130321061b49384918481b321536052653253b1b67163515341904184b064b081b061b0918484b380b3605243b150b140b1b031))).map Grid.toRows)
private def box19941_31_gram95_run0 : Option (Grid 12) := box19941_31_gram95_run0Rows.map Grid.ofRows
private theorem box19941_31_gram95_run0_eq : (box19941_31_gram91_right.bind (run row19941Orientation.signs 32 0x60526532635065406094908490626052653260b1b671635192318031503161b02130321061b49384918481b321536052653253b1b67163515341904184b064b081b061b0918484b380b3605243b150b140b1b031)) = box19941_31_gram95_run0 := by decide +kernel

private def box19941_31_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram95_run0.bind (run row19941Orientation.signs 10 0x60526532635065406094908490626052653260b1))).map Grid.toRows)
private def box19941_31_gram95_run32 : Option (Grid 12) := box19941_31_gram95_run32Rows.map Grid.ofRows
private theorem box19941_31_gram95_run32_eq : (box19941_31_gram95_run0.bind (run row19941Orientation.signs 10 0x60526532635065406094908490626052653260b1)) = box19941_31_gram95_run32 := by decide +kernel

private theorem box19941_31_gram95_run : box19941_31_gram91_right.bind (run row19941Orientation.signs 42 0x60526532635065406094908490626052653260b1b671635192318031503161b02130321061b49384918481b321536052653253b1b67163515341904184b064b081b061b0918484b380b3605243b150b140b1b031) = box19941_31_gram95_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x60526532635065406094908490626052653260b1b671635192318031503161b02130321061b49384918481b321536052653253b1b67163515341904184b064b081b061b0918484b380b3605243b150b140b1b031 box19941_31_gram95_run0_eq (box19941_31_gram95_run32_eq)

def box19941_31_gram95 : Tree 12 := .close 42 0x60526532635065406094908490626052653260b1b671635192318031503161b02130321061b49384918481b321536052653253b1b67163515341904184b064b081b061b0918484b380b3605243b150b140b1b031
private theorem box19941_31_gram95_checked : box19941_31_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram91_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram95_run (by decide +kernel)

def box19941_31_gram91 : Tree 12 := .split 5 0x4351a05143baa1b454b1 3 11 (-125664754436261) box19941_31_gram92 box19941_31_gram95
private theorem box19941_31_gram91_checked : box19941_31_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram87_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram91_run box19941_31_gram91_left_eq box19941_31_gram91_right_eq box19941_31_gram92_checked box19941_31_gram95_checked

def box19941_31_gram87 : Tree 12 := .split 5 0xb0737081657187b381b3 4 11 (41630651223080) box19941_31_gram88 box19941_31_gram91
private theorem box19941_31_gram87_checked : box19941_31_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram75_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram87_run box19941_31_gram87_left_eq box19941_31_gram87_right_eq box19941_31_gram88_checked box19941_31_gram91_checked

def box19941_31_gram75 : Tree 12 := .split 5 0xb652b671b251b051b731 3 11 (-131267027983806) box19941_31_gram76 box19941_31_gram87
theorem box19941_31_gram75_checked : box19941_31_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram74_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram75_run box19941_31_gram75_left_eq box19941_31_gram75_right_eq box19941_31_gram76_checked box19941_31_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
