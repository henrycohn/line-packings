module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_13_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram244_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
private def box12112_13_gram245_run0 : Option (Grid 12) := box12112_13_gram245_run0Rows.map Grid.ofRows
private theorem box12112_13_gram245_run0_eq : (box12112_13_gram244_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_13_gram245_run0 := by decide +kernel

private theorem box12112_13_gram245_run : box12112_13_gram244_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_13_gram245_run0 :=
  box12112_13_gram245_run0_eq

private def box12112_13_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram245_run0 0 0 2 8 (-67047317874558) false).map Grid.toRows)
private def box12112_13_gram245_left : Option (Grid 12) := box12112_13_gram245_leftRows.map Grid.ofRows
private theorem box12112_13_gram245_left_eq : splitChild? row12112Orientation.signs box12112_13_gram245_run0 0 0 2 8 (-67047317874558) false = box12112_13_gram245_left := by decide +kernel

private def box12112_13_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram245_run0 0 0 2 8 (-67047317874558) true).map Grid.toRows)
private def box12112_13_gram245_right : Option (Grid 12) := box12112_13_gram245_rightRows.map Grid.ofRows
private theorem box12112_13_gram245_right_eq : splitChild? row12112Orientation.signs box12112_13_gram245_run0 0 0 2 8 (-67047317874558) true = box12112_13_gram245_right := by decide +kernel

private theorem box12112_13_gram246_run : box12112_13_gram245_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram245_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram245_left

private def box12112_13_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram245_left 0 0 2 3 (53247655738402) false).map Grid.toRows)
private def box12112_13_gram246_left : Option (Grid 12) := box12112_13_gram246_leftRows.map Grid.ofRows
private theorem box12112_13_gram246_left_eq : splitChild? row12112Orientation.signs box12112_13_gram245_left 0 0 2 3 (53247655738402) false = box12112_13_gram246_left := by decide +kernel

private def box12112_13_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram245_left 0 0 2 3 (53247655738402) true).map Grid.toRows)
private def box12112_13_gram246_right : Option (Grid 12) := box12112_13_gram246_rightRows.map Grid.ofRows
private theorem box12112_13_gram246_right_eq : splitChild? row12112Orientation.signs box12112_13_gram245_left 0 0 2 3 (53247655738402) true = box12112_13_gram246_right := by decide +kernel

private def box12112_13_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram246_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_13_gram247_run0 : Option (Grid 12) := box12112_13_gram247_run0Rows.map Grid.ofRows
private theorem box12112_13_gram247_run0_eq : (box12112_13_gram246_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_13_gram247_run0 := by decide +kernel

private theorem box12112_13_gram247_run : box12112_13_gram246_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_13_gram247_run0 :=
  box12112_13_gram247_run0_eq

private def box12112_13_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram247_run0 0 0 3 6 (-57183195583917) false).map Grid.toRows)
private def box12112_13_gram247_left : Option (Grid 12) := box12112_13_gram247_leftRows.map Grid.ofRows
private theorem box12112_13_gram247_left_eq : splitChild? row12112Orientation.signs box12112_13_gram247_run0 0 0 3 6 (-57183195583917) false = box12112_13_gram247_left := by decide +kernel

private def box12112_13_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram247_run0 0 0 3 6 (-57183195583917) true).map Grid.toRows)
private def box12112_13_gram247_right : Option (Grid 12) := box12112_13_gram247_rightRows.map Grid.ofRows
private theorem box12112_13_gram247_right_eq : splitChild? row12112Orientation.signs box12112_13_gram247_run0 0 0 3 6 (-57183195583917) true = box12112_13_gram247_right := by decide +kernel

private def box12112_13_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram247_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_13_gram248_run0 : Option (Grid 12) := box12112_13_gram248_run0Rows.map Grid.ofRows
private theorem box12112_13_gram248_run0_eq : (box12112_13_gram247_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_13_gram248_run0 := by decide +kernel

private theorem box12112_13_gram248_run : box12112_13_gram247_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_13_gram248_run0 :=
  box12112_13_gram248_run0_eq

private def box12112_13_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram248_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram248_left : Option (Grid 12) := box12112_13_gram248_leftRows.map Grid.ofRows
private theorem box12112_13_gram248_left_eq : splitChild? row12112Orientation.signs box12112_13_gram248_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram248_left := by decide +kernel

private def box12112_13_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram248_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram248_right : Option (Grid 12) := box12112_13_gram248_rightRows.map Grid.ofRows
private theorem box12112_13_gram248_right_eq : splitChild? row12112Orientation.signs box12112_13_gram248_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram248_right := by decide +kernel

private theorem box12112_13_gram249_run : box12112_13_gram248_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram248_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram248_left

private def box12112_13_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram248_left 0 0 2 3 (36926384037732) false).map Grid.toRows)
private def box12112_13_gram249_left : Option (Grid 12) := box12112_13_gram249_leftRows.map Grid.ofRows
private theorem box12112_13_gram249_left_eq : splitChild? row12112Orientation.signs box12112_13_gram248_left 0 0 2 3 (36926384037732) false = box12112_13_gram249_left := by decide +kernel

private def box12112_13_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram248_left 0 0 2 3 (36926384037732) true).map Grid.toRows)
private def box12112_13_gram249_right : Option (Grid 12) := box12112_13_gram249_rightRows.map Grid.ofRows
private theorem box12112_13_gram249_right_eq : splitChild? row12112Orientation.signs box12112_13_gram248_left 0 0 2 3 (36926384037732) true = box12112_13_gram249_right := by decide +kernel

private def box12112_13_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram249_left.bind (run row12112Orientation.signs 28 0x4283426343828432843143214263438264814281843142316480431042964031648043104031438192839362813292868163863261322130))).map Grid.toRows)
private def box12112_13_gram250_run0 : Option (Grid 12) := box12112_13_gram250_run0Rows.map Grid.ofRows
private theorem box12112_13_gram250_run0_eq : (box12112_13_gram249_left.bind (run row12112Orientation.signs 28 0x4283426343828432843143214263438264814281843142316480431042964031648043104031438192839362813292868163863261322130)) = box12112_13_gram250_run0 := by decide +kernel

private theorem box12112_13_gram250_run : box12112_13_gram249_left.bind (run row12112Orientation.signs 28 0x4283426343828432843143214263438264814281843142316480431042964031648043104031438192839362813292868163863261322130) = box12112_13_gram250_run0 :=
  box12112_13_gram250_run0_eq

def box12112_13_gram250 : Tree 12 := .close 28 0x4283426343828432843143214263438264814281843142316480431042964031648043104031438192839362813292868163863261322130
private theorem box12112_13_gram250_checked : box12112_13_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram249_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram250_run (by decide +kernel)

private def box12112_13_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram249_right.bind (run row12112Orientation.signs 17 0x61946483845343616194648043104031431040314381918286328132613260322130))).map Grid.toRows)
private def box12112_13_gram251_run0 : Option (Grid 12) := box12112_13_gram251_run0Rows.map Grid.ofRows
private theorem box12112_13_gram251_run0_eq : (box12112_13_gram249_right.bind (run row12112Orientation.signs 17 0x61946483845343616194648043104031431040314381918286328132613260322130)) = box12112_13_gram251_run0 := by decide +kernel

private theorem box12112_13_gram251_run : box12112_13_gram249_right.bind (run row12112Orientation.signs 17 0x61946483845343616194648043104031431040314381918286328132613260322130) = box12112_13_gram251_run0 :=
  box12112_13_gram251_run0_eq

def box12112_13_gram251 : Tree 12 := .close 17 0x61946483845343616194648043104031431040314381918286328132613260322130
private theorem box12112_13_gram251_checked : box12112_13_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram249_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram251_run (by decide +kernel)

def box12112_13_gram249 : Tree 12 := .split 0 0x0 2 3 (36926384037732) box12112_13_gram250 box12112_13_gram251
private theorem box12112_13_gram249_checked : box12112_13_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram248_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram249_run box12112_13_gram249_left_eq box12112_13_gram249_right_eq box12112_13_gram250_checked box12112_13_gram251_checked

private def box12112_13_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram248_right.bind (run row12112Orientation.signs 2 0x42858632))).map Grid.toRows)
private def box12112_13_gram252_run0 : Option (Grid 12) := box12112_13_gram252_run0Rows.map Grid.ofRows
private theorem box12112_13_gram252_run0_eq : (box12112_13_gram248_right.bind (run row12112Orientation.signs 2 0x42858632)) = box12112_13_gram252_run0 := by decide +kernel

private theorem box12112_13_gram252_run : box12112_13_gram248_right.bind (run row12112Orientation.signs 2 0x42858632) = box12112_13_gram252_run0 :=
  box12112_13_gram252_run0_eq

private def box12112_13_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram252_run0 0 0 2 3 (36926384037732) false).map Grid.toRows)
private def box12112_13_gram252_left : Option (Grid 12) := box12112_13_gram252_leftRows.map Grid.ofRows
private theorem box12112_13_gram252_left_eq : splitChild? row12112Orientation.signs box12112_13_gram252_run0 0 0 2 3 (36926384037732) false = box12112_13_gram252_left := by decide +kernel

private def box12112_13_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram252_run0 0 0 2 3 (36926384037732) true).map Grid.toRows)
private def box12112_13_gram252_right : Option (Grid 12) := box12112_13_gram252_rightRows.map Grid.ofRows
private theorem box12112_13_gram252_right_eq : splitChild? row12112Orientation.signs box12112_13_gram252_run0 0 0 2 3 (36926384037732) true = box12112_13_gram252_right := by decide +kernel

private def box12112_13_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram252_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632))).map Grid.toRows)
private def box12112_13_gram253_run0 : Option (Grid 12) := box12112_13_gram253_run0Rows.map Grid.ofRows
private theorem box12112_13_gram253_run0_eq : (box12112_13_gram252_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632)) = box12112_13_gram253_run0 := by decide +kernel

private theorem box12112_13_gram253_run : box12112_13_gram252_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632) = box12112_13_gram253_run0 :=
  box12112_13_gram253_run0_eq

def box12112_13_gram253 : Tree 12 := .close 6 0x63b77683863263b776838632
private theorem box12112_13_gram253_checked : box12112_13_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram252_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram253_run (by decide +kernel)

private def box12112_13_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram252_right.bind (run row12112Orientation.signs 11 0x86428432843142314321431042104031438181322130))).map Grid.toRows)
private def box12112_13_gram254_run0 : Option (Grid 12) := box12112_13_gram254_run0Rows.map Grid.ofRows
private theorem box12112_13_gram254_run0_eq : (box12112_13_gram252_right.bind (run row12112Orientation.signs 11 0x86428432843142314321431042104031438181322130)) = box12112_13_gram254_run0 := by decide +kernel

private theorem box12112_13_gram254_run : box12112_13_gram252_right.bind (run row12112Orientation.signs 11 0x86428432843142314321431042104031438181322130) = box12112_13_gram254_run0 :=
  box12112_13_gram254_run0_eq

def box12112_13_gram254 : Tree 12 := .close 11 0x86428432843142314321431042104031438181322130
private theorem box12112_13_gram254_checked : box12112_13_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram252_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram254_run (by decide +kernel)

def box12112_13_gram252 : Tree 12 := .split 2 0x42858632 2 3 (36926384037732) box12112_13_gram253 box12112_13_gram254
private theorem box12112_13_gram252_checked : box12112_13_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram248_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram252_run box12112_13_gram252_left_eq box12112_13_gram252_right_eq box12112_13_gram253_checked box12112_13_gram254_checked

def box12112_13_gram248 : Tree 12 := .split 2 0x61306032 2 8 (-90268420643306) box12112_13_gram249 box12112_13_gram252
private theorem box12112_13_gram248_checked : box12112_13_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram247_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram248_run box12112_13_gram248_left_eq box12112_13_gram248_right_eq box12112_13_gram249_checked box12112_13_gram252_checked

private def box12112_13_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram247_right.bind (run row12112Orientation.signs 4 0x8632865265326130))).map Grid.toRows)
private def box12112_13_gram255_run0 : Option (Grid 12) := box12112_13_gram255_run0Rows.map Grid.ofRows
private theorem box12112_13_gram255_run0_eq : (box12112_13_gram247_right.bind (run row12112Orientation.signs 4 0x8632865265326130)) = box12112_13_gram255_run0 := by decide +kernel

private theorem box12112_13_gram255_run : box12112_13_gram247_right.bind (run row12112Orientation.signs 4 0x8632865265326130) = box12112_13_gram255_run0 :=
  box12112_13_gram255_run0_eq

private def box12112_13_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram255_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram255_left : Option (Grid 12) := box12112_13_gram255_leftRows.map Grid.ofRows
private theorem box12112_13_gram255_left_eq : splitChild? row12112Orientation.signs box12112_13_gram255_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram255_left := by decide +kernel

private def box12112_13_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram255_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram255_right : Option (Grid 12) := box12112_13_gram255_rightRows.map Grid.ofRows
private theorem box12112_13_gram255_right_eq : splitChild? row12112Orientation.signs box12112_13_gram255_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram255_right := by decide +kernel

private def box12112_13_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram255_left.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_13_gram256_run0 : Option (Grid 12) := box12112_13_gram256_run0Rows.map Grid.ofRows
private theorem box12112_13_gram256_run0_eq : (box12112_13_gram255_left.bind (run row12112Orientation.signs 1 0x9286)) = box12112_13_gram256_run0 := by decide +kernel

private theorem box12112_13_gram256_run : box12112_13_gram255_left.bind (run row12112Orientation.signs 1 0x9286) = box12112_13_gram256_run0 :=
  box12112_13_gram256_run0_eq

private def box12112_13_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram256_run0 0 0 2 3 (36926384037732) false).map Grid.toRows)
private def box12112_13_gram256_left : Option (Grid 12) := box12112_13_gram256_leftRows.map Grid.ofRows
private theorem box12112_13_gram256_left_eq : splitChild? row12112Orientation.signs box12112_13_gram256_run0 0 0 2 3 (36926384037732) false = box12112_13_gram256_left := by decide +kernel

private def box12112_13_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram256_run0 0 0 2 3 (36926384037732) true).map Grid.toRows)
private def box12112_13_gram256_right : Option (Grid 12) := box12112_13_gram256_rightRows.map Grid.ofRows
private theorem box12112_13_gram256_right_eq : splitChild? row12112Orientation.signs box12112_13_gram256_run0 0 0 2 3 (36926384037732) true = box12112_13_gram256_right := by decide +kernel

private def box12112_13_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram256_left.bind (run row12112Orientation.signs 21 0x72969286927686b376b3b8737263b38776b3b873b863b387b873b863b372b27676839283728393628632))).map Grid.toRows)
private def box12112_13_gram257_run0 : Option (Grid 12) := box12112_13_gram257_run0Rows.map Grid.ofRows
private theorem box12112_13_gram257_run0_eq : (box12112_13_gram256_left.bind (run row12112Orientation.signs 21 0x72969286927686b376b3b8737263b38776b3b873b863b387b873b863b372b27676839283728393628632)) = box12112_13_gram257_run0 := by decide +kernel

private theorem box12112_13_gram257_run : box12112_13_gram256_left.bind (run row12112Orientation.signs 21 0x72969286927686b376b3b8737263b38776b3b873b863b387b873b863b372b27676839283728393628632) = box12112_13_gram257_run0 :=
  box12112_13_gram257_run0_eq

def box12112_13_gram257 : Tree 12 := .close 21 0x72969286927686b376b3b8737263b38776b3b873b863b387b873b863b372b27676839283728393628632
private theorem box12112_13_gram257_checked : box12112_13_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram256_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram257_run (by decide +kernel)

private def box12112_13_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram256_right.bind (run row12112Orientation.signs 15 0x619491848461619464804031431040314381918281326132803260322130))).map Grid.toRows)
private def box12112_13_gram258_run0 : Option (Grid 12) := box12112_13_gram258_run0Rows.map Grid.ofRows
private theorem box12112_13_gram258_run0_eq : (box12112_13_gram256_right.bind (run row12112Orientation.signs 15 0x619491848461619464804031431040314381918281326132803260322130)) = box12112_13_gram258_run0 := by decide +kernel

private theorem box12112_13_gram258_run : box12112_13_gram256_right.bind (run row12112Orientation.signs 15 0x619491848461619464804031431040314381918281326132803260322130) = box12112_13_gram258_run0 :=
  box12112_13_gram258_run0_eq

def box12112_13_gram258 : Tree 12 := .close 15 0x619491848461619464804031431040314381918281326132803260322130
private theorem box12112_13_gram258_checked : box12112_13_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram256_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram258_run (by decide +kernel)

def box12112_13_gram256 : Tree 12 := .split 1 0x9286 2 3 (36926384037732) box12112_13_gram257 box12112_13_gram258
private theorem box12112_13_gram256_checked : box12112_13_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram256_run box12112_13_gram256_left_eq box12112_13_gram256_right_eq box12112_13_gram257_checked box12112_13_gram258_checked

private def box12112_13_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram255_right.bind (run row12112Orientation.signs 7 0x63b7768363b7768363b776838632))).map Grid.toRows)
private def box12112_13_gram259_run0 : Option (Grid 12) := box12112_13_gram259_run0Rows.map Grid.ofRows
private theorem box12112_13_gram259_run0_eq : (box12112_13_gram255_right.bind (run row12112Orientation.signs 7 0x63b7768363b7768363b776838632)) = box12112_13_gram259_run0 := by decide +kernel

private theorem box12112_13_gram259_run : box12112_13_gram255_right.bind (run row12112Orientation.signs 7 0x63b7768363b7768363b776838632) = box12112_13_gram259_run0 :=
  box12112_13_gram259_run0_eq

def box12112_13_gram259 : Tree 12 := .close 7 0x63b7768363b7768363b776838632
private theorem box12112_13_gram259_checked : box12112_13_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram255_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram259_run (by decide +kernel)

def box12112_13_gram255 : Tree 12 := .split 4 0x8632865265326130 2 8 (-90268420643306) box12112_13_gram256 box12112_13_gram259
private theorem box12112_13_gram255_checked : box12112_13_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram247_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram255_run box12112_13_gram255_left_eq box12112_13_gram255_right_eq box12112_13_gram256_checked box12112_13_gram259_checked

def box12112_13_gram247 : Tree 12 := .split 3 0x865265326032 3 6 (-57183195583917) box12112_13_gram248 box12112_13_gram255
private theorem box12112_13_gram247_checked : box12112_13_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram246_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram247_run box12112_13_gram247_left_eq box12112_13_gram247_right_eq box12112_13_gram248_checked box12112_13_gram255_checked

private theorem box12112_13_gram260_run : box12112_13_gram246_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram246_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram246_right

private def box12112_13_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram246_right 0 0 3 6 (-57183195583917) false).map Grid.toRows)
private def box12112_13_gram260_left : Option (Grid 12) := box12112_13_gram260_leftRows.map Grid.ofRows
private theorem box12112_13_gram260_left_eq : splitChild? row12112Orientation.signs box12112_13_gram246_right 0 0 3 6 (-57183195583917) false = box12112_13_gram260_left := by decide +kernel

private def box12112_13_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram246_right 0 0 3 6 (-57183195583917) true).map Grid.toRows)
private def box12112_13_gram260_right : Option (Grid 12) := box12112_13_gram260_rightRows.map Grid.ofRows
private theorem box12112_13_gram260_right_eq : splitChild? row12112Orientation.signs box12112_13_gram246_right 0 0 3 6 (-57183195583917) true = box12112_13_gram260_right := by decide +kernel

private def box12112_13_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram260_left.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_13_gram261_run0 : Option (Grid 12) := box12112_13_gram261_run0Rows.map Grid.ofRows
private theorem box12112_13_gram261_run0_eq : (box12112_13_gram260_left.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_13_gram261_run0 := by decide +kernel

private theorem box12112_13_gram261_run : box12112_13_gram260_left.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_13_gram261_run0 :=
  box12112_13_gram261_run0_eq

private def box12112_13_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram261_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram261_left : Option (Grid 12) := box12112_13_gram261_leftRows.map Grid.ofRows
private theorem box12112_13_gram261_left_eq : splitChild? row12112Orientation.signs box12112_13_gram261_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram261_left := by decide +kernel

private def box12112_13_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram261_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram261_right : Option (Grid 12) := box12112_13_gram261_rightRows.map Grid.ofRows
private theorem box12112_13_gram261_right_eq : splitChild? row12112Orientation.signs box12112_13_gram261_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram261_right := by decide +kernel

private def box12112_13_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram261_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_13_gram262_run0 : Option (Grid 12) := box12112_13_gram262_run0Rows.map Grid.ofRows
private theorem box12112_13_gram262_run0_eq : (box12112_13_gram261_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_13_gram262_run0 := by decide +kernel

private theorem box12112_13_gram262_run : box12112_13_gram261_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_13_gram262_run0 :=
  box12112_13_gram262_run0_eq

private def box12112_13_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram262_run0 0 0 2 3 (69568927439072) false).map Grid.toRows)
private def box12112_13_gram262_left : Option (Grid 12) := box12112_13_gram262_leftRows.map Grid.ofRows
private theorem box12112_13_gram262_left_eq : splitChild? row12112Orientation.signs box12112_13_gram262_run0 0 0 2 3 (69568927439072) false = box12112_13_gram262_left := by decide +kernel

private def box12112_13_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram262_run0 0 0 2 3 (69568927439072) true).map Grid.toRows)
private def box12112_13_gram262_right : Option (Grid 12) := box12112_13_gram262_rightRows.map Grid.ofRows
private theorem box12112_13_gram262_right_eq : splitChild? row12112Orientation.signs box12112_13_gram262_run0 0 0 2 3 (69568927439072) true = box12112_13_gram262_right := by decide +kernel

private def box12112_13_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram262_left.bind (run row12112Orientation.signs 20 0x82969285956386526598829692859563956292719183936265327132728353828632813292712130))).map Grid.toRows)
private def box12112_13_gram263_run0 : Option (Grid 12) := box12112_13_gram263_run0Rows.map Grid.ofRows
private theorem box12112_13_gram263_run0_eq : (box12112_13_gram262_left.bind (run row12112Orientation.signs 20 0x82969285956386526598829692859563956292719183936265327132728353828632813292712130)) = box12112_13_gram263_run0 := by decide +kernel

private theorem box12112_13_gram263_run : box12112_13_gram262_left.bind (run row12112Orientation.signs 20 0x82969285956386526598829692859563956292719183936265327132728353828632813292712130) = box12112_13_gram263_run0 :=
  box12112_13_gram263_run0_eq

def box12112_13_gram263 : Tree 12 := .close 20 0x82969285956386526598829692859563956292719183936265327132728353828632813292712130
private theorem box12112_13_gram263_checked : box12112_13_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram262_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram263_run (by decide +kernel)

private def box12112_13_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram262_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_13_gram264_run0 : Option (Grid 12) := box12112_13_gram264_run0Rows.map Grid.ofRows
private theorem box12112_13_gram264_run0_eq : (box12112_13_gram262_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_13_gram264_run0 := by decide +kernel

private theorem box12112_13_gram264_run : box12112_13_gram262_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_13_gram264_run0 :=
  box12112_13_gram264_run0_eq

def box12112_13_gram264 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_13_gram264_checked : box12112_13_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram262_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram264_run (by decide +kernel)

def box12112_13_gram262 : Tree 12 := .split 1 0x7283 2 3 (69568927439072) box12112_13_gram263 box12112_13_gram264
private theorem box12112_13_gram262_checked : box12112_13_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram261_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram262_run box12112_13_gram262_left_eq box12112_13_gram262_right_eq box12112_13_gram263_checked box12112_13_gram264_checked

private theorem box12112_13_gram265_run : box12112_13_gram261_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram261_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram261_right

private def box12112_13_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram261_right 0 0 2 3 (69568927439072) false).map Grid.toRows)
private def box12112_13_gram265_left : Option (Grid 12) := box12112_13_gram265_leftRows.map Grid.ofRows
private theorem box12112_13_gram265_left_eq : splitChild? row12112Orientation.signs box12112_13_gram261_right 0 0 2 3 (69568927439072) false = box12112_13_gram265_left := by decide +kernel

private def box12112_13_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram261_right 0 0 2 3 (69568927439072) true).map Grid.toRows)
private def box12112_13_gram265_right : Option (Grid 12) := box12112_13_gram265_rightRows.map Grid.ofRows
private theorem box12112_13_gram265_right_eq : splitChild? row12112Orientation.signs box12112_13_gram261_right 0 0 2 3 (69568927439072) true = box12112_13_gram265_right := by decide +kernel

private def box12112_13_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram265_left.bind (run row12112Orientation.signs 15 0x631061946480918240319286863243818652653281326132803260322130))).map Grid.toRows)
private def box12112_13_gram266_run0 : Option (Grid 12) := box12112_13_gram266_run0Rows.map Grid.ofRows
private theorem box12112_13_gram266_run0_eq : (box12112_13_gram265_left.bind (run row12112Orientation.signs 15 0x631061946480918240319286863243818652653281326132803260322130)) = box12112_13_gram266_run0 := by decide +kernel

private theorem box12112_13_gram266_run : box12112_13_gram265_left.bind (run row12112Orientation.signs 15 0x631061946480918240319286863243818652653281326132803260322130) = box12112_13_gram266_run0 :=
  box12112_13_gram266_run0_eq

def box12112_13_gram266 : Tree 12 := .close 15 0x631061946480918240319286863243818652653281326132803260322130
private theorem box12112_13_gram266_checked : box12112_13_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram265_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram266_run (by decide +kernel)

private def box12112_13_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram265_right.bind (run row12112Orientation.signs 10 0x9562653270329271728371835382863281322130))).map Grid.toRows)
private def box12112_13_gram267_run0 : Option (Grid 12) := box12112_13_gram267_run0Rows.map Grid.ofRows
private theorem box12112_13_gram267_run0_eq : (box12112_13_gram265_right.bind (run row12112Orientation.signs 10 0x9562653270329271728371835382863281322130)) = box12112_13_gram267_run0 := by decide +kernel

private theorem box12112_13_gram267_run : box12112_13_gram265_right.bind (run row12112Orientation.signs 10 0x9562653270329271728371835382863281322130) = box12112_13_gram267_run0 :=
  box12112_13_gram267_run0_eq

private def box12112_13_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram267_run0 0 0 3 6 (-69163065132597) false).map Grid.toRows)
private def box12112_13_gram267_left : Option (Grid 12) := box12112_13_gram267_leftRows.map Grid.ofRows
private theorem box12112_13_gram267_left_eq : splitChild? row12112Orientation.signs box12112_13_gram267_run0 0 0 3 6 (-69163065132597) false = box12112_13_gram267_left := by decide +kernel

private def box12112_13_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram267_run0 0 0 3 6 (-69163065132597) true).map Grid.toRows)
private def box12112_13_gram267_right : Option (Grid 12) := box12112_13_gram267_rightRows.map Grid.ofRows
private theorem box12112_13_gram267_right_eq : splitChild? row12112Orientation.signs box12112_13_gram267_run0 0 0 3 6 (-69163065132597) true = box12112_13_gram267_right := by decide +kernel

private def box12112_13_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram267_left.bind (run row12112Orientation.signs 5 0x82969285956386326532))).map Grid.toRows)
private def box12112_13_gram268_run0 : Option (Grid 12) := box12112_13_gram268_run0Rows.map Grid.ofRows
private theorem box12112_13_gram268_run0_eq : (box12112_13_gram267_left.bind (run row12112Orientation.signs 5 0x82969285956386326532)) = box12112_13_gram268_run0 := by decide +kernel

private theorem box12112_13_gram268_run : box12112_13_gram267_left.bind (run row12112Orientation.signs 5 0x82969285956386326532) = box12112_13_gram268_run0 :=
  box12112_13_gram268_run0_eq

def box12112_13_gram268 : Tree 12 := .close 5 0x82969285956386326532
private theorem box12112_13_gram268_checked : box12112_13_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram267_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram268_run (by decide +kernel)

private def box12112_13_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram267_right.bind (run row12112Orientation.signs 32 0x865286906598829690869285956386929582538290829362906286328032907190216598829692869563926391829362863265989286928586739563936265326032))).map Grid.toRows)
private def box12112_13_gram269_run0 : Option (Grid 12) := box12112_13_gram269_run0Rows.map Grid.ofRows
private theorem box12112_13_gram269_run0_eq : (box12112_13_gram267_right.bind (run row12112Orientation.signs 32 0x865286906598829690869285956386929582538290829362906286328032907190216598829692869563926391829362863265989286928586739563936265326032)) = box12112_13_gram269_run0 := by decide +kernel

private def box12112_13_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram269_run0.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_13_gram269_run32 : Option (Grid 12) := box12112_13_gram269_run32Rows.map Grid.ofRows
private theorem box12112_13_gram269_run32_eq : (box12112_13_gram269_run0.bind (run row12112Orientation.signs 1 0x8652)) = box12112_13_gram269_run32 := by decide +kernel

private theorem box12112_13_gram269_run : box12112_13_gram267_right.bind (run row12112Orientation.signs 33 0x865286906598829690869285956386929582538290829362906286328032907190216598829692869563926391829362863265989286928586739563936265326032) = box12112_13_gram269_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x865286906598829690869285956386929582538290829362906286328032907190216598829692869563926391829362863265989286928586739563936265326032 box12112_13_gram269_run0_eq (box12112_13_gram269_run32_eq)

def box12112_13_gram269 : Tree 12 := .close 33 0x865286906598829690869285956386929582538290829362906286328032907190216598829692869563926391829362863265989286928586739563936265326032
private theorem box12112_13_gram269_checked : box12112_13_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram267_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram269_run (by decide +kernel)

def box12112_13_gram267 : Tree 12 := .split 10 0x9562653270329271728371835382863281322130 3 6 (-69163065132597) box12112_13_gram268 box12112_13_gram269
private theorem box12112_13_gram267_checked : box12112_13_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram267_run box12112_13_gram267_left_eq box12112_13_gram267_right_eq box12112_13_gram268_checked box12112_13_gram269_checked

def box12112_13_gram265 : Tree 12 := .split 0 0x0 2 3 (69568927439072) box12112_13_gram266 box12112_13_gram267
private theorem box12112_13_gram265_checked : box12112_13_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram261_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram265_run box12112_13_gram265_left_eq box12112_13_gram265_right_eq box12112_13_gram266_checked box12112_13_gram267_checked

def box12112_13_gram261 : Tree 12 := .split 3 0x613072636032 2 8 (-90268420643306) box12112_13_gram262 box12112_13_gram265
private theorem box12112_13_gram261_checked : box12112_13_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram260_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram261_run box12112_13_gram261_left_eq box12112_13_gram261_right_eq box12112_13_gram262_checked box12112_13_gram265_checked

private def box12112_13_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram260_right.bind (run row12112Orientation.signs 5 0x61307263506365326032))).map Grid.toRows)
private def box12112_13_gram270_run0 : Option (Grid 12) := box12112_13_gram270_run0Rows.map Grid.ofRows
private theorem box12112_13_gram270_run0_eq : (box12112_13_gram260_right.bind (run row12112Orientation.signs 5 0x61307263506365326032)) = box12112_13_gram270_run0 := by decide +kernel

private theorem box12112_13_gram270_run : box12112_13_gram260_right.bind (run row12112Orientation.signs 5 0x61307263506365326032) = box12112_13_gram270_run0 :=
  box12112_13_gram270_run0_eq

private def box12112_13_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram270_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram270_left : Option (Grid 12) := box12112_13_gram270_leftRows.map Grid.ofRows
private theorem box12112_13_gram270_left_eq : splitChild? row12112Orientation.signs box12112_13_gram270_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram270_left := by decide +kernel

private def box12112_13_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram270_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram270_right : Option (Grid 12) := box12112_13_gram270_rightRows.map Grid.ofRows
private theorem box12112_13_gram270_right_eq : splitChild? row12112Orientation.signs box12112_13_gram270_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram270_right := by decide +kernel

private def box12112_13_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram270_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_13_gram271_run0 : Option (Grid 12) := box12112_13_gram271_run0Rows.map Grid.ofRows
private theorem box12112_13_gram271_run0_eq : (box12112_13_gram270_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_13_gram271_run0 := by decide +kernel

private theorem box12112_13_gram271_run : box12112_13_gram270_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_13_gram271_run0 :=
  box12112_13_gram271_run0_eq

private def box12112_13_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram271_run0 0 0 2 3 (69568927439072) false).map Grid.toRows)
private def box12112_13_gram271_left : Option (Grid 12) := box12112_13_gram271_leftRows.map Grid.ofRows
private theorem box12112_13_gram271_left_eq : splitChild? row12112Orientation.signs box12112_13_gram271_run0 0 0 2 3 (69568927439072) false = box12112_13_gram271_left := by decide +kernel

private def box12112_13_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram271_run0 0 0 2 3 (69568927439072) true).map Grid.toRows)
private def box12112_13_gram271_right : Option (Grid 12) := box12112_13_gram271_rightRows.map Grid.ofRows
private theorem box12112_13_gram271_right_eq : splitChild? row12112Orientation.signs box12112_13_gram271_run0 0 0 2 3 (69568927439072) true = box12112_13_gram271_right := by decide +kernel

private def box12112_13_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram271_left.bind (run row12112Orientation.signs 8 0x86526532813292717283815251322130))).map Grid.toRows)
private def box12112_13_gram272_run0 : Option (Grid 12) := box12112_13_gram272_run0Rows.map Grid.ofRows
private theorem box12112_13_gram272_run0_eq : (box12112_13_gram271_left.bind (run row12112Orientation.signs 8 0x86526532813292717283815251322130)) = box12112_13_gram272_run0 := by decide +kernel

private theorem box12112_13_gram272_run : box12112_13_gram271_left.bind (run row12112Orientation.signs 8 0x86526532813292717283815251322130) = box12112_13_gram272_run0 :=
  box12112_13_gram272_run0_eq

private def box12112_13_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram272_run0 0 0 3 6 (-45203326035237) false).map Grid.toRows)
private def box12112_13_gram272_left : Option (Grid 12) := box12112_13_gram272_leftRows.map Grid.ofRows
private theorem box12112_13_gram272_left_eq : splitChild? row12112Orientation.signs box12112_13_gram272_run0 0 0 3 6 (-45203326035237) false = box12112_13_gram272_left := by decide +kernel

private def box12112_13_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram272_run0 0 0 3 6 (-45203326035237) true).map Grid.toRows)
private def box12112_13_gram272_right : Option (Grid 12) := box12112_13_gram272_rightRows.map Grid.ofRows
private theorem box12112_13_gram272_right_eq : splitChild? row12112Orientation.signs box12112_13_gram272_run0 0 0 3 6 (-45203326035237) true = box12112_13_gram272_right := by decide +kernel

private def box12112_13_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram272_left.bind (run row12112Orientation.signs 3 0x926393626132))).map Grid.toRows)
private def box12112_13_gram273_run0 : Option (Grid 12) := box12112_13_gram273_run0Rows.map Grid.ofRows
private theorem box12112_13_gram273_run0_eq : (box12112_13_gram272_left.bind (run row12112Orientation.signs 3 0x926393626132)) = box12112_13_gram273_run0 := by decide +kernel

private theorem box12112_13_gram273_run : box12112_13_gram272_left.bind (run row12112Orientation.signs 3 0x926393626132) = box12112_13_gram273_run0 :=
  box12112_13_gram273_run0_eq

private def box12112_13_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram273_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram273_left : Option (Grid 12) := box12112_13_gram273_leftRows.map Grid.ofRows
private theorem box12112_13_gram273_left_eq : splitChild? row12112Orientation.signs box12112_13_gram273_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram273_left := by decide +kernel

private def box12112_13_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram273_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram273_right : Option (Grid 12) := box12112_13_gram273_rightRows.map Grid.ofRows
private theorem box12112_13_gram273_right_eq : splitChild? row12112Orientation.signs box12112_13_gram273_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram273_right := by decide +kernel

private def box12112_13_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram273_left.bind (run row12112Orientation.signs 7 0x8296928692859563958265828632))).map Grid.toRows)
private def box12112_13_gram274_run0 : Option (Grid 12) := box12112_13_gram274_run0Rows.map Grid.ofRows
private theorem box12112_13_gram274_run0_eq : (box12112_13_gram273_left.bind (run row12112Orientation.signs 7 0x8296928692859563958265828632)) = box12112_13_gram274_run0 := by decide +kernel

private theorem box12112_13_gram274_run : box12112_13_gram273_left.bind (run row12112Orientation.signs 7 0x8296928692859563958265828632) = box12112_13_gram274_run0 :=
  box12112_13_gram274_run0_eq

def box12112_13_gram274 : Tree 12 := .close 7 0x8296928692859563958265828632
private theorem box12112_13_gram274_checked : box12112_13_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram273_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram274_run (by decide +kernel)

private def box12112_13_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram273_right.bind (run row12112Orientation.signs 14 0x61946482849142515496956395829182928642856582518286328132))).map Grid.toRows)
private def box12112_13_gram275_run0 : Option (Grid 12) := box12112_13_gram275_run0Rows.map Grid.ofRows
private theorem box12112_13_gram275_run0_eq : (box12112_13_gram273_right.bind (run row12112Orientation.signs 14 0x61946482849142515496956395829182928642856582518286328132)) = box12112_13_gram275_run0 := by decide +kernel

private theorem box12112_13_gram275_run : box12112_13_gram273_right.bind (run row12112Orientation.signs 14 0x61946482849142515496956395829182928642856582518286328132) = box12112_13_gram275_run0 :=
  box12112_13_gram275_run0_eq

def box12112_13_gram275 : Tree 12 := .close 14 0x61946482849142515496956395829182928642856582518286328132
private theorem box12112_13_gram275_checked : box12112_13_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram273_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram275_run (by decide +kernel)

def box12112_13_gram273 : Tree 12 := .split 3 0x926393626132 2 8 (-101878972027680) box12112_13_gram274 box12112_13_gram275
private theorem box12112_13_gram273_checked : box12112_13_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram272_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram273_run box12112_13_gram273_left_eq box12112_13_gram273_right_eq box12112_13_gram274_checked box12112_13_gram275_checked

private def box12112_13_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram272_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b276b16576838632))).map Grid.toRows)
private def box12112_13_gram276_run0 : Option (Grid 12) := box12112_13_gram276_run0Rows.map Grid.ofRows
private theorem box12112_13_gram276_run0_eq : (box12112_13_gram272_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b276b16576838632)) = box12112_13_gram276_run0 := by decide +kernel

private theorem box12112_13_gram276_run : box12112_13_gram272_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b276b16576838632) = box12112_13_gram276_run0 :=
  box12112_13_gram276_run0_eq

private def box12112_13_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram276_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram276_left : Option (Grid 12) := box12112_13_gram276_leftRows.map Grid.ofRows
private theorem box12112_13_gram276_left_eq : splitChild? row12112Orientation.signs box12112_13_gram276_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram276_left := by decide +kernel

private def box12112_13_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram276_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram276_right : Option (Grid 12) := box12112_13_gram276_rightRows.map Grid.ofRows
private theorem box12112_13_gram276_right_eq : splitChild? row12112Orientation.signs box12112_13_gram276_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram276_right := by decide +kernel

private def box12112_13_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram276_left.bind (run row12112Orientation.signs 23 0x9762763272b1b271b1a5a194b563b2639182b37271329271928672837183b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_13_gram277_run0 : Option (Grid 12) := box12112_13_gram277_run0Rows.map Grid.ofRows
private theorem box12112_13_gram277_run0_eq : (box12112_13_gram276_left.bind (run row12112Orientation.signs 23 0x9762763272b1b271b1a5a194b563b2639182b37271329271928672837183b2636582538291825182b37286328132)) = box12112_13_gram277_run0 := by decide +kernel

private theorem box12112_13_gram277_run : box12112_13_gram276_left.bind (run row12112Orientation.signs 23 0x9762763272b1b271b1a5a194b563b2639182b37271329271928672837183b2636582538291825182b37286328132) = box12112_13_gram277_run0 :=
  box12112_13_gram277_run0_eq

def box12112_13_gram277 : Tree 12 := .close 23 0x9762763272b1b271b1a5a194b563b2639182b37271329271928672837183b2636582538291825182b37286328132
private theorem box12112_13_gram277_checked : box12112_13_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram276_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram277_run (by decide +kernel)

private def box12112_13_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram276_right.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b2639182a1527132a251b3879286a1947283b873b8636582538291825182b372863281327281))).map Grid.toRows)
private def box12112_13_gram278_run0 : Option (Grid 12) := box12112_13_gram278_run0Rows.map Grid.ofRows
private theorem box12112_13_gram278_run0_eq : (box12112_13_gram276_right.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b2639182a1527132a251b3879286a1947283b873b8636582538291825182b372863281327281)) = box12112_13_gram278_run0 := by decide +kernel

private theorem box12112_13_gram278_run : box12112_13_gram276_right.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b2639182a1527132a251b3879286a1947283b873b8636582538291825182b372863281327281) = box12112_13_gram278_run0 :=
  box12112_13_gram278_run0_eq

def box12112_13_gram278 : Tree 12 := .close 23 0x21b7b1a5a194b563b2639182a1527132a251b3879286a1947283b873b8636582538291825182b372863281327281
private theorem box12112_13_gram278_checked : box12112_13_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram276_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram278_run (by decide +kernel)

def box12112_13_gram276 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b276b16576838632 2 8 (-101878972027680) box12112_13_gram277 box12112_13_gram278
private theorem box12112_13_gram276_checked : box12112_13_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram272_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram276_run box12112_13_gram276_left_eq box12112_13_gram276_right_eq box12112_13_gram277_checked box12112_13_gram278_checked

def box12112_13_gram272 : Tree 12 := .split 8 0x86526532813292717283815251322130 3 6 (-45203326035237) box12112_13_gram273 box12112_13_gram276
private theorem box12112_13_gram272_checked : box12112_13_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram271_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram272_run box12112_13_gram272_left_eq box12112_13_gram272_right_eq box12112_13_gram273_checked box12112_13_gram276_checked

private def box12112_13_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram271_right.bind (run row12112Orientation.signs 5 0x71329271728372632130))).map Grid.toRows)
private def box12112_13_gram279_run0 : Option (Grid 12) := box12112_13_gram279_run0Rows.map Grid.ofRows
private theorem box12112_13_gram279_run0_eq : (box12112_13_gram271_right.bind (run row12112Orientation.signs 5 0x71329271728372632130)) = box12112_13_gram279_run0 := by decide +kernel

private theorem box12112_13_gram279_run : box12112_13_gram271_right.bind (run row12112Orientation.signs 5 0x71329271728372632130) = box12112_13_gram279_run0 :=
  box12112_13_gram279_run0_eq

private def box12112_13_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram279_run0 0 0 3 6 (-45203326035237) false).map Grid.toRows)
private def box12112_13_gram279_left : Option (Grid 12) := box12112_13_gram279_leftRows.map Grid.ofRows
private theorem box12112_13_gram279_left_eq : splitChild? row12112Orientation.signs box12112_13_gram279_run0 0 0 3 6 (-45203326035237) false = box12112_13_gram279_left := by decide +kernel

private def box12112_13_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram279_run0 0 0 3 6 (-45203326035237) true).map Grid.toRows)
private def box12112_13_gram279_right : Option (Grid 12) := box12112_13_gram279_rightRows.map Grid.ofRows
private theorem box12112_13_gram279_right_eq : splitChild? row12112Orientation.signs box12112_13_gram279_run0 0 0 3 6 (-45203326035237) true = box12112_13_gram279_right := by decide +kernel

private def box12112_13_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram279_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532))).map Grid.toRows)
private def box12112_13_gram280_run0 : Option (Grid 12) := box12112_13_gram280_run0Rows.map Grid.ofRows
private theorem box12112_13_gram280_run0_eq : (box12112_13_gram279_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532)) = box12112_13_gram280_run0 := by decide +kernel

private theorem box12112_13_gram280_run : box12112_13_gram279_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532) = box12112_13_gram280_run0 :=
  box12112_13_gram280_run0_eq

def box12112_13_gram280 : Tree 12 := .close 9 0x829692869285867395639562936286326532
private theorem box12112_13_gram280_checked : box12112_13_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram279_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram280_run (by decide +kernel)

private def box12112_13_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram279_right.bind (run row12112Orientation.signs 4 0x9271867376326132))).map Grid.toRows)
private def box12112_13_gram281_run0 : Option (Grid 12) := box12112_13_gram281_run0Rows.map Grid.ofRows
private theorem box12112_13_gram281_run0_eq : (box12112_13_gram279_right.bind (run row12112Orientation.signs 4 0x9271867376326132)) = box12112_13_gram281_run0 := by decide +kernel

private theorem box12112_13_gram281_run : box12112_13_gram279_right.bind (run row12112Orientation.signs 4 0x9271867376326132) = box12112_13_gram281_run0 :=
  box12112_13_gram281_run0_eq

private def box12112_13_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram281_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram281_left : Option (Grid 12) := box12112_13_gram281_leftRows.map Grid.ofRows
private theorem box12112_13_gram281_left_eq : splitChild? row12112Orientation.signs box12112_13_gram281_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram281_left := by decide +kernel

private def box12112_13_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram281_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram281_right : Option (Grid 12) := box12112_13_gram281_rightRows.map Grid.ofRows
private theorem box12112_13_gram281_right_eq : splitChild? row12112Orientation.signs box12112_13_gram281_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram281_right := by decide +kernel

private def box12112_13_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram281_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_13_gram282_run0 : Option (Grid 12) := box12112_13_gram282_run0Rows.map Grid.ofRows
private theorem box12112_13_gram282_run0_eq : (box12112_13_gram281_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_13_gram282_run0 := by decide +kernel

private theorem box12112_13_gram282_run : box12112_13_gram281_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_13_gram282_run0 :=
  box12112_13_gram282_run0_eq

def box12112_13_gram282 : Tree 12 := .close 3 0x829692868632
private theorem box12112_13_gram282_checked : box12112_13_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram281_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram282_run (by decide +kernel)

private def box12112_13_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram281_right.bind (run row12112Orientation.signs 16 0x3210219882968196928691868163869292716198928672837183918286328132))).map Grid.toRows)
private def box12112_13_gram283_run0 : Option (Grid 12) := box12112_13_gram283_run0Rows.map Grid.ofRows
private theorem box12112_13_gram283_run0_eq : (box12112_13_gram281_right.bind (run row12112Orientation.signs 16 0x3210219882968196928691868163869292716198928672837183918286328132)) = box12112_13_gram283_run0 := by decide +kernel

private theorem box12112_13_gram283_run : box12112_13_gram281_right.bind (run row12112Orientation.signs 16 0x3210219882968196928691868163869292716198928672837183918286328132) = box12112_13_gram283_run0 :=
  box12112_13_gram283_run0_eq

def box12112_13_gram283 : Tree 12 := .close 16 0x3210219882968196928691868163869292716198928672837183918286328132
private theorem box12112_13_gram283_checked : box12112_13_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram281_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram283_run (by decide +kernel)

def box12112_13_gram281 : Tree 12 := .split 4 0x9271867376326132 2 8 (-101878972027680) box12112_13_gram282 box12112_13_gram283
private theorem box12112_13_gram281_checked : box12112_13_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram279_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram281_run box12112_13_gram281_left_eq box12112_13_gram281_right_eq box12112_13_gram282_checked box12112_13_gram283_checked

def box12112_13_gram279 : Tree 12 := .split 5 0x71329271728372632130 3 6 (-45203326035237) box12112_13_gram280 box12112_13_gram281
private theorem box12112_13_gram279_checked : box12112_13_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram271_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram279_run box12112_13_gram279_left_eq box12112_13_gram279_right_eq box12112_13_gram280_checked box12112_13_gram281_checked

def box12112_13_gram271 : Tree 12 := .split 1 0x5120 2 3 (69568927439072) box12112_13_gram272 box12112_13_gram279
private theorem box12112_13_gram271_checked : box12112_13_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram270_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram271_run box12112_13_gram271_left_eq box12112_13_gram271_right_eq box12112_13_gram272_checked box12112_13_gram279_checked

private theorem box12112_13_gram284_run : box12112_13_gram270_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram270_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram270_right

private def box12112_13_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram270_right 0 0 2 3 (69568927439072) false).map Grid.toRows)
private def box12112_13_gram284_left : Option (Grid 12) := box12112_13_gram284_leftRows.map Grid.ofRows
private theorem box12112_13_gram284_left_eq : splitChild? row12112Orientation.signs box12112_13_gram270_right 0 0 2 3 (69568927439072) false = box12112_13_gram284_left := by decide +kernel

private def box12112_13_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram270_right 0 0 2 3 (69568927439072) true).map Grid.toRows)
private def box12112_13_gram284_right : Option (Grid 12) := box12112_13_gram284_rightRows.map Grid.ofRows
private theorem box12112_13_gram284_right_eq : splitChild? row12112Orientation.signs box12112_13_gram270_right 0 0 2 3 (69568927439072) true = box12112_13_gram284_right := by decide +kernel

private def box12112_13_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram284_left.bind (run row12112Orientation.signs 14 0x63106194648040318632438191828652653281326132803260322130))).map Grid.toRows)
private def box12112_13_gram285_run0 : Option (Grid 12) := box12112_13_gram285_run0Rows.map Grid.ofRows
private theorem box12112_13_gram285_run0_eq : (box12112_13_gram284_left.bind (run row12112Orientation.signs 14 0x63106194648040318632438191828652653281326132803260322130)) = box12112_13_gram285_run0 := by decide +kernel

private theorem box12112_13_gram285_run : box12112_13_gram284_left.bind (run row12112Orientation.signs 14 0x63106194648040318632438191828652653281326132803260322130) = box12112_13_gram285_run0 :=
  box12112_13_gram285_run0_eq

def box12112_13_gram285 : Tree 12 := .close 14 0x63106194648040318632438191828652653281326132803260322130
private theorem box12112_13_gram285_checked : box12112_13_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram284_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram285_run (by decide +kernel)

private def box12112_13_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram284_right.bind (run row12112Orientation.signs 8 0x92714210728371839182865281322130))).map Grid.toRows)
private def box12112_13_gram286_run0 : Option (Grid 12) := box12112_13_gram286_run0Rows.map Grid.ofRows
private theorem box12112_13_gram286_run0_eq : (box12112_13_gram284_right.bind (run row12112Orientation.signs 8 0x92714210728371839182865281322130)) = box12112_13_gram286_run0 := by decide +kernel

private theorem box12112_13_gram286_run : box12112_13_gram284_right.bind (run row12112Orientation.signs 8 0x92714210728371839182865281322130) = box12112_13_gram286_run0 :=
  box12112_13_gram286_run0_eq

private def box12112_13_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram286_run0 0 0 3 6 (-45203326035237) false).map Grid.toRows)
private def box12112_13_gram286_left : Option (Grid 12) := box12112_13_gram286_leftRows.map Grid.ofRows
private theorem box12112_13_gram286_left_eq : splitChild? row12112Orientation.signs box12112_13_gram286_run0 0 0 3 6 (-45203326035237) false = box12112_13_gram286_left := by decide +kernel

private def box12112_13_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram286_run0 0 0 3 6 (-45203326035237) true).map Grid.toRows)
private def box12112_13_gram286_right : Option (Grid 12) := box12112_13_gram286_rightRows.map Grid.ofRows
private theorem box12112_13_gram286_right_eq : splitChild? row12112Orientation.signs box12112_13_gram286_run0 0 0 3 6 (-45203326035237) true = box12112_13_gram286_right := by decide +kernel

private def box12112_13_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram286_left.bind (run row12112Orientation.signs 5 0x92639362928686326532))).map Grid.toRows)
private def box12112_13_gram287_run0 : Option (Grid 12) := box12112_13_gram287_run0Rows.map Grid.ofRows
private theorem box12112_13_gram287_run0_eq : (box12112_13_gram286_left.bind (run row12112Orientation.signs 5 0x92639362928686326532)) = box12112_13_gram287_run0 := by decide +kernel

private theorem box12112_13_gram287_run : box12112_13_gram286_left.bind (run row12112Orientation.signs 5 0x92639362928686326532) = box12112_13_gram287_run0 :=
  box12112_13_gram287_run0_eq

private def box12112_13_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram287_run0 0 0 2 8 (-78657869258932) false).map Grid.toRows)
private def box12112_13_gram287_left : Option (Grid 12) := box12112_13_gram287_leftRows.map Grid.ofRows
private theorem box12112_13_gram287_left_eq : splitChild? row12112Orientation.signs box12112_13_gram287_run0 0 0 2 8 (-78657869258932) false = box12112_13_gram287_left := by decide +kernel

private def box12112_13_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram287_run0 0 0 2 8 (-78657869258932) true).map Grid.toRows)
private def box12112_13_gram287_right : Option (Grid 12) := box12112_13_gram287_rightRows.map Grid.ofRows
private theorem box12112_13_gram287_right_eq : splitChild? row12112Orientation.signs box12112_13_gram287_run0 0 0 2 8 (-78657869258932) true = box12112_13_gram287_right := by decide +kernel

private def box12112_13_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram287_left.bind (run row12112Orientation.signs 19 0x9276928576837283956386929582936286526598829695869286928595639582658253828632))).map Grid.toRows)
private def box12112_13_gram288_run0 : Option (Grid 12) := box12112_13_gram288_run0Rows.map Grid.ofRows
private theorem box12112_13_gram288_run0_eq : (box12112_13_gram287_left.bind (run row12112Orientation.signs 19 0x9276928576837283956386929582936286526598829695869286928595639582658253828632)) = box12112_13_gram288_run0 := by decide +kernel

private theorem box12112_13_gram288_run : box12112_13_gram287_left.bind (run row12112Orientation.signs 19 0x9276928576837283956386929582936286526598829695869286928595639582658253828632) = box12112_13_gram288_run0 :=
  box12112_13_gram288_run0_eq

def box12112_13_gram288 : Tree 12 := .close 19 0x9276928576837283956386929582936286526598829695869286928595639582658253828632
private theorem box12112_13_gram288_checked : box12112_13_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram287_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram288_run (by decide +kernel)

private def box12112_13_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram287_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_13_gram289_run0 : Option (Grid 12) := box12112_13_gram289_run0Rows.map Grid.ofRows
private theorem box12112_13_gram289_run0_eq : (box12112_13_gram287_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_13_gram289_run0 := by decide +kernel

private theorem box12112_13_gram289_run : box12112_13_gram287_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_13_gram289_run0 :=
  box12112_13_gram289_run0_eq

def box12112_13_gram289 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_13_gram289_checked : box12112_13_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram287_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram289_run (by decide +kernel)

def box12112_13_gram287 : Tree 12 := .split 5 0x92639362928686326532 2 8 (-78657869258932) box12112_13_gram288 box12112_13_gram289
private theorem box12112_13_gram287_checked : box12112_13_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram286_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram287_run box12112_13_gram287_left_eq box12112_13_gram287_right_eq box12112_13_gram288_checked box12112_13_gram289_checked

private def box12112_13_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram286_right.bind (run row12112Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12112_13_gram290_run0 : Option (Grid 12) := box12112_13_gram290_run0Rows.map Grid.ofRows
private theorem box12112_13_gram290_run0_eq : (box12112_13_gram286_right.bind (run row12112Orientation.signs 2 0x61326032)) = box12112_13_gram290_run0 := by decide +kernel

private theorem box12112_13_gram290_run : box12112_13_gram286_right.bind (run row12112Orientation.signs 2 0x61326032) = box12112_13_gram290_run0 :=
  box12112_13_gram290_run0_eq

private def box12112_13_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram290_run0 0 0 2 8 (-78657869258932) false).map Grid.toRows)
private def box12112_13_gram290_left : Option (Grid 12) := box12112_13_gram290_leftRows.map Grid.ofRows
private theorem box12112_13_gram290_left_eq : splitChild? row12112Orientation.signs box12112_13_gram290_run0 0 0 2 8 (-78657869258932) false = box12112_13_gram290_left := by decide +kernel

private def box12112_13_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram290_run0 0 0 2 8 (-78657869258932) true).map Grid.toRows)
private def box12112_13_gram290_right : Option (Grid 12) := box12112_13_gram290_rightRows.map Grid.ofRows
private theorem box12112_13_gram290_right_eq : splitChild? row12112Orientation.signs box12112_13_gram290_run0 0 0 2 8 (-78657869258932) true = box12112_13_gram290_right := by decide +kernel

private def box12112_13_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram290_left.bind (run row12112Orientation.signs 9 0x619464838491439191829362928686328132))).map Grid.toRows)
private def box12112_13_gram291_run0 : Option (Grid 12) := box12112_13_gram291_run0Rows.map Grid.ofRows
private theorem box12112_13_gram291_run0_eq : (box12112_13_gram290_left.bind (run row12112Orientation.signs 9 0x619464838491439191829362928686328132)) = box12112_13_gram291_run0 := by decide +kernel

private theorem box12112_13_gram291_run : box12112_13_gram290_left.bind (run row12112Orientation.signs 9 0x619464838491439191829362928686328132) = box12112_13_gram291_run0 :=
  box12112_13_gram291_run0_eq

def box12112_13_gram291 : Tree 12 := .close 9 0x619464838491439191829362928686328132
private theorem box12112_13_gram291_checked : box12112_13_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram290_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram291_run (by decide +kernel)

private def box12112_13_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram290_right.bind (run row12112Orientation.signs 8 0x61949184842164804285863281328032))).map Grid.toRows)
private def box12112_13_gram292_run0 : Option (Grid 12) := box12112_13_gram292_run0Rows.map Grid.ofRows
private theorem box12112_13_gram292_run0_eq : (box12112_13_gram290_right.bind (run row12112Orientation.signs 8 0x61949184842164804285863281328032)) = box12112_13_gram292_run0 := by decide +kernel

private theorem box12112_13_gram292_run : box12112_13_gram290_right.bind (run row12112Orientation.signs 8 0x61949184842164804285863281328032) = box12112_13_gram292_run0 :=
  box12112_13_gram292_run0_eq

def box12112_13_gram292 : Tree 12 := .close 8 0x61949184842164804285863281328032
private theorem box12112_13_gram292_checked : box12112_13_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram290_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram292_run (by decide +kernel)

def box12112_13_gram290 : Tree 12 := .split 2 0x61326032 2 8 (-78657869258932) box12112_13_gram291 box12112_13_gram292
private theorem box12112_13_gram290_checked : box12112_13_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram286_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram290_run box12112_13_gram290_left_eq box12112_13_gram290_right_eq box12112_13_gram291_checked box12112_13_gram292_checked

def box12112_13_gram286 : Tree 12 := .split 8 0x92714210728371839182865281322130 3 6 (-45203326035237) box12112_13_gram287 box12112_13_gram290
private theorem box12112_13_gram286_checked : box12112_13_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram284_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram286_run box12112_13_gram286_left_eq box12112_13_gram286_right_eq box12112_13_gram287_checked box12112_13_gram290_checked

def box12112_13_gram284 : Tree 12 := .split 0 0x0 2 3 (69568927439072) box12112_13_gram285 box12112_13_gram286
private theorem box12112_13_gram284_checked : box12112_13_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram270_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram284_run box12112_13_gram284_left_eq box12112_13_gram284_right_eq box12112_13_gram285_checked box12112_13_gram286_checked

def box12112_13_gram270 : Tree 12 := .split 5 0x61307263506365326032 2 8 (-90268420643306) box12112_13_gram271 box12112_13_gram284
private theorem box12112_13_gram270_checked : box12112_13_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram260_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram270_run box12112_13_gram270_left_eq box12112_13_gram270_right_eq box12112_13_gram271_checked box12112_13_gram284_checked

def box12112_13_gram260 : Tree 12 := .split 0 0x0 3 6 (-57183195583917) box12112_13_gram261 box12112_13_gram270
private theorem box12112_13_gram260_checked : box12112_13_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram246_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram260_run box12112_13_gram260_left_eq box12112_13_gram260_right_eq box12112_13_gram261_checked box12112_13_gram270_checked

def box12112_13_gram246 : Tree 12 := .split 0 0x0 2 3 (53247655738402) box12112_13_gram247 box12112_13_gram260
private theorem box12112_13_gram246_checked : box12112_13_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram245_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram246_run box12112_13_gram246_left_eq box12112_13_gram246_right_eq box12112_13_gram247_checked box12112_13_gram260_checked

private def box12112_13_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram245_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_13_gram293_run0 : Option (Grid 12) := box12112_13_gram293_run0Rows.map Grid.ofRows
private theorem box12112_13_gram293_run0_eq : (box12112_13_gram245_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_13_gram293_run0 := by decide +kernel

private theorem box12112_13_gram293_run : box12112_13_gram245_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_13_gram293_run0 :=
  box12112_13_gram293_run0_eq

private def box12112_13_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram293_run0 0 0 2 3 (53247655738402) false).map Grid.toRows)
private def box12112_13_gram293_left : Option (Grid 12) := box12112_13_gram293_leftRows.map Grid.ofRows
private theorem box12112_13_gram293_left_eq : splitChild? row12112Orientation.signs box12112_13_gram293_run0 0 0 2 3 (53247655738402) false = box12112_13_gram293_left := by decide +kernel

private def box12112_13_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram293_run0 0 0 2 3 (53247655738402) true).map Grid.toRows)
private def box12112_13_gram293_right : Option (Grid 12) := box12112_13_gram293_rightRows.map Grid.ofRows
private theorem box12112_13_gram293_right_eq : splitChild? row12112Orientation.signs box12112_13_gram293_run0 0 0 2 3 (53247655738402) true = box12112_13_gram293_right := by decide +kernel

private def box12112_13_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram293_left.bind (run row12112Orientation.signs 17 0x63b776836382863263b77683863263b776836382863263b776836382863286526532))).map Grid.toRows)
private def box12112_13_gram294_run0 : Option (Grid 12) := box12112_13_gram294_run0Rows.map Grid.ofRows
private theorem box12112_13_gram294_run0_eq : (box12112_13_gram293_left.bind (run row12112Orientation.signs 17 0x63b776836382863263b77683863263b776836382863263b776836382863286526532)) = box12112_13_gram294_run0 := by decide +kernel

private theorem box12112_13_gram294_run : box12112_13_gram293_left.bind (run row12112Orientation.signs 17 0x63b776836382863263b77683863263b776836382863263b776836382863286526532) = box12112_13_gram294_run0 :=
  box12112_13_gram294_run0_eq

def box12112_13_gram294 : Tree 12 := .close 17 0x63b776836382863263b77683863263b776836382863263b776836382863286526532
private theorem box12112_13_gram294_checked : box12112_13_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram293_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram294_run (by decide +kernel)

private def box12112_13_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram293_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_13_gram295_run0 : Option (Grid 12) := box12112_13_gram295_run0Rows.map Grid.ofRows
private theorem box12112_13_gram295_run0_eq : (box12112_13_gram293_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_13_gram295_run0 := by decide +kernel

private theorem box12112_13_gram295_run : box12112_13_gram293_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_13_gram295_run0 :=
  box12112_13_gram295_run0_eq

def box12112_13_gram295 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_13_gram295_checked : box12112_13_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram293_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram295_run (by decide +kernel)

def box12112_13_gram293 : Tree 12 := .split 1 0x4285 2 3 (53247655738402) box12112_13_gram294 box12112_13_gram295
private theorem box12112_13_gram293_checked : box12112_13_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram245_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram293_run box12112_13_gram293_left_eq box12112_13_gram293_right_eq box12112_13_gram294_checked box12112_13_gram295_checked

def box12112_13_gram245 : Tree 12 := .split 2 0xb2637263 2 8 (-67047317874558) box12112_13_gram246 box12112_13_gram293
theorem box12112_13_gram245_checked : box12112_13_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram244_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram245_run box12112_13_gram245_left_eq box12112_13_gram245_right_eq box12112_13_gram246_checked box12112_13_gram293_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
