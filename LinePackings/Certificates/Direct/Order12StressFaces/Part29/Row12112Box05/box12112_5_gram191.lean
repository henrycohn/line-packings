module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_5_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram190_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_5_gram191_run0 : Option (Grid 12) := box12112_5_gram191_run0Rows.map Grid.ofRows
private theorem box12112_5_gram191_run0_eq : (box12112_5_gram190_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_5_gram191_run0 := by decide +kernel

private theorem box12112_5_gram191_run : box12112_5_gram190_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_5_gram191_run0 :=
  box12112_5_gram191_run0_eq

private def box12112_5_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram191_run0 0 0 2 8 (-63442039038289) false).map Grid.toRows)
private def box12112_5_gram191_left : Option (Grid 12) := box12112_5_gram191_leftRows.map Grid.ofRows
private theorem box12112_5_gram191_left_eq : splitChild? row12112Orientation.signs box12112_5_gram191_run0 0 0 2 8 (-63442039038289) false = box12112_5_gram191_left := by decide +kernel

private def box12112_5_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram191_run0 0 0 2 8 (-63442039038289) true).map Grid.toRows)
private def box12112_5_gram191_right : Option (Grid 12) := box12112_5_gram191_rightRows.map Grid.ofRows
private theorem box12112_5_gram191_right_eq : splitChild? row12112Orientation.signs box12112_5_gram191_run0 0 0 2 8 (-63442039038289) true = box12112_5_gram191_right := by decide +kernel

private theorem box12112_5_gram192_run : box12112_5_gram191_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram191_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram191_left

private def box12112_5_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram191_left 0 0 2 3 (49472263744079) false).map Grid.toRows)
private def box12112_5_gram192_left : Option (Grid 12) := box12112_5_gram192_leftRows.map Grid.ofRows
private theorem box12112_5_gram192_left_eq : splitChild? row12112Orientation.signs box12112_5_gram191_left 0 0 2 3 (49472263744079) false = box12112_5_gram192_left := by decide +kernel

private def box12112_5_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram191_left 0 0 2 3 (49472263744079) true).map Grid.toRows)
private def box12112_5_gram192_right : Option (Grid 12) := box12112_5_gram192_rightRows.map Grid.ofRows
private theorem box12112_5_gram192_right_eq : splitChild? row12112Orientation.signs box12112_5_gram191_left 0 0 2 3 (49472263744079) true = box12112_5_gram192_right := by decide +kernel

private def box12112_5_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram192_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_5_gram193_run0 : Option (Grid 12) := box12112_5_gram193_run0Rows.map Grid.ofRows
private theorem box12112_5_gram193_run0_eq : (box12112_5_gram192_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_5_gram193_run0 := by decide +kernel

private theorem box12112_5_gram193_run : box12112_5_gram192_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_5_gram193_run0 :=
  box12112_5_gram193_run0_eq

private def box12112_5_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram193_run0 0 0 3 6 (-61084450010565) false).map Grid.toRows)
private def box12112_5_gram193_left : Option (Grid 12) := box12112_5_gram193_leftRows.map Grid.ofRows
private theorem box12112_5_gram193_left_eq : splitChild? row12112Orientation.signs box12112_5_gram193_run0 0 0 3 6 (-61084450010565) false = box12112_5_gram193_left := by decide +kernel

private def box12112_5_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram193_run0 0 0 3 6 (-61084450010565) true).map Grid.toRows)
private def box12112_5_gram193_right : Option (Grid 12) := box12112_5_gram193_rightRows.map Grid.ofRows
private theorem box12112_5_gram193_right_eq : splitChild? row12112Orientation.signs box12112_5_gram193_run0 0 0 3 6 (-61084450010565) true = box12112_5_gram193_right := by decide +kernel

private def box12112_5_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram193_left.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_5_gram194_run0 : Option (Grid 12) := box12112_5_gram194_run0Rows.map Grid.ofRows
private theorem box12112_5_gram194_run0_eq : (box12112_5_gram193_left.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_5_gram194_run0 := by decide +kernel

private theorem box12112_5_gram194_run : box12112_5_gram193_left.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_5_gram194_run0 :=
  box12112_5_gram194_run0_eq

private def box12112_5_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram194_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram194_left : Option (Grid 12) := box12112_5_gram194_leftRows.map Grid.ofRows
private theorem box12112_5_gram194_left_eq : splitChild? row12112Orientation.signs box12112_5_gram194_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram194_left := by decide +kernel

private def box12112_5_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram194_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram194_right : Option (Grid 12) := box12112_5_gram194_rightRows.map Grid.ofRows
private theorem box12112_5_gram194_right_eq : splitChild? row12112Orientation.signs box12112_5_gram194_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram194_right := by decide +kernel

private theorem box12112_5_gram195_run : box12112_5_gram194_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram194_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram194_left

private def box12112_5_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram194_left 0 0 2 3 (32881459421013) false).map Grid.toRows)
private def box12112_5_gram195_left : Option (Grid 12) := box12112_5_gram195_leftRows.map Grid.ofRows
private theorem box12112_5_gram195_left_eq : splitChild? row12112Orientation.signs box12112_5_gram194_left 0 0 2 3 (32881459421013) false = box12112_5_gram195_left := by decide +kernel

private def box12112_5_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram194_left 0 0 2 3 (32881459421013) true).map Grid.toRows)
private def box12112_5_gram195_right : Option (Grid 12) := box12112_5_gram195_rightRows.map Grid.ofRows
private theorem box12112_5_gram195_right_eq : splitChild? row12112Orientation.signs box12112_5_gram194_left 0 0 2 3 (32881459421013) true = box12112_5_gram195_right := by decide +kernel

private def box12112_5_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram195_left.bind (run row12112Orientation.signs 26 0x9286927686b376b3b873b387b873b863b387b873b832b387b27676b3b873b372b832b376b2769285768372839563538286326532))).map Grid.toRows)
private def box12112_5_gram196_run0 : Option (Grid 12) := box12112_5_gram196_run0Rows.map Grid.ofRows
private theorem box12112_5_gram196_run0_eq : (box12112_5_gram195_left.bind (run row12112Orientation.signs 26 0x9286927686b376b3b873b387b873b863b387b873b832b387b27676b3b873b372b832b376b2769285768372839563538286326532)) = box12112_5_gram196_run0 := by decide +kernel

private theorem box12112_5_gram196_run : box12112_5_gram195_left.bind (run row12112Orientation.signs 26 0x9286927686b376b3b873b387b873b863b387b873b832b387b27676b3b873b372b832b376b2769285768372839563538286326532) = box12112_5_gram196_run0 :=
  box12112_5_gram196_run0_eq

def box12112_5_gram196 : Tree 12 := .close 26 0x9286927686b376b3b873b387b873b863b387b873b832b387b27676b3b873b372b832b376b2769285768372839563538286326532
private theorem box12112_5_gram196_checked : box12112_5_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram195_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram196_run (by decide +kernel)

private def box12112_5_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram195_right.bind (run row12112Orientation.signs 10 0x6194648040314381918286328132613260322130))).map Grid.toRows)
private def box12112_5_gram197_run0 : Option (Grid 12) := box12112_5_gram197_run0Rows.map Grid.ofRows
private theorem box12112_5_gram197_run0_eq : (box12112_5_gram195_right.bind (run row12112Orientation.signs 10 0x6194648040314381918286328132613260322130)) = box12112_5_gram197_run0 := by decide +kernel

private theorem box12112_5_gram197_run : box12112_5_gram195_right.bind (run row12112Orientation.signs 10 0x6194648040314381918286328132613260322130) = box12112_5_gram197_run0 :=
  box12112_5_gram197_run0_eq

def box12112_5_gram197 : Tree 12 := .close 10 0x6194648040314381918286328132613260322130
private theorem box12112_5_gram197_checked : box12112_5_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram195_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram197_run (by decide +kernel)

def box12112_5_gram195 : Tree 12 := .split 0 0x0 2 3 (32881459421013) box12112_5_gram196 box12112_5_gram197
private theorem box12112_5_gram195_checked : box12112_5_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram194_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram195_run box12112_5_gram195_left_eq box12112_5_gram195_right_eq box12112_5_gram196_checked box12112_5_gram197_checked

private def box12112_5_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram194_right.bind (run row12112Orientation.signs 31 0x9286927686b376b3b873b387b873b863b387b873b863b387b873b832b387b873b832b387b832b387b2969283b8739362b8329286b376b276768372838632))).map Grid.toRows)
private def box12112_5_gram198_run0 : Option (Grid 12) := box12112_5_gram198_run0Rows.map Grid.ofRows
private theorem box12112_5_gram198_run0_eq : (box12112_5_gram194_right.bind (run row12112Orientation.signs 31 0x9286927686b376b3b873b387b873b863b387b873b863b387b873b832b387b873b832b387b832b387b2969283b8739362b8329286b376b276768372838632)) = box12112_5_gram198_run0 := by decide +kernel

private theorem box12112_5_gram198_run : box12112_5_gram194_right.bind (run row12112Orientation.signs 31 0x9286927686b376b3b873b387b873b863b387b873b863b387b873b832b387b873b832b387b832b387b2969283b8739362b8329286b376b276768372838632) = box12112_5_gram198_run0 :=
  box12112_5_gram198_run0_eq

def box12112_5_gram198 : Tree 12 := .close 31 0x9286927686b376b3b873b387b873b863b387b873b863b387b873b832b387b873b832b387b832b387b2969283b8739362b8329286b376b276768372838632
private theorem box12112_5_gram198_checked : box12112_5_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram194_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram198_run (by decide +kernel)

def box12112_5_gram194 : Tree 12 := .split 3 0x6130b2636032 2 8 (-87017731008460) box12112_5_gram195 box12112_5_gram198
private theorem box12112_5_gram194_checked : box12112_5_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram193_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram194_run box12112_5_gram194_left_eq box12112_5_gram194_right_eq box12112_5_gram195_checked box12112_5_gram198_checked

private def box12112_5_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram193_right.bind (run row12112Orientation.signs 4 0x8632865265326130))).map Grid.toRows)
private def box12112_5_gram199_run0 : Option (Grid 12) := box12112_5_gram199_run0Rows.map Grid.ofRows
private theorem box12112_5_gram199_run0_eq : (box12112_5_gram193_right.bind (run row12112Orientation.signs 4 0x8632865265326130)) = box12112_5_gram199_run0 := by decide +kernel

private theorem box12112_5_gram199_run : box12112_5_gram193_right.bind (run row12112Orientation.signs 4 0x8632865265326130) = box12112_5_gram199_run0 :=
  box12112_5_gram199_run0_eq

private def box12112_5_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram199_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram199_left : Option (Grid 12) := box12112_5_gram199_leftRows.map Grid.ofRows
private theorem box12112_5_gram199_left_eq : splitChild? row12112Orientation.signs box12112_5_gram199_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram199_left := by decide +kernel

private def box12112_5_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram199_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram199_right : Option (Grid 12) := box12112_5_gram199_rightRows.map Grid.ofRows
private theorem box12112_5_gram199_right_eq : splitChild? row12112Orientation.signs box12112_5_gram199_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram199_right := by decide +kernel

private theorem box12112_5_gram200_run : box12112_5_gram199_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram199_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram199_left

private def box12112_5_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram199_left 0 0 2 3 (32881459421013) false).map Grid.toRows)
private def box12112_5_gram200_left : Option (Grid 12) := box12112_5_gram200_leftRows.map Grid.ofRows
private theorem box12112_5_gram200_left_eq : splitChild? row12112Orientation.signs box12112_5_gram199_left 0 0 2 3 (32881459421013) false = box12112_5_gram200_left := by decide +kernel

private def box12112_5_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram199_left 0 0 2 3 (32881459421013) true).map Grid.toRows)
private def box12112_5_gram200_right : Option (Grid 12) := box12112_5_gram200_rightRows.map Grid.ofRows
private theorem box12112_5_gram200_right_eq : splitChild? row12112Orientation.signs box12112_5_gram199_left 0 0 2 3 (32881459421013) true = box12112_5_gram200_right := by decide +kernel

private def box12112_5_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram200_left.bind (run row12112Orientation.signs 11 0x32b772b6b273b263b37263b7b27676837283b2638632))).map Grid.toRows)
private def box12112_5_gram201_run0 : Option (Grid 12) := box12112_5_gram201_run0Rows.map Grid.ofRows
private theorem box12112_5_gram201_run0_eq : (box12112_5_gram200_left.bind (run row12112Orientation.signs 11 0x32b772b6b273b263b37263b7b27676837283b2638632)) = box12112_5_gram201_run0 := by decide +kernel

private theorem box12112_5_gram201_run : box12112_5_gram200_left.bind (run row12112Orientation.signs 11 0x32b772b6b273b263b37263b7b27676837283b2638632) = box12112_5_gram201_run0 :=
  box12112_5_gram201_run0_eq

def box12112_5_gram201 : Tree 12 := .close 11 0x32b772b6b273b263b37263b7b27676837283b2638632
private theorem box12112_5_gram201_checked : box12112_5_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram200_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram201_run (by decide +kernel)

private def box12112_5_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram200_right.bind (run row12112Orientation.signs 9 0x619464804031438191828132613260322130))).map Grid.toRows)
private def box12112_5_gram202_run0 : Option (Grid 12) := box12112_5_gram202_run0Rows.map Grid.ofRows
private theorem box12112_5_gram202_run0_eq : (box12112_5_gram200_right.bind (run row12112Orientation.signs 9 0x619464804031438191828132613260322130)) = box12112_5_gram202_run0 := by decide +kernel

private theorem box12112_5_gram202_run : box12112_5_gram200_right.bind (run row12112Orientation.signs 9 0x619464804031438191828132613260322130) = box12112_5_gram202_run0 :=
  box12112_5_gram202_run0_eq

def box12112_5_gram202 : Tree 12 := .close 9 0x619464804031438191828132613260322130
private theorem box12112_5_gram202_checked : box12112_5_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram200_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram202_run (by decide +kernel)

def box12112_5_gram200 : Tree 12 := .split 0 0x0 2 3 (32881459421013) box12112_5_gram201 box12112_5_gram202
private theorem box12112_5_gram200_checked : box12112_5_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram199_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram200_run box12112_5_gram200_left_eq box12112_5_gram200_right_eq box12112_5_gram201_checked box12112_5_gram202_checked

private def box12112_5_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram199_right.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632))).map Grid.toRows)
private def box12112_5_gram203_run0 : Option (Grid 12) := box12112_5_gram203_run0Rows.map Grid.ofRows
private theorem box12112_5_gram203_run0_eq : (box12112_5_gram199_right.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632)) = box12112_5_gram203_run0 := by decide +kernel

private theorem box12112_5_gram203_run : box12112_5_gram199_right.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632) = box12112_5_gram203_run0 :=
  box12112_5_gram203_run0_eq

def box12112_5_gram203 : Tree 12 := .close 11 0x32b772b6b2767683b273863263b7b376768372838632
private theorem box12112_5_gram203_checked : box12112_5_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram199_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram203_run (by decide +kernel)

def box12112_5_gram199 : Tree 12 := .split 4 0x8632865265326130 2 8 (-87017731008460) box12112_5_gram200 box12112_5_gram203
private theorem box12112_5_gram199_checked : box12112_5_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram193_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram199_run box12112_5_gram199_left_eq box12112_5_gram199_right_eq box12112_5_gram200_checked box12112_5_gram203_checked

def box12112_5_gram193 : Tree 12 := .split 3 0x865265326032 3 6 (-61084450010565) box12112_5_gram194 box12112_5_gram199
private theorem box12112_5_gram193_checked : box12112_5_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram192_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram193_run box12112_5_gram193_left_eq box12112_5_gram193_right_eq box12112_5_gram194_checked box12112_5_gram199_checked

private def box12112_5_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram192_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_5_gram204_run0 : Option (Grid 12) := box12112_5_gram204_run0Rows.map Grid.ofRows
private theorem box12112_5_gram204_run0_eq : (box12112_5_gram192_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_5_gram204_run0 := by decide +kernel

private theorem box12112_5_gram204_run : box12112_5_gram192_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_5_gram204_run0 :=
  box12112_5_gram204_run0_eq

private def box12112_5_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram204_run0 0 0 3 6 (-61084450010565) false).map Grid.toRows)
private def box12112_5_gram204_left : Option (Grid 12) := box12112_5_gram204_leftRows.map Grid.ofRows
private theorem box12112_5_gram204_left_eq : splitChild? row12112Orientation.signs box12112_5_gram204_run0 0 0 3 6 (-61084450010565) false = box12112_5_gram204_left := by decide +kernel

private def box12112_5_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram204_run0 0 0 3 6 (-61084450010565) true).map Grid.toRows)
private def box12112_5_gram204_right : Option (Grid 12) := box12112_5_gram204_rightRows.map Grid.ofRows
private theorem box12112_5_gram204_right_eq : splitChild? row12112Orientation.signs box12112_5_gram204_run0 0 0 3 6 (-61084450010565) true = box12112_5_gram204_right := by decide +kernel

private def box12112_5_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram204_left.bind (run row12112Orientation.signs 5 0x51207263506365326032))).map Grid.toRows)
private def box12112_5_gram205_run0 : Option (Grid 12) := box12112_5_gram205_run0Rows.map Grid.ofRows
private theorem box12112_5_gram205_run0_eq : (box12112_5_gram204_left.bind (run row12112Orientation.signs 5 0x51207263506365326032)) = box12112_5_gram205_run0 := by decide +kernel

private theorem box12112_5_gram205_run : box12112_5_gram204_left.bind (run row12112Orientation.signs 5 0x51207263506365326032) = box12112_5_gram205_run0 :=
  box12112_5_gram205_run0_eq

private def box12112_5_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram205_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram205_left : Option (Grid 12) := box12112_5_gram205_leftRows.map Grid.ofRows
private theorem box12112_5_gram205_left_eq : splitChild? row12112Orientation.signs box12112_5_gram205_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram205_left := by decide +kernel

private def box12112_5_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram205_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram205_right : Option (Grid 12) := box12112_5_gram205_rightRows.map Grid.ofRows
private theorem box12112_5_gram205_right_eq : splitChild? row12112Orientation.signs box12112_5_gram205_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram205_right := by decide +kernel

private def box12112_5_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram205_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_5_gram206_run0 : Option (Grid 12) := box12112_5_gram206_run0Rows.map Grid.ofRows
private theorem box12112_5_gram206_run0_eq : (box12112_5_gram205_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_5_gram206_run0 := by decide +kernel

private theorem box12112_5_gram206_run : box12112_5_gram205_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_5_gram206_run0 :=
  box12112_5_gram206_run0_eq

private def box12112_5_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram206_run0 0 0 2 3 (66063068067145) false).map Grid.toRows)
private def box12112_5_gram206_left : Option (Grid 12) := box12112_5_gram206_leftRows.map Grid.ofRows
private theorem box12112_5_gram206_left_eq : splitChild? row12112Orientation.signs box12112_5_gram206_run0 0 0 2 3 (66063068067145) false = box12112_5_gram206_left := by decide +kernel

private def box12112_5_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram206_run0 0 0 2 3 (66063068067145) true).map Grid.toRows)
private def box12112_5_gram206_right : Option (Grid 12) := box12112_5_gram206_rightRows.map Grid.ofRows
private theorem box12112_5_gram206_right_eq : splitChild? row12112Orientation.signs box12112_5_gram206_run0 0 0 2 3 (66063068067145) true = box12112_5_gram206_right := by decide +kernel

private def box12112_5_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram206_left.bind (run row12112Orientation.signs 12 0x829686526598928595635382956293628632653292712130))).map Grid.toRows)
private def box12112_5_gram207_run0 : Option (Grid 12) := box12112_5_gram207_run0Rows.map Grid.ofRows
private theorem box12112_5_gram207_run0_eq : (box12112_5_gram206_left.bind (run row12112Orientation.signs 12 0x829686526598928595635382956293628632653292712130)) = box12112_5_gram207_run0 := by decide +kernel

private theorem box12112_5_gram207_run : box12112_5_gram206_left.bind (run row12112Orientation.signs 12 0x829686526598928595635382956293628632653292712130) = box12112_5_gram207_run0 :=
  box12112_5_gram207_run0_eq

def box12112_5_gram207 : Tree 12 := .close 12 0x829686526598928595635382956293628632653292712130
private theorem box12112_5_gram207_checked : box12112_5_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram206_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram207_run (by decide +kernel)

private def box12112_5_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram206_right.bind (run row12112Orientation.signs 9 0x829692859563956293628632653292712130))).map Grid.toRows)
private def box12112_5_gram208_run0 : Option (Grid 12) := box12112_5_gram208_run0Rows.map Grid.ofRows
private theorem box12112_5_gram208_run0_eq : (box12112_5_gram206_right.bind (run row12112Orientation.signs 9 0x829692859563956293628632653292712130)) = box12112_5_gram208_run0 := by decide +kernel

private theorem box12112_5_gram208_run : box12112_5_gram206_right.bind (run row12112Orientation.signs 9 0x829692859563956293628632653292712130) = box12112_5_gram208_run0 :=
  box12112_5_gram208_run0_eq

def box12112_5_gram208 : Tree 12 := .close 9 0x829692859563956293628632653292712130
private theorem box12112_5_gram208_checked : box12112_5_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram206_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram208_run (by decide +kernel)

def box12112_5_gram206 : Tree 12 := .split 1 0x7283 2 3 (66063068067145) box12112_5_gram207 box12112_5_gram208
private theorem box12112_5_gram206_checked : box12112_5_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram205_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram206_run box12112_5_gram206_left_eq box12112_5_gram206_right_eq box12112_5_gram207_checked box12112_5_gram208_checked

private def box12112_5_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram205_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_5_gram209_run0 : Option (Grid 12) := box12112_5_gram209_run0Rows.map Grid.ofRows
private theorem box12112_5_gram209_run0_eq : (box12112_5_gram205_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_5_gram209_run0 := by decide +kernel

private theorem box12112_5_gram209_run : box12112_5_gram205_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_5_gram209_run0 :=
  box12112_5_gram209_run0_eq

private def box12112_5_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram209_run0 0 0 2 3 (66063068067145) false).map Grid.toRows)
private def box12112_5_gram209_left : Option (Grid 12) := box12112_5_gram209_leftRows.map Grid.ofRows
private theorem box12112_5_gram209_left_eq : splitChild? row12112Orientation.signs box12112_5_gram209_run0 0 0 2 3 (66063068067145) false = box12112_5_gram209_left := by decide +kernel

private def box12112_5_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram209_run0 0 0 2 3 (66063068067145) true).map Grid.toRows)
private def box12112_5_gram209_right : Option (Grid 12) := box12112_5_gram209_rightRows.map Grid.ofRows
private theorem box12112_5_gram209_right_eq : splitChild? row12112Orientation.signs box12112_5_gram209_run0 0 0 2 3 (66063068067145) true = box12112_5_gram209_right := by decide +kernel

private def box12112_5_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram209_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104031863243818652653281322130))).map Grid.toRows)
private def box12112_5_gram210_run0 : Option (Grid 12) := box12112_5_gram210_run0Rows.map Grid.ofRows
private theorem box12112_5_gram210_run0_eq : (box12112_5_gram209_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104031863243818652653281322130)) = box12112_5_gram210_run0 := by decide +kernel

private theorem box12112_5_gram210_run : box12112_5_gram209_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104031863243818652653281322130) = box12112_5_gram210_run0 :=
  box12112_5_gram210_run0_eq

def box12112_5_gram210 : Tree 12 := .close 13 0x8642428184314321431042104031863243818652653281322130
private theorem box12112_5_gram210_checked : box12112_5_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram209_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram210_run (by decide +kernel)

private def box12112_5_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram209_right.bind (run row12112Orientation.signs 32 0x6194648084a9a985956365829382a821a285a194a1829182a82186909286a1829071a2518690a194918293629062907192869182905286329286956395628652653270325032927172837183538251828632813261325132803260322130))).map Grid.toRows)
private def box12112_5_gram211_run0 : Option (Grid 12) := box12112_5_gram211_run0Rows.map Grid.ofRows
private theorem box12112_5_gram211_run0_eq : (box12112_5_gram209_right.bind (run row12112Orientation.signs 32 0x6194648084a9a985956365829382a821a285a194a1829182a82186909286a1829071a2518690a194918293629062907192869182905286329286956395628652653270325032927172837183538251828632813261325132803260322130)) = box12112_5_gram211_run0 := by decide +kernel

private def box12112_5_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram211_run0.bind (run row12112Orientation.signs 15 0x6194648084a9a985956365829382a821a285a194a1829182a82186909286))).map Grid.toRows)
private def box12112_5_gram211_run32 : Option (Grid 12) := box12112_5_gram211_run32Rows.map Grid.ofRows
private theorem box12112_5_gram211_run32_eq : (box12112_5_gram211_run0.bind (run row12112Orientation.signs 15 0x6194648084a9a985956365829382a821a285a194a1829182a82186909286)) = box12112_5_gram211_run32 := by decide +kernel

private theorem box12112_5_gram211_run : box12112_5_gram209_right.bind (run row12112Orientation.signs 47 0x6194648084a9a985956365829382a821a285a194a1829182a82186909286a1829071a2518690a194918293629062907192869182905286329286956395628652653270325032927172837183538251828632813261325132803260322130) = box12112_5_gram211_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x6194648084a9a985956365829382a821a285a194a1829182a82186909286a1829071a2518690a194918293629062907192869182905286329286956395628652653270325032927172837183538251828632813261325132803260322130 box12112_5_gram211_run0_eq (box12112_5_gram211_run32_eq)

def box12112_5_gram211 : Tree 12 := .close 47 0x6194648084a9a985956365829382a821a285a194a1829182a82186909286a1829071a2518690a194918293629062907192869182905286329286956395628652653270325032927172837183538251828632813261325132803260322130
private theorem box12112_5_gram211_checked : box12112_5_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram209_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram211_run (by decide +kernel)

def box12112_5_gram209 : Tree 12 := .split 1 0x4285 2 3 (66063068067145) box12112_5_gram210 box12112_5_gram211
private theorem box12112_5_gram209_checked : box12112_5_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram205_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram209_run box12112_5_gram209_left_eq box12112_5_gram209_right_eq box12112_5_gram210_checked box12112_5_gram211_checked

def box12112_5_gram205 : Tree 12 := .split 5 0x51207263506365326032 2 8 (-87017731008460) box12112_5_gram206 box12112_5_gram209
private theorem box12112_5_gram205_checked : box12112_5_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram204_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram205_run box12112_5_gram205_left_eq box12112_5_gram205_right_eq box12112_5_gram206_checked box12112_5_gram209_checked

private def box12112_5_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram204_right.bind (run row12112Orientation.signs 4 0x5120726350636532))).map Grid.toRows)
private def box12112_5_gram212_run0 : Option (Grid 12) := box12112_5_gram212_run0Rows.map Grid.ofRows
private theorem box12112_5_gram212_run0_eq : (box12112_5_gram204_right.bind (run row12112Orientation.signs 4 0x5120726350636532)) = box12112_5_gram212_run0 := by decide +kernel

private theorem box12112_5_gram212_run : box12112_5_gram204_right.bind (run row12112Orientation.signs 4 0x5120726350636532) = box12112_5_gram212_run0 :=
  box12112_5_gram212_run0_eq

private def box12112_5_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram212_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram212_left : Option (Grid 12) := box12112_5_gram212_leftRows.map Grid.ofRows
private theorem box12112_5_gram212_left_eq : splitChild? row12112Orientation.signs box12112_5_gram212_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram212_left := by decide +kernel

private def box12112_5_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram212_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram212_right : Option (Grid 12) := box12112_5_gram212_rightRows.map Grid.ofRows
private theorem box12112_5_gram212_right_eq : splitChild? row12112Orientation.signs box12112_5_gram212_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram212_right := by decide +kernel

private theorem box12112_5_gram213_run : box12112_5_gram212_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram212_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram212_left

private def box12112_5_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram212_left 0 0 2 3 (66063068067145) false).map Grid.toRows)
private def box12112_5_gram213_left : Option (Grid 12) := box12112_5_gram213_leftRows.map Grid.ofRows
private theorem box12112_5_gram213_left_eq : splitChild? row12112Orientation.signs box12112_5_gram212_left 0 0 2 3 (66063068067145) false = box12112_5_gram213_left := by decide +kernel

private def box12112_5_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram212_left 0 0 2 3 (66063068067145) true).map Grid.toRows)
private def box12112_5_gram213_right : Option (Grid 12) := box12112_5_gram213_rightRows.map Grid.ofRows
private theorem box12112_5_gram213_right_eq : splitChild? row12112Orientation.signs box12112_5_gram212_left 0 0 2 3 (66063068067145) true = box12112_5_gram213_right := by decide +kernel

private def box12112_5_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram213_left.bind (run row12112Orientation.signs 9 0x9271b1657283518286526532813251322130))).map Grid.toRows)
private def box12112_5_gram214_run0 : Option (Grid 12) := box12112_5_gram214_run0Rows.map Grid.ofRows
private theorem box12112_5_gram214_run0_eq : (box12112_5_gram213_left.bind (run row12112Orientation.signs 9 0x9271b1657283518286526532813251322130)) = box12112_5_gram214_run0 := by decide +kernel

private theorem box12112_5_gram214_run : box12112_5_gram213_left.bind (run row12112Orientation.signs 9 0x9271b1657283518286526532813251322130) = box12112_5_gram214_run0 :=
  box12112_5_gram214_run0_eq

private def box12112_5_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram214_run0 0 0 3 6 (-48994420880116) false).map Grid.toRows)
private def box12112_5_gram214_left : Option (Grid 12) := box12112_5_gram214_leftRows.map Grid.ofRows
private theorem box12112_5_gram214_left_eq : splitChild? row12112Orientation.signs box12112_5_gram214_run0 0 0 3 6 (-48994420880116) false = box12112_5_gram214_left := by decide +kernel

private def box12112_5_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram214_run0 0 0 3 6 (-48994420880116) true).map Grid.toRows)
private def box12112_5_gram214_right : Option (Grid 12) := box12112_5_gram214_rightRows.map Grid.ofRows
private theorem box12112_5_gram214_right_eq : splitChild? row12112Orientation.signs box12112_5_gram214_run0 0 0 3 6 (-48994420880116) true = box12112_5_gram214_right := by decide +kernel

private def box12112_5_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram214_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b2767683b263936286326532))).map Grid.toRows)
private def box12112_5_gram215_run0 : Option (Grid 12) := box12112_5_gram215_run0Rows.map Grid.ofRows
private theorem box12112_5_gram215_run0_eq : (box12112_5_gram214_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b2767683b263936286326532)) = box12112_5_gram215_run0 := by decide +kernel

private theorem box12112_5_gram215_run : box12112_5_gram214_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b2767683b263936286326532) = box12112_5_gram215_run0 :=
  box12112_5_gram215_run0_eq

private def box12112_5_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram215_run0 0 0 2 8 (-98805576993545) false).map Grid.toRows)
private def box12112_5_gram215_left : Option (Grid 12) := box12112_5_gram215_leftRows.map Grid.ofRows
private theorem box12112_5_gram215_left_eq : splitChild? row12112Orientation.signs box12112_5_gram215_run0 0 0 2 8 (-98805576993545) false = box12112_5_gram215_left := by decide +kernel

private def box12112_5_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram215_run0 0 0 2 8 (-98805576993545) true).map Grid.toRows)
private def box12112_5_gram215_right : Option (Grid 12) := box12112_5_gram215_rightRows.map Grid.ofRows
private theorem box12112_5_gram215_right_eq : splitChild? row12112Orientation.signs box12112_5_gram215_run0 0 0 2 8 (-98805576993545) true = box12112_5_gram215_right := by decide +kernel

private def box12112_5_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram215_left.bind (run row12112Orientation.signs 6 0x829692859563958265828632))).map Grid.toRows)
private def box12112_5_gram216_run0 : Option (Grid 12) := box12112_5_gram216_run0Rows.map Grid.ofRows
private theorem box12112_5_gram216_run0_eq : (box12112_5_gram215_left.bind (run row12112Orientation.signs 6 0x829692859563958265828632)) = box12112_5_gram216_run0 := by decide +kernel

private theorem box12112_5_gram216_run : box12112_5_gram215_left.bind (run row12112Orientation.signs 6 0x829692859563958265828632) = box12112_5_gram216_run0 :=
  box12112_5_gram216_run0_eq

def box12112_5_gram216 : Tree 12 := .close 6 0x829692859563958265828632
private theorem box12112_5_gram216_checked : box12112_5_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram215_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram216_run (by decide +kernel)

private def box12112_5_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram215_right.bind (run row12112Orientation.signs 16 0x98628632829692869276928576b3768372839563958265825382b37286327281))).map Grid.toRows)
private def box12112_5_gram217_run0 : Option (Grid 12) := box12112_5_gram217_run0Rows.map Grid.ofRows
private theorem box12112_5_gram217_run0_eq : (box12112_5_gram215_right.bind (run row12112Orientation.signs 16 0x98628632829692869276928576b3768372839563958265825382b37286327281)) = box12112_5_gram217_run0 := by decide +kernel

private theorem box12112_5_gram217_run : box12112_5_gram215_right.bind (run row12112Orientation.signs 16 0x98628632829692869276928576b3768372839563958265825382b37286327281) = box12112_5_gram217_run0 :=
  box12112_5_gram217_run0_eq

def box12112_5_gram217 : Tree 12 := .close 16 0x98628632829692869276928576b3768372839563958265825382b37286327281
private theorem box12112_5_gram217_checked : box12112_5_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram215_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram217_run (by decide +kernel)

def box12112_5_gram215 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b2767683b263936286326532 2 8 (-98805576993545) box12112_5_gram216 box12112_5_gram217
private theorem box12112_5_gram215_checked : box12112_5_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram214_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram215_run box12112_5_gram215_left_eq box12112_5_gram215_right_eq box12112_5_gram216_checked box12112_5_gram217_checked

private def box12112_5_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram214_right.bind (run row12112Orientation.signs 32 0x21b7b28772969286b1a5a19476b3b8738673b563b2639182b1327132b387928676b3b8738673b8637263b38776b3b873b863b387b873b863b387b873b863b372b263b372b2767683b2639263936286326532))).map Grid.toRows)
private def box12112_5_gram218_run0 : Option (Grid 12) := box12112_5_gram218_run0Rows.map Grid.ofRows
private theorem box12112_5_gram218_run0_eq : (box12112_5_gram214_right.bind (run row12112Orientation.signs 32 0x21b7b28772969286b1a5a19476b3b8738673b563b2639182b1327132b387928676b3b8738673b8637263b38776b3b873b863b387b873b863b387b873b863b372b263b372b2767683b2639263936286326532)) = box12112_5_gram218_run0 := by decide +kernel

private def box12112_5_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram218_run0.bind (run row12112Orientation.signs 9 0x21b7b28772969286b1a5a19476b3b8738673))).map Grid.toRows)
private def box12112_5_gram218_run32 : Option (Grid 12) := box12112_5_gram218_run32Rows.map Grid.ofRows
private theorem box12112_5_gram218_run32_eq : (box12112_5_gram218_run0.bind (run row12112Orientation.signs 9 0x21b7b28772969286b1a5a19476b3b8738673)) = box12112_5_gram218_run32 := by decide +kernel

private theorem box12112_5_gram218_run : box12112_5_gram214_right.bind (run row12112Orientation.signs 41 0x21b7b28772969286b1a5a19476b3b8738673b563b2639182b1327132b387928676b3b8738673b8637263b38776b3b873b863b387b873b863b387b873b863b372b263b372b2767683b2639263936286326532) = box12112_5_gram218_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x21b7b28772969286b1a5a19476b3b8738673b563b2639182b1327132b387928676b3b8738673b8637263b38776b3b873b863b387b873b863b387b873b863b372b263b372b2767683b2639263936286326532 box12112_5_gram218_run0_eq (box12112_5_gram218_run32_eq)

def box12112_5_gram218 : Tree 12 := .close 41 0x21b7b28772969286b1a5a19476b3b8738673b563b2639182b1327132b387928676b3b8738673b8637263b38776b3b873b863b387b873b863b387b873b863b372b263b372b2767683b2639263936286326532
private theorem box12112_5_gram218_checked : box12112_5_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram214_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram218_run (by decide +kernel)

def box12112_5_gram214 : Tree 12 := .split 9 0x9271b1657283518286526532813251322130 3 6 (-48994420880116) box12112_5_gram215 box12112_5_gram218
private theorem box12112_5_gram214_checked : box12112_5_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram213_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram214_run box12112_5_gram214_left_eq box12112_5_gram214_right_eq box12112_5_gram215_checked box12112_5_gram218_checked

private def box12112_5_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram213_right.bind (run row12112Orientation.signs 13 0x9071902191828132713270329271728381528632513280322130))).map Grid.toRows)
private def box12112_5_gram219_run0 : Option (Grid 12) := box12112_5_gram219_run0Rows.map Grid.ofRows
private theorem box12112_5_gram219_run0_eq : (box12112_5_gram213_right.bind (run row12112Orientation.signs 13 0x9071902191828132713270329271728381528632513280322130)) = box12112_5_gram219_run0 := by decide +kernel

private theorem box12112_5_gram219_run : box12112_5_gram213_right.bind (run row12112Orientation.signs 13 0x9071902191828132713270329271728381528632513280322130) = box12112_5_gram219_run0 :=
  box12112_5_gram219_run0_eq

private def box12112_5_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram219_run0 0 0 3 6 (-48994420880116) false).map Grid.toRows)
private def box12112_5_gram219_left : Option (Grid 12) := box12112_5_gram219_leftRows.map Grid.ofRows
private theorem box12112_5_gram219_left_eq : splitChild? row12112Orientation.signs box12112_5_gram219_run0 0 0 3 6 (-48994420880116) false = box12112_5_gram219_left := by decide +kernel

private def box12112_5_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram219_run0 0 0 3 6 (-48994420880116) true).map Grid.toRows)
private def box12112_5_gram219_right : Option (Grid 12) := box12112_5_gram219_rightRows.map Grid.ofRows
private theorem box12112_5_gram219_right_eq : splitChild? row12112Orientation.signs box12112_5_gram219_run0 0 0 3 6 (-48994420880116) true = box12112_5_gram219_right := by decide +kernel

private def box12112_5_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram219_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_5_gram220_run0 : Option (Grid 12) := box12112_5_gram220_run0Rows.map Grid.ofRows
private theorem box12112_5_gram220_run0_eq : (box12112_5_gram219_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_5_gram220_run0 := by decide +kernel

private theorem box12112_5_gram220_run : box12112_5_gram219_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_5_gram220_run0 :=
  box12112_5_gram220_run0_eq

def box12112_5_gram220 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_5_gram220_checked : box12112_5_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram219_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram220_run (by decide +kernel)

private def box12112_5_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram219_right.bind (run row12112Orientation.signs 15 0x839693868690906380639362869092868063869086739073936276326032))).map Grid.toRows)
private def box12112_5_gram221_run0 : Option (Grid 12) := box12112_5_gram221_run0Rows.map Grid.ofRows
private theorem box12112_5_gram221_run0_eq : (box12112_5_gram219_right.bind (run row12112Orientation.signs 15 0x839693868690906380639362869092868063869086739073936276326032)) = box12112_5_gram221_run0 := by decide +kernel

private theorem box12112_5_gram221_run : box12112_5_gram219_right.bind (run row12112Orientation.signs 15 0x839693868690906380639362869092868063869086739073936276326032) = box12112_5_gram221_run0 :=
  box12112_5_gram221_run0_eq

def box12112_5_gram221 : Tree 12 := .close 15 0x839693868690906380639362869092868063869086739073936276326032
private theorem box12112_5_gram221_checked : box12112_5_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram219_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram221_run (by decide +kernel)

def box12112_5_gram219 : Tree 12 := .split 13 0x9071902191828132713270329271728381528632513280322130 3 6 (-48994420880116) box12112_5_gram220 box12112_5_gram221
private theorem box12112_5_gram219_checked : box12112_5_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram213_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram219_run box12112_5_gram219_left_eq box12112_5_gram219_right_eq box12112_5_gram220_checked box12112_5_gram221_checked

def box12112_5_gram213 : Tree 12 := .split 0 0x0 2 3 (66063068067145) box12112_5_gram214 box12112_5_gram219
private theorem box12112_5_gram213_checked : box12112_5_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram212_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram213_run box12112_5_gram213_left_eq box12112_5_gram213_right_eq box12112_5_gram214_checked box12112_5_gram219_checked

private def box12112_5_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram212_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_5_gram222_run0 : Option (Grid 12) := box12112_5_gram222_run0Rows.map Grid.ofRows
private theorem box12112_5_gram222_run0_eq : (box12112_5_gram212_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_5_gram222_run0 := by decide +kernel

private theorem box12112_5_gram222_run : box12112_5_gram212_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_5_gram222_run0 :=
  box12112_5_gram222_run0_eq

private def box12112_5_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram222_run0 0 0 2 3 (66063068067145) false).map Grid.toRows)
private def box12112_5_gram222_left : Option (Grid 12) := box12112_5_gram222_leftRows.map Grid.ofRows
private theorem box12112_5_gram222_left_eq : splitChild? row12112Orientation.signs box12112_5_gram222_run0 0 0 2 3 (66063068067145) false = box12112_5_gram222_left := by decide +kernel

private def box12112_5_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram222_run0 0 0 2 3 (66063068067145) true).map Grid.toRows)
private def box12112_5_gram222_right : Option (Grid 12) := box12112_5_gram222_rightRows.map Grid.ofRows
private theorem box12112_5_gram222_right_eq : splitChild? row12112Orientation.signs box12112_5_gram222_run0 0 0 2 3 (66063068067145) true = box12112_5_gram222_right := by decide +kernel

private def box12112_5_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram222_left.bind (run row12112Orientation.signs 16 0x4321421042854381846140316194438164809182863281326132803260322130))).map Grid.toRows)
private def box12112_5_gram223_run0 : Option (Grid 12) := box12112_5_gram223_run0Rows.map Grid.ofRows
private theorem box12112_5_gram223_run0_eq : (box12112_5_gram222_left.bind (run row12112Orientation.signs 16 0x4321421042854381846140316194438164809182863281326132803260322130)) = box12112_5_gram223_run0 := by decide +kernel

private theorem box12112_5_gram223_run : box12112_5_gram222_left.bind (run row12112Orientation.signs 16 0x4321421042854381846140316194438164809182863281326132803260322130) = box12112_5_gram223_run0 :=
  box12112_5_gram223_run0_eq

def box12112_5_gram223 : Tree 12 := .close 16 0x4321421042854381846140316194438164809182863281326132803260322130
private theorem box12112_5_gram223_checked : box12112_5_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram222_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram223_run (by decide +kernel)

private def box12112_5_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram222_right.bind (run row12112Orientation.signs 2 0x81322130))).map Grid.toRows)
private def box12112_5_gram224_run0 : Option (Grid 12) := box12112_5_gram224_run0Rows.map Grid.ofRows
private theorem box12112_5_gram224_run0_eq : (box12112_5_gram222_right.bind (run row12112Orientation.signs 2 0x81322130)) = box12112_5_gram224_run0 := by decide +kernel

private theorem box12112_5_gram224_run : box12112_5_gram222_right.bind (run row12112Orientation.signs 2 0x81322130) = box12112_5_gram224_run0 :=
  box12112_5_gram224_run0_eq

private def box12112_5_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram224_run0 0 0 3 6 (-48994420880116) false).map Grid.toRows)
private def box12112_5_gram224_left : Option (Grid 12) := box12112_5_gram224_leftRows.map Grid.ofRows
private theorem box12112_5_gram224_left_eq : splitChild? row12112Orientation.signs box12112_5_gram224_run0 0 0 3 6 (-48994420880116) false = box12112_5_gram224_left := by decide +kernel

private def box12112_5_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram224_run0 0 0 3 6 (-48994420880116) true).map Grid.toRows)
private def box12112_5_gram224_right : Option (Grid 12) := box12112_5_gram224_rightRows.map Grid.ofRows
private theorem box12112_5_gram224_right_eq : splitChild? row12112Orientation.signs box12112_5_gram224_run0 0 0 3 6 (-48994420880116) true = box12112_5_gram224_right := by decide +kernel

private def box12112_5_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram224_left.bind (run row12112Orientation.signs 8 0x63216194918264808063863261326032))).map Grid.toRows)
private def box12112_5_gram225_run0 : Option (Grid 12) := box12112_5_gram225_run0Rows.map Grid.ofRows
private theorem box12112_5_gram225_run0_eq : (box12112_5_gram224_left.bind (run row12112Orientation.signs 8 0x63216194918264808063863261326032)) = box12112_5_gram225_run0 := by decide +kernel

private theorem box12112_5_gram225_run : box12112_5_gram224_left.bind (run row12112Orientation.signs 8 0x63216194918264808063863261326032) = box12112_5_gram225_run0 :=
  box12112_5_gram225_run0_eq

def box12112_5_gram225 : Tree 12 := .close 8 0x63216194918264808063863261326032
private theorem box12112_5_gram225_checked : box12112_5_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram224_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram225_run (by decide +kernel)

private def box12112_5_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram224_right.bind (run row12112Orientation.signs 8 0x63216194918264808063863261326032))).map Grid.toRows)
private def box12112_5_gram226_run0 : Option (Grid 12) := box12112_5_gram226_run0Rows.map Grid.ofRows
private theorem box12112_5_gram226_run0_eq : (box12112_5_gram224_right.bind (run row12112Orientation.signs 8 0x63216194918264808063863261326032)) = box12112_5_gram226_run0 := by decide +kernel

private theorem box12112_5_gram226_run : box12112_5_gram224_right.bind (run row12112Orientation.signs 8 0x63216194918264808063863261326032) = box12112_5_gram226_run0 :=
  box12112_5_gram226_run0_eq

def box12112_5_gram226 : Tree 12 := .close 8 0x63216194918264808063863261326032
private theorem box12112_5_gram226_checked : box12112_5_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram224_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram226_run (by decide +kernel)

def box12112_5_gram224 : Tree 12 := .split 2 0x81322130 3 6 (-48994420880116) box12112_5_gram225 box12112_5_gram226
private theorem box12112_5_gram224_checked : box12112_5_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram222_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram224_run box12112_5_gram224_left_eq box12112_5_gram224_right_eq box12112_5_gram225_checked box12112_5_gram226_checked

def box12112_5_gram222 : Tree 12 := .split 1 0x8652 2 3 (66063068067145) box12112_5_gram223 box12112_5_gram224
private theorem box12112_5_gram222_checked : box12112_5_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram212_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram222_run box12112_5_gram222_left_eq box12112_5_gram222_right_eq box12112_5_gram223_checked box12112_5_gram224_checked

def box12112_5_gram212 : Tree 12 := .split 4 0x5120726350636532 2 8 (-87017731008460) box12112_5_gram213 box12112_5_gram222
private theorem box12112_5_gram212_checked : box12112_5_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram204_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram212_run box12112_5_gram212_left_eq box12112_5_gram212_right_eq box12112_5_gram213_checked box12112_5_gram222_checked

def box12112_5_gram204 : Tree 12 := .split 2 0x61306032 3 6 (-61084450010565) box12112_5_gram205 box12112_5_gram212
private theorem box12112_5_gram204_checked : box12112_5_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram192_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram204_run box12112_5_gram204_left_eq box12112_5_gram204_right_eq box12112_5_gram205_checked box12112_5_gram212_checked

def box12112_5_gram192 : Tree 12 := .split 0 0x0 2 3 (49472263744079) box12112_5_gram193 box12112_5_gram204
private theorem box12112_5_gram192_checked : box12112_5_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram191_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram192_run box12112_5_gram192_left_eq box12112_5_gram192_right_eq box12112_5_gram193_checked box12112_5_gram204_checked

private def box12112_5_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram191_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_5_gram227_run0 : Option (Grid 12) := box12112_5_gram227_run0Rows.map Grid.ofRows
private theorem box12112_5_gram227_run0_eq : (box12112_5_gram191_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_5_gram227_run0 := by decide +kernel

private theorem box12112_5_gram227_run : box12112_5_gram191_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_5_gram227_run0 :=
  box12112_5_gram227_run0_eq

private def box12112_5_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram227_run0 0 0 2 3 (49472263744079) false).map Grid.toRows)
private def box12112_5_gram227_left : Option (Grid 12) := box12112_5_gram227_leftRows.map Grid.ofRows
private theorem box12112_5_gram227_left_eq : splitChild? row12112Orientation.signs box12112_5_gram227_run0 0 0 2 3 (49472263744079) false = box12112_5_gram227_left := by decide +kernel

private def box12112_5_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram227_run0 0 0 2 3 (49472263744079) true).map Grid.toRows)
private def box12112_5_gram227_right : Option (Grid 12) := box12112_5_gram227_rightRows.map Grid.ofRows
private theorem box12112_5_gram227_right_eq : splitChild? row12112Orientation.signs box12112_5_gram227_run0 0 0 2 3 (49472263744079) true = box12112_5_gram227_right := by decide +kernel

private def box12112_5_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram227_left.bind (run row12112Orientation.signs 15 0x108380414031842121804298928393628132438192712180728381322130))).map Grid.toRows)
private def box12112_5_gram228_run0 : Option (Grid 12) := box12112_5_gram228_run0Rows.map Grid.ofRows
private theorem box12112_5_gram228_run0_eq : (box12112_5_gram227_left.bind (run row12112Orientation.signs 15 0x108380414031842121804298928393628132438192712180728381322130)) = box12112_5_gram228_run0 := by decide +kernel

private theorem box12112_5_gram228_run : box12112_5_gram227_left.bind (run row12112Orientation.signs 15 0x108380414031842121804298928393628132438192712180728381322130) = box12112_5_gram228_run0 :=
  box12112_5_gram228_run0_eq

def box12112_5_gram228 : Tree 12 := .close 15 0x108380414031842121804298928393628132438192712180728381322130
private theorem box12112_5_gram228_checked : box12112_5_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram227_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram228_run (by decide +kernel)

private def box12112_5_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram227_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_5_gram229_run0 : Option (Grid 12) := box12112_5_gram229_run0Rows.map Grid.ofRows
private theorem box12112_5_gram229_run0_eq : (box12112_5_gram227_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_5_gram229_run0 := by decide +kernel

private theorem box12112_5_gram229_run : box12112_5_gram227_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_5_gram229_run0 :=
  box12112_5_gram229_run0_eq

def box12112_5_gram229 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_5_gram229_checked : box12112_5_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram227_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram229_run (by decide +kernel)

def box12112_5_gram227 : Tree 12 := .split 1 0x4285 2 3 (49472263744079) box12112_5_gram228 box12112_5_gram229
private theorem box12112_5_gram227_checked : box12112_5_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram191_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram227_run box12112_5_gram227_left_eq box12112_5_gram227_right_eq box12112_5_gram228_checked box12112_5_gram229_checked

def box12112_5_gram191 : Tree 12 := .split 1 0x7263 2 8 (-63442039038289) box12112_5_gram192 box12112_5_gram227
theorem box12112_5_gram191_checked : box12112_5_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram190_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram191_run box12112_5_gram191_left_eq box12112_5_gram191_right_eq box12112_5_gram192_checked box12112_5_gram227_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
