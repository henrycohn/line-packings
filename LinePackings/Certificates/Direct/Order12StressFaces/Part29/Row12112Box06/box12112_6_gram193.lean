module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_6_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram192_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_6_gram193_run0 : Option (Grid 12) := box12112_6_gram193_run0Rows.map Grid.ofRows
private theorem box12112_6_gram193_run0_eq : (box12112_6_gram192_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_6_gram193_run0 := by decide +kernel

private theorem box12112_6_gram193_run : box12112_6_gram192_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_6_gram193_run0 :=
  box12112_6_gram193_run0_eq

private def box12112_6_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram193_run0 0 0 2 8 (-63891426070676) false).map Grid.toRows)
private def box12112_6_gram193_left : Option (Grid 12) := box12112_6_gram193_leftRows.map Grid.ofRows
private theorem box12112_6_gram193_left_eq : splitChild? row12112Orientation.signs box12112_6_gram193_run0 0 0 2 8 (-63891426070676) false = box12112_6_gram193_left := by decide +kernel

private def box12112_6_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram193_run0 0 0 2 8 (-63891426070676) true).map Grid.toRows)
private def box12112_6_gram193_right : Option (Grid 12) := box12112_6_gram193_rightRows.map Grid.ofRows
private theorem box12112_6_gram193_right_eq : splitChild? row12112Orientation.signs box12112_6_gram193_run0 0 0 2 8 (-63891426070676) true = box12112_6_gram193_right := by decide +kernel

private theorem box12112_6_gram194_run : box12112_6_gram193_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram193_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram193_left

private def box12112_6_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram193_left 0 0 2 3 (49942702785355) false).map Grid.toRows)
private def box12112_6_gram194_left : Option (Grid 12) := box12112_6_gram194_leftRows.map Grid.ofRows
private theorem box12112_6_gram194_left_eq : splitChild? row12112Orientation.signs box12112_6_gram193_left 0 0 2 3 (49942702785355) false = box12112_6_gram194_left := by decide +kernel

private def box12112_6_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram193_left 0 0 2 3 (49942702785355) true).map Grid.toRows)
private def box12112_6_gram194_right : Option (Grid 12) := box12112_6_gram194_rightRows.map Grid.ofRows
private theorem box12112_6_gram194_right_eq : splitChild? row12112Orientation.signs box12112_6_gram193_left 0 0 2 3 (49942702785355) true = box12112_6_gram194_right := by decide +kernel

private def box12112_6_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram194_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_6_gram195_run0 : Option (Grid 12) := box12112_6_gram195_run0Rows.map Grid.ofRows
private theorem box12112_6_gram195_run0_eq : (box12112_6_gram194_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_6_gram195_run0 := by decide +kernel

private theorem box12112_6_gram195_run : box12112_6_gram194_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_6_gram195_run0 :=
  box12112_6_gram195_run0_eq

private def box12112_6_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram195_run0 0 0 3 6 (-60601895148135) false).map Grid.toRows)
private def box12112_6_gram195_left : Option (Grid 12) := box12112_6_gram195_leftRows.map Grid.ofRows
private theorem box12112_6_gram195_left_eq : splitChild? row12112Orientation.signs box12112_6_gram195_run0 0 0 3 6 (-60601895148135) false = box12112_6_gram195_left := by decide +kernel

private def box12112_6_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram195_run0 0 0 3 6 (-60601895148135) true).map Grid.toRows)
private def box12112_6_gram195_right : Option (Grid 12) := box12112_6_gram195_rightRows.map Grid.ofRows
private theorem box12112_6_gram195_right_eq : splitChild? row12112Orientation.signs box12112_6_gram195_run0 0 0 3 6 (-60601895148135) true = box12112_6_gram195_right := by decide +kernel

private def box12112_6_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram195_left.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_6_gram196_run0 : Option (Grid 12) := box12112_6_gram196_run0Rows.map Grid.ofRows
private theorem box12112_6_gram196_run0_eq : (box12112_6_gram195_left.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_6_gram196_run0 := by decide +kernel

private theorem box12112_6_gram196_run : box12112_6_gram195_left.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_6_gram196_run0 :=
  box12112_6_gram196_run0_eq

private def box12112_6_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram196_run0 0 0 2 8 (-87423006527693) false).map Grid.toRows)
private def box12112_6_gram196_left : Option (Grid 12) := box12112_6_gram196_leftRows.map Grid.ofRows
private theorem box12112_6_gram196_left_eq : splitChild? row12112Orientation.signs box12112_6_gram196_run0 0 0 2 8 (-87423006527693) false = box12112_6_gram196_left := by decide +kernel

private def box12112_6_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram196_run0 0 0 2 8 (-87423006527693) true).map Grid.toRows)
private def box12112_6_gram196_right : Option (Grid 12) := box12112_6_gram196_rightRows.map Grid.ofRows
private theorem box12112_6_gram196_right_eq : splitChild? row12112Orientation.signs box12112_6_gram196_run0 0 0 2 8 (-87423006527693) true = box12112_6_gram196_right := by decide +kernel

private def box12112_6_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram196_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_6_gram197_run0 : Option (Grid 12) := box12112_6_gram197_run0Rows.map Grid.ofRows
private theorem box12112_6_gram197_run0_eq : (box12112_6_gram196_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_6_gram197_run0 := by decide +kernel

private theorem box12112_6_gram197_run : box12112_6_gram196_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_6_gram197_run0 :=
  box12112_6_gram197_run0_eq

private def box12112_6_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram197_run0 0 0 2 3 (33385483970998) false).map Grid.toRows)
private def box12112_6_gram197_left : Option (Grid 12) := box12112_6_gram197_leftRows.map Grid.ofRows
private theorem box12112_6_gram197_left_eq : splitChild? row12112Orientation.signs box12112_6_gram197_run0 0 0 2 3 (33385483970998) false = box12112_6_gram197_left := by decide +kernel

private def box12112_6_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram197_run0 0 0 2 3 (33385483970998) true).map Grid.toRows)
private def box12112_6_gram197_right : Option (Grid 12) := box12112_6_gram197_rightRows.map Grid.ofRows
private theorem box12112_6_gram197_right_eq : splitChild? row12112Orientation.signs box12112_6_gram197_run0 0 0 2 3 (33385483970998) true = box12112_6_gram197_right := by decide +kernel

private def box12112_6_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram197_left.bind (run row12112Orientation.signs 32 0x2087829672969286927686b376b3b873b387b873b863b387b873b832b387b27676b3b873b372b832b376b2769285768372839563538293628632653292712130))).map Grid.toRows)
private def box12112_6_gram198_run0 : Option (Grid 12) := box12112_6_gram198_run0Rows.map Grid.ofRows
private theorem box12112_6_gram198_run0_eq : (box12112_6_gram197_left.bind (run row12112Orientation.signs 32 0x2087829672969286927686b376b3b873b387b873b863b387b873b832b387b27676b3b873b372b832b376b2769285768372839563538293628632653292712130)) = box12112_6_gram198_run0 := by decide +kernel

private theorem box12112_6_gram198_run : box12112_6_gram197_left.bind (run row12112Orientation.signs 32 0x2087829672969286927686b376b3b873b387b873b863b387b873b832b387b27676b3b873b372b832b376b2769285768372839563538293628632653292712130) = box12112_6_gram198_run0 :=
  box12112_6_gram198_run0_eq

def box12112_6_gram198 : Tree 12 := .close 32 0x2087829672969286927686b376b3b873b387b873b863b387b873b832b387b27676b3b873b372b832b376b2769285768372839563538293628632653292712130
private theorem box12112_6_gram198_checked : box12112_6_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram197_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram198_run (by decide +kernel)

private def box12112_6_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram197_right.bind (run row12112Orientation.signs 10 0x6194648040314381918286328132613260322130))).map Grid.toRows)
private def box12112_6_gram199_run0 : Option (Grid 12) := box12112_6_gram199_run0Rows.map Grid.ofRows
private theorem box12112_6_gram199_run0_eq : (box12112_6_gram197_right.bind (run row12112Orientation.signs 10 0x6194648040314381918286328132613260322130)) = box12112_6_gram199_run0 := by decide +kernel

private theorem box12112_6_gram199_run : box12112_6_gram197_right.bind (run row12112Orientation.signs 10 0x6194648040314381918286328132613260322130) = box12112_6_gram199_run0 :=
  box12112_6_gram199_run0_eq

def box12112_6_gram199 : Tree 12 := .close 10 0x6194648040314381918286328132613260322130
private theorem box12112_6_gram199_checked : box12112_6_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram197_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram199_run (by decide +kernel)

def box12112_6_gram197 : Tree 12 := .split 1 0x7283 2 3 (33385483970998) box12112_6_gram198 box12112_6_gram199
private theorem box12112_6_gram197_checked : box12112_6_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram196_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram197_run box12112_6_gram197_left_eq box12112_6_gram197_right_eq box12112_6_gram198_checked box12112_6_gram199_checked

private def box12112_6_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram196_right.bind (run row12112Orientation.signs 32 0x82969286927686b376b3b873b387b873b863b387b873b863b387b873b832b387b873b273b832b387b873b832b387b873b832b387b2969283b8739362b8329286b376b276768372838632))).map Grid.toRows)
private def box12112_6_gram200_run0 : Option (Grid 12) := box12112_6_gram200_run0Rows.map Grid.ofRows
private theorem box12112_6_gram200_run0_eq : (box12112_6_gram196_right.bind (run row12112Orientation.signs 32 0x82969286927686b376b3b873b387b873b863b387b873b863b387b873b832b387b873b273b832b387b873b832b387b873b832b387b2969283b8739362b8329286b376b276768372838632)) = box12112_6_gram200_run0 := by decide +kernel

private def box12112_6_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram200_run0.bind (run row12112Orientation.signs 5 0x82969286927686b376b3))).map Grid.toRows)
private def box12112_6_gram200_run32 : Option (Grid 12) := box12112_6_gram200_run32Rows.map Grid.ofRows
private theorem box12112_6_gram200_run32_eq : (box12112_6_gram200_run0.bind (run row12112Orientation.signs 5 0x82969286927686b376b3)) = box12112_6_gram200_run32 := by decide +kernel

private theorem box12112_6_gram200_run : box12112_6_gram196_right.bind (run row12112Orientation.signs 37 0x82969286927686b376b3b873b387b873b863b387b873b863b387b873b832b387b873b273b832b387b873b832b387b873b832b387b2969283b8739362b8329286b376b276768372838632) = box12112_6_gram200_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x82969286927686b376b3b873b387b873b863b387b873b863b387b873b832b387b873b273b832b387b873b832b387b873b832b387b2969283b8739362b8329286b376b276768372838632 box12112_6_gram200_run0_eq (box12112_6_gram200_run32_eq)

def box12112_6_gram200 : Tree 12 := .close 37 0x82969286927686b376b3b873b387b873b863b387b873b863b387b873b832b387b873b273b832b387b873b832b387b873b832b387b2969283b8739362b8329286b376b276768372838632
private theorem box12112_6_gram200_checked : box12112_6_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram196_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram200_run (by decide +kernel)

def box12112_6_gram196 : Tree 12 := .split 3 0x6130b2636032 2 8 (-87423006527693) box12112_6_gram197 box12112_6_gram200
private theorem box12112_6_gram196_checked : box12112_6_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram195_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram196_run box12112_6_gram196_left_eq box12112_6_gram196_right_eq box12112_6_gram197_checked box12112_6_gram200_checked

private def box12112_6_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram195_right.bind (run row12112Orientation.signs 4 0x8632865265326130))).map Grid.toRows)
private def box12112_6_gram201_run0 : Option (Grid 12) := box12112_6_gram201_run0Rows.map Grid.ofRows
private theorem box12112_6_gram201_run0_eq : (box12112_6_gram195_right.bind (run row12112Orientation.signs 4 0x8632865265326130)) = box12112_6_gram201_run0 := by decide +kernel

private theorem box12112_6_gram201_run : box12112_6_gram195_right.bind (run row12112Orientation.signs 4 0x8632865265326130) = box12112_6_gram201_run0 :=
  box12112_6_gram201_run0_eq

private def box12112_6_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram201_run0 0 0 2 8 (-87423006527693) false).map Grid.toRows)
private def box12112_6_gram201_left : Option (Grid 12) := box12112_6_gram201_leftRows.map Grid.ofRows
private theorem box12112_6_gram201_left_eq : splitChild? row12112Orientation.signs box12112_6_gram201_run0 0 0 2 8 (-87423006527693) false = box12112_6_gram201_left := by decide +kernel

private def box12112_6_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram201_run0 0 0 2 8 (-87423006527693) true).map Grid.toRows)
private def box12112_6_gram201_right : Option (Grid 12) := box12112_6_gram201_rightRows.map Grid.ofRows
private theorem box12112_6_gram201_right_eq : splitChild? row12112Orientation.signs box12112_6_gram201_run0 0 0 2 8 (-87423006527693) true = box12112_6_gram201_right := by decide +kernel

private theorem box12112_6_gram202_run : box12112_6_gram201_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram201_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram201_left

private def box12112_6_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram201_left 0 0 2 3 (33385483970998) false).map Grid.toRows)
private def box12112_6_gram202_left : Option (Grid 12) := box12112_6_gram202_leftRows.map Grid.ofRows
private theorem box12112_6_gram202_left_eq : splitChild? row12112Orientation.signs box12112_6_gram201_left 0 0 2 3 (33385483970998) false = box12112_6_gram202_left := by decide +kernel

private def box12112_6_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram201_left 0 0 2 3 (33385483970998) true).map Grid.toRows)
private def box12112_6_gram202_right : Option (Grid 12) := box12112_6_gram202_rightRows.map Grid.ofRows
private theorem box12112_6_gram202_right_eq : splitChild? row12112Orientation.signs box12112_6_gram201_left 0 0 2 3 (33385483970998) true = box12112_6_gram202_right := by decide +kernel

private def box12112_6_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram202_left.bind (run row12112Orientation.signs 11 0x32b772b67683b273b263b37263b7b276768372838632))).map Grid.toRows)
private def box12112_6_gram203_run0 : Option (Grid 12) := box12112_6_gram203_run0Rows.map Grid.ofRows
private theorem box12112_6_gram203_run0_eq : (box12112_6_gram202_left.bind (run row12112Orientation.signs 11 0x32b772b67683b273b263b37263b7b276768372838632)) = box12112_6_gram203_run0 := by decide +kernel

private theorem box12112_6_gram203_run : box12112_6_gram202_left.bind (run row12112Orientation.signs 11 0x32b772b67683b273b263b37263b7b276768372838632) = box12112_6_gram203_run0 :=
  box12112_6_gram203_run0_eq

def box12112_6_gram203 : Tree 12 := .close 11 0x32b772b67683b273b263b37263b7b276768372838632
private theorem box12112_6_gram203_checked : box12112_6_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram202_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram203_run (by decide +kernel)

private def box12112_6_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram202_right.bind (run row12112Orientation.signs 9 0x619464804031438191828132613260322130))).map Grid.toRows)
private def box12112_6_gram204_run0 : Option (Grid 12) := box12112_6_gram204_run0Rows.map Grid.ofRows
private theorem box12112_6_gram204_run0_eq : (box12112_6_gram202_right.bind (run row12112Orientation.signs 9 0x619464804031438191828132613260322130)) = box12112_6_gram204_run0 := by decide +kernel

private theorem box12112_6_gram204_run : box12112_6_gram202_right.bind (run row12112Orientation.signs 9 0x619464804031438191828132613260322130) = box12112_6_gram204_run0 :=
  box12112_6_gram204_run0_eq

def box12112_6_gram204 : Tree 12 := .close 9 0x619464804031438191828132613260322130
private theorem box12112_6_gram204_checked : box12112_6_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram202_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram204_run (by decide +kernel)

def box12112_6_gram202 : Tree 12 := .split 0 0x0 2 3 (33385483970998) box12112_6_gram203 box12112_6_gram204
private theorem box12112_6_gram202_checked : box12112_6_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram201_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram202_run box12112_6_gram202_left_eq box12112_6_gram202_right_eq box12112_6_gram203_checked box12112_6_gram204_checked

private def box12112_6_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram201_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632))).map Grid.toRows)
private def box12112_6_gram205_run0 : Option (Grid 12) := box12112_6_gram205_run0Rows.map Grid.ofRows
private theorem box12112_6_gram205_run0_eq : (box12112_6_gram201_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632)) = box12112_6_gram205_run0 := by decide +kernel

private theorem box12112_6_gram205_run : box12112_6_gram201_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632) = box12112_6_gram205_run0 :=
  box12112_6_gram205_run0_eq

def box12112_6_gram205 : Tree 12 := .close 5 0x63b7768363b776838632
private theorem box12112_6_gram205_checked : box12112_6_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram201_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram205_run (by decide +kernel)

def box12112_6_gram201 : Tree 12 := .split 4 0x8632865265326130 2 8 (-87423006527693) box12112_6_gram202 box12112_6_gram205
private theorem box12112_6_gram201_checked : box12112_6_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram195_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram201_run box12112_6_gram201_left_eq box12112_6_gram201_right_eq box12112_6_gram202_checked box12112_6_gram205_checked

def box12112_6_gram195 : Tree 12 := .split 3 0x865265326032 3 6 (-60601895148135) box12112_6_gram196 box12112_6_gram201
private theorem box12112_6_gram195_checked : box12112_6_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram194_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram195_run box12112_6_gram195_left_eq box12112_6_gram195_right_eq box12112_6_gram196_checked box12112_6_gram201_checked

private def box12112_6_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram194_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_6_gram206_run0 : Option (Grid 12) := box12112_6_gram206_run0Rows.map Grid.ofRows
private theorem box12112_6_gram206_run0_eq : (box12112_6_gram194_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_6_gram206_run0 := by decide +kernel

private theorem box12112_6_gram206_run : box12112_6_gram194_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_6_gram206_run0 :=
  box12112_6_gram206_run0_eq

private def box12112_6_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram206_run0 0 0 3 6 (-60601895148135) false).map Grid.toRows)
private def box12112_6_gram206_left : Option (Grid 12) := box12112_6_gram206_leftRows.map Grid.ofRows
private theorem box12112_6_gram206_left_eq : splitChild? row12112Orientation.signs box12112_6_gram206_run0 0 0 3 6 (-60601895148135) false = box12112_6_gram206_left := by decide +kernel

private def box12112_6_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram206_run0 0 0 3 6 (-60601895148135) true).map Grid.toRows)
private def box12112_6_gram206_right : Option (Grid 12) := box12112_6_gram206_rightRows.map Grid.ofRows
private theorem box12112_6_gram206_right_eq : splitChild? row12112Orientation.signs box12112_6_gram206_run0 0 0 3 6 (-60601895148135) true = box12112_6_gram206_right := by decide +kernel

private def box12112_6_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram206_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_6_gram207_run0 : Option (Grid 12) := box12112_6_gram207_run0Rows.map Grid.ofRows
private theorem box12112_6_gram207_run0_eq : (box12112_6_gram206_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_6_gram207_run0 := by decide +kernel

private theorem box12112_6_gram207_run : box12112_6_gram206_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_6_gram207_run0 :=
  box12112_6_gram207_run0_eq

private def box12112_6_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram207_run0 0 0 2 8 (-87423006527693) false).map Grid.toRows)
private def box12112_6_gram207_left : Option (Grid 12) := box12112_6_gram207_leftRows.map Grid.ofRows
private theorem box12112_6_gram207_left_eq : splitChild? row12112Orientation.signs box12112_6_gram207_run0 0 0 2 8 (-87423006527693) false = box12112_6_gram207_left := by decide +kernel

private def box12112_6_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram207_run0 0 0 2 8 (-87423006527693) true).map Grid.toRows)
private def box12112_6_gram207_right : Option (Grid 12) := box12112_6_gram207_rightRows.map Grid.ofRows
private theorem box12112_6_gram207_right_eq : splitChild? row12112Orientation.signs box12112_6_gram207_run0 0 0 2 8 (-87423006527693) true = box12112_6_gram207_right := by decide +kernel

private def box12112_6_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram207_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_6_gram208_run0 : Option (Grid 12) := box12112_6_gram208_run0Rows.map Grid.ofRows
private theorem box12112_6_gram208_run0_eq : (box12112_6_gram207_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_6_gram208_run0 := by decide +kernel

private theorem box12112_6_gram208_run : box12112_6_gram207_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_6_gram208_run0 :=
  box12112_6_gram208_run0_eq

private def box12112_6_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram208_run0 0 0 2 3 (66499921599711) false).map Grid.toRows)
private def box12112_6_gram208_left : Option (Grid 12) := box12112_6_gram208_leftRows.map Grid.ofRows
private theorem box12112_6_gram208_left_eq : splitChild? row12112Orientation.signs box12112_6_gram208_run0 0 0 2 3 (66499921599711) false = box12112_6_gram208_left := by decide +kernel

private def box12112_6_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram208_run0 0 0 2 3 (66499921599711) true).map Grid.toRows)
private def box12112_6_gram208_right : Option (Grid 12) := box12112_6_gram208_rightRows.map Grid.ofRows
private theorem box12112_6_gram208_right_eq : splitChild? row12112Orientation.signs box12112_6_gram208_run0 0 0 2 3 (66499921599711) true = box12112_6_gram208_right := by decide +kernel

private def box12112_6_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram208_left.bind (run row12112Orientation.signs 12 0x829686526598928595635382956293628632653292712130))).map Grid.toRows)
private def box12112_6_gram209_run0 : Option (Grid 12) := box12112_6_gram209_run0Rows.map Grid.ofRows
private theorem box12112_6_gram209_run0_eq : (box12112_6_gram208_left.bind (run row12112Orientation.signs 12 0x829686526598928595635382956293628632653292712130)) = box12112_6_gram209_run0 := by decide +kernel

private theorem box12112_6_gram209_run : box12112_6_gram208_left.bind (run row12112Orientation.signs 12 0x829686526598928595635382956293628632653292712130) = box12112_6_gram209_run0 :=
  box12112_6_gram209_run0_eq

def box12112_6_gram209 : Tree 12 := .close 12 0x829686526598928595635382956293628632653292712130
private theorem box12112_6_gram209_checked : box12112_6_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram208_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram209_run (by decide +kernel)

private def box12112_6_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram208_right.bind (run row12112Orientation.signs 9 0x829692859563956293628632653292712130))).map Grid.toRows)
private def box12112_6_gram210_run0 : Option (Grid 12) := box12112_6_gram210_run0Rows.map Grid.ofRows
private theorem box12112_6_gram210_run0_eq : (box12112_6_gram208_right.bind (run row12112Orientation.signs 9 0x829692859563956293628632653292712130)) = box12112_6_gram210_run0 := by decide +kernel

private theorem box12112_6_gram210_run : box12112_6_gram208_right.bind (run row12112Orientation.signs 9 0x829692859563956293628632653292712130) = box12112_6_gram210_run0 :=
  box12112_6_gram210_run0_eq

def box12112_6_gram210 : Tree 12 := .close 9 0x829692859563956293628632653292712130
private theorem box12112_6_gram210_checked : box12112_6_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram208_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram210_run (by decide +kernel)

def box12112_6_gram208 : Tree 12 := .split 1 0x7283 2 3 (66499921599711) box12112_6_gram209 box12112_6_gram210
private theorem box12112_6_gram208_checked : box12112_6_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram207_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram208_run box12112_6_gram208_left_eq box12112_6_gram208_right_eq box12112_6_gram209_checked box12112_6_gram210_checked

private def box12112_6_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram207_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_6_gram211_run0 : Option (Grid 12) := box12112_6_gram211_run0Rows.map Grid.ofRows
private theorem box12112_6_gram211_run0_eq : (box12112_6_gram207_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_6_gram211_run0 := by decide +kernel

private theorem box12112_6_gram211_run : box12112_6_gram207_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_6_gram211_run0 :=
  box12112_6_gram211_run0_eq

private def box12112_6_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram211_run0 0 0 2 3 (66499921599711) false).map Grid.toRows)
private def box12112_6_gram211_left : Option (Grid 12) := box12112_6_gram211_leftRows.map Grid.ofRows
private theorem box12112_6_gram211_left_eq : splitChild? row12112Orientation.signs box12112_6_gram211_run0 0 0 2 3 (66499921599711) false = box12112_6_gram211_left := by decide +kernel

private def box12112_6_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram211_run0 0 0 2 3 (66499921599711) true).map Grid.toRows)
private def box12112_6_gram211_right : Option (Grid 12) := box12112_6_gram211_rightRows.map Grid.ofRows
private theorem box12112_6_gram211_right_eq : splitChild? row12112Orientation.signs box12112_6_gram211_run0 0 0 2 3 (66499921599711) true = box12112_6_gram211_right := by decide +kernel

private def box12112_6_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram211_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104031863243818652653281322130))).map Grid.toRows)
private def box12112_6_gram212_run0 : Option (Grid 12) := box12112_6_gram212_run0Rows.map Grid.ofRows
private theorem box12112_6_gram212_run0_eq : (box12112_6_gram211_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104031863243818652653281322130)) = box12112_6_gram212_run0 := by decide +kernel

private theorem box12112_6_gram212_run : box12112_6_gram211_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104031863243818652653281322130) = box12112_6_gram212_run0 :=
  box12112_6_gram212_run0_eq

def box12112_6_gram212 : Tree 12 := .close 13 0x8642428184314321431042104031863243818652653281322130
private theorem box12112_6_gram212_checked : box12112_6_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram211_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram212_run (by decide +kernel)

private def box12112_6_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram211_right.bind (run row12112Orientation.signs 9 0x927186526532728371835382918281322130))).map Grid.toRows)
private def box12112_6_gram213_run0 : Option (Grid 12) := box12112_6_gram213_run0Rows.map Grid.ofRows
private theorem box12112_6_gram213_run0_eq : (box12112_6_gram211_right.bind (run row12112Orientation.signs 9 0x927186526532728371835382918281322130)) = box12112_6_gram213_run0 := by decide +kernel

private theorem box12112_6_gram213_run : box12112_6_gram211_right.bind (run row12112Orientation.signs 9 0x927186526532728371835382918281322130) = box12112_6_gram213_run0 :=
  box12112_6_gram213_run0_eq

private def box12112_6_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram213_run0 0 0 3 6 (-72678386237267) false).map Grid.toRows)
private def box12112_6_gram213_left : Option (Grid 12) := box12112_6_gram213_leftRows.map Grid.ofRows
private theorem box12112_6_gram213_left_eq : splitChild? row12112Orientation.signs box12112_6_gram213_run0 0 0 3 6 (-72678386237267) false = box12112_6_gram213_left := by decide +kernel

private def box12112_6_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram213_run0 0 0 3 6 (-72678386237267) true).map Grid.toRows)
private def box12112_6_gram213_right : Option (Grid 12) := box12112_6_gram213_rightRows.map Grid.ofRows
private theorem box12112_6_gram213_right_eq : splitChild? row12112Orientation.signs box12112_6_gram213_run0 0 0 3 6 (-72678386237267) true = box12112_6_gram213_right := by decide +kernel

private def box12112_6_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram213_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_6_gram214_run0 : Option (Grid 12) := box12112_6_gram214_run0Rows.map Grid.ofRows
private theorem box12112_6_gram214_run0_eq : (box12112_6_gram213_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_6_gram214_run0 := by decide +kernel

private theorem box12112_6_gram214_run : box12112_6_gram213_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_6_gram214_run0 :=
  box12112_6_gram214_run0_eq

def box12112_6_gram214 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_6_gram214_checked : box12112_6_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram213_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram214_run (by decide +kernel)

private def box12112_6_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram213_right.bind (run row12112Orientation.signs 15 0x829692769285768395638692958286328296729692867683926393628632))).map Grid.toRows)
private def box12112_6_gram215_run0 : Option (Grid 12) := box12112_6_gram215_run0Rows.map Grid.ofRows
private theorem box12112_6_gram215_run0_eq : (box12112_6_gram213_right.bind (run row12112Orientation.signs 15 0x829692769285768395638692958286328296729692867683926393628632)) = box12112_6_gram215_run0 := by decide +kernel

private theorem box12112_6_gram215_run : box12112_6_gram213_right.bind (run row12112Orientation.signs 15 0x829692769285768395638692958286328296729692867683926393628632) = box12112_6_gram215_run0 :=
  box12112_6_gram215_run0_eq

def box12112_6_gram215 : Tree 12 := .close 15 0x829692769285768395638692958286328296729692867683926393628632
private theorem box12112_6_gram215_checked : box12112_6_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram213_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram215_run (by decide +kernel)

def box12112_6_gram213 : Tree 12 := .split 9 0x927186526532728371835382918281322130 3 6 (-72678386237267) box12112_6_gram214 box12112_6_gram215
private theorem box12112_6_gram213_checked : box12112_6_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram213_run box12112_6_gram213_left_eq box12112_6_gram213_right_eq box12112_6_gram214_checked box12112_6_gram215_checked

def box12112_6_gram211 : Tree 12 := .split 1 0x4285 2 3 (66499921599711) box12112_6_gram212 box12112_6_gram213
private theorem box12112_6_gram211_checked : box12112_6_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram207_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram211_run box12112_6_gram211_left_eq box12112_6_gram211_right_eq box12112_6_gram212_checked box12112_6_gram213_checked

def box12112_6_gram207 : Tree 12 := .split 1 0x7263 2 8 (-87423006527693) box12112_6_gram208 box12112_6_gram211
private theorem box12112_6_gram207_checked : box12112_6_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram206_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram207_run box12112_6_gram207_left_eq box12112_6_gram207_right_eq box12112_6_gram208_checked box12112_6_gram211_checked

private def box12112_6_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram206_right.bind (run row12112Orientation.signs 4 0x5120726350636532))).map Grid.toRows)
private def box12112_6_gram216_run0 : Option (Grid 12) := box12112_6_gram216_run0Rows.map Grid.ofRows
private theorem box12112_6_gram216_run0_eq : (box12112_6_gram206_right.bind (run row12112Orientation.signs 4 0x5120726350636532)) = box12112_6_gram216_run0 := by decide +kernel

private theorem box12112_6_gram216_run : box12112_6_gram206_right.bind (run row12112Orientation.signs 4 0x5120726350636532) = box12112_6_gram216_run0 :=
  box12112_6_gram216_run0_eq

private def box12112_6_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram216_run0 0 0 2 8 (-87423006527693) false).map Grid.toRows)
private def box12112_6_gram216_left : Option (Grid 12) := box12112_6_gram216_leftRows.map Grid.ofRows
private theorem box12112_6_gram216_left_eq : splitChild? row12112Orientation.signs box12112_6_gram216_run0 0 0 2 8 (-87423006527693) false = box12112_6_gram216_left := by decide +kernel

private def box12112_6_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram216_run0 0 0 2 8 (-87423006527693) true).map Grid.toRows)
private def box12112_6_gram216_right : Option (Grid 12) := box12112_6_gram216_rightRows.map Grid.ofRows
private theorem box12112_6_gram216_right_eq : splitChild? row12112Orientation.signs box12112_6_gram216_run0 0 0 2 8 (-87423006527693) true = box12112_6_gram216_right := by decide +kernel

private theorem box12112_6_gram217_run : box12112_6_gram216_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram216_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram216_left

private def box12112_6_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram216_left 0 0 2 3 (66499921599711) false).map Grid.toRows)
private def box12112_6_gram217_left : Option (Grid 12) := box12112_6_gram217_leftRows.map Grid.ofRows
private theorem box12112_6_gram217_left_eq : splitChild? row12112Orientation.signs box12112_6_gram216_left 0 0 2 3 (66499921599711) false = box12112_6_gram217_left := by decide +kernel

private def box12112_6_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram216_left 0 0 2 3 (66499921599711) true).map Grid.toRows)
private def box12112_6_gram217_right : Option (Grid 12) := box12112_6_gram217_rightRows.map Grid.ofRows
private theorem box12112_6_gram217_right_eq : splitChild? row12112Orientation.signs box12112_6_gram216_left 0 0 2 3 (66499921599711) true = box12112_6_gram217_right := by decide +kernel

private def box12112_6_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram217_left.bind (run row12112Orientation.signs 10 0x9271b16572835382518286526532813251322130))).map Grid.toRows)
private def box12112_6_gram218_run0 : Option (Grid 12) := box12112_6_gram218_run0Rows.map Grid.ofRows
private theorem box12112_6_gram218_run0_eq : (box12112_6_gram217_left.bind (run row12112Orientation.signs 10 0x9271b16572835382518286526532813251322130)) = box12112_6_gram218_run0 := by decide +kernel

private theorem box12112_6_gram218_run : box12112_6_gram217_left.bind (run row12112Orientation.signs 10 0x9271b16572835382518286526532813251322130) = box12112_6_gram218_run0 :=
  box12112_6_gram218_run0_eq

private def box12112_6_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram218_run0 0 0 3 6 (-48525404059003) false).map Grid.toRows)
private def box12112_6_gram218_left : Option (Grid 12) := box12112_6_gram218_leftRows.map Grid.ofRows
private theorem box12112_6_gram218_left_eq : splitChild? row12112Orientation.signs box12112_6_gram218_run0 0 0 3 6 (-48525404059003) false = box12112_6_gram218_left := by decide +kernel

private def box12112_6_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram218_run0 0 0 3 6 (-48525404059003) true).map Grid.toRows)
private def box12112_6_gram218_right : Option (Grid 12) := box12112_6_gram218_rightRows.map Grid.ofRows
private theorem box12112_6_gram218_right_eq : splitChild? row12112Orientation.signs box12112_6_gram218_run0 0 0 3 6 (-48525404059003) true = box12112_6_gram218_right := by decide +kernel

private def box12112_6_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram218_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b27676839263936286326532))).map Grid.toRows)
private def box12112_6_gram219_run0 : Option (Grid 12) := box12112_6_gram219_run0Rows.map Grid.ofRows
private theorem box12112_6_gram219_run0_eq : (box12112_6_gram218_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b27676839263936286326532)) = box12112_6_gram219_run0 := by decide +kernel

private theorem box12112_6_gram219_run : box12112_6_gram218_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b27676839263936286326532) = box12112_6_gram219_run0 :=
  box12112_6_gram219_run0_eq

private def box12112_6_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram219_run0 0 0 2 8 (-99188796756202) false).map Grid.toRows)
private def box12112_6_gram219_left : Option (Grid 12) := box12112_6_gram219_leftRows.map Grid.ofRows
private theorem box12112_6_gram219_left_eq : splitChild? row12112Orientation.signs box12112_6_gram219_run0 0 0 2 8 (-99188796756202) false = box12112_6_gram219_left := by decide +kernel

private def box12112_6_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram219_run0 0 0 2 8 (-99188796756202) true).map Grid.toRows)
private def box12112_6_gram219_right : Option (Grid 12) := box12112_6_gram219_rightRows.map Grid.ofRows
private theorem box12112_6_gram219_right_eq : splitChild? row12112Orientation.signs box12112_6_gram219_run0 0 0 2 8 (-99188796756202) true = box12112_6_gram219_right := by decide +kernel

private def box12112_6_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram219_left.bind (run row12112Orientation.signs 5 0x82969285956395828632))).map Grid.toRows)
private def box12112_6_gram220_run0 : Option (Grid 12) := box12112_6_gram220_run0Rows.map Grid.ofRows
private theorem box12112_6_gram220_run0_eq : (box12112_6_gram219_left.bind (run row12112Orientation.signs 5 0x82969285956395828632)) = box12112_6_gram220_run0 := by decide +kernel

private theorem box12112_6_gram220_run : box12112_6_gram219_left.bind (run row12112Orientation.signs 5 0x82969285956395828632) = box12112_6_gram220_run0 :=
  box12112_6_gram220_run0_eq

def box12112_6_gram220 : Tree 12 := .close 5 0x82969285956395828632
private theorem box12112_6_gram220_checked : box12112_6_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram219_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram220_run (by decide +kernel)

private def box12112_6_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram219_right.bind (run row12112Orientation.signs 24 0xb1a5a194b5639182b372b17272969286a985928576b3768372839563b2639582658253825182b3728632813271327281))).map Grid.toRows)
private def box12112_6_gram221_run0 : Option (Grid 12) := box12112_6_gram221_run0Rows.map Grid.ofRows
private theorem box12112_6_gram221_run0_eq : (box12112_6_gram219_right.bind (run row12112Orientation.signs 24 0xb1a5a194b5639182b372b17272969286a985928576b3768372839563b2639582658253825182b3728632813271327281)) = box12112_6_gram221_run0 := by decide +kernel

private theorem box12112_6_gram221_run : box12112_6_gram219_right.bind (run row12112Orientation.signs 24 0xb1a5a194b5639182b372b17272969286a985928576b3768372839563b2639582658253825182b3728632813271327281) = box12112_6_gram221_run0 :=
  box12112_6_gram221_run0_eq

def box12112_6_gram221 : Tree 12 := .close 24 0xb1a5a194b5639182b372b17272969286a985928576b3768372839563b2639582658253825182b3728632813271327281
private theorem box12112_6_gram221_checked : box12112_6_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram219_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram221_run (by decide +kernel)

def box12112_6_gram219 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b27676839263936286326532 2 8 (-99188796756202) box12112_6_gram220 box12112_6_gram221
private theorem box12112_6_gram219_checked : box12112_6_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram218_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram219_run box12112_6_gram219_left_eq box12112_6_gram219_right_eq box12112_6_gram220_checked box12112_6_gram221_checked

private def box12112_6_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram218_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b2637263a18291827132a251b3879286a8b5a194b8738673b863b5639182b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b372b263b372b263b372b276768386326532))).map Grid.toRows)
private def box12112_6_gram222_run0 : Option (Grid 12) := box12112_6_gram222_run0Rows.map Grid.ofRows
private theorem box12112_6_gram222_run0_eq : (box12112_6_gram218_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b2637263a18291827132a251b3879286a8b5a194b8738673b863b5639182b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b372b263b372b263b372b276768386326532)) = box12112_6_gram222_run0 := by decide +kernel

private def box12112_6_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram222_run0.bind (run row12112Orientation.signs 12 0x21b7b1a5a194b563b2637263a18291827132a251b3879286))).map Grid.toRows)
private def box12112_6_gram222_run32 : Option (Grid 12) := box12112_6_gram222_run32Rows.map Grid.ofRows
private theorem box12112_6_gram222_run32_eq : (box12112_6_gram222_run0.bind (run row12112Orientation.signs 12 0x21b7b1a5a194b563b2637263a18291827132a251b3879286)) = box12112_6_gram222_run32 := by decide +kernel

private theorem box12112_6_gram222_run : box12112_6_gram218_right.bind (run row12112Orientation.signs 44 0x21b7b1a5a194b563b2637263a18291827132a251b3879286a8b5a194b8738673b863b5639182b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b372b263b372b263b372b276768386326532) = box12112_6_gram222_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x21b7b1a5a194b563b2637263a18291827132a251b3879286a8b5a194b8738673b863b5639182b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b372b263b372b263b372b276768386326532 box12112_6_gram222_run0_eq (box12112_6_gram222_run32_eq)

def box12112_6_gram222 : Tree 12 := .close 44 0x21b7b1a5a194b563b2637263a18291827132a251b3879286a8b5a194b8738673b863b5639182b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b372b263b372b263b372b276768386326532
private theorem box12112_6_gram222_checked : box12112_6_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram218_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram222_run (by decide +kernel)

def box12112_6_gram218 : Tree 12 := .split 10 0x9271b16572835382518286526532813251322130 3 6 (-48525404059003) box12112_6_gram219 box12112_6_gram222
private theorem box12112_6_gram218_checked : box12112_6_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram218_run box12112_6_gram218_left_eq box12112_6_gram218_right_eq box12112_6_gram219_checked box12112_6_gram222_checked

private def box12112_6_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram217_right.bind (run row12112Orientation.signs 14 0x92719071902191828132713270329271728381528632513280322130))).map Grid.toRows)
private def box12112_6_gram223_run0 : Option (Grid 12) := box12112_6_gram223_run0Rows.map Grid.ofRows
private theorem box12112_6_gram223_run0_eq : (box12112_6_gram217_right.bind (run row12112Orientation.signs 14 0x92719071902191828132713270329271728381528632513280322130)) = box12112_6_gram223_run0 := by decide +kernel

private theorem box12112_6_gram223_run : box12112_6_gram217_right.bind (run row12112Orientation.signs 14 0x92719071902191828132713270329271728381528632513280322130) = box12112_6_gram223_run0 :=
  box12112_6_gram223_run0_eq

private def box12112_6_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram223_run0 0 0 3 6 (-48525404059003) false).map Grid.toRows)
private def box12112_6_gram223_left : Option (Grid 12) := box12112_6_gram223_leftRows.map Grid.ofRows
private theorem box12112_6_gram223_left_eq : splitChild? row12112Orientation.signs box12112_6_gram223_run0 0 0 3 6 (-48525404059003) false = box12112_6_gram223_left := by decide +kernel

private def box12112_6_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram223_run0 0 0 3 6 (-48525404059003) true).map Grid.toRows)
private def box12112_6_gram223_right : Option (Grid 12) := box12112_6_gram223_rightRows.map Grid.ofRows
private theorem box12112_6_gram223_right_eq : splitChild? row12112Orientation.signs box12112_6_gram223_run0 0 0 3 6 (-48525404059003) true = box12112_6_gram223_right := by decide +kernel

private def box12112_6_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram223_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_6_gram224_run0 : Option (Grid 12) := box12112_6_gram224_run0Rows.map Grid.ofRows
private theorem box12112_6_gram224_run0_eq : (box12112_6_gram223_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_6_gram224_run0 := by decide +kernel

private theorem box12112_6_gram224_run : box12112_6_gram223_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_6_gram224_run0 :=
  box12112_6_gram224_run0_eq

def box12112_6_gram224 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_6_gram224_checked : box12112_6_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram223_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram224_run (by decide +kernel)

private def box12112_6_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram223_right.bind (run row12112Orientation.signs 16 0x8396938686909082905250329586928680636582869086739073936276326032))).map Grid.toRows)
private def box12112_6_gram225_run0 : Option (Grid 12) := box12112_6_gram225_run0Rows.map Grid.ofRows
private theorem box12112_6_gram225_run0_eq : (box12112_6_gram223_right.bind (run row12112Orientation.signs 16 0x8396938686909082905250329586928680636582869086739073936276326032)) = box12112_6_gram225_run0 := by decide +kernel

private theorem box12112_6_gram225_run : box12112_6_gram223_right.bind (run row12112Orientation.signs 16 0x8396938686909082905250329586928680636582869086739073936276326032) = box12112_6_gram225_run0 :=
  box12112_6_gram225_run0_eq

def box12112_6_gram225 : Tree 12 := .close 16 0x8396938686909082905250329586928680636582869086739073936276326032
private theorem box12112_6_gram225_checked : box12112_6_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram223_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram225_run (by decide +kernel)

def box12112_6_gram223 : Tree 12 := .split 14 0x92719071902191828132713270329271728381528632513280322130 3 6 (-48525404059003) box12112_6_gram224 box12112_6_gram225
private theorem box12112_6_gram223_checked : box12112_6_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram217_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram223_run box12112_6_gram223_left_eq box12112_6_gram223_right_eq box12112_6_gram224_checked box12112_6_gram225_checked

def box12112_6_gram217 : Tree 12 := .split 0 0x0 2 3 (66499921599711) box12112_6_gram218 box12112_6_gram223
private theorem box12112_6_gram217_checked : box12112_6_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram216_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram217_run box12112_6_gram217_left_eq box12112_6_gram217_right_eq box12112_6_gram218_checked box12112_6_gram223_checked

private def box12112_6_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram216_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_6_gram226_run0 : Option (Grid 12) := box12112_6_gram226_run0Rows.map Grid.ofRows
private theorem box12112_6_gram226_run0_eq : (box12112_6_gram216_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_6_gram226_run0 := by decide +kernel

private theorem box12112_6_gram226_run : box12112_6_gram216_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_6_gram226_run0 :=
  box12112_6_gram226_run0_eq

private def box12112_6_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram226_run0 0 0 2 3 (66499921599711) false).map Grid.toRows)
private def box12112_6_gram226_left : Option (Grid 12) := box12112_6_gram226_leftRows.map Grid.ofRows
private theorem box12112_6_gram226_left_eq : splitChild? row12112Orientation.signs box12112_6_gram226_run0 0 0 2 3 (66499921599711) false = box12112_6_gram226_left := by decide +kernel

private def box12112_6_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram226_run0 0 0 2 3 (66499921599711) true).map Grid.toRows)
private def box12112_6_gram226_right : Option (Grid 12) := box12112_6_gram226_rightRows.map Grid.ofRows
private theorem box12112_6_gram226_right_eq : splitChild? row12112Orientation.signs box12112_6_gram226_run0 0 0 2 3 (66499921599711) true = box12112_6_gram226_right := by decide +kernel

private def box12112_6_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram226_left.bind (run row12112Orientation.signs 17 0x86418431432164804310421061944031438164809182863281326132803260322130))).map Grid.toRows)
private def box12112_6_gram227_run0 : Option (Grid 12) := box12112_6_gram227_run0Rows.map Grid.ofRows
private theorem box12112_6_gram227_run0_eq : (box12112_6_gram226_left.bind (run row12112Orientation.signs 17 0x86418431432164804310421061944031438164809182863281326132803260322130)) = box12112_6_gram227_run0 := by decide +kernel

private theorem box12112_6_gram227_run : box12112_6_gram226_left.bind (run row12112Orientation.signs 17 0x86418431432164804310421061944031438164809182863281326132803260322130) = box12112_6_gram227_run0 :=
  box12112_6_gram227_run0_eq

def box12112_6_gram227 : Tree 12 := .close 17 0x86418431432164804310421061944031438164809182863281326132803260322130
private theorem box12112_6_gram227_checked : box12112_6_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram226_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram227_run (by decide +kernel)

private def box12112_6_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram226_right.bind (run row12112Orientation.signs 7 0x9271728353825182813251322130))).map Grid.toRows)
private def box12112_6_gram228_run0 : Option (Grid 12) := box12112_6_gram228_run0Rows.map Grid.ofRows
private theorem box12112_6_gram228_run0_eq : (box12112_6_gram226_right.bind (run row12112Orientation.signs 7 0x9271728353825182813251322130)) = box12112_6_gram228_run0 := by decide +kernel

private theorem box12112_6_gram228_run : box12112_6_gram226_right.bind (run row12112Orientation.signs 7 0x9271728353825182813251322130) = box12112_6_gram228_run0 :=
  box12112_6_gram228_run0_eq

private def box12112_6_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram228_run0 0 0 3 6 (-48525404059003) false).map Grid.toRows)
private def box12112_6_gram228_left : Option (Grid 12) := box12112_6_gram228_leftRows.map Grid.ofRows
private theorem box12112_6_gram228_left_eq : splitChild? row12112Orientation.signs box12112_6_gram228_run0 0 0 3 6 (-48525404059003) false = box12112_6_gram228_left := by decide +kernel

private def box12112_6_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram228_run0 0 0 3 6 (-48525404059003) true).map Grid.toRows)
private def box12112_6_gram228_right : Option (Grid 12) := box12112_6_gram228_rightRows.map Grid.ofRows
private theorem box12112_6_gram228_right_eq : splitChild? row12112Orientation.signs box12112_6_gram228_run0 0 0 3 6 (-48525404059003) true = box12112_6_gram228_right := by decide +kernel

private def box12112_6_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram228_left.bind (run row12112Orientation.signs 32 0xa285a182a821a285a182a821a285a182a821a285a182a821a285a182a821a285a182a821a182a251a821a182a251a821a182a251a19491829362425154969286956392639562936286326532))).map Grid.toRows)
private def box12112_6_gram229_run0 : Option (Grid 12) := box12112_6_gram229_run0Rows.map Grid.ofRows
private theorem box12112_6_gram229_run0_eq : (box12112_6_gram228_left.bind (run row12112Orientation.signs 32 0xa285a182a821a285a182a821a285a182a821a285a182a821a285a182a821a285a182a821a182a251a821a182a251a821a182a251a19491829362425154969286956392639562936286326532)) = box12112_6_gram229_run0 := by decide +kernel

private def box12112_6_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram229_run0.bind (run row12112Orientation.signs 6 0xa285a182a821a285a182a821))).map Grid.toRows)
private def box12112_6_gram229_run32 : Option (Grid 12) := box12112_6_gram229_run32Rows.map Grid.ofRows
private theorem box12112_6_gram229_run32_eq : (box12112_6_gram229_run0.bind (run row12112Orientation.signs 6 0xa285a182a821a285a182a821)) = box12112_6_gram229_run32 := by decide +kernel

private theorem box12112_6_gram229_run : box12112_6_gram228_left.bind (run row12112Orientation.signs 38 0xa285a182a821a285a182a821a285a182a821a285a182a821a285a182a821a285a182a821a182a251a821a182a251a821a182a251a19491829362425154969286956392639562936286326532) = box12112_6_gram229_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xa285a182a821a285a182a821a285a182a821a285a182a821a285a182a821a285a182a821a182a251a821a182a251a821a182a251a19491829362425154969286956392639562936286326532 box12112_6_gram229_run0_eq (box12112_6_gram229_run32_eq)

private def box12112_6_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram229_run32 0 0 2 8 (-75657216299185) false).map Grid.toRows)
private def box12112_6_gram229_left : Option (Grid 12) := box12112_6_gram229_leftRows.map Grid.ofRows
private theorem box12112_6_gram229_left_eq : splitChild? row12112Orientation.signs box12112_6_gram229_run32 0 0 2 8 (-75657216299185) false = box12112_6_gram229_left := by decide +kernel

private def box12112_6_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram229_run32 0 0 2 8 (-75657216299185) true).map Grid.toRows)
private def box12112_6_gram229_right : Option (Grid 12) := box12112_6_gram229_rightRows.map Grid.ofRows
private theorem box12112_6_gram229_right_eq : splitChild? row12112Orientation.signs box12112_6_gram229_run32 0 0 2 8 (-75657216299185) true = box12112_6_gram229_right := by decide +kernel

private def box12112_6_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram229_left.bind (run row12112Orientation.signs 12 0x986286526598829695869286928595639582658253828632))).map Grid.toRows)
private def box12112_6_gram230_run0 : Option (Grid 12) := box12112_6_gram230_run0Rows.map Grid.ofRows
private theorem box12112_6_gram230_run0_eq : (box12112_6_gram229_left.bind (run row12112Orientation.signs 12 0x986286526598829695869286928595639582658253828632)) = box12112_6_gram230_run0 := by decide +kernel

private theorem box12112_6_gram230_run : box12112_6_gram229_left.bind (run row12112Orientation.signs 12 0x986286526598829695869286928595639582658253828632) = box12112_6_gram230_run0 :=
  box12112_6_gram230_run0_eq

def box12112_6_gram230 : Tree 12 := .close 12 0x986286526598829695869286928595639582658253828632
private theorem box12112_6_gram230_checked : box12112_6_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram229_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram230_run (by decide +kernel)

private def box12112_6_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram229_right.bind (run row12112Orientation.signs 14 0xa152a281a251a841a8218421a2854285a194a182918251828132a821))).map Grid.toRows)
private def box12112_6_gram231_run0 : Option (Grid 12) := box12112_6_gram231_run0Rows.map Grid.ofRows
private theorem box12112_6_gram231_run0_eq : (box12112_6_gram229_right.bind (run row12112Orientation.signs 14 0xa152a281a251a841a8218421a2854285a194a182918251828132a821)) = box12112_6_gram231_run0 := by decide +kernel

private theorem box12112_6_gram231_run : box12112_6_gram229_right.bind (run row12112Orientation.signs 14 0xa152a281a251a841a8218421a2854285a194a182918251828132a821) = box12112_6_gram231_run0 :=
  box12112_6_gram231_run0_eq

def box12112_6_gram231 : Tree 12 := .close 14 0xa152a281a251a841a8218421a2854285a194a182918251828132a821
private theorem box12112_6_gram231_checked : box12112_6_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram229_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram231_run (by decide +kernel)

def box12112_6_gram229 : Tree 12 := .split 38 0xa285a182a821a285a182a821a285a182a821a285a182a821a285a182a821a285a182a821a182a251a821a182a251a821a182a251a19491829362425154969286956392639562936286326532 2 8 (-75657216299185) box12112_6_gram230 box12112_6_gram231
private theorem box12112_6_gram229_checked : box12112_6_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram228_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram229_run box12112_6_gram229_left_eq box12112_6_gram229_right_eq box12112_6_gram230_checked box12112_6_gram231_checked

private def box12112_6_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram228_right.bind (run row12112Orientation.signs 10 0x6194918484616194918264806130806386326032))).map Grid.toRows)
private def box12112_6_gram232_run0 : Option (Grid 12) := box12112_6_gram232_run0Rows.map Grid.ofRows
private theorem box12112_6_gram232_run0_eq : (box12112_6_gram228_right.bind (run row12112Orientation.signs 10 0x6194918484616194918264806130806386326032)) = box12112_6_gram232_run0 := by decide +kernel

private theorem box12112_6_gram232_run : box12112_6_gram228_right.bind (run row12112Orientation.signs 10 0x6194918484616194918264806130806386326032) = box12112_6_gram232_run0 :=
  box12112_6_gram232_run0_eq

def box12112_6_gram232 : Tree 12 := .close 10 0x6194918484616194918264806130806386326032
private theorem box12112_6_gram232_checked : box12112_6_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram228_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram232_run (by decide +kernel)

def box12112_6_gram228 : Tree 12 := .split 7 0x9271728353825182813251322130 3 6 (-48525404059003) box12112_6_gram229 box12112_6_gram232
private theorem box12112_6_gram228_checked : box12112_6_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram226_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram228_run box12112_6_gram228_left_eq box12112_6_gram228_right_eq box12112_6_gram229_checked box12112_6_gram232_checked

def box12112_6_gram226 : Tree 12 := .split 2 0x42858652 2 3 (66499921599711) box12112_6_gram227 box12112_6_gram228
private theorem box12112_6_gram226_checked : box12112_6_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram216_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram226_run box12112_6_gram226_left_eq box12112_6_gram226_right_eq box12112_6_gram227_checked box12112_6_gram228_checked

def box12112_6_gram216 : Tree 12 := .split 4 0x5120726350636532 2 8 (-87423006527693) box12112_6_gram217 box12112_6_gram226
private theorem box12112_6_gram216_checked : box12112_6_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram206_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram216_run box12112_6_gram216_left_eq box12112_6_gram216_right_eq box12112_6_gram217_checked box12112_6_gram226_checked

def box12112_6_gram206 : Tree 12 := .split 2 0x61306032 3 6 (-60601895148135) box12112_6_gram207 box12112_6_gram216
private theorem box12112_6_gram206_checked : box12112_6_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram194_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram206_run box12112_6_gram206_left_eq box12112_6_gram206_right_eq box12112_6_gram207_checked box12112_6_gram216_checked

def box12112_6_gram194 : Tree 12 := .split 0 0x0 2 3 (49942702785355) box12112_6_gram195 box12112_6_gram206
private theorem box12112_6_gram194_checked : box12112_6_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram193_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram194_run box12112_6_gram194_left_eq box12112_6_gram194_right_eq box12112_6_gram195_checked box12112_6_gram206_checked

private def box12112_6_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram193_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_6_gram233_run0 : Option (Grid 12) := box12112_6_gram233_run0Rows.map Grid.ofRows
private theorem box12112_6_gram233_run0_eq : (box12112_6_gram193_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_6_gram233_run0 := by decide +kernel

private theorem box12112_6_gram233_run : box12112_6_gram193_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_6_gram233_run0 :=
  box12112_6_gram233_run0_eq

private def box12112_6_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram233_run0 0 0 2 3 (49942702785355) false).map Grid.toRows)
private def box12112_6_gram233_left : Option (Grid 12) := box12112_6_gram233_leftRows.map Grid.ofRows
private theorem box12112_6_gram233_left_eq : splitChild? row12112Orientation.signs box12112_6_gram233_run0 0 0 2 3 (49942702785355) false = box12112_6_gram233_left := by decide +kernel

private def box12112_6_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram233_run0 0 0 2 3 (49942702785355) true).map Grid.toRows)
private def box12112_6_gram233_right : Option (Grid 12) := box12112_6_gram233_rightRows.map Grid.ofRows
private theorem box12112_6_gram233_right_eq : splitChild? row12112Orientation.signs box12112_6_gram233_run0 0 0 2 3 (49942702785355) true = box12112_6_gram233_right := by decide +kernel

private def box12112_6_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram233_left.bind (run row12112Orientation.signs 21 0x108381328041403184212180429892839362813243819271218092867283826372538652653281322130))).map Grid.toRows)
private def box12112_6_gram234_run0 : Option (Grid 12) := box12112_6_gram234_run0Rows.map Grid.ofRows
private theorem box12112_6_gram234_run0_eq : (box12112_6_gram233_left.bind (run row12112Orientation.signs 21 0x108381328041403184212180429892839362813243819271218092867283826372538652653281322130)) = box12112_6_gram234_run0 := by decide +kernel

private theorem box12112_6_gram234_run : box12112_6_gram233_left.bind (run row12112Orientation.signs 21 0x108381328041403184212180429892839362813243819271218092867283826372538652653281322130) = box12112_6_gram234_run0 :=
  box12112_6_gram234_run0_eq

def box12112_6_gram234 : Tree 12 := .close 21 0x108381328041403184212180429892839362813243819271218092867283826372538652653281322130
private theorem box12112_6_gram234_checked : box12112_6_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram233_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram234_run (by decide +kernel)

private def box12112_6_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram233_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_6_gram235_run0 : Option (Grid 12) := box12112_6_gram235_run0Rows.map Grid.ofRows
private theorem box12112_6_gram235_run0_eq : (box12112_6_gram233_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_6_gram235_run0 := by decide +kernel

private theorem box12112_6_gram235_run : box12112_6_gram233_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_6_gram235_run0 :=
  box12112_6_gram235_run0_eq

def box12112_6_gram235 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_6_gram235_checked : box12112_6_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram233_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram235_run (by decide +kernel)

def box12112_6_gram233 : Tree 12 := .split 1 0x4285 2 3 (49942702785355) box12112_6_gram234 box12112_6_gram235
private theorem box12112_6_gram233_checked : box12112_6_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram193_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram233_run box12112_6_gram233_left_eq box12112_6_gram233_right_eq box12112_6_gram234_checked box12112_6_gram235_checked

def box12112_6_gram193 : Tree 12 := .split 1 0x7263 2 8 (-63891426070676) box12112_6_gram194 box12112_6_gram233
theorem box12112_6_gram193_checked : box12112_6_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram192_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram193_run box12112_6_gram193_left_eq box12112_6_gram193_right_eq box12112_6_gram194_checked box12112_6_gram233_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
