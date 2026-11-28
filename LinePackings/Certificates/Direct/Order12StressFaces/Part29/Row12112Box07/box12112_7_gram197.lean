module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_7_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram196_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_7_gram197_run0 : Option (Grid 12) := box12112_7_gram197_run0Rows.map Grid.ofRows
private theorem box12112_7_gram197_run0_eq : (box12112_7_gram196_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_7_gram197_run0 := by decide +kernel

private theorem box12112_7_gram197_run : box12112_7_gram196_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_7_gram197_run0 :=
  box12112_7_gram197_run0_eq

private def box12112_7_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram197_run0 0 0 2 8 (-64341176766532) false).map Grid.toRows)
private def box12112_7_gram197_left : Option (Grid 12) := box12112_7_gram197_leftRows.map Grid.ofRows
private theorem box12112_7_gram197_left_eq : splitChild? row12112Orientation.signs box12112_7_gram197_run0 0 0 2 8 (-64341176766532) false = box12112_7_gram197_left := by decide +kernel

private def box12112_7_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram197_run0 0 0 2 8 (-64341176766532) true).map Grid.toRows)
private def box12112_7_gram197_right : Option (Grid 12) := box12112_7_gram197_rightRows.map Grid.ofRows
private theorem box12112_7_gram197_right_eq : splitChild? row12112Orientation.signs box12112_7_gram197_run0 0 0 2 8 (-64341176766532) true = box12112_7_gram197_right := by decide +kernel

private theorem box12112_7_gram198_run : box12112_7_gram197_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram197_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram197_left

private def box12112_7_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram197_left 0 0 2 3 (50413566100351) false).map Grid.toRows)
private def box12112_7_gram198_left : Option (Grid 12) := box12112_7_gram198_leftRows.map Grid.ofRows
private theorem box12112_7_gram198_left_eq : splitChild? row12112Orientation.signs box12112_7_gram197_left 0 0 2 3 (50413566100351) false = box12112_7_gram198_left := by decide +kernel

private def box12112_7_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram197_left 0 0 2 3 (50413566100351) true).map Grid.toRows)
private def box12112_7_gram198_right : Option (Grid 12) := box12112_7_gram198_rightRows.map Grid.ofRows
private theorem box12112_7_gram198_right_eq : splitChild? row12112Orientation.signs box12112_7_gram197_left 0 0 2 3 (50413566100351) true = box12112_7_gram198_right := by decide +kernel

private def box12112_7_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram198_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_7_gram199_run0 : Option (Grid 12) := box12112_7_gram199_run0Rows.map Grid.ofRows
private theorem box12112_7_gram199_run0_eq : (box12112_7_gram198_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_7_gram199_run0 := by decide +kernel

private theorem box12112_7_gram199_run : box12112_7_gram198_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_7_gram199_run0 :=
  box12112_7_gram199_run0_eq

private def box12112_7_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram199_run0 0 0 3 6 (-60117885212983) false).map Grid.toRows)
private def box12112_7_gram199_left : Option (Grid 12) := box12112_7_gram199_leftRows.map Grid.ofRows
private theorem box12112_7_gram199_left_eq : splitChild? row12112Orientation.signs box12112_7_gram199_run0 0 0 3 6 (-60117885212983) false = box12112_7_gram199_left := by decide +kernel

private def box12112_7_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram199_run0 0 0 3 6 (-60117885212983) true).map Grid.toRows)
private def box12112_7_gram199_right : Option (Grid 12) := box12112_7_gram199_rightRows.map Grid.ofRows
private theorem box12112_7_gram199_right_eq : splitChild? row12112Orientation.signs box12112_7_gram199_run0 0 0 3 6 (-60117885212983) true = box12112_7_gram199_right := by decide +kernel

private def box12112_7_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram199_left.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_7_gram200_run0 : Option (Grid 12) := box12112_7_gram200_run0Rows.map Grid.ofRows
private theorem box12112_7_gram200_run0_eq : (box12112_7_gram199_left.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_7_gram200_run0 := by decide +kernel

private theorem box12112_7_gram200_run : box12112_7_gram199_left.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_7_gram200_run0 :=
  box12112_7_gram200_run0_eq

private def box12112_7_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram200_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram200_left : Option (Grid 12) := box12112_7_gram200_leftRows.map Grid.ofRows
private theorem box12112_7_gram200_left_eq : splitChild? row12112Orientation.signs box12112_7_gram200_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram200_left := by decide +kernel

private def box12112_7_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram200_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram200_right : Option (Grid 12) := box12112_7_gram200_rightRows.map Grid.ofRows
private theorem box12112_7_gram200_right_eq : splitChild? row12112Orientation.signs box12112_7_gram200_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram200_right := by decide +kernel

private def box12112_7_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram200_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_7_gram201_run0 : Option (Grid 12) := box12112_7_gram201_run0Rows.map Grid.ofRows
private theorem box12112_7_gram201_run0_eq : (box12112_7_gram200_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_7_gram201_run0 := by decide +kernel

private theorem box12112_7_gram201_run : box12112_7_gram200_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_7_gram201_run0 :=
  box12112_7_gram201_run0_eq

private def box12112_7_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram201_run0 0 0 2 3 (33889963100155) false).map Grid.toRows)
private def box12112_7_gram201_left : Option (Grid 12) := box12112_7_gram201_leftRows.map Grid.ofRows
private theorem box12112_7_gram201_left_eq : splitChild? row12112Orientation.signs box12112_7_gram201_run0 0 0 2 3 (33889963100155) false = box12112_7_gram201_left := by decide +kernel

private def box12112_7_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram201_run0 0 0 2 3 (33889963100155) true).map Grid.toRows)
private def box12112_7_gram201_right : Option (Grid 12) := box12112_7_gram201_rightRows.map Grid.ofRows
private theorem box12112_7_gram201_right_eq : splitChild? row12112Orientation.signs box12112_7_gram201_run0 0 0 2 3 (33889963100155) true = box12112_7_gram201_right := by decide +kernel

private def box12112_7_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram201_left.bind (run row12112Orientation.signs 30 0x843242818461864184314321429661946481843164804310813261324031218043819182813292859563816353829362863265326132603292712130))).map Grid.toRows)
private def box12112_7_gram202_run0 : Option (Grid 12) := box12112_7_gram202_run0Rows.map Grid.ofRows
private theorem box12112_7_gram202_run0_eq : (box12112_7_gram201_left.bind (run row12112Orientation.signs 30 0x843242818461864184314321429661946481843164804310813261324031218043819182813292859563816353829362863265326132603292712130)) = box12112_7_gram202_run0 := by decide +kernel

private theorem box12112_7_gram202_run : box12112_7_gram201_left.bind (run row12112Orientation.signs 30 0x843242818461864184314321429661946481843164804310813261324031218043819182813292859563816353829362863265326132603292712130) = box12112_7_gram202_run0 :=
  box12112_7_gram202_run0_eq

def box12112_7_gram202 : Tree 12 := .close 30 0x843242818461864184314321429661946481843164804310813261324031218043819182813292859563816353829362863265326132603292712130
private theorem box12112_7_gram202_checked : box12112_7_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram201_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram202_run (by decide +kernel)

private def box12112_7_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram201_right.bind (run row12112Orientation.signs 11 0x61946480403143819182863281326132803260322130))).map Grid.toRows)
private def box12112_7_gram203_run0 : Option (Grid 12) := box12112_7_gram203_run0Rows.map Grid.ofRows
private theorem box12112_7_gram203_run0_eq : (box12112_7_gram201_right.bind (run row12112Orientation.signs 11 0x61946480403143819182863281326132803260322130)) = box12112_7_gram203_run0 := by decide +kernel

private theorem box12112_7_gram203_run : box12112_7_gram201_right.bind (run row12112Orientation.signs 11 0x61946480403143819182863281326132803260322130) = box12112_7_gram203_run0 :=
  box12112_7_gram203_run0_eq

def box12112_7_gram203 : Tree 12 := .close 11 0x61946480403143819182863281326132803260322130
private theorem box12112_7_gram203_checked : box12112_7_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram201_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram203_run (by decide +kernel)

def box12112_7_gram201 : Tree 12 := .split 1 0x7283 2 3 (33889963100155) box12112_7_gram202 box12112_7_gram203
private theorem box12112_7_gram201_checked : box12112_7_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram200_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram201_run box12112_7_gram201_left_eq box12112_7_gram201_right_eq box12112_7_gram202_checked box12112_7_gram203_checked

private def box12112_7_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram200_right.bind (run row12112Orientation.signs 32 0xb387b873b863b387b863b832b387b873b263b832b387b27676b3b873b273b832b387b873b832b387b873b273b832b387b873b832b387b873b832b387b873b832b387b29692839362b832b2969283b87393629286b376768372838632))).map Grid.toRows)
private def box12112_7_gram204_run0 : Option (Grid 12) := box12112_7_gram204_run0Rows.map Grid.ofRows
private theorem box12112_7_gram204_run0_eq : (box12112_7_gram200_right.bind (run row12112Orientation.signs 32 0xb387b873b863b387b863b832b387b873b263b832b387b27676b3b873b273b832b387b873b832b387b873b273b832b387b873b832b387b873b832b387b873b832b387b29692839362b832b2969283b87393629286b376768372838632)) = box12112_7_gram204_run0 := by decide +kernel

private def box12112_7_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram204_run0.bind (run row12112Orientation.signs 14 0xb387b873b863b387b863b832b387b873b263b832b387b27676b3b873))).map Grid.toRows)
private def box12112_7_gram204_run32 : Option (Grid 12) := box12112_7_gram204_run32Rows.map Grid.ofRows
private theorem box12112_7_gram204_run32_eq : (box12112_7_gram204_run0.bind (run row12112Orientation.signs 14 0xb387b873b863b387b863b832b387b873b263b832b387b27676b3b873)) = box12112_7_gram204_run32 := by decide +kernel

private theorem box12112_7_gram204_run : box12112_7_gram200_right.bind (run row12112Orientation.signs 46 0xb387b873b863b387b863b832b387b873b263b832b387b27676b3b873b273b832b387b873b832b387b873b273b832b387b873b832b387b873b832b387b873b832b387b29692839362b832b2969283b87393629286b376768372838632) = box12112_7_gram204_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb387b873b863b387b863b832b387b873b263b832b387b27676b3b873b273b832b387b873b832b387b873b273b832b387b873b832b387b873b832b387b873b832b387b29692839362b832b2969283b87393629286b376768372838632 box12112_7_gram204_run0_eq (box12112_7_gram204_run32_eq)

private def box12112_7_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram204_run32 0 0 2 3 (33889963100155) false).map Grid.toRows)
private def box12112_7_gram204_left : Option (Grid 12) := box12112_7_gram204_leftRows.map Grid.ofRows
private theorem box12112_7_gram204_left_eq : splitChild? row12112Orientation.signs box12112_7_gram204_run32 0 0 2 3 (33889963100155) false = box12112_7_gram204_left := by decide +kernel

private def box12112_7_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram204_run32 0 0 2 3 (33889963100155) true).map Grid.toRows)
private def box12112_7_gram204_right : Option (Grid 12) := box12112_7_gram204_rightRows.map Grid.ofRows
private theorem box12112_7_gram204_right_eq : splitChild? row12112Orientation.signs box12112_7_gram204_run32 0 0 2 3 (33889963100155) true = box12112_7_gram204_right := by decide +kernel

private def box12112_7_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram204_left.bind (run row12112Orientation.signs 3 0x32b77283b263))).map Grid.toRows)
private def box12112_7_gram205_run0 : Option (Grid 12) := box12112_7_gram205_run0Rows.map Grid.ofRows
private theorem box12112_7_gram205_run0_eq : (box12112_7_gram204_left.bind (run row12112Orientation.signs 3 0x32b77283b263)) = box12112_7_gram205_run0 := by decide +kernel

private theorem box12112_7_gram205_run : box12112_7_gram204_left.bind (run row12112Orientation.signs 3 0x32b77283b263) = box12112_7_gram205_run0 :=
  box12112_7_gram205_run0_eq

def box12112_7_gram205 : Tree 12 := .close 3 0x32b77283b263
private theorem box12112_7_gram205_checked : box12112_7_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram204_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram205_run (by decide +kernel)

private def box12112_7_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram204_right.bind (run row12112Orientation.signs 9 0x9286927686b376b3b873b3877283b873b863))).map Grid.toRows)
private def box12112_7_gram206_run0 : Option (Grid 12) := box12112_7_gram206_run0Rows.map Grid.ofRows
private theorem box12112_7_gram206_run0_eq : (box12112_7_gram204_right.bind (run row12112Orientation.signs 9 0x9286927686b376b3b873b3877283b873b863)) = box12112_7_gram206_run0 := by decide +kernel

private theorem box12112_7_gram206_run : box12112_7_gram204_right.bind (run row12112Orientation.signs 9 0x9286927686b376b3b873b3877283b873b863) = box12112_7_gram206_run0 :=
  box12112_7_gram206_run0_eq

def box12112_7_gram206 : Tree 12 := .close 9 0x9286927686b376b3b873b3877283b873b863
private theorem box12112_7_gram206_checked : box12112_7_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram204_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram206_run (by decide +kernel)

def box12112_7_gram204 : Tree 12 := .split 46 0xb387b873b863b387b863b832b387b873b263b832b387b27676b3b873b273b832b387b873b832b387b873b273b832b387b873b832b387b873b832b387b873b832b387b29692839362b832b2969283b87393629286b376768372838632 2 3 (33889963100155) box12112_7_gram205 box12112_7_gram206
private theorem box12112_7_gram204_checked : box12112_7_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram200_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram204_run box12112_7_gram204_left_eq box12112_7_gram204_right_eq box12112_7_gram205_checked box12112_7_gram206_checked

def box12112_7_gram200 : Tree 12 := .split 3 0x6130b2636032 2 8 (-87828585099818) box12112_7_gram201 box12112_7_gram204
private theorem box12112_7_gram200_checked : box12112_7_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram199_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram200_run box12112_7_gram200_left_eq box12112_7_gram200_right_eq box12112_7_gram201_checked box12112_7_gram204_checked

private def box12112_7_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram199_right.bind (run row12112Orientation.signs 4 0x8632865265326130))).map Grid.toRows)
private def box12112_7_gram207_run0 : Option (Grid 12) := box12112_7_gram207_run0Rows.map Grid.ofRows
private theorem box12112_7_gram207_run0_eq : (box12112_7_gram199_right.bind (run row12112Orientation.signs 4 0x8632865265326130)) = box12112_7_gram207_run0 := by decide +kernel

private theorem box12112_7_gram207_run : box12112_7_gram199_right.bind (run row12112Orientation.signs 4 0x8632865265326130) = box12112_7_gram207_run0 :=
  box12112_7_gram207_run0_eq

private def box12112_7_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram207_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram207_left : Option (Grid 12) := box12112_7_gram207_leftRows.map Grid.ofRows
private theorem box12112_7_gram207_left_eq : splitChild? row12112Orientation.signs box12112_7_gram207_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram207_left := by decide +kernel

private def box12112_7_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram207_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram207_right : Option (Grid 12) := box12112_7_gram207_rightRows.map Grid.ofRows
private theorem box12112_7_gram207_right_eq : splitChild? row12112Orientation.signs box12112_7_gram207_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram207_right := by decide +kernel

private theorem box12112_7_gram208_run : box12112_7_gram207_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram207_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram207_left

private def box12112_7_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram207_left 0 0 2 3 (33889963100155) false).map Grid.toRows)
private def box12112_7_gram208_left : Option (Grid 12) := box12112_7_gram208_leftRows.map Grid.ofRows
private theorem box12112_7_gram208_left_eq : splitChild? row12112Orientation.signs box12112_7_gram207_left 0 0 2 3 (33889963100155) false = box12112_7_gram208_left := by decide +kernel

private def box12112_7_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram207_left 0 0 2 3 (33889963100155) true).map Grid.toRows)
private def box12112_7_gram208_right : Option (Grid 12) := box12112_7_gram208_rightRows.map Grid.ofRows
private theorem box12112_7_gram208_right_eq : splitChild? row12112Orientation.signs box12112_7_gram207_left 0 0 2 3 (33889963100155) true = box12112_7_gram208_right := by decide +kernel

private def box12112_7_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram208_left.bind (run row12112Orientation.signs 12 0x32b772b67683b273b263b372863263b7b276768372838632))).map Grid.toRows)
private def box12112_7_gram209_run0 : Option (Grid 12) := box12112_7_gram209_run0Rows.map Grid.ofRows
private theorem box12112_7_gram209_run0_eq : (box12112_7_gram208_left.bind (run row12112Orientation.signs 12 0x32b772b67683b273b263b372863263b7b276768372838632)) = box12112_7_gram209_run0 := by decide +kernel

private theorem box12112_7_gram209_run : box12112_7_gram208_left.bind (run row12112Orientation.signs 12 0x32b772b67683b273b263b372863263b7b276768372838632) = box12112_7_gram209_run0 :=
  box12112_7_gram209_run0_eq

def box12112_7_gram209 : Tree 12 := .close 12 0x32b772b67683b273b263b372863263b7b276768372838632
private theorem box12112_7_gram209_checked : box12112_7_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram208_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram209_run (by decide +kernel)

private def box12112_7_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram208_right.bind (run row12112Orientation.signs 14 0x31606310619464808073403170324381728391828132613260322130))).map Grid.toRows)
private def box12112_7_gram210_run0 : Option (Grid 12) := box12112_7_gram210_run0Rows.map Grid.ofRows
private theorem box12112_7_gram210_run0_eq : (box12112_7_gram208_right.bind (run row12112Orientation.signs 14 0x31606310619464808073403170324381728391828132613260322130)) = box12112_7_gram210_run0 := by decide +kernel

private theorem box12112_7_gram210_run : box12112_7_gram208_right.bind (run row12112Orientation.signs 14 0x31606310619464808073403170324381728391828132613260322130) = box12112_7_gram210_run0 :=
  box12112_7_gram210_run0_eq

def box12112_7_gram210 : Tree 12 := .close 14 0x31606310619464808073403170324381728391828132613260322130
private theorem box12112_7_gram210_checked : box12112_7_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram208_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram210_run (by decide +kernel)

def box12112_7_gram208 : Tree 12 := .split 0 0x0 2 3 (33889963100155) box12112_7_gram209 box12112_7_gram210
private theorem box12112_7_gram208_checked : box12112_7_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram207_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram208_run box12112_7_gram208_left_eq box12112_7_gram208_right_eq box12112_7_gram209_checked box12112_7_gram210_checked

private def box12112_7_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram207_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632))).map Grid.toRows)
private def box12112_7_gram211_run0 : Option (Grid 12) := box12112_7_gram211_run0Rows.map Grid.ofRows
private theorem box12112_7_gram211_run0_eq : (box12112_7_gram207_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632)) = box12112_7_gram211_run0 := by decide +kernel

private theorem box12112_7_gram211_run : box12112_7_gram207_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632) = box12112_7_gram211_run0 :=
  box12112_7_gram211_run0_eq

def box12112_7_gram211 : Tree 12 := .close 5 0x63b7768363b776838632
private theorem box12112_7_gram211_checked : box12112_7_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram207_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram211_run (by decide +kernel)

def box12112_7_gram207 : Tree 12 := .split 4 0x8632865265326130 2 8 (-87828585099818) box12112_7_gram208 box12112_7_gram211
private theorem box12112_7_gram207_checked : box12112_7_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram199_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram207_run box12112_7_gram207_left_eq box12112_7_gram207_right_eq box12112_7_gram208_checked box12112_7_gram211_checked

def box12112_7_gram199 : Tree 12 := .split 3 0x865265326032 3 6 (-60117885212983) box12112_7_gram200 box12112_7_gram207
private theorem box12112_7_gram199_checked : box12112_7_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram198_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram199_run box12112_7_gram199_left_eq box12112_7_gram199_right_eq box12112_7_gram200_checked box12112_7_gram207_checked

private theorem box12112_7_gram212_run : box12112_7_gram198_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram198_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram198_right

private def box12112_7_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram198_right 0 0 3 6 (-60117885212983) false).map Grid.toRows)
private def box12112_7_gram212_left : Option (Grid 12) := box12112_7_gram212_leftRows.map Grid.ofRows
private theorem box12112_7_gram212_left_eq : splitChild? row12112Orientation.signs box12112_7_gram198_right 0 0 3 6 (-60117885212983) false = box12112_7_gram212_left := by decide +kernel

private def box12112_7_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram198_right 0 0 3 6 (-60117885212983) true).map Grid.toRows)
private def box12112_7_gram212_right : Option (Grid 12) := box12112_7_gram212_rightRows.map Grid.ofRows
private theorem box12112_7_gram212_right_eq : splitChild? row12112Orientation.signs box12112_7_gram198_right 0 0 3 6 (-60117885212983) true = box12112_7_gram212_right := by decide +kernel

private def box12112_7_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram212_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_7_gram213_run0 : Option (Grid 12) := box12112_7_gram213_run0Rows.map Grid.ofRows
private theorem box12112_7_gram213_run0_eq : (box12112_7_gram212_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_7_gram213_run0 := by decide +kernel

private theorem box12112_7_gram213_run : box12112_7_gram212_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_7_gram213_run0 :=
  box12112_7_gram213_run0_eq

private def box12112_7_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram213_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram213_left : Option (Grid 12) := box12112_7_gram213_leftRows.map Grid.ofRows
private theorem box12112_7_gram213_left_eq : splitChild? row12112Orientation.signs box12112_7_gram213_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram213_left := by decide +kernel

private def box12112_7_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram213_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram213_right : Option (Grid 12) := box12112_7_gram213_rightRows.map Grid.ofRows
private theorem box12112_7_gram213_right_eq : splitChild? row12112Orientation.signs box12112_7_gram213_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram213_right := by decide +kernel

private def box12112_7_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram213_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_7_gram214_run0 : Option (Grid 12) := box12112_7_gram214_run0Rows.map Grid.ofRows
private theorem box12112_7_gram214_run0_eq : (box12112_7_gram213_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_7_gram214_run0 := by decide +kernel

private theorem box12112_7_gram214_run : box12112_7_gram213_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_7_gram214_run0 :=
  box12112_7_gram214_run0_eq

private def box12112_7_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram214_run0 0 0 2 3 (66937169100546) false).map Grid.toRows)
private def box12112_7_gram214_left : Option (Grid 12) := box12112_7_gram214_leftRows.map Grid.ofRows
private theorem box12112_7_gram214_left_eq : splitChild? row12112Orientation.signs box12112_7_gram214_run0 0 0 2 3 (66937169100546) false = box12112_7_gram214_left := by decide +kernel

private def box12112_7_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram214_run0 0 0 2 3 (66937169100546) true).map Grid.toRows)
private def box12112_7_gram214_right : Option (Grid 12) := box12112_7_gram214_rightRows.map Grid.ofRows
private theorem box12112_7_gram214_right_eq : splitChild? row12112Orientation.signs box12112_7_gram214_run0 0 0 2 3 (66937169100546) true = box12112_7_gram214_right := by decide +kernel

private def box12112_7_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram214_left.bind (run row12112Orientation.signs 12 0x829686526598928595639562936265325382863292712130))).map Grid.toRows)
private def box12112_7_gram215_run0 : Option (Grid 12) := box12112_7_gram215_run0Rows.map Grid.ofRows
private theorem box12112_7_gram215_run0_eq : (box12112_7_gram214_left.bind (run row12112Orientation.signs 12 0x829686526598928595639562936265325382863292712130)) = box12112_7_gram215_run0 := by decide +kernel

private theorem box12112_7_gram215_run : box12112_7_gram214_left.bind (run row12112Orientation.signs 12 0x829686526598928595639562936265325382863292712130) = box12112_7_gram215_run0 :=
  box12112_7_gram215_run0_eq

def box12112_7_gram215 : Tree 12 := .close 12 0x829686526598928595639562936265325382863292712130
private theorem box12112_7_gram215_checked : box12112_7_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram214_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram215_run (by decide +kernel)

private def box12112_7_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram214_right.bind (run row12112Orientation.signs 8 0x82969286928595628632653292712130))).map Grid.toRows)
private def box12112_7_gram216_run0 : Option (Grid 12) := box12112_7_gram216_run0Rows.map Grid.ofRows
private theorem box12112_7_gram216_run0_eq : (box12112_7_gram214_right.bind (run row12112Orientation.signs 8 0x82969286928595628632653292712130)) = box12112_7_gram216_run0 := by decide +kernel

private theorem box12112_7_gram216_run : box12112_7_gram214_right.bind (run row12112Orientation.signs 8 0x82969286928595628632653292712130) = box12112_7_gram216_run0 :=
  box12112_7_gram216_run0_eq

def box12112_7_gram216 : Tree 12 := .close 8 0x82969286928595628632653292712130
private theorem box12112_7_gram216_checked : box12112_7_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram214_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram216_run (by decide +kernel)

def box12112_7_gram214 : Tree 12 := .split 1 0x7283 2 3 (66937169100546) box12112_7_gram215 box12112_7_gram216
private theorem box12112_7_gram214_checked : box12112_7_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram213_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram214_run box12112_7_gram214_left_eq box12112_7_gram214_right_eq box12112_7_gram215_checked box12112_7_gram216_checked

private def box12112_7_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram213_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_7_gram217_run0 : Option (Grid 12) := box12112_7_gram217_run0Rows.map Grid.ofRows
private theorem box12112_7_gram217_run0_eq : (box12112_7_gram213_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_7_gram217_run0 := by decide +kernel

private theorem box12112_7_gram217_run : box12112_7_gram213_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_7_gram217_run0 :=
  box12112_7_gram217_run0_eq

private def box12112_7_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram217_run0 0 0 2 3 (66937169100546) false).map Grid.toRows)
private def box12112_7_gram217_left : Option (Grid 12) := box12112_7_gram217_leftRows.map Grid.ofRows
private theorem box12112_7_gram217_left_eq : splitChild? row12112Orientation.signs box12112_7_gram217_run0 0 0 2 3 (66937169100546) false = box12112_7_gram217_left := by decide +kernel

private def box12112_7_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram217_run0 0 0 2 3 (66937169100546) true).map Grid.toRows)
private def box12112_7_gram217_right : Option (Grid 12) := box12112_7_gram217_rightRows.map Grid.ofRows
private theorem box12112_7_gram217_right_eq : splitChild? row12112Orientation.signs box12112_7_gram217_run0 0 0 2 3 (66937169100546) true = box12112_7_gram217_right := by decide +kernel

private def box12112_7_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram217_left.bind (run row12112Orientation.signs 14 0x86424281843143216480431042104031863243818652653281322130))).map Grid.toRows)
private def box12112_7_gram218_run0 : Option (Grid 12) := box12112_7_gram218_run0Rows.map Grid.ofRows
private theorem box12112_7_gram218_run0_eq : (box12112_7_gram217_left.bind (run row12112Orientation.signs 14 0x86424281843143216480431042104031863243818652653281322130)) = box12112_7_gram218_run0 := by decide +kernel

private theorem box12112_7_gram218_run : box12112_7_gram217_left.bind (run row12112Orientation.signs 14 0x86424281843143216480431042104031863243818652653281322130) = box12112_7_gram218_run0 :=
  box12112_7_gram218_run0_eq

def box12112_7_gram218 : Tree 12 := .close 14 0x86424281843143216480431042104031863243818652653281322130
private theorem box12112_7_gram218_checked : box12112_7_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram217_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram218_run (by decide +kernel)

private def box12112_7_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram217_right.bind (run row12112Orientation.signs 9 0x956286526532927172837183538281322130))).map Grid.toRows)
private def box12112_7_gram219_run0 : Option (Grid 12) := box12112_7_gram219_run0Rows.map Grid.ofRows
private theorem box12112_7_gram219_run0_eq : (box12112_7_gram217_right.bind (run row12112Orientation.signs 9 0x956286526532927172837183538281322130)) = box12112_7_gram219_run0 := by decide +kernel

private theorem box12112_7_gram219_run : box12112_7_gram217_right.bind (run row12112Orientation.signs 9 0x956286526532927172837183538281322130) = box12112_7_gram219_run0 :=
  box12112_7_gram219_run0_eq

private def box12112_7_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram219_run0 0 0 3 6 (-72180772121130) false).map Grid.toRows)
private def box12112_7_gram219_left : Option (Grid 12) := box12112_7_gram219_leftRows.map Grid.ofRows
private theorem box12112_7_gram219_left_eq : splitChild? row12112Orientation.signs box12112_7_gram219_run0 0 0 3 6 (-72180772121130) false = box12112_7_gram219_left := by decide +kernel

private def box12112_7_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram219_run0 0 0 3 6 (-72180772121130) true).map Grid.toRows)
private def box12112_7_gram219_right : Option (Grid 12) := box12112_7_gram219_rightRows.map Grid.ofRows
private theorem box12112_7_gram219_right_eq : splitChild? row12112Orientation.signs box12112_7_gram219_run0 0 0 3 6 (-72180772121130) true = box12112_7_gram219_right := by decide +kernel

private def box12112_7_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram219_left.bind (run row12112Orientation.signs 5 0x82969285956386326532))).map Grid.toRows)
private def box12112_7_gram220_run0 : Option (Grid 12) := box12112_7_gram220_run0Rows.map Grid.ofRows
private theorem box12112_7_gram220_run0_eq : (box12112_7_gram219_left.bind (run row12112Orientation.signs 5 0x82969285956386326532)) = box12112_7_gram220_run0 := by decide +kernel

private theorem box12112_7_gram220_run : box12112_7_gram219_left.bind (run row12112Orientation.signs 5 0x82969285956386326532) = box12112_7_gram220_run0 :=
  box12112_7_gram220_run0_eq

def box12112_7_gram220 : Tree 12 := .close 5 0x82969285956386326532
private theorem box12112_7_gram220_checked : box12112_7_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram219_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram220_run (by decide +kernel)

private def box12112_7_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram219_right.bind (run row12112Orientation.signs 13 0x8296928595639582863265988296928695639263936286326532))).map Grid.toRows)
private def box12112_7_gram221_run0 : Option (Grid 12) := box12112_7_gram221_run0Rows.map Grid.ofRows
private theorem box12112_7_gram221_run0_eq : (box12112_7_gram219_right.bind (run row12112Orientation.signs 13 0x8296928595639582863265988296928695639263936286326532)) = box12112_7_gram221_run0 := by decide +kernel

private theorem box12112_7_gram221_run : box12112_7_gram219_right.bind (run row12112Orientation.signs 13 0x8296928595639582863265988296928695639263936286326532) = box12112_7_gram221_run0 :=
  box12112_7_gram221_run0_eq

def box12112_7_gram221 : Tree 12 := .close 13 0x8296928595639582863265988296928695639263936286326532
private theorem box12112_7_gram221_checked : box12112_7_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram219_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram221_run (by decide +kernel)

def box12112_7_gram219 : Tree 12 := .split 9 0x956286526532927172837183538281322130 3 6 (-72180772121130) box12112_7_gram220 box12112_7_gram221
private theorem box12112_7_gram219_checked : box12112_7_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram217_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram219_run box12112_7_gram219_left_eq box12112_7_gram219_right_eq box12112_7_gram220_checked box12112_7_gram221_checked

def box12112_7_gram217 : Tree 12 := .split 1 0x4285 2 3 (66937169100546) box12112_7_gram218 box12112_7_gram219
private theorem box12112_7_gram217_checked : box12112_7_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram213_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram217_run box12112_7_gram217_left_eq box12112_7_gram217_right_eq box12112_7_gram218_checked box12112_7_gram219_checked

def box12112_7_gram213 : Tree 12 := .split 1 0x8673 2 8 (-87828585099818) box12112_7_gram214 box12112_7_gram217
private theorem box12112_7_gram213_checked : box12112_7_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram212_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram213_run box12112_7_gram213_left_eq box12112_7_gram213_right_eq box12112_7_gram214_checked box12112_7_gram217_checked

private def box12112_7_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram212_right.bind (run row12112Orientation.signs 5 0x61305120506365326032))).map Grid.toRows)
private def box12112_7_gram222_run0 : Option (Grid 12) := box12112_7_gram222_run0Rows.map Grid.ofRows
private theorem box12112_7_gram222_run0_eq : (box12112_7_gram212_right.bind (run row12112Orientation.signs 5 0x61305120506365326032)) = box12112_7_gram222_run0 := by decide +kernel

private theorem box12112_7_gram222_run : box12112_7_gram212_right.bind (run row12112Orientation.signs 5 0x61305120506365326032) = box12112_7_gram222_run0 :=
  box12112_7_gram222_run0_eq

private def box12112_7_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram222_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram222_left : Option (Grid 12) := box12112_7_gram222_leftRows.map Grid.ofRows
private theorem box12112_7_gram222_left_eq : splitChild? row12112Orientation.signs box12112_7_gram222_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram222_left := by decide +kernel

private def box12112_7_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram222_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram222_right : Option (Grid 12) := box12112_7_gram222_rightRows.map Grid.ofRows
private theorem box12112_7_gram222_right_eq : splitChild? row12112Orientation.signs box12112_7_gram222_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram222_right := by decide +kernel

private theorem box12112_7_gram223_run : box12112_7_gram222_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram222_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram222_left

private def box12112_7_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram222_left 0 0 2 3 (66937169100546) false).map Grid.toRows)
private def box12112_7_gram223_left : Option (Grid 12) := box12112_7_gram223_leftRows.map Grid.ofRows
private theorem box12112_7_gram223_left_eq : splitChild? row12112Orientation.signs box12112_7_gram222_left 0 0 2 3 (66937169100546) false = box12112_7_gram223_left := by decide +kernel

private def box12112_7_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram222_left 0 0 2 3 (66937169100546) true).map Grid.toRows)
private def box12112_7_gram223_right : Option (Grid 12) := box12112_7_gram223_rightRows.map Grid.ofRows
private theorem box12112_7_gram223_right_eq : splitChild? row12112Orientation.signs box12112_7_gram222_left 0 0 2 3 (66937169100546) true = box12112_7_gram223_right := by decide +kernel

private def box12112_7_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram223_left.bind (run row12112Orientation.signs 8 0x9271b165728386526532813251322130))).map Grid.toRows)
private def box12112_7_gram224_run0 : Option (Grid 12) := box12112_7_gram224_run0Rows.map Grid.ofRows
private theorem box12112_7_gram224_run0_eq : (box12112_7_gram223_left.bind (run row12112Orientation.signs 8 0x9271b165728386526532813251322130)) = box12112_7_gram224_run0 := by decide +kernel

private theorem box12112_7_gram224_run : box12112_7_gram223_left.bind (run row12112Orientation.signs 8 0x9271b165728386526532813251322130) = box12112_7_gram224_run0 :=
  box12112_7_gram224_run0_eq

private def box12112_7_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram224_run0 0 0 3 6 (-48054998304836) false).map Grid.toRows)
private def box12112_7_gram224_left : Option (Grid 12) := box12112_7_gram224_leftRows.map Grid.ofRows
private theorem box12112_7_gram224_left_eq : splitChild? row12112Orientation.signs box12112_7_gram224_run0 0 0 3 6 (-48054998304836) false = box12112_7_gram224_left := by decide +kernel

private def box12112_7_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram224_run0 0 0 3 6 (-48054998304836) true).map Grid.toRows)
private def box12112_7_gram224_right : Option (Grid 12) := box12112_7_gram224_rightRows.map Grid.ofRows
private theorem box12112_7_gram224_right_eq : splitChild? row12112Orientation.signs box12112_7_gram224_run0 0 0 3 6 (-48054998304836) true = box12112_7_gram224_right := by decide +kernel

private def box12112_7_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram224_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2767683b2639263936286326532))).map Grid.toRows)
private def box12112_7_gram225_run0 : Option (Grid 12) := box12112_7_gram225_run0Rows.map Grid.ofRows
private theorem box12112_7_gram225_run0_eq : (box12112_7_gram224_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2767683b2639263936286326532)) = box12112_7_gram225_run0 := by decide +kernel

private theorem box12112_7_gram225_run : box12112_7_gram224_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2767683b2639263936286326532) = box12112_7_gram225_run0 :=
  box12112_7_gram225_run0_eq

private def box12112_7_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram225_run0 0 0 2 8 (-99572289266461) false).map Grid.toRows)
private def box12112_7_gram225_left : Option (Grid 12) := box12112_7_gram225_leftRows.map Grid.ofRows
private theorem box12112_7_gram225_left_eq : splitChild? row12112Orientation.signs box12112_7_gram225_run0 0 0 2 8 (-99572289266461) false = box12112_7_gram225_left := by decide +kernel

private def box12112_7_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram225_run0 0 0 2 8 (-99572289266461) true).map Grid.toRows)
private def box12112_7_gram225_right : Option (Grid 12) := box12112_7_gram225_rightRows.map Grid.ofRows
private theorem box12112_7_gram225_right_eq : splitChild? row12112Orientation.signs box12112_7_gram225_run0 0 0 2 8 (-99572289266461) true = box12112_7_gram225_right := by decide +kernel

private def box12112_7_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram225_left.bind (run row12112Orientation.signs 5 0x82969285956395828632))).map Grid.toRows)
private def box12112_7_gram226_run0 : Option (Grid 12) := box12112_7_gram226_run0Rows.map Grid.ofRows
private theorem box12112_7_gram226_run0_eq : (box12112_7_gram225_left.bind (run row12112Orientation.signs 5 0x82969285956395828632)) = box12112_7_gram226_run0 := by decide +kernel

private theorem box12112_7_gram226_run : box12112_7_gram225_left.bind (run row12112Orientation.signs 5 0x82969285956395828632) = box12112_7_gram226_run0 :=
  box12112_7_gram226_run0_eq

def box12112_7_gram226 : Tree 12 := .close 5 0x82969285956395828632
private theorem box12112_7_gram226_checked : box12112_7_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram225_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram226_run (by decide +kernel)

private def box12112_7_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram225_right.bind (run row12112Orientation.signs 20 0x72969286927676b376838692b3729286b276928576b3768372839563958265825382b37286327281))).map Grid.toRows)
private def box12112_7_gram227_run0 : Option (Grid 12) := box12112_7_gram227_run0Rows.map Grid.ofRows
private theorem box12112_7_gram227_run0_eq : (box12112_7_gram225_right.bind (run row12112Orientation.signs 20 0x72969286927676b376838692b3729286b276928576b3768372839563958265825382b37286327281)) = box12112_7_gram227_run0 := by decide +kernel

private theorem box12112_7_gram227_run : box12112_7_gram225_right.bind (run row12112Orientation.signs 20 0x72969286927676b376838692b3729286b276928576b3768372839563958265825382b37286327281) = box12112_7_gram227_run0 :=
  box12112_7_gram227_run0_eq

def box12112_7_gram227 : Tree 12 := .close 20 0x72969286927676b376838692b3729286b276928576b3768372839563958265825382b37286327281
private theorem box12112_7_gram227_checked : box12112_7_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram225_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram227_run (by decide +kernel)

def box12112_7_gram225 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2767683b2639263936286326532 2 8 (-99572289266461) box12112_7_gram226 box12112_7_gram227
private theorem box12112_7_gram225_checked : box12112_7_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram224_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram225_run box12112_7_gram225_left_eq box12112_7_gram225_right_eq box12112_7_gram226_checked box12112_7_gram227_checked

private def box12112_7_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram224_right.bind (run row12112Orientation.signs 30 0x9286867376b3b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b2767683b2638632))).map Grid.toRows)
private def box12112_7_gram228_run0 : Option (Grid 12) := box12112_7_gram228_run0Rows.map Grid.ofRows
private theorem box12112_7_gram228_run0_eq : (box12112_7_gram224_right.bind (run row12112Orientation.signs 30 0x9286867376b3b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b2767683b2638632)) = box12112_7_gram228_run0 := by decide +kernel

private theorem box12112_7_gram228_run : box12112_7_gram224_right.bind (run row12112Orientation.signs 30 0x9286867376b3b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b2767683b2638632) = box12112_7_gram228_run0 :=
  box12112_7_gram228_run0_eq

private def box12112_7_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram228_run0 0 0 2 8 (-99572289266461) false).map Grid.toRows)
private def box12112_7_gram228_left : Option (Grid 12) := box12112_7_gram228_leftRows.map Grid.ofRows
private theorem box12112_7_gram228_left_eq : splitChild? row12112Orientation.signs box12112_7_gram228_run0 0 0 2 8 (-99572289266461) false = box12112_7_gram228_left := by decide +kernel

private def box12112_7_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram228_run0 0 0 2 8 (-99572289266461) true).map Grid.toRows)
private def box12112_7_gram228_right : Option (Grid 12) := box12112_7_gram228_rightRows.map Grid.ofRows
private theorem box12112_7_gram228_right_eq : splitChild? row12112Orientation.signs box12112_7_gram228_run0 0 0 2 8 (-99572289266461) true = box12112_7_gram228_right := by decide +kernel

private def box12112_7_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram228_left.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582538291825182b1328132))).map Grid.toRows)
private def box12112_7_gram229_run0 : Option (Grid 12) := box12112_7_gram229_run0Rows.map Grid.ofRows
private theorem box12112_7_gram229_run0_eq : (box12112_7_gram228_left.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582538291825182b1328132)) = box12112_7_gram229_run0 := by decide +kernel

private theorem box12112_7_gram229_run : box12112_7_gram228_left.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582538291825182b1328132) = box12112_7_gram229_run0 :=
  box12112_7_gram229_run0_eq

def box12112_7_gram229 : Tree 12 := .close 9 0xb1a5a194b5636582538291825182b1328132
private theorem box12112_7_gram229_checked : box12112_7_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram228_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram229_run (by decide +kernel)

private def box12112_7_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram228_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132))).map Grid.toRows)
private def box12112_7_gram230_run0 : Option (Grid 12) := box12112_7_gram230_run0Rows.map Grid.ofRows
private theorem box12112_7_gram230_run0_eq : (box12112_7_gram228_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132)) = box12112_7_gram230_run0 := by decide +kernel

private theorem box12112_7_gram230_run : box12112_7_gram228_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132) = box12112_7_gram230_run0 :=
  box12112_7_gram230_run0_eq

def box12112_7_gram230 : Tree 12 := .close 10 0xb1a5a194b56365825382918251828632b1328132
private theorem box12112_7_gram230_checked : box12112_7_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram228_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram230_run (by decide +kernel)

def box12112_7_gram228 : Tree 12 := .split 30 0x9286867376b3b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b2767683b2638632 2 8 (-99572289266461) box12112_7_gram229 box12112_7_gram230
private theorem box12112_7_gram228_checked : box12112_7_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram224_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram228_run box12112_7_gram228_left_eq box12112_7_gram228_right_eq box12112_7_gram229_checked box12112_7_gram230_checked

def box12112_7_gram224 : Tree 12 := .split 8 0x9271b165728386526532813251322130 3 6 (-48054998304836) box12112_7_gram225 box12112_7_gram228
private theorem box12112_7_gram224_checked : box12112_7_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram223_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram224_run box12112_7_gram224_left_eq box12112_7_gram224_right_eq box12112_7_gram225_checked box12112_7_gram228_checked

private def box12112_7_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram223_right.bind (run row12112Orientation.signs 15 0x927190719021918281327132703292717283726381528632513280322130))).map Grid.toRows)
private def box12112_7_gram231_run0 : Option (Grid 12) := box12112_7_gram231_run0Rows.map Grid.ofRows
private theorem box12112_7_gram231_run0_eq : (box12112_7_gram223_right.bind (run row12112Orientation.signs 15 0x927190719021918281327132703292717283726381528632513280322130)) = box12112_7_gram231_run0 := by decide +kernel

private theorem box12112_7_gram231_run : box12112_7_gram223_right.bind (run row12112Orientation.signs 15 0x927190719021918281327132703292717283726381528632513280322130) = box12112_7_gram231_run0 :=
  box12112_7_gram231_run0_eq

private def box12112_7_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram231_run0 0 0 3 6 (-48054998304836) false).map Grid.toRows)
private def box12112_7_gram231_left : Option (Grid 12) := box12112_7_gram231_leftRows.map Grid.ofRows
private theorem box12112_7_gram231_left_eq : splitChild? row12112Orientation.signs box12112_7_gram231_run0 0 0 3 6 (-48054998304836) false = box12112_7_gram231_left := by decide +kernel

private def box12112_7_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram231_run0 0 0 3 6 (-48054998304836) true).map Grid.toRows)
private def box12112_7_gram231_right : Option (Grid 12) := box12112_7_gram231_rightRows.map Grid.ofRows
private theorem box12112_7_gram231_right_eq : splitChild? row12112Orientation.signs box12112_7_gram231_run0 0 0 3 6 (-48054998304836) true = box12112_7_gram231_right := by decide +kernel

private def box12112_7_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram231_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_7_gram232_run0 : Option (Grid 12) := box12112_7_gram232_run0Rows.map Grid.ofRows
private theorem box12112_7_gram232_run0_eq : (box12112_7_gram231_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_7_gram232_run0 := by decide +kernel

private theorem box12112_7_gram232_run : box12112_7_gram231_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_7_gram232_run0 :=
  box12112_7_gram232_run0_eq

def box12112_7_gram232 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_7_gram232_checked : box12112_7_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram231_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram232_run (by decide +kernel)

private def box12112_7_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram231_right.bind (run row12112Orientation.signs 13 0x8396938686909082906292868063869086739073936276326032))).map Grid.toRows)
private def box12112_7_gram233_run0 : Option (Grid 12) := box12112_7_gram233_run0Rows.map Grid.ofRows
private theorem box12112_7_gram233_run0_eq : (box12112_7_gram231_right.bind (run row12112Orientation.signs 13 0x8396938686909082906292868063869086739073936276326032)) = box12112_7_gram233_run0 := by decide +kernel

private theorem box12112_7_gram233_run : box12112_7_gram231_right.bind (run row12112Orientation.signs 13 0x8396938686909082906292868063869086739073936276326032) = box12112_7_gram233_run0 :=
  box12112_7_gram233_run0_eq

def box12112_7_gram233 : Tree 12 := .close 13 0x8396938686909082906292868063869086739073936276326032
private theorem box12112_7_gram233_checked : box12112_7_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram231_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram233_run (by decide +kernel)

def box12112_7_gram231 : Tree 12 := .split 15 0x927190719021918281327132703292717283726381528632513280322130 3 6 (-48054998304836) box12112_7_gram232 box12112_7_gram233
private theorem box12112_7_gram231_checked : box12112_7_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram223_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram231_run box12112_7_gram231_left_eq box12112_7_gram231_right_eq box12112_7_gram232_checked box12112_7_gram233_checked

def box12112_7_gram223 : Tree 12 := .split 0 0x0 2 3 (66937169100546) box12112_7_gram224 box12112_7_gram231
private theorem box12112_7_gram223_checked : box12112_7_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram222_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram223_run box12112_7_gram223_left_eq box12112_7_gram223_right_eq box12112_7_gram224_checked box12112_7_gram231_checked

private def box12112_7_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram222_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_7_gram234_run0 : Option (Grid 12) := box12112_7_gram234_run0Rows.map Grid.ofRows
private theorem box12112_7_gram234_run0_eq : (box12112_7_gram222_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_7_gram234_run0 := by decide +kernel

private theorem box12112_7_gram234_run : box12112_7_gram222_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_7_gram234_run0 :=
  box12112_7_gram234_run0_eq

private def box12112_7_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram234_run0 0 0 2 3 (66937169100546) false).map Grid.toRows)
private def box12112_7_gram234_left : Option (Grid 12) := box12112_7_gram234_leftRows.map Grid.ofRows
private theorem box12112_7_gram234_left_eq : splitChild? row12112Orientation.signs box12112_7_gram234_run0 0 0 2 3 (66937169100546) false = box12112_7_gram234_left := by decide +kernel

private def box12112_7_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram234_run0 0 0 2 3 (66937169100546) true).map Grid.toRows)
private def box12112_7_gram234_right : Option (Grid 12) := box12112_7_gram234_rightRows.map Grid.ofRows
private theorem box12112_7_gram234_right_eq : splitChild? row12112Orientation.signs box12112_7_gram234_run0 0 0 2 3 (66937169100546) true = box12112_7_gram234_right := by decide +kernel

private def box12112_7_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram234_left.bind (run row12112Orientation.signs 20 0x86418431432164804310421061944031648080737032438170817283918286328132613260322130))).map Grid.toRows)
private def box12112_7_gram235_run0 : Option (Grid 12) := box12112_7_gram235_run0Rows.map Grid.ofRows
private theorem box12112_7_gram235_run0_eq : (box12112_7_gram234_left.bind (run row12112Orientation.signs 20 0x86418431432164804310421061944031648080737032438170817283918286328132613260322130)) = box12112_7_gram235_run0 := by decide +kernel

private theorem box12112_7_gram235_run : box12112_7_gram234_left.bind (run row12112Orientation.signs 20 0x86418431432164804310421061944031648080737032438170817283918286328132613260322130) = box12112_7_gram235_run0 :=
  box12112_7_gram235_run0_eq

def box12112_7_gram235 : Tree 12 := .close 20 0x86418431432164804310421061944031648080737032438170817283918286328132613260322130
private theorem box12112_7_gram235_checked : box12112_7_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram234_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram235_run (by decide +kernel)

private def box12112_7_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram234_right.bind (run row12112Orientation.signs 6 0x927142107283718381322130))).map Grid.toRows)
private def box12112_7_gram236_run0 : Option (Grid 12) := box12112_7_gram236_run0Rows.map Grid.ofRows
private theorem box12112_7_gram236_run0_eq : (box12112_7_gram234_right.bind (run row12112Orientation.signs 6 0x927142107283718381322130)) = box12112_7_gram236_run0 := by decide +kernel

private theorem box12112_7_gram236_run : box12112_7_gram234_right.bind (run row12112Orientation.signs 6 0x927142107283718381322130) = box12112_7_gram236_run0 :=
  box12112_7_gram236_run0_eq

private def box12112_7_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram236_run0 0 0 3 6 (-48054998304836) false).map Grid.toRows)
private def box12112_7_gram236_left : Option (Grid 12) := box12112_7_gram236_leftRows.map Grid.ofRows
private theorem box12112_7_gram236_left_eq : splitChild? row12112Orientation.signs box12112_7_gram236_run0 0 0 3 6 (-48054998304836) false = box12112_7_gram236_left := by decide +kernel

private def box12112_7_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram236_run0 0 0 3 6 (-48054998304836) true).map Grid.toRows)
private def box12112_7_gram236_right : Option (Grid 12) := box12112_7_gram236_rightRows.map Grid.ofRows
private theorem box12112_7_gram236_right_eq : splitChild? row12112Orientation.signs box12112_7_gram236_run0 0 0 3 6 (-48054998304836) true = box12112_7_gram236_right := by decide +kernel

private def box12112_7_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram236_left.bind (run row12112Orientation.signs 6 0x936292869263936286326532))).map Grid.toRows)
private def box12112_7_gram237_run0 : Option (Grid 12) := box12112_7_gram237_run0Rows.map Grid.ofRows
private theorem box12112_7_gram237_run0_eq : (box12112_7_gram236_left.bind (run row12112Orientation.signs 6 0x936292869263936286326532)) = box12112_7_gram237_run0 := by decide +kernel

private theorem box12112_7_gram237_run : box12112_7_gram236_left.bind (run row12112Orientation.signs 6 0x936292869263936286326532) = box12112_7_gram237_run0 :=
  box12112_7_gram237_run0_eq

private def box12112_7_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram237_run0 0 0 2 8 (-76084880933175) false).map Grid.toRows)
private def box12112_7_gram237_left : Option (Grid 12) := box12112_7_gram237_leftRows.map Grid.ofRows
private theorem box12112_7_gram237_left_eq : splitChild? row12112Orientation.signs box12112_7_gram237_run0 0 0 2 8 (-76084880933175) false = box12112_7_gram237_left := by decide +kernel

private def box12112_7_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram237_run0 0 0 2 8 (-76084880933175) true).map Grid.toRows)
private def box12112_7_gram237_right : Option (Grid 12) := box12112_7_gram237_rightRows.map Grid.ofRows
private theorem box12112_7_gram237_right_eq : splitChild? row12112Orientation.signs box12112_7_gram237_run0 0 0 2 8 (-76084880933175) true = box12112_7_gram237_right := by decide +kernel

private def box12112_7_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram237_left.bind (run row12112Orientation.signs 12 0x986286526598829695869286928595639582658253828632))).map Grid.toRows)
private def box12112_7_gram238_run0 : Option (Grid 12) := box12112_7_gram238_run0Rows.map Grid.ofRows
private theorem box12112_7_gram238_run0_eq : (box12112_7_gram237_left.bind (run row12112Orientation.signs 12 0x986286526598829695869286928595639582658253828632)) = box12112_7_gram238_run0 := by decide +kernel

private theorem box12112_7_gram238_run : box12112_7_gram237_left.bind (run row12112Orientation.signs 12 0x986286526598829695869286928595639582658253828632) = box12112_7_gram238_run0 :=
  box12112_7_gram238_run0_eq

def box12112_7_gram238 : Tree 12 := .close 12 0x986286526598829695869286928595639582658253828632
private theorem box12112_7_gram238_checked : box12112_7_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram237_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram238_run (by decide +kernel)

private def box12112_7_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram237_right.bind (run row12112Orientation.signs 6 0x918491828421928642858632))).map Grid.toRows)
private def box12112_7_gram239_run0 : Option (Grid 12) := box12112_7_gram239_run0Rows.map Grid.ofRows
private theorem box12112_7_gram239_run0_eq : (box12112_7_gram237_right.bind (run row12112Orientation.signs 6 0x918491828421928642858632)) = box12112_7_gram239_run0 := by decide +kernel

private theorem box12112_7_gram239_run : box12112_7_gram237_right.bind (run row12112Orientation.signs 6 0x918491828421928642858632) = box12112_7_gram239_run0 :=
  box12112_7_gram239_run0_eq

def box12112_7_gram239 : Tree 12 := .close 6 0x918491828421928642858632
private theorem box12112_7_gram239_checked : box12112_7_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram237_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram239_run (by decide +kernel)

def box12112_7_gram237 : Tree 12 := .split 6 0x936292869263936286326532 2 8 (-76084880933175) box12112_7_gram238 box12112_7_gram239
private theorem box12112_7_gram237_checked : box12112_7_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram236_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram237_run box12112_7_gram237_left_eq box12112_7_gram237_right_eq box12112_7_gram238_checked box12112_7_gram239_checked

private def box12112_7_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram236_right.bind (run row12112Orientation.signs 10 0x6194918484616194918264806130806386326032))).map Grid.toRows)
private def box12112_7_gram240_run0 : Option (Grid 12) := box12112_7_gram240_run0Rows.map Grid.ofRows
private theorem box12112_7_gram240_run0_eq : (box12112_7_gram236_right.bind (run row12112Orientation.signs 10 0x6194918484616194918264806130806386326032)) = box12112_7_gram240_run0 := by decide +kernel

private theorem box12112_7_gram240_run : box12112_7_gram236_right.bind (run row12112Orientation.signs 10 0x6194918484616194918264806130806386326032) = box12112_7_gram240_run0 :=
  box12112_7_gram240_run0_eq

def box12112_7_gram240 : Tree 12 := .close 10 0x6194918484616194918264806130806386326032
private theorem box12112_7_gram240_checked : box12112_7_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram236_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram240_run (by decide +kernel)

def box12112_7_gram236 : Tree 12 := .split 6 0x927142107283718381322130 3 6 (-48054998304836) box12112_7_gram237 box12112_7_gram240
private theorem box12112_7_gram236_checked : box12112_7_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram234_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram236_run box12112_7_gram236_left_eq box12112_7_gram236_right_eq box12112_7_gram237_checked box12112_7_gram240_checked

def box12112_7_gram234 : Tree 12 := .split 2 0x42858652 2 3 (66937169100546) box12112_7_gram235 box12112_7_gram236
private theorem box12112_7_gram234_checked : box12112_7_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram222_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram234_run box12112_7_gram234_left_eq box12112_7_gram234_right_eq box12112_7_gram235_checked box12112_7_gram236_checked

def box12112_7_gram222 : Tree 12 := .split 5 0x61305120506365326032 2 8 (-87828585099818) box12112_7_gram223 box12112_7_gram234
private theorem box12112_7_gram222_checked : box12112_7_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram212_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram222_run box12112_7_gram222_left_eq box12112_7_gram222_right_eq box12112_7_gram223_checked box12112_7_gram234_checked

def box12112_7_gram212 : Tree 12 := .split 0 0x0 3 6 (-60117885212983) box12112_7_gram213 box12112_7_gram222
private theorem box12112_7_gram212_checked : box12112_7_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram198_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram212_run box12112_7_gram212_left_eq box12112_7_gram212_right_eq box12112_7_gram213_checked box12112_7_gram222_checked

def box12112_7_gram198 : Tree 12 := .split 0 0x0 2 3 (50413566100351) box12112_7_gram199 box12112_7_gram212
private theorem box12112_7_gram198_checked : box12112_7_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram197_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram198_run box12112_7_gram198_left_eq box12112_7_gram198_right_eq box12112_7_gram199_checked box12112_7_gram212_checked

private def box12112_7_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram197_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_7_gram241_run0 : Option (Grid 12) := box12112_7_gram241_run0Rows.map Grid.ofRows
private theorem box12112_7_gram241_run0_eq : (box12112_7_gram197_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_7_gram241_run0 := by decide +kernel

private theorem box12112_7_gram241_run : box12112_7_gram197_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_7_gram241_run0 :=
  box12112_7_gram241_run0_eq

private def box12112_7_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram241_run0 0 0 2 3 (50413566100351) false).map Grid.toRows)
private def box12112_7_gram241_left : Option (Grid 12) := box12112_7_gram241_leftRows.map Grid.ofRows
private theorem box12112_7_gram241_left_eq : splitChild? row12112Orientation.signs box12112_7_gram241_run0 0 0 2 3 (50413566100351) false = box12112_7_gram241_left := by decide +kernel

private def box12112_7_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram241_run0 0 0 2 3 (50413566100351) true).map Grid.toRows)
private def box12112_7_gram241_right : Option (Grid 12) := box12112_7_gram241_rightRows.map Grid.ofRows
private theorem box12112_7_gram241_right_eq : splitChild? row12112Orientation.signs box12112_7_gram241_run0 0 0 2 3 (50413566100351) true = box12112_7_gram241_right := by decide +kernel

private def box12112_7_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram241_left.bind (run row12112Orientation.signs 32 0x1086619491849182618260828632813280414031842164802180429863b776839283807382636082936286328132703243819271218061309286728386526532813272302130))).map Grid.toRows)
private def box12112_7_gram242_run0 : Option (Grid 12) := box12112_7_gram242_run0Rows.map Grid.ofRows
private theorem box12112_7_gram242_run0_eq : (box12112_7_gram241_left.bind (run row12112Orientation.signs 32 0x1086619491849182618260828632813280414031842164802180429863b776839283807382636082936286328132703243819271218061309286728386526532813272302130)) = box12112_7_gram242_run0 := by decide +kernel

private def box12112_7_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram242_run0.bind (run row12112Orientation.signs 3 0x108661949184))).map Grid.toRows)
private def box12112_7_gram242_run32 : Option (Grid 12) := box12112_7_gram242_run32Rows.map Grid.ofRows
private theorem box12112_7_gram242_run32_eq : (box12112_7_gram242_run0.bind (run row12112Orientation.signs 3 0x108661949184)) = box12112_7_gram242_run32 := by decide +kernel

private theorem box12112_7_gram242_run : box12112_7_gram241_left.bind (run row12112Orientation.signs 35 0x1086619491849182618260828632813280414031842164802180429863b776839283807382636082936286328132703243819271218061309286728386526532813272302130) = box12112_7_gram242_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x1086619491849182618260828632813280414031842164802180429863b776839283807382636082936286328132703243819271218061309286728386526532813272302130 box12112_7_gram242_run0_eq (box12112_7_gram242_run32_eq)

def box12112_7_gram242 : Tree 12 := .close 35 0x1086619491849182618260828632813280414031842164802180429863b776839283807382636082936286328132703243819271218061309286728386526532813272302130
private theorem box12112_7_gram242_checked : box12112_7_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram241_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram242_run (by decide +kernel)

private def box12112_7_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram241_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_7_gram243_run0 : Option (Grid 12) := box12112_7_gram243_run0Rows.map Grid.ofRows
private theorem box12112_7_gram243_run0_eq : (box12112_7_gram241_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_7_gram243_run0 := by decide +kernel

private theorem box12112_7_gram243_run : box12112_7_gram241_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_7_gram243_run0 :=
  box12112_7_gram243_run0_eq

def box12112_7_gram243 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_7_gram243_checked : box12112_7_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram241_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram243_run (by decide +kernel)

def box12112_7_gram241 : Tree 12 := .split 1 0x4285 2 3 (50413566100351) box12112_7_gram242 box12112_7_gram243
private theorem box12112_7_gram241_checked : box12112_7_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram197_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram241_run box12112_7_gram241_left_eq box12112_7_gram241_right_eq box12112_7_gram242_checked box12112_7_gram243_checked

def box12112_7_gram197 : Tree 12 := .split 1 0x7263 2 8 (-64341176766532) box12112_7_gram198 box12112_7_gram241
theorem box12112_7_gram197_checked : box12112_7_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram196_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram197_run box12112_7_gram197_left_eq box12112_7_gram197_right_eq box12112_7_gram198_checked box12112_7_gram241_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
