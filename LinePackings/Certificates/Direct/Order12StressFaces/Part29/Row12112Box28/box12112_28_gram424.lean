module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_28_gram424_run : box12112_28_gram380_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram380_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram380_right

private def box12112_28_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram380_right 0 0 3 6 (-49615230648674) false).map Grid.toRows)
private def box12112_28_gram424_left : Option (Grid 12) := box12112_28_gram424_leftRows.map Grid.ofRows
private theorem box12112_28_gram424_left_eq : splitChild? row12112Orientation.signs box12112_28_gram380_right 0 0 3 6 (-49615230648674) false = box12112_28_gram424_left := by decide +kernel

private def box12112_28_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram380_right 0 0 3 6 (-49615230648674) true).map Grid.toRows)
private def box12112_28_gram424_right : Option (Grid 12) := box12112_28_gram424_rightRows.map Grid.ofRows
private theorem box12112_28_gram424_right_eq : splitChild? row12112Orientation.signs box12112_28_gram380_right 0 0 3 6 (-49615230648674) true = box12112_28_gram424_right := by decide +kernel

private def box12112_28_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram424_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_28_gram425_run0 : Option (Grid 12) := box12112_28_gram425_run0Rows.map Grid.ofRows
private theorem box12112_28_gram425_run0_eq : (box12112_28_gram424_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_28_gram425_run0 := by decide +kernel

private theorem box12112_28_gram425_run : box12112_28_gram424_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_28_gram425_run0 :=
  box12112_28_gram425_run0_eq

private def box12112_28_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram425_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram425_left : Option (Grid 12) := box12112_28_gram425_leftRows.map Grid.ofRows
private theorem box12112_28_gram425_left_eq : splitChild? row12112Orientation.signs box12112_28_gram425_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram425_left := by decide +kernel

private def box12112_28_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram425_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram425_right : Option (Grid 12) := box12112_28_gram425_rightRows.map Grid.ofRows
private theorem box12112_28_gram425_right_eq : splitChild? row12112Orientation.signs box12112_28_gram425_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram425_right := by decide +kernel

private def box12112_28_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram425_left.bind (run row12112Orientation.signs 3 0x928672838632))).map Grid.toRows)
private def box12112_28_gram426_run0 : Option (Grid 12) := box12112_28_gram426_run0Rows.map Grid.ofRows
private theorem box12112_28_gram426_run0_eq : (box12112_28_gram425_left.bind (run row12112Orientation.signs 3 0x928672838632)) = box12112_28_gram426_run0 := by decide +kernel

private theorem box12112_28_gram426_run : box12112_28_gram425_left.bind (run row12112Orientation.signs 3 0x928672838632) = box12112_28_gram426_run0 :=
  box12112_28_gram426_run0_eq

private def box12112_28_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram426_run0 0 0 2 3 (76210373282339) false).map Grid.toRows)
private def box12112_28_gram426_left : Option (Grid 12) := box12112_28_gram426_leftRows.map Grid.ofRows
private theorem box12112_28_gram426_left_eq : splitChild? row12112Orientation.signs box12112_28_gram426_run0 0 0 2 3 (76210373282339) false = box12112_28_gram426_left := by decide +kernel

private def box12112_28_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram426_run0 0 0 2 3 (76210373282339) true).map Grid.toRows)
private def box12112_28_gram426_right : Option (Grid 12) := box12112_28_gram426_rightRows.map Grid.ofRows
private theorem box12112_28_gram426_right_eq : splitChild? row12112Orientation.signs box12112_28_gram426_run0 0 0 2 3 (76210373282339) true = box12112_28_gram426_right := by decide +kernel

private def box12112_28_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram426_left.bind (run row12112Orientation.signs 12 0x927191839362927171327283918393628132603292712130))).map Grid.toRows)
private def box12112_28_gram427_run0 : Option (Grid 12) := box12112_28_gram427_run0Rows.map Grid.ofRows
private theorem box12112_28_gram427_run0_eq : (box12112_28_gram426_left.bind (run row12112Orientation.signs 12 0x927191839362927171327283918393628132603292712130)) = box12112_28_gram427_run0 := by decide +kernel

private theorem box12112_28_gram427_run : box12112_28_gram426_left.bind (run row12112Orientation.signs 12 0x927191839362927171327283918393628132603292712130) = box12112_28_gram427_run0 :=
  box12112_28_gram427_run0_eq

private def box12112_28_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram427_run0 0 0 3 6 (-61377045850388) false).map Grid.toRows)
private def box12112_28_gram427_left : Option (Grid 12) := box12112_28_gram427_leftRows.map Grid.ofRows
private theorem box12112_28_gram427_left_eq : splitChild? row12112Orientation.signs box12112_28_gram427_run0 0 0 3 6 (-61377045850388) false = box12112_28_gram427_left := by decide +kernel

private def box12112_28_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram427_run0 0 0 3 6 (-61377045850388) true).map Grid.toRows)
private def box12112_28_gram427_right : Option (Grid 12) := box12112_28_gram427_rightRows.map Grid.ofRows
private theorem box12112_28_gram427_right_eq : splitChild? row12112Orientation.signs box12112_28_gram427_run0 0 0 3 6 (-61377045850388) true = box12112_28_gram427_right := by decide +kernel

private def box12112_28_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram427_left.bind (run row12112Orientation.signs 17 0x92859563659295829362927165988296729692867683918386739562936286326532))).map Grid.toRows)
private def box12112_28_gram428_run0 : Option (Grid 12) := box12112_28_gram428_run0Rows.map Grid.ofRows
private theorem box12112_28_gram428_run0_eq : (box12112_28_gram427_left.bind (run row12112Orientation.signs 17 0x92859563659295829362927165988296729692867683918386739562936286326532)) = box12112_28_gram428_run0 := by decide +kernel

private theorem box12112_28_gram428_run : box12112_28_gram427_left.bind (run row12112Orientation.signs 17 0x92859563659295829362927165988296729692867683918386739562936286326532) = box12112_28_gram428_run0 :=
  box12112_28_gram428_run0_eq

def box12112_28_gram428 : Tree 12 := .close 17 0x92859563659295829362927165988296729692867683918386739562936286326532
private theorem box12112_28_gram428_checked : box12112_28_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram427_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram428_run (by decide +kernel)

private def box12112_28_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram427_right.bind (run row12112Orientation.signs 11 0x95629271918292869183816393628632867365326130))).map Grid.toRows)
private def box12112_28_gram429_run0 : Option (Grid 12) := box12112_28_gram429_run0Rows.map Grid.ofRows
private theorem box12112_28_gram429_run0_eq : (box12112_28_gram427_right.bind (run row12112Orientation.signs 11 0x95629271918292869183816393628632867365326130)) = box12112_28_gram429_run0 := by decide +kernel

private theorem box12112_28_gram429_run : box12112_28_gram427_right.bind (run row12112Orientation.signs 11 0x95629271918292869183816393628632867365326130) = box12112_28_gram429_run0 :=
  box12112_28_gram429_run0_eq

private def box12112_28_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram429_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram429_left : Option (Grid 12) := box12112_28_gram429_leftRows.map Grid.ofRows
private theorem box12112_28_gram429_left_eq : splitChild? row12112Orientation.signs box12112_28_gram429_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram429_left := by decide +kernel

private def box12112_28_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram429_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram429_right : Option (Grid 12) := box12112_28_gram429_rightRows.map Grid.ofRows
private theorem box12112_28_gram429_right_eq : splitChild? row12112Orientation.signs box12112_28_gram429_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram429_right := by decide +kernel

private def box12112_28_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram429_left.bind (run row12112Orientation.signs 10 0x8692863292718296729692867683918286328132))).map Grid.toRows)
private def box12112_28_gram430_run0 : Option (Grid 12) := box12112_28_gram430_run0Rows.map Grid.ofRows
private theorem box12112_28_gram430_run0_eq : (box12112_28_gram429_left.bind (run row12112Orientation.signs 10 0x8692863292718296729692867683918286328132)) = box12112_28_gram430_run0 := by decide +kernel

private theorem box12112_28_gram430_run : box12112_28_gram429_left.bind (run row12112Orientation.signs 10 0x8692863292718296729692867683918286328132) = box12112_28_gram430_run0 :=
  box12112_28_gram430_run0_eq

def box12112_28_gram430 : Tree 12 := .close 10 0x8692863292718296729692867683918286328132
private theorem box12112_28_gram430_checked : box12112_28_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram429_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram430_run (by decide +kernel)

private def box12112_28_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram429_right.bind (run row12112Orientation.signs 6 0x829692859563658253828632))).map Grid.toRows)
private def box12112_28_gram431_run0 : Option (Grid 12) := box12112_28_gram431_run0Rows.map Grid.ofRows
private theorem box12112_28_gram431_run0_eq : (box12112_28_gram429_right.bind (run row12112Orientation.signs 6 0x829692859563658253828632)) = box12112_28_gram431_run0 := by decide +kernel

private theorem box12112_28_gram431_run : box12112_28_gram429_right.bind (run row12112Orientation.signs 6 0x829692859563658253828632) = box12112_28_gram431_run0 :=
  box12112_28_gram431_run0_eq

def box12112_28_gram431 : Tree 12 := .close 6 0x829692859563658253828632
private theorem box12112_28_gram431_checked : box12112_28_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram429_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram431_run (by decide +kernel)

def box12112_28_gram429 : Tree 12 := .split 11 0x95629271918292869183816393628632867365326130 2 8 (-107688636678230) box12112_28_gram430 box12112_28_gram431
private theorem box12112_28_gram429_checked : box12112_28_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram427_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram429_run box12112_28_gram429_left_eq box12112_28_gram429_right_eq box12112_28_gram430_checked box12112_28_gram431_checked

def box12112_28_gram427 : Tree 12 := .split 12 0x927191839362927171327283918393628132603292712130 3 6 (-61377045850388) box12112_28_gram428 box12112_28_gram429
private theorem box12112_28_gram427_checked : box12112_28_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram426_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram427_run box12112_28_gram427_left_eq box12112_28_gram427_right_eq box12112_28_gram428_checked box12112_28_gram429_checked

private def box12112_28_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram426_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_28_gram432_run0 : Option (Grid 12) := box12112_28_gram432_run0Rows.map Grid.ofRows
private theorem box12112_28_gram432_run0_eq : (box12112_28_gram426_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_28_gram432_run0 := by decide +kernel

private theorem box12112_28_gram432_run : box12112_28_gram426_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_28_gram432_run0 :=
  box12112_28_gram432_run0_eq

def box12112_28_gram432 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_28_gram432_checked : box12112_28_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram426_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram432_run (by decide +kernel)

def box12112_28_gram426 : Tree 12 := .split 3 0x928672838632 2 3 (76210373282339) box12112_28_gram427 box12112_28_gram432
private theorem box12112_28_gram426_checked : box12112_28_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram425_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram426_run box12112_28_gram426_left_eq box12112_28_gram426_right_eq box12112_28_gram427_checked box12112_28_gram432_checked

private def box12112_28_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram425_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_28_gram433_run0 : Option (Grid 12) := box12112_28_gram433_run0Rows.map Grid.ofRows
private theorem box12112_28_gram433_run0_eq : (box12112_28_gram425_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram433_run0 := by decide +kernel

private theorem box12112_28_gram433_run : box12112_28_gram425_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram433_run0 :=
  box12112_28_gram433_run0_eq

private def box12112_28_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram433_run0 0 0 2 3 (76210373282339) false).map Grid.toRows)
private def box12112_28_gram433_left : Option (Grid 12) := box12112_28_gram433_leftRows.map Grid.ofRows
private theorem box12112_28_gram433_left_eq : splitChild? row12112Orientation.signs box12112_28_gram433_run0 0 0 2 3 (76210373282339) false = box12112_28_gram433_left := by decide +kernel

private def box12112_28_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram433_run0 0 0 2 3 (76210373282339) true).map Grid.toRows)
private def box12112_28_gram433_right : Option (Grid 12) := box12112_28_gram433_rightRows.map Grid.ofRows
private theorem box12112_28_gram433_right_eq : splitChild? row12112Orientation.signs box12112_28_gram433_run0 0 0 2 3 (76210373282339) true = box12112_28_gram433_right := by decide +kernel

private def box12112_28_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram433_left.bind (run row12112Orientation.signs 8 0x92714210728351838132513260322130))).map Grid.toRows)
private def box12112_28_gram434_run0 : Option (Grid 12) := box12112_28_gram434_run0Rows.map Grid.ofRows
private theorem box12112_28_gram434_run0_eq : (box12112_28_gram433_left.bind (run row12112Orientation.signs 8 0x92714210728351838132513260322130)) = box12112_28_gram434_run0 := by decide +kernel

private theorem box12112_28_gram434_run : box12112_28_gram433_left.bind (run row12112Orientation.signs 8 0x92714210728351838132513260322130) = box12112_28_gram434_run0 :=
  box12112_28_gram434_run0_eq

private def box12112_28_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram434_run0 0 0 3 6 (-61377045850388) false).map Grid.toRows)
private def box12112_28_gram434_left : Option (Grid 12) := box12112_28_gram434_leftRows.map Grid.ofRows
private theorem box12112_28_gram434_left_eq : splitChild? row12112Orientation.signs box12112_28_gram434_run0 0 0 3 6 (-61377045850388) false = box12112_28_gram434_left := by decide +kernel

private def box12112_28_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram434_run0 0 0 3 6 (-61377045850388) true).map Grid.toRows)
private def box12112_28_gram434_right : Option (Grid 12) := box12112_28_gram434_rightRows.map Grid.ofRows
private theorem box12112_28_gram434_right_eq : splitChild? row12112Orientation.signs box12112_28_gram434_run0 0 0 3 6 (-61377045850388) true = box12112_28_gram434_right := by decide +kernel

private def box12112_28_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram434_left.bind (run row12112Orientation.signs 7 0x9562927191829362928686326532))).map Grid.toRows)
private def box12112_28_gram435_run0 : Option (Grid 12) := box12112_28_gram435_run0Rows.map Grid.ofRows
private theorem box12112_28_gram435_run0_eq : (box12112_28_gram434_left.bind (run row12112Orientation.signs 7 0x9562927191829362928686326532)) = box12112_28_gram435_run0 := by decide +kernel

private theorem box12112_28_gram435_run : box12112_28_gram434_left.bind (run row12112Orientation.signs 7 0x9562927191829362928686326532) = box12112_28_gram435_run0 :=
  box12112_28_gram435_run0_eq

private def box12112_28_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram435_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram435_left : Option (Grid 12) := box12112_28_gram435_leftRows.map Grid.ofRows
private theorem box12112_28_gram435_left_eq : splitChild? row12112Orientation.signs box12112_28_gram435_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram435_left := by decide +kernel

private def box12112_28_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram435_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram435_right : Option (Grid 12) := box12112_28_gram435_rightRows.map Grid.ofRows
private theorem box12112_28_gram435_right_eq : splitChild? row12112Orientation.signs box12112_28_gram435_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram435_right := by decide +kernel

private def box12112_28_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram435_left.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632))).map Grid.toRows)
private def box12112_28_gram436_run0 : Option (Grid 12) := box12112_28_gram436_run0Rows.map Grid.ofRows
private theorem box12112_28_gram436_run0_eq : (box12112_28_gram435_left.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632)) = box12112_28_gram436_run0 := by decide +kernel

private theorem box12112_28_gram436_run : box12112_28_gram435_left.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632) = box12112_28_gram436_run0 :=
  box12112_28_gram436_run0_eq

def box12112_28_gram436 : Tree 12 := .close 9 0x928692769285768372839563658253828632
private theorem box12112_28_gram436_checked : box12112_28_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram435_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram436_run (by decide +kernel)

private def box12112_28_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram435_right.bind (run row12112Orientation.signs 10 0x9184849393829182438184219286428586328132))).map Grid.toRows)
private def box12112_28_gram437_run0 : Option (Grid 12) := box12112_28_gram437_run0Rows.map Grid.ofRows
private theorem box12112_28_gram437_run0_eq : (box12112_28_gram435_right.bind (run row12112Orientation.signs 10 0x9184849393829182438184219286428586328132)) = box12112_28_gram437_run0 := by decide +kernel

private theorem box12112_28_gram437_run : box12112_28_gram435_right.bind (run row12112Orientation.signs 10 0x9184849393829182438184219286428586328132) = box12112_28_gram437_run0 :=
  box12112_28_gram437_run0_eq

def box12112_28_gram437 : Tree 12 := .close 10 0x9184849393829182438184219286428586328132
private theorem box12112_28_gram437_checked : box12112_28_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram435_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram437_run (by decide +kernel)

def box12112_28_gram435 : Tree 12 := .split 7 0x9562927191829362928686326532 2 8 (-85142843986939) box12112_28_gram436 box12112_28_gram437
private theorem box12112_28_gram435_checked : box12112_28_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram434_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram435_run box12112_28_gram435_left_eq box12112_28_gram435_right_eq box12112_28_gram436_checked box12112_28_gram437_checked

private def box12112_28_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram434_right.bind (run row12112Orientation.signs 3 0x653260326130))).map Grid.toRows)
private def box12112_28_gram438_run0 : Option (Grid 12) := box12112_28_gram438_run0Rows.map Grid.ofRows
private theorem box12112_28_gram438_run0_eq : (box12112_28_gram434_right.bind (run row12112Orientation.signs 3 0x653260326130)) = box12112_28_gram438_run0 := by decide +kernel

private theorem box12112_28_gram438_run : box12112_28_gram434_right.bind (run row12112Orientation.signs 3 0x653260326130) = box12112_28_gram438_run0 :=
  box12112_28_gram438_run0_eq

private def box12112_28_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram438_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram438_left : Option (Grid 12) := box12112_28_gram438_leftRows.map Grid.ofRows
private theorem box12112_28_gram438_left_eq : splitChild? row12112Orientation.signs box12112_28_gram438_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram438_left := by decide +kernel

private def box12112_28_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram438_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram438_right : Option (Grid 12) := box12112_28_gram438_rightRows.map Grid.ofRows
private theorem box12112_28_gram438_right_eq : splitChild? row12112Orientation.signs box12112_28_gram438_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram438_right := by decide +kernel

private def box12112_28_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram438_left.bind (run row12112Orientation.signs 20 0x31606194648284914251549695639582938291829362927192867283718365825382518286328132))).map Grid.toRows)
private def box12112_28_gram439_run0 : Option (Grid 12) := box12112_28_gram439_run0Rows.map Grid.ofRows
private theorem box12112_28_gram439_run0_eq : (box12112_28_gram438_left.bind (run row12112Orientation.signs 20 0x31606194648284914251549695639582938291829362927192867283718365825382518286328132)) = box12112_28_gram439_run0 := by decide +kernel

private theorem box12112_28_gram439_run : box12112_28_gram438_left.bind (run row12112Orientation.signs 20 0x31606194648284914251549695639582938291829362927192867283718365825382518286328132) = box12112_28_gram439_run0 :=
  box12112_28_gram439_run0_eq

def box12112_28_gram439 : Tree 12 := .close 20 0x31606194648284914251549695639582938291829362927192867283718365825382518286328132
private theorem box12112_28_gram439_checked : box12112_28_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram438_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram439_run (by decide +kernel)

private def box12112_28_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram438_right.bind (run row12112Orientation.signs 6 0x819491828421928642858632))).map Grid.toRows)
private def box12112_28_gram440_run0 : Option (Grid 12) := box12112_28_gram440_run0Rows.map Grid.ofRows
private theorem box12112_28_gram440_run0_eq : (box12112_28_gram438_right.bind (run row12112Orientation.signs 6 0x819491828421928642858632)) = box12112_28_gram440_run0 := by decide +kernel

private theorem box12112_28_gram440_run : box12112_28_gram438_right.bind (run row12112Orientation.signs 6 0x819491828421928642858632) = box12112_28_gram440_run0 :=
  box12112_28_gram440_run0_eq

def box12112_28_gram440 : Tree 12 := .close 6 0x819491828421928642858632
private theorem box12112_28_gram440_checked : box12112_28_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram438_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram440_run (by decide +kernel)

def box12112_28_gram438 : Tree 12 := .split 3 0x653260326130 2 8 (-85142843986939) box12112_28_gram439 box12112_28_gram440
private theorem box12112_28_gram438_checked : box12112_28_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram434_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram438_run box12112_28_gram438_left_eq box12112_28_gram438_right_eq box12112_28_gram439_checked box12112_28_gram440_checked

def box12112_28_gram434 : Tree 12 := .split 8 0x92714210728351838132513260322130 3 6 (-61377045850388) box12112_28_gram435 box12112_28_gram438
private theorem box12112_28_gram434_checked : box12112_28_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram433_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram434_run box12112_28_gram434_left_eq box12112_28_gram434_right_eq box12112_28_gram435_checked box12112_28_gram438_checked

private def box12112_28_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram433_right.bind (run row12112Orientation.signs 18 0x502151329271902151989182956281329271817371327032928672838632653280322130))).map Grid.toRows)
private def box12112_28_gram441_run0 : Option (Grid 12) := box12112_28_gram441_run0Rows.map Grid.ofRows
private theorem box12112_28_gram441_run0_eq : (box12112_28_gram433_right.bind (run row12112Orientation.signs 18 0x502151329271902151989182956281329271817371327032928672838632653280322130)) = box12112_28_gram441_run0 := by decide +kernel

private theorem box12112_28_gram441_run : box12112_28_gram433_right.bind (run row12112Orientation.signs 18 0x502151329271902151989182956281329271817371327032928672838632653280322130) = box12112_28_gram441_run0 :=
  box12112_28_gram441_run0_eq

private def box12112_28_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram441_run0 0 0 3 6 (-61377045850388) false).map Grid.toRows)
private def box12112_28_gram441_left : Option (Grid 12) := box12112_28_gram441_leftRows.map Grid.ofRows
private theorem box12112_28_gram441_left_eq : splitChild? row12112Orientation.signs box12112_28_gram441_run0 0 0 3 6 (-61377045850388) false = box12112_28_gram441_left := by decide +kernel

private def box12112_28_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram441_run0 0 0 3 6 (-61377045850388) true).map Grid.toRows)
private def box12112_28_gram441_right : Option (Grid 12) := box12112_28_gram441_rightRows.map Grid.ofRows
private theorem box12112_28_gram441_right_eq : splitChild? row12112Orientation.signs box12112_28_gram441_run0 0 0 3 6 (-61377045850388) true = box12112_28_gram441_right := by decide +kernel

private def box12112_28_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram441_left.bind (run row12112Orientation.signs 12 0x928592659563958265826598829692869562936286326532))).map Grid.toRows)
private def box12112_28_gram442_run0 : Option (Grid 12) := box12112_28_gram442_run0Rows.map Grid.ofRows
private theorem box12112_28_gram442_run0_eq : (box12112_28_gram441_left.bind (run row12112Orientation.signs 12 0x928592659563958265826598829692869562936286326532)) = box12112_28_gram442_run0 := by decide +kernel

private theorem box12112_28_gram442_run : box12112_28_gram441_left.bind (run row12112Orientation.signs 12 0x928592659563958265826598829692869562936286326532) = box12112_28_gram442_run0 :=
  box12112_28_gram442_run0_eq

def box12112_28_gram442 : Tree 12 := .close 12 0x928592659563958265826598829692869562936286326532
private theorem box12112_28_gram442_checked : box12112_28_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram441_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram442_run (by decide +kernel)

private def box12112_28_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram441_right.bind (run row12112Orientation.signs 32 0x9685956386926582936286528690659853988296928690869285956365829082936286905398928692638063869295829362905250329286538295629271907186905398958291829562936290629071928691828632928686736032))).map Grid.toRows)
private def box12112_28_gram443_run0 : Option (Grid 12) := box12112_28_gram443_run0Rows.map Grid.ofRows
private theorem box12112_28_gram443_run0_eq : (box12112_28_gram441_right.bind (run row12112Orientation.signs 32 0x9685956386926582936286528690659853988296928690869285956365829082936286905398928692638063869295829362905250329286538295629271907186905398958291829562936290629071928691828632928686736032)) = box12112_28_gram443_run0 := by decide +kernel

private def box12112_28_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram443_run0.bind (run row12112Orientation.signs 14 0x96859563869265829362865286906598539882969286908692859563))).map Grid.toRows)
private def box12112_28_gram443_run32 : Option (Grid 12) := box12112_28_gram443_run32Rows.map Grid.ofRows
private theorem box12112_28_gram443_run32_eq : (box12112_28_gram443_run0.bind (run row12112Orientation.signs 14 0x96859563869265829362865286906598539882969286908692859563)) = box12112_28_gram443_run32 := by decide +kernel

private theorem box12112_28_gram443_run : box12112_28_gram441_right.bind (run row12112Orientation.signs 46 0x9685956386926582936286528690659853988296928690869285956365829082936286905398928692638063869295829362905250329286538295629271907186905398958291829562936290629071928691828632928686736032) = box12112_28_gram443_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x9685956386926582936286528690659853988296928690869285956365829082936286905398928692638063869295829362905250329286538295629271907186905398958291829562936290629071928691828632928686736032 box12112_28_gram443_run0_eq (box12112_28_gram443_run32_eq)

def box12112_28_gram443 : Tree 12 := .close 46 0x9685956386926582936286528690659853988296928690869285956365829082936286905398928692638063869295829362905250329286538295629271907186905398958291829562936290629071928691828632928686736032
private theorem box12112_28_gram443_checked : box12112_28_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram441_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram443_run (by decide +kernel)

def box12112_28_gram441 : Tree 12 := .split 18 0x502151329271902151989182956281329271817371327032928672838632653280322130 3 6 (-61377045850388) box12112_28_gram442 box12112_28_gram443
private theorem box12112_28_gram441_checked : box12112_28_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram433_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram441_run box12112_28_gram441_left_eq box12112_28_gram441_right_eq box12112_28_gram442_checked box12112_28_gram443_checked

def box12112_28_gram433 : Tree 12 := .split 1 0x4285 2 3 (76210373282339) box12112_28_gram434 box12112_28_gram441
private theorem box12112_28_gram433_checked : box12112_28_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram425_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram433_run box12112_28_gram433_left_eq box12112_28_gram433_right_eq box12112_28_gram434_checked box12112_28_gram441_checked

def box12112_28_gram425 : Tree 12 := .split 2 0x86737263 2 8 (-96415740332584) box12112_28_gram426 box12112_28_gram433
private theorem box12112_28_gram425_checked : box12112_28_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram424_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram425_run box12112_28_gram425_left_eq box12112_28_gram425_right_eq box12112_28_gram426_checked box12112_28_gram433_checked

private def box12112_28_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram424_right.bind (run row12112Orientation.signs 4 0x6130867372636032))).map Grid.toRows)
private def box12112_28_gram444_run0 : Option (Grid 12) := box12112_28_gram444_run0Rows.map Grid.ofRows
private theorem box12112_28_gram444_run0_eq : (box12112_28_gram424_right.bind (run row12112Orientation.signs 4 0x6130867372636032)) = box12112_28_gram444_run0 := by decide +kernel

private theorem box12112_28_gram444_run : box12112_28_gram424_right.bind (run row12112Orientation.signs 4 0x6130867372636032) = box12112_28_gram444_run0 :=
  box12112_28_gram444_run0_eq

private def box12112_28_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram444_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram444_left : Option (Grid 12) := box12112_28_gram444_leftRows.map Grid.ofRows
private theorem box12112_28_gram444_left_eq : splitChild? row12112Orientation.signs box12112_28_gram444_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram444_left := by decide +kernel

private def box12112_28_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram444_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram444_right : Option (Grid 12) := box12112_28_gram444_rightRows.map Grid.ofRows
private theorem box12112_28_gram444_right_eq : splitChild? row12112Orientation.signs box12112_28_gram444_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram444_right := by decide +kernel

private theorem box12112_28_gram445_run : box12112_28_gram444_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram444_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram444_left

private def box12112_28_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram444_left 0 0 2 3 (76210373282339) false).map Grid.toRows)
private def box12112_28_gram445_left : Option (Grid 12) := box12112_28_gram445_leftRows.map Grid.ofRows
private theorem box12112_28_gram445_left_eq : splitChild? row12112Orientation.signs box12112_28_gram444_left 0 0 2 3 (76210373282339) false = box12112_28_gram445_left := by decide +kernel

private def box12112_28_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram444_left 0 0 2 3 (76210373282339) true).map Grid.toRows)
private def box12112_28_gram445_right : Option (Grid 12) := box12112_28_gram445_rightRows.map Grid.ofRows
private theorem box12112_28_gram445_right_eq : splitChild? row12112Orientation.signs box12112_28_gram444_left 0 0 2 3 (76210373282339) true = box12112_28_gram445_right := by decide +kernel

private def box12112_28_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram445_left.bind (run row12112Orientation.signs 8 0x81737132513272835162653261322130))).map Grid.toRows)
private def box12112_28_gram446_run0 : Option (Grid 12) := box12112_28_gram446_run0Rows.map Grid.ofRows
private theorem box12112_28_gram446_run0_eq : (box12112_28_gram445_left.bind (run row12112Orientation.signs 8 0x81737132513272835162653261322130)) = box12112_28_gram446_run0 := by decide +kernel

private theorem box12112_28_gram446_run : box12112_28_gram445_left.bind (run row12112Orientation.signs 8 0x81737132513272835162653261322130) = box12112_28_gram446_run0 :=
  box12112_28_gram446_run0_eq

private def box12112_28_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram446_run0 0 0 3 6 (-37853415446960) false).map Grid.toRows)
private def box12112_28_gram446_left : Option (Grid 12) := box12112_28_gram446_leftRows.map Grid.ofRows
private theorem box12112_28_gram446_left_eq : splitChild? row12112Orientation.signs box12112_28_gram446_run0 0 0 3 6 (-37853415446960) false = box12112_28_gram446_left := by decide +kernel

private def box12112_28_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram446_run0 0 0 3 6 (-37853415446960) true).map Grid.toRows)
private def box12112_28_gram446_right : Option (Grid 12) := box12112_28_gram446_rightRows.map Grid.ofRows
private theorem box12112_28_gram446_right_eq : splitChild? row12112Orientation.signs box12112_28_gram446_run0 0 0 3 6 (-37853415446960) true = box12112_28_gram446_right := by decide +kernel

private def box12112_28_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram446_left.bind (run row12112Orientation.signs 7 0x9562936292718673506365326032))).map Grid.toRows)
private def box12112_28_gram447_run0 : Option (Grid 12) := box12112_28_gram447_run0Rows.map Grid.ofRows
private theorem box12112_28_gram447_run0_eq : (box12112_28_gram446_left.bind (run row12112Orientation.signs 7 0x9562936292718673506365326032)) = box12112_28_gram447_run0 := by decide +kernel

private theorem box12112_28_gram447_run : box12112_28_gram446_left.bind (run row12112Orientation.signs 7 0x9562936292718673506365326032) = box12112_28_gram447_run0 :=
  box12112_28_gram447_run0_eq

private def box12112_28_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram447_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram447_left : Option (Grid 12) := box12112_28_gram447_leftRows.map Grid.ofRows
private theorem box12112_28_gram447_left_eq : splitChild? row12112Orientation.signs box12112_28_gram447_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram447_left := by decide +kernel

private def box12112_28_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram447_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram447_right : Option (Grid 12) := box12112_28_gram447_rightRows.map Grid.ofRows
private theorem box12112_28_gram447_right_eq : splitChild? row12112Orientation.signs box12112_28_gram447_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram447_right := by decide +kernel

private def box12112_28_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram447_left.bind (run row12112Orientation.signs 18 0x829692859563659295829562936292719286869291729271928672839183538286328132))).map Grid.toRows)
private def box12112_28_gram448_run0 : Option (Grid 12) := box12112_28_gram448_run0Rows.map Grid.ofRows
private theorem box12112_28_gram448_run0_eq : (box12112_28_gram447_left.bind (run row12112Orientation.signs 18 0x829692859563659295829562936292719286869291729271928672839183538286328132)) = box12112_28_gram448_run0 := by decide +kernel

private theorem box12112_28_gram448_run : box12112_28_gram447_left.bind (run row12112Orientation.signs 18 0x829692859563659295829562936292719286869291729271928672839183538286328132) = box12112_28_gram448_run0 :=
  box12112_28_gram448_run0_eq

def box12112_28_gram448 : Tree 12 := .close 18 0x829692859563659295829562936292719286869291729271928672839183538286328132
private theorem box12112_28_gram448_checked : box12112_28_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram447_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram448_run (by decide +kernel)

private def box12112_28_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram447_right.bind (run row12112Orientation.signs 27 0x842142104296928640818690648084919271907191829082905280327032503292719586928672838063658253829182508286328132))).map Grid.toRows)
private def box12112_28_gram449_run0 : Option (Grid 12) := box12112_28_gram449_run0Rows.map Grid.ofRows
private theorem box12112_28_gram449_run0_eq : (box12112_28_gram447_right.bind (run row12112Orientation.signs 27 0x842142104296928640818690648084919271907191829082905280327032503292719586928672838063658253829182508286328132)) = box12112_28_gram449_run0 := by decide +kernel

private theorem box12112_28_gram449_run : box12112_28_gram447_right.bind (run row12112Orientation.signs 27 0x842142104296928640818690648084919271907191829082905280327032503292719586928672838063658253829182508286328132) = box12112_28_gram449_run0 :=
  box12112_28_gram449_run0_eq

def box12112_28_gram449 : Tree 12 := .close 27 0x842142104296928640818690648084919271907191829082905280327032503292719586928672838063658253829182508286328132
private theorem box12112_28_gram449_checked : box12112_28_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram447_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram449_run (by decide +kernel)

def box12112_28_gram447 : Tree 12 := .split 7 0x9562936292718673506365326032 2 8 (-107688636678230) box12112_28_gram448 box12112_28_gram449
private theorem box12112_28_gram447_checked : box12112_28_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram446_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram447_run box12112_28_gram447_left_eq box12112_28_gram447_right_eq box12112_28_gram448_checked box12112_28_gram449_checked

private def box12112_28_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram446_right.bind (run row12112Orientation.signs 4 0x8673506361326032))).map Grid.toRows)
private def box12112_28_gram450_run0 : Option (Grid 12) := box12112_28_gram450_run0Rows.map Grid.ofRows
private theorem box12112_28_gram450_run0_eq : (box12112_28_gram446_right.bind (run row12112Orientation.signs 4 0x8673506361326032)) = box12112_28_gram450_run0 := by decide +kernel

private theorem box12112_28_gram450_run : box12112_28_gram446_right.bind (run row12112Orientation.signs 4 0x8673506361326032) = box12112_28_gram450_run0 :=
  box12112_28_gram450_run0_eq

private def box12112_28_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram450_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram450_left : Option (Grid 12) := box12112_28_gram450_leftRows.map Grid.ofRows
private theorem box12112_28_gram450_left_eq : splitChild? row12112Orientation.signs box12112_28_gram450_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram450_left := by decide +kernel

private def box12112_28_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram450_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram450_right : Option (Grid 12) := box12112_28_gram450_rightRows.map Grid.ofRows
private theorem box12112_28_gram450_right_eq : splitChild? row12112Orientation.signs box12112_28_gram450_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram450_right := by decide +kernel

private def box12112_28_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram450_left.bind (run row12112Orientation.signs 32 0x84218490429681969286648391828491439140819271425186906198549681969086658260829172956290718690619892869086806391728491907186909286908680639182905292719071869092869065907380638692958291829562813292719071928691838163658293628632927192868673905276327132513270325032927172835382508286328132))).map Grid.toRows)
private def box12112_28_gram451_run0 : Option (Grid 12) := box12112_28_gram451_run0Rows.map Grid.ofRows
private theorem box12112_28_gram451_run0_eq : (box12112_28_gram450_left.bind (run row12112Orientation.signs 32 0x84218490429681969286648391828491439140819271425186906198549681969086658260829172956290718690619892869086806391728491907186909286908680639182905292719071869092869065907380638692958291829562813292719071928691838163658293628632927192868673905276327132513270325032927172835382508286328132)) = box12112_28_gram451_run0 := by decide +kernel

private def box12112_28_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram451_run0.bind (run row12112Orientation.signs 32 0x842184904296819692866483918284914391408192714251869061985496819690866582608291729562907186906198928690868063917284919071869092869086806391829052927190718690))).map Grid.toRows)
private def box12112_28_gram451_run32 : Option (Grid 12) := box12112_28_gram451_run32Rows.map Grid.ofRows
private theorem box12112_28_gram451_run32_eq : (box12112_28_gram451_run0.bind (run row12112Orientation.signs 32 0x842184904296819692866483918284914391408192714251869061985496819690866582608291729562907186906198928690868063917284919071869092869086806391829052927190718690)) = box12112_28_gram451_run32 := by decide +kernel

private def box12112_28_gram451_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram451_run32.bind (run row12112Orientation.signs 7 0x8421849042968196928664839182))).map Grid.toRows)
private def box12112_28_gram451_run64 : Option (Grid 12) := box12112_28_gram451_run64Rows.map Grid.ofRows
private theorem box12112_28_gram451_run64_eq : (box12112_28_gram451_run32.bind (run row12112Orientation.signs 7 0x8421849042968196928664839182)) = box12112_28_gram451_run64 := by decide +kernel

private theorem box12112_28_gram451_run : box12112_28_gram450_left.bind (run row12112Orientation.signs 71 0x84218490429681969286648391828491439140819271425186906198549681969086658260829172956290718690619892869086806391728491907186909286908680639182905292719071869092869065907380638692958291829562813292719071928691838163658293628632927192868673905276327132513270325032927172835382508286328132) = box12112_28_gram451_run64 :=
  run_from_eq row12112Orientation.signs 32 39 0x84218490429681969286648391828491439140819271425186906198549681969086658260829172956290718690619892869086806391728491907186909286908680639182905292719071869092869065907380638692958291829562813292719071928691838163658293628632927192868673905276327132513270325032927172835382508286328132 box12112_28_gram451_run0_eq (run_from_eq row12112Orientation.signs 32 7 0x842184904296819692866483918284914391408192714251869061985496819690866582608291729562907186906198928690868063917284919071869092869086806391829052927190718690 box12112_28_gram451_run32_eq (box12112_28_gram451_run64_eq))

def box12112_28_gram451 : Tree 12 := .close 71 0x84218490429681969286648391828491439140819271425186906198549681969086658260829172956290718690619892869086806391728491907186909286908680639182905292719071869092869065907380638692958291829562813292719071928691838163658293628632927192868673905276327132513270325032927172835382508286328132
private theorem box12112_28_gram451_checked : box12112_28_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram450_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram451_run (by decide +kernel)

private def box12112_28_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram450_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639071a251a194958291829082b3727132703292719286b276b165768372835382518286328132))).map Grid.toRows)
private def box12112_28_gram452_run0 : Option (Grid 12) := box12112_28_gram452_run0Rows.map Grid.ofRows
private theorem box12112_28_gram452_run0_eq : (box12112_28_gram450_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639071a251a194958291829082b3727132703292719286b276b165768372835382518286328132)) = box12112_28_gram452_run0 := by decide +kernel

private def box12112_28_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram452_run0.bind (run row12112Orientation.signs 4 0xb263b372b263b372))).map Grid.toRows)
private def box12112_28_gram452_run32 : Option (Grid 12) := box12112_28_gram452_run32Rows.map Grid.ofRows
private theorem box12112_28_gram452_run32_eq : (box12112_28_gram452_run0.bind (run row12112Orientation.signs 4 0xb263b372b263b372)) = box12112_28_gram452_run32 := by decide +kernel

private theorem box12112_28_gram452_run : box12112_28_gram450_right.bind (run row12112Orientation.signs 36 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639071a251a194958291829082b3727132703292719286b276b165768372835382518286328132) = box12112_28_gram452_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639071a251a194958291829082b3727132703292719286b276b165768372835382518286328132 box12112_28_gram452_run0_eq (box12112_28_gram452_run32_eq)

private def box12112_28_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram452_run32 0 0 2 3 (68305038111734) false).map Grid.toRows)
private def box12112_28_gram452_left : Option (Grid 12) := box12112_28_gram452_leftRows.map Grid.ofRows
private theorem box12112_28_gram452_left_eq : splitChild? row12112Orientation.signs box12112_28_gram452_run32 0 0 2 3 (68305038111734) false = box12112_28_gram452_left := by decide +kernel

private def box12112_28_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram452_run32 0 0 2 3 (68305038111734) true).map Grid.toRows)
private def box12112_28_gram452_right : Option (Grid 12) := box12112_28_gram452_rightRows.map Grid.ofRows
private theorem box12112_28_gram452_right_eq : splitChild? row12112Orientation.signs box12112_28_gram452_run32 0 0 2 3 (68305038111734) true = box12112_28_gram452_right := by decide +kernel

private def box12112_28_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram452_left.bind (run row12112Orientation.signs 23 0xb372b36272b1b271b1a5a19472837183b563b263a9826582538291825182b372b1728632653281325132a8212130))).map Grid.toRows)
private def box12112_28_gram453_run0 : Option (Grid 12) := box12112_28_gram453_run0Rows.map Grid.ofRows
private theorem box12112_28_gram453_run0_eq : (box12112_28_gram452_left.bind (run row12112Orientation.signs 23 0xb372b36272b1b271b1a5a19472837183b563b263a9826582538291825182b372b1728632653281325132a8212130)) = box12112_28_gram453_run0 := by decide +kernel

private theorem box12112_28_gram453_run : box12112_28_gram452_left.bind (run row12112Orientation.signs 23 0xb372b36272b1b271b1a5a19472837183b563b263a9826582538291825182b372b1728632653281325132a8212130) = box12112_28_gram453_run0 :=
  box12112_28_gram453_run0_eq

def box12112_28_gram453 : Tree 12 := .close 23 0xb372b36272b1b271b1a5a19472837183b563b263a9826582538291825182b372b1728632653281325132a8212130
private theorem box12112_28_gram453_checked : box12112_28_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram452_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram453_run (by decide +kernel)

private def box12112_28_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram452_right.bind (run row12112Orientation.signs 32 0x71b6b1a5a1946194b5a37683b563a9538692658264829182b372b172956293627132849192714251a32186909180a3b7549692869086a19472837183b263a982538291825182b3729562a3529052863265328132613251328032603250329271a251a8212130))).map Grid.toRows)
private def box12112_28_gram454_run0 : Option (Grid 12) := box12112_28_gram454_run0Rows.map Grid.ofRows
private theorem box12112_28_gram454_run0_eq : (box12112_28_gram452_right.bind (run row12112Orientation.signs 32 0x71b6b1a5a1946194b5a37683b563a9538692658264829182b372b172956293627132849192714251a32186909180a3b7549692869086a19472837183b263a982538291825182b3729562a3529052863265328132613251328032603250329271a251a8212130)) = box12112_28_gram454_run0 := by decide +kernel

private def box12112_28_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram454_run0.bind (run row12112Orientation.signs 19 0x71b6b1a5a1946194b5a37683b563a9538692658264829182b372b17295629362713284919271))).map Grid.toRows)
private def box12112_28_gram454_run32 : Option (Grid 12) := box12112_28_gram454_run32Rows.map Grid.ofRows
private theorem box12112_28_gram454_run32_eq : (box12112_28_gram454_run0.bind (run row12112Orientation.signs 19 0x71b6b1a5a1946194b5a37683b563a9538692658264829182b372b17295629362713284919271)) = box12112_28_gram454_run32 := by decide +kernel

private theorem box12112_28_gram454_run : box12112_28_gram452_right.bind (run row12112Orientation.signs 51 0x71b6b1a5a1946194b5a37683b563a9538692658264829182b372b172956293627132849192714251a32186909180a3b7549692869086a19472837183b263a982538291825182b3729562a3529052863265328132613251328032603250329271a251a8212130) = box12112_28_gram454_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x71b6b1a5a1946194b5a37683b563a9538692658264829182b372b172956293627132849192714251a32186909180a3b7549692869086a19472837183b263a982538291825182b3729562a3529052863265328132613251328032603250329271a251a8212130 box12112_28_gram454_run0_eq (box12112_28_gram454_run32_eq)

def box12112_28_gram454 : Tree 12 := .close 51 0x71b6b1a5a1946194b5a37683b563a9538692658264829182b372b172956293627132849192714251a32186909180a3b7549692869086a19472837183b263a982538291825182b3729562a3529052863265328132613251328032603250329271a251a8212130
private theorem box12112_28_gram454_checked : box12112_28_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram452_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram454_run (by decide +kernel)

def box12112_28_gram452 : Tree 12 := .split 36 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639071a251a194958291829082b3727132703292719286b276b165768372835382518286328132 2 3 (68305038111734) box12112_28_gram453 box12112_28_gram454
private theorem box12112_28_gram452_checked : box12112_28_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram450_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram452_run box12112_28_gram452_left_eq box12112_28_gram452_right_eq box12112_28_gram453_checked box12112_28_gram454_checked

def box12112_28_gram450 : Tree 12 := .split 4 0x8673506361326032 2 8 (-107688636678230) box12112_28_gram451 box12112_28_gram452
private theorem box12112_28_gram450_checked : box12112_28_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram446_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram450_run box12112_28_gram450_left_eq box12112_28_gram450_right_eq box12112_28_gram451_checked box12112_28_gram452_checked

def box12112_28_gram446 : Tree 12 := .split 8 0x81737132513272835162653261322130 3 6 (-37853415446960) box12112_28_gram447 box12112_28_gram450
private theorem box12112_28_gram446_checked : box12112_28_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram445_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram446_run box12112_28_gram446_left_eq box12112_28_gram446_right_eq box12112_28_gram447_checked box12112_28_gram450_checked

private def box12112_28_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram445_right.bind (run row12112Orientation.signs 21 0x829692859562863292718296728386328296927191839362713292719286728372638632653281322130))).map Grid.toRows)
private def box12112_28_gram455_run0 : Option (Grid 12) := box12112_28_gram455_run0Rows.map Grid.ofRows
private theorem box12112_28_gram455_run0_eq : (box12112_28_gram445_right.bind (run row12112Orientation.signs 21 0x829692859562863292718296728386328296927191839362713292719286728372638632653281322130)) = box12112_28_gram455_run0 := by decide +kernel

private theorem box12112_28_gram455_run : box12112_28_gram445_right.bind (run row12112Orientation.signs 21 0x829692859562863292718296728386328296927191839362713292719286728372638632653281322130) = box12112_28_gram455_run0 :=
  box12112_28_gram455_run0_eq

def box12112_28_gram455 : Tree 12 := .close 21 0x829692859562863292718296728386328296927191839362713292719286728372638632653281322130
private theorem box12112_28_gram455_checked : box12112_28_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram445_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram455_run (by decide +kernel)

def box12112_28_gram445 : Tree 12 := .split 0 0x0 2 3 (76210373282339) box12112_28_gram446 box12112_28_gram455
private theorem box12112_28_gram445_checked : box12112_28_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram444_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram445_run box12112_28_gram445_left_eq box12112_28_gram445_right_eq box12112_28_gram446_checked box12112_28_gram455_checked

private def box12112_28_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram444_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_28_gram456_run0 : Option (Grid 12) := box12112_28_gram456_run0Rows.map Grid.ofRows
private theorem box12112_28_gram456_run0_eq : (box12112_28_gram444_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram456_run0 := by decide +kernel

private theorem box12112_28_gram456_run : box12112_28_gram444_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram456_run0 :=
  box12112_28_gram456_run0_eq

private def box12112_28_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram456_run0 0 0 2 3 (76210373282339) false).map Grid.toRows)
private def box12112_28_gram456_left : Option (Grid 12) := box12112_28_gram456_leftRows.map Grid.ofRows
private theorem box12112_28_gram456_left_eq : splitChild? row12112Orientation.signs box12112_28_gram456_run0 0 0 2 3 (76210373282339) false = box12112_28_gram456_left := by decide +kernel

private def box12112_28_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram456_run0 0 0 2 3 (76210373282339) true).map Grid.toRows)
private def box12112_28_gram456_right : Option (Grid 12) := box12112_28_gram456_rightRows.map Grid.ofRows
private theorem box12112_28_gram456_right_eq : splitChild? row12112Orientation.signs box12112_28_gram456_run0 0 0 2 3 (76210373282339) true = box12112_28_gram456_right := by decide +kernel

private def box12112_28_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram456_left.bind (run row12112Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box12112_28_gram457_run0 : Option (Grid 12) := box12112_28_gram457_run0Rows.map Grid.ofRows
private theorem box12112_28_gram457_run0_eq : (box12112_28_gram456_left.bind (run row12112Orientation.signs 2 0x42102130)) = box12112_28_gram457_run0 := by decide +kernel

private theorem box12112_28_gram457_run : box12112_28_gram456_left.bind (run row12112Orientation.signs 2 0x42102130) = box12112_28_gram457_run0 :=
  box12112_28_gram457_run0_eq

private def box12112_28_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram457_run0 0 0 3 6 (-37853415446960) false).map Grid.toRows)
private def box12112_28_gram457_left : Option (Grid 12) := box12112_28_gram457_leftRows.map Grid.ofRows
private theorem box12112_28_gram457_left_eq : splitChild? row12112Orientation.signs box12112_28_gram457_run0 0 0 3 6 (-37853415446960) false = box12112_28_gram457_left := by decide +kernel

private def box12112_28_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram457_run0 0 0 3 6 (-37853415446960) true).map Grid.toRows)
private def box12112_28_gram457_right : Option (Grid 12) := box12112_28_gram457_rightRows.map Grid.ofRows
private theorem box12112_28_gram457_right_eq : splitChild? row12112Orientation.signs box12112_28_gram457_run0 0 0 3 6 (-37853415446960) true = box12112_28_gram457_right := by decide +kernel

private theorem box12112_28_gram458_run : box12112_28_gram457_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram457_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram457_left

private def box12112_28_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram457_left 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram458_left : Option (Grid 12) := box12112_28_gram458_leftRows.map Grid.ofRows
private theorem box12112_28_gram458_left_eq : splitChild? row12112Orientation.signs box12112_28_gram457_left 0 0 2 8 (-85142843986939) false = box12112_28_gram458_left := by decide +kernel

private def box12112_28_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram457_left 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram458_right : Option (Grid 12) := box12112_28_gram458_rightRows.map Grid.ofRows
private theorem box12112_28_gram458_right_eq : splitChild? row12112Orientation.signs box12112_28_gram457_left 0 0 2 8 (-85142843986939) true = box12112_28_gram458_right := by decide +kernel

private def box12112_28_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram458_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104081849191829286863281328032))).map Grid.toRows)
private def box12112_28_gram459_run0 : Option (Grid 12) := box12112_28_gram459_run0Rows.map Grid.ofRows
private theorem box12112_28_gram459_run0_eq : (box12112_28_gram458_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104081849191829286863281328032)) = box12112_28_gram459_run0 := by decide +kernel

private theorem box12112_28_gram459_run : box12112_28_gram458_left.bind (run row12112Orientation.signs 13 0x8642428184314321431042104081849191829286863281328032) = box12112_28_gram459_run0 :=
  box12112_28_gram459_run0_eq

def box12112_28_gram459 : Tree 12 := .close 13 0x8642428184314321431042104081849191829286863281328032
private theorem box12112_28_gram459_checked : box12112_28_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram458_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram459_run (by decide +kernel)

private def box12112_28_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram458_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_28_gram460_run0 : Option (Grid 12) := box12112_28_gram460_run0Rows.map Grid.ofRows
private theorem box12112_28_gram460_run0_eq : (box12112_28_gram458_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_28_gram460_run0 := by decide +kernel

private theorem box12112_28_gram460_run : box12112_28_gram458_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_28_gram460_run0 :=
  box12112_28_gram460_run0_eq

def box12112_28_gram460 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_28_gram460_checked : box12112_28_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram458_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram460_run (by decide +kernel)

def box12112_28_gram458 : Tree 12 := .split 0 0x0 2 8 (-85142843986939) box12112_28_gram459 box12112_28_gram460
private theorem box12112_28_gram458_checked : box12112_28_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram457_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram458_run box12112_28_gram458_left_eq box12112_28_gram458_right_eq box12112_28_gram459_checked box12112_28_gram460_checked

private theorem box12112_28_gram461_run : box12112_28_gram457_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram457_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram457_right

private def box12112_28_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram457_right 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram461_left : Option (Grid 12) := box12112_28_gram461_leftRows.map Grid.ofRows
private theorem box12112_28_gram461_left_eq : splitChild? row12112Orientation.signs box12112_28_gram457_right 0 0 2 8 (-85142843986939) false = box12112_28_gram461_left := by decide +kernel

private def box12112_28_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram457_right 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram461_right : Option (Grid 12) := box12112_28_gram461_rightRows.map Grid.ofRows
private theorem box12112_28_gram461_right_eq : splitChild? row12112Orientation.signs box12112_28_gram457_right 0 0 2 8 (-85142843986939) true = box12112_28_gram461_right := by decide +kernel

private theorem box12112_28_gram462_run : box12112_28_gram461_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram461_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram461_left

private def box12112_28_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram461_left 0 0 2 3 (68305038111734) false).map Grid.toRows)
private def box12112_28_gram462_left : Option (Grid 12) := box12112_28_gram462_leftRows.map Grid.ofRows
private theorem box12112_28_gram462_left_eq : splitChild? row12112Orientation.signs box12112_28_gram461_left 0 0 2 3 (68305038111734) false = box12112_28_gram462_left := by decide +kernel

private def box12112_28_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram461_left 0 0 2 3 (68305038111734) true).map Grid.toRows)
private def box12112_28_gram462_right : Option (Grid 12) := box12112_28_gram462_rightRows.map Grid.ofRows
private theorem box12112_28_gram462_right_eq : splitChild? row12112Orientation.signs box12112_28_gram461_left 0 0 2 3 (68305038111734) true = box12112_28_gram462_right := by decide +kernel

private def box12112_28_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram462_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130))).map Grid.toRows)
private def box12112_28_gram463_run0 : Option (Grid 12) := box12112_28_gram463_run0Rows.map Grid.ofRows
private theorem box12112_28_gram463_run0_eq : (box12112_28_gram462_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130)) = box12112_28_gram463_run0 := by decide +kernel

private theorem box12112_28_gram463_run : box12112_28_gram462_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130) = box12112_28_gram463_run0 :=
  box12112_28_gram463_run0_eq

def box12112_28_gram463 : Tree 12 := .close 12 0x619491846483845391824381846153828632813261322130
private theorem box12112_28_gram463_checked : box12112_28_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram462_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram463_run (by decide +kernel)

private def box12112_28_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram462_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130))).map Grid.toRows)
private def box12112_28_gram464_run0 : Option (Grid 12) := box12112_28_gram464_run0Rows.map Grid.ofRows
private theorem box12112_28_gram464_run0_eq : (box12112_28_gram462_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130)) = box12112_28_gram464_run0 := by decide +kernel

private theorem box12112_28_gram464_run : box12112_28_gram462_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130) = box12112_28_gram464_run0 :=
  box12112_28_gram464_run0_eq

def box12112_28_gram464 : Tree 12 := .close 8 0x91849182846192868632813261322130
private theorem box12112_28_gram464_checked : box12112_28_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram462_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram464_run (by decide +kernel)

def box12112_28_gram462 : Tree 12 := .split 0 0x0 2 3 (68305038111734) box12112_28_gram463 box12112_28_gram464
private theorem box12112_28_gram462_checked : box12112_28_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram461_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram462_run box12112_28_gram462_left_eq box12112_28_gram462_right_eq box12112_28_gram463_checked box12112_28_gram464_checked

private def box12112_28_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram461_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_28_gram465_run0 : Option (Grid 12) := box12112_28_gram465_run0Rows.map Grid.ofRows
private theorem box12112_28_gram465_run0_eq : (box12112_28_gram461_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_28_gram465_run0 := by decide +kernel

private theorem box12112_28_gram465_run : box12112_28_gram461_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_28_gram465_run0 :=
  box12112_28_gram465_run0_eq

def box12112_28_gram465 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_28_gram465_checked : box12112_28_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram461_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram465_run (by decide +kernel)

def box12112_28_gram461 : Tree 12 := .split 0 0x0 2 8 (-85142843986939) box12112_28_gram462 box12112_28_gram465
private theorem box12112_28_gram461_checked : box12112_28_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram457_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram461_run box12112_28_gram461_left_eq box12112_28_gram461_right_eq box12112_28_gram462_checked box12112_28_gram465_checked

def box12112_28_gram457 : Tree 12 := .split 2 0x42102130 3 6 (-37853415446960) box12112_28_gram458 box12112_28_gram461
private theorem box12112_28_gram457_checked : box12112_28_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram456_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram457_run box12112_28_gram457_left_eq box12112_28_gram457_right_eq box12112_28_gram458_checked box12112_28_gram461_checked

private def box12112_28_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram456_right.bind (run row12112Orientation.signs 5 0x81737132421072832130))).map Grid.toRows)
private def box12112_28_gram466_run0 : Option (Grid 12) := box12112_28_gram466_run0Rows.map Grid.ofRows
private theorem box12112_28_gram466_run0_eq : (box12112_28_gram456_right.bind (run row12112Orientation.signs 5 0x81737132421072832130)) = box12112_28_gram466_run0 := by decide +kernel

private theorem box12112_28_gram466_run : box12112_28_gram456_right.bind (run row12112Orientation.signs 5 0x81737132421072832130) = box12112_28_gram466_run0 :=
  box12112_28_gram466_run0_eq

private def box12112_28_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram466_run0 0 0 3 6 (-37853415446960) false).map Grid.toRows)
private def box12112_28_gram466_left : Option (Grid 12) := box12112_28_gram466_leftRows.map Grid.ofRows
private theorem box12112_28_gram466_left_eq : splitChild? row12112Orientation.signs box12112_28_gram466_run0 0 0 3 6 (-37853415446960) false = box12112_28_gram466_left := by decide +kernel

private def box12112_28_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram466_run0 0 0 3 6 (-37853415446960) true).map Grid.toRows)
private def box12112_28_gram466_right : Option (Grid 12) := box12112_28_gram466_rightRows.map Grid.ofRows
private theorem box12112_28_gram466_right_eq : splitChild? row12112Orientation.signs box12112_28_gram466_run0 0 0 3 6 (-37853415446960) true = box12112_28_gram466_right := by decide +kernel

private def box12112_28_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram466_left.bind (run row12112Orientation.signs 5 0x92868673863261326032))).map Grid.toRows)
private def box12112_28_gram467_run0 : Option (Grid 12) := box12112_28_gram467_run0Rows.map Grid.ofRows
private theorem box12112_28_gram467_run0_eq : (box12112_28_gram466_left.bind (run row12112Orientation.signs 5 0x92868673863261326032)) = box12112_28_gram467_run0 := by decide +kernel

private theorem box12112_28_gram467_run : box12112_28_gram466_left.bind (run row12112Orientation.signs 5 0x92868673863261326032) = box12112_28_gram467_run0 :=
  box12112_28_gram467_run0_eq

private def box12112_28_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram467_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram467_left : Option (Grid 12) := box12112_28_gram467_leftRows.map Grid.ofRows
private theorem box12112_28_gram467_left_eq : splitChild? row12112Orientation.signs box12112_28_gram467_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram467_left := by decide +kernel

private def box12112_28_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram467_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram467_right : Option (Grid 12) := box12112_28_gram467_rightRows.map Grid.ofRows
private theorem box12112_28_gram467_right_eq : splitChild? row12112Orientation.signs box12112_28_gram467_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram467_right := by decide +kernel

private def box12112_28_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram467_left.bind (run row12112Orientation.signs 14 0x31606310619881968692918292716198928672837183918286328132))).map Grid.toRows)
private def box12112_28_gram468_run0 : Option (Grid 12) := box12112_28_gram468_run0Rows.map Grid.ofRows
private theorem box12112_28_gram468_run0_eq : (box12112_28_gram467_left.bind (run row12112Orientation.signs 14 0x31606310619881968692918292716198928672837183918286328132)) = box12112_28_gram468_run0 := by decide +kernel

private theorem box12112_28_gram468_run : box12112_28_gram467_left.bind (run row12112Orientation.signs 14 0x31606310619881968692918292716198928672837183918286328132) = box12112_28_gram468_run0 :=
  box12112_28_gram468_run0_eq

def box12112_28_gram468 : Tree 12 := .close 14 0x31606310619881968692918292716198928672837183918286328132
private theorem box12112_28_gram468_checked : box12112_28_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram467_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram468_run (by decide +kernel)

private def box12112_28_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram467_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_28_gram469_run0 : Option (Grid 12) := box12112_28_gram469_run0Rows.map Grid.ofRows
private theorem box12112_28_gram469_run0_eq : (box12112_28_gram467_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_28_gram469_run0 := by decide +kernel

private theorem box12112_28_gram469_run : box12112_28_gram467_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_28_gram469_run0 :=
  box12112_28_gram469_run0_eq

def box12112_28_gram469 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_28_gram469_checked : box12112_28_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram467_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram469_run (by decide +kernel)

def box12112_28_gram467 : Tree 12 := .split 5 0x92868673863261326032 2 8 (-85142843986939) box12112_28_gram468 box12112_28_gram469
private theorem box12112_28_gram467_checked : box12112_28_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram466_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram467_run box12112_28_gram467_left_eq box12112_28_gram467_right_eq box12112_28_gram468_checked box12112_28_gram469_checked

private def box12112_28_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram466_right.bind (run row12112Orientation.signs 3 0x613086736032))).map Grid.toRows)
private def box12112_28_gram470_run0 : Option (Grid 12) := box12112_28_gram470_run0Rows.map Grid.ofRows
private theorem box12112_28_gram470_run0_eq : (box12112_28_gram466_right.bind (run row12112Orientation.signs 3 0x613086736032)) = box12112_28_gram470_run0 := by decide +kernel

private theorem box12112_28_gram470_run : box12112_28_gram466_right.bind (run row12112Orientation.signs 3 0x613086736032) = box12112_28_gram470_run0 :=
  box12112_28_gram470_run0_eq

private def box12112_28_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram470_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram470_left : Option (Grid 12) := box12112_28_gram470_leftRows.map Grid.ofRows
private theorem box12112_28_gram470_left_eq : splitChild? row12112Orientation.signs box12112_28_gram470_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram470_left := by decide +kernel

private def box12112_28_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram470_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram470_right : Option (Grid 12) := box12112_28_gram470_rightRows.map Grid.ofRows
private theorem box12112_28_gram470_right_eq : splitChild? row12112Orientation.signs box12112_28_gram470_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram470_right := by decide +kernel

private def box12112_28_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram470_left.bind (run row12112Orientation.signs 15 0x619464818690648084919071918290827032928672837183863281328032))).map Grid.toRows)
private def box12112_28_gram471_run0 : Option (Grid 12) := box12112_28_gram471_run0Rows.map Grid.ofRows
private theorem box12112_28_gram471_run0_eq : (box12112_28_gram470_left.bind (run row12112Orientation.signs 15 0x619464818690648084919071918290827032928672837183863281328032)) = box12112_28_gram471_run0 := by decide +kernel

private theorem box12112_28_gram471_run : box12112_28_gram470_left.bind (run row12112Orientation.signs 15 0x619464818690648084919071918290827032928672837183863281328032) = box12112_28_gram471_run0 :=
  box12112_28_gram471_run0_eq

def box12112_28_gram471 : Tree 12 := .close 15 0x619464818690648084919071918290827032928672837183863281328032
private theorem box12112_28_gram471_checked : box12112_28_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram470_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram471_run (by decide +kernel)

private def box12112_28_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram470_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_28_gram472_run0 : Option (Grid 12) := box12112_28_gram472_run0Rows.map Grid.ofRows
private theorem box12112_28_gram472_run0_eq : (box12112_28_gram470_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_28_gram472_run0 := by decide +kernel

private theorem box12112_28_gram472_run : box12112_28_gram470_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_28_gram472_run0 :=
  box12112_28_gram472_run0_eq

def box12112_28_gram472 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_28_gram472_checked : box12112_28_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram470_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram472_run (by decide +kernel)

def box12112_28_gram470 : Tree 12 := .split 3 0x613086736032 2 8 (-85142843986939) box12112_28_gram471 box12112_28_gram472
private theorem box12112_28_gram470_checked : box12112_28_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram466_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram470_run box12112_28_gram470_left_eq box12112_28_gram470_right_eq box12112_28_gram471_checked box12112_28_gram472_checked

def box12112_28_gram466 : Tree 12 := .split 5 0x81737132421072832130 3 6 (-37853415446960) box12112_28_gram467 box12112_28_gram470
private theorem box12112_28_gram466_checked : box12112_28_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram456_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram466_run box12112_28_gram466_left_eq box12112_28_gram466_right_eq box12112_28_gram467_checked box12112_28_gram470_checked

def box12112_28_gram456 : Tree 12 := .split 1 0x4285 2 3 (76210373282339) box12112_28_gram457 box12112_28_gram466
private theorem box12112_28_gram456_checked : box12112_28_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram444_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram456_run box12112_28_gram456_left_eq box12112_28_gram456_right_eq box12112_28_gram457_checked box12112_28_gram466_checked

def box12112_28_gram444 : Tree 12 := .split 4 0x6130867372636032 2 8 (-96415740332584) box12112_28_gram445 box12112_28_gram456
private theorem box12112_28_gram444_checked : box12112_28_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram424_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram444_run box12112_28_gram444_left_eq box12112_28_gram444_right_eq box12112_28_gram445_checked box12112_28_gram456_checked

def box12112_28_gram424 : Tree 12 := .split 0 0x0 3 6 (-49615230648674) box12112_28_gram425 box12112_28_gram444
theorem box12112_28_gram424_checked : box12112_28_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram380_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram424_run box12112_28_gram424_left_eq box12112_28_gram424_right_eq box12112_28_gram425_checked box12112_28_gram444_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
