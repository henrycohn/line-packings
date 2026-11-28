module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_26_gram420_run : box12112_26_gram384_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram384_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram384_right

private def box12112_26_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram384_right 0 0 3 6 (-50643487233730) false).map Grid.toRows)
private def box12112_26_gram420_left : Option (Grid 12) := box12112_26_gram420_leftRows.map Grid.ofRows
private theorem box12112_26_gram420_left_eq : splitChild? row12112Orientation.signs box12112_26_gram384_right 0 0 3 6 (-50643487233730) false = box12112_26_gram420_left := by decide +kernel

private def box12112_26_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram384_right 0 0 3 6 (-50643487233730) true).map Grid.toRows)
private def box12112_26_gram420_right : Option (Grid 12) := box12112_26_gram420_rightRows.map Grid.ofRows
private theorem box12112_26_gram420_right_eq : splitChild? row12112Orientation.signs box12112_26_gram384_right 0 0 3 6 (-50643487233730) true = box12112_26_gram420_right := by decide +kernel

private def box12112_26_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram420_left.bind (run row12112Orientation.signs 4 0x6130867372636032))).map Grid.toRows)
private def box12112_26_gram421_run0 : Option (Grid 12) := box12112_26_gram421_run0Rows.map Grid.ofRows
private theorem box12112_26_gram421_run0_eq : (box12112_26_gram420_left.bind (run row12112Orientation.signs 4 0x6130867372636032)) = box12112_26_gram421_run0 := by decide +kernel

private theorem box12112_26_gram421_run : box12112_26_gram420_left.bind (run row12112Orientation.signs 4 0x6130867372636032) = box12112_26_gram421_run0 :=
  box12112_26_gram421_run0_eq

private def box12112_26_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram421_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram421_left : Option (Grid 12) := box12112_26_gram421_leftRows.map Grid.ofRows
private theorem box12112_26_gram421_left_eq : splitChild? row12112Orientation.signs box12112_26_gram421_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram421_left := by decide +kernel

private def box12112_26_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram421_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram421_right : Option (Grid 12) := box12112_26_gram421_rightRows.map Grid.ofRows
private theorem box12112_26_gram421_right_eq : splitChild? row12112Orientation.signs box12112_26_gram421_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram421_right := by decide +kernel

private def box12112_26_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram421_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_26_gram422_run0 : Option (Grid 12) := box12112_26_gram422_run0Rows.map Grid.ofRows
private theorem box12112_26_gram422_run0_eq : (box12112_26_gram421_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_26_gram422_run0 := by decide +kernel

private theorem box12112_26_gram422_run : box12112_26_gram421_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_26_gram422_run0 :=
  box12112_26_gram422_run0_eq

private def box12112_26_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram422_run0 0 0 2 3 (75319725583181) false).map Grid.toRows)
private def box12112_26_gram422_left : Option (Grid 12) := box12112_26_gram422_leftRows.map Grid.ofRows
private theorem box12112_26_gram422_left_eq : splitChild? row12112Orientation.signs box12112_26_gram422_run0 0 0 2 3 (75319725583181) false = box12112_26_gram422_left := by decide +kernel

private def box12112_26_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram422_run0 0 0 2 3 (75319725583181) true).map Grid.toRows)
private def box12112_26_gram422_right : Option (Grid 12) := box12112_26_gram422_rightRows.map Grid.ofRows
private theorem box12112_26_gram422_right_eq : splitChild? row12112Orientation.signs box12112_26_gram422_run0 0 0 2 3 (75319725583181) true = box12112_26_gram422_right := by decide +kernel

private def box12112_26_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram422_left.bind (run row12112Orientation.signs 5 0x92719172713272832130))).map Grid.toRows)
private def box12112_26_gram423_run0 : Option (Grid 12) := box12112_26_gram423_run0Rows.map Grid.ofRows
private theorem box12112_26_gram423_run0_eq : (box12112_26_gram422_left.bind (run row12112Orientation.signs 5 0x92719172713272832130)) = box12112_26_gram423_run0 := by decide +kernel

private theorem box12112_26_gram423_run : box12112_26_gram422_left.bind (run row12112Orientation.signs 5 0x92719172713272832130) = box12112_26_gram423_run0 :=
  box12112_26_gram423_run0_eq

private def box12112_26_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram423_run0 0 0 3 6 (-62435248829904) false).map Grid.toRows)
private def box12112_26_gram423_left : Option (Grid 12) := box12112_26_gram423_leftRows.map Grid.ofRows
private theorem box12112_26_gram423_left_eq : splitChild? row12112Orientation.signs box12112_26_gram423_run0 0 0 3 6 (-62435248829904) false = box12112_26_gram423_left := by decide +kernel

private def box12112_26_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram423_run0 0 0 3 6 (-62435248829904) true).map Grid.toRows)
private def box12112_26_gram423_right : Option (Grid 12) := box12112_26_gram423_rightRows.map Grid.ofRows
private theorem box12112_26_gram423_right_eq : splitChild? row12112Orientation.signs box12112_26_gram423_run0 0 0 3 6 (-62435248829904) true = box12112_26_gram423_right := by decide +kernel

private def box12112_26_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram423_left.bind (run row12112Orientation.signs 13 0x9276928576839563658253829562936282969286867386326532))).map Grid.toRows)
private def box12112_26_gram424_run0 : Option (Grid 12) := box12112_26_gram424_run0Rows.map Grid.ofRows
private theorem box12112_26_gram424_run0_eq : (box12112_26_gram423_left.bind (run row12112Orientation.signs 13 0x9276928576839563658253829562936282969286867386326532)) = box12112_26_gram424_run0 := by decide +kernel

private theorem box12112_26_gram424_run : box12112_26_gram423_left.bind (run row12112Orientation.signs 13 0x9276928576839563658253829562936282969286867386326532) = box12112_26_gram424_run0 :=
  box12112_26_gram424_run0_eq

def box12112_26_gram424 : Tree 12 := .close 13 0x9276928576839563658253829562936282969286867386326532
private theorem box12112_26_gram424_checked : box12112_26_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram423_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram424_run (by decide +kernel)

private def box12112_26_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram423_right.bind (run row12112Orientation.signs 14 0x82969285956353829562829692639362927191729286863286736532))).map Grid.toRows)
private def box12112_26_gram425_run0 : Option (Grid 12) := box12112_26_gram425_run0Rows.map Grid.ofRows
private theorem box12112_26_gram425_run0_eq : (box12112_26_gram423_right.bind (run row12112Orientation.signs 14 0x82969285956353829562829692639362927191729286863286736532)) = box12112_26_gram425_run0 := by decide +kernel

private theorem box12112_26_gram425_run : box12112_26_gram423_right.bind (run row12112Orientation.signs 14 0x82969285956353829562829692639362927191729286863286736532) = box12112_26_gram425_run0 :=
  box12112_26_gram425_run0_eq

def box12112_26_gram425 : Tree 12 := .close 14 0x82969285956353829562829692639362927191729286863286736532
private theorem box12112_26_gram425_checked : box12112_26_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram423_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram425_run (by decide +kernel)

def box12112_26_gram423 : Tree 12 := .split 5 0x92719172713272832130 3 6 (-62435248829904) box12112_26_gram424 box12112_26_gram425
private theorem box12112_26_gram423_checked : box12112_26_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram422_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram423_run box12112_26_gram423_left_eq box12112_26_gram423_right_eq box12112_26_gram424_checked box12112_26_gram425_checked

private def box12112_26_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram422_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_26_gram426_run0 : Option (Grid 12) := box12112_26_gram426_run0Rows.map Grid.ofRows
private theorem box12112_26_gram426_run0_eq : (box12112_26_gram422_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_26_gram426_run0 := by decide +kernel

private theorem box12112_26_gram426_run : box12112_26_gram422_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_26_gram426_run0 :=
  box12112_26_gram426_run0_eq

def box12112_26_gram426 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_26_gram426_checked : box12112_26_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram422_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram426_run (by decide +kernel)

def box12112_26_gram422 : Tree 12 := .split 1 0x7283 2 3 (75319725583181) box12112_26_gram423 box12112_26_gram426
private theorem box12112_26_gram422_checked : box12112_26_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram421_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram422_run box12112_26_gram422_left_eq box12112_26_gram422_right_eq box12112_26_gram423_checked box12112_26_gram426_checked

private def box12112_26_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram421_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_26_gram427_run0 : Option (Grid 12) := box12112_26_gram427_run0Rows.map Grid.ofRows
private theorem box12112_26_gram427_run0_eq : (box12112_26_gram421_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_26_gram427_run0 := by decide +kernel

private theorem box12112_26_gram427_run : box12112_26_gram421_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_26_gram427_run0 :=
  box12112_26_gram427_run0_eq

private def box12112_26_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram427_run0 0 0 2 3 (75319725583181) false).map Grid.toRows)
private def box12112_26_gram427_left : Option (Grid 12) := box12112_26_gram427_leftRows.map Grid.ofRows
private theorem box12112_26_gram427_left_eq : splitChild? row12112Orientation.signs box12112_26_gram427_run0 0 0 2 3 (75319725583181) false = box12112_26_gram427_left := by decide +kernel

private def box12112_26_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram427_run0 0 0 2 3 (75319725583181) true).map Grid.toRows)
private def box12112_26_gram427_right : Option (Grid 12) := box12112_26_gram427_rightRows.map Grid.ofRows
private theorem box12112_26_gram427_right_eq : splitChild? row12112Orientation.signs box12112_26_gram427_run0 0 0 2 3 (75319725583181) true = box12112_26_gram427_right := by decide +kernel

private def box12112_26_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram427_left.bind (run row12112Orientation.signs 12 0x927142107283718351635382516265328132613251322130))).map Grid.toRows)
private def box12112_26_gram428_run0 : Option (Grid 12) := box12112_26_gram428_run0Rows.map Grid.ofRows
private theorem box12112_26_gram428_run0_eq : (box12112_26_gram427_left.bind (run row12112Orientation.signs 12 0x927142107283718351635382516265328132613251322130)) = box12112_26_gram428_run0 := by decide +kernel

private theorem box12112_26_gram428_run : box12112_26_gram427_left.bind (run row12112Orientation.signs 12 0x927142107283718351635382516265328132613251322130) = box12112_26_gram428_run0 :=
  box12112_26_gram428_run0_eq

private def box12112_26_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram428_run0 0 0 3 6 (-62435248829904) false).map Grid.toRows)
private def box12112_26_gram428_left : Option (Grid 12) := box12112_26_gram428_leftRows.map Grid.ofRows
private theorem box12112_26_gram428_left_eq : splitChild? row12112Orientation.signs box12112_26_gram428_run0 0 0 3 6 (-62435248829904) false = box12112_26_gram428_left := by decide +kernel

private def box12112_26_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram428_run0 0 0 3 6 (-62435248829904) true).map Grid.toRows)
private def box12112_26_gram428_right : Option (Grid 12) := box12112_26_gram428_rightRows.map Grid.ofRows
private theorem box12112_26_gram428_right_eq : splitChild? row12112Orientation.signs box12112_26_gram428_run0 0 0 3 6 (-62435248829904) true = box12112_26_gram428_right := by decide +kernel

private def box12112_26_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram428_left.bind (run row12112Orientation.signs 4 0x9562928393626532))).map Grid.toRows)
private def box12112_26_gram429_run0 : Option (Grid 12) := box12112_26_gram429_run0Rows.map Grid.ofRows
private theorem box12112_26_gram429_run0_eq : (box12112_26_gram428_left.bind (run row12112Orientation.signs 4 0x9562928393626532)) = box12112_26_gram429_run0 := by decide +kernel

private theorem box12112_26_gram429_run : box12112_26_gram428_left.bind (run row12112Orientation.signs 4 0x9562928393626532) = box12112_26_gram429_run0 :=
  box12112_26_gram429_run0_eq

private def box12112_26_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram429_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram429_left : Option (Grid 12) := box12112_26_gram429_leftRows.map Grid.ofRows
private theorem box12112_26_gram429_left_eq : splitChild? row12112Orientation.signs box12112_26_gram429_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram429_left := by decide +kernel

private def box12112_26_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram429_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram429_right : Option (Grid 12) := box12112_26_gram429_rightRows.map Grid.ofRows
private theorem box12112_26_gram429_right_eq : splitChild? row12112Orientation.signs box12112_26_gram429_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram429_right := by decide +kernel

private def box12112_26_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram429_left.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632))).map Grid.toRows)
private def box12112_26_gram430_run0 : Option (Grid 12) := box12112_26_gram430_run0Rows.map Grid.ofRows
private theorem box12112_26_gram430_run0_eq : (box12112_26_gram429_left.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632)) = box12112_26_gram430_run0 := by decide +kernel

private theorem box12112_26_gram430_run : box12112_26_gram429_left.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632) = box12112_26_gram430_run0 :=
  box12112_26_gram430_run0_eq

def box12112_26_gram430 : Tree 12 := .close 9 0x928692769285768372839563658253828632
private theorem box12112_26_gram430_checked : box12112_26_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram429_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram430_run (by decide +kernel)

private def box12112_26_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram429_right.bind (run row12112Orientation.signs 10 0x9184849393829182438184219286428586328132))).map Grid.toRows)
private def box12112_26_gram431_run0 : Option (Grid 12) := box12112_26_gram431_run0Rows.map Grid.ofRows
private theorem box12112_26_gram431_run0_eq : (box12112_26_gram429_right.bind (run row12112Orientation.signs 10 0x9184849393829182438184219286428586328132)) = box12112_26_gram431_run0 := by decide +kernel

private theorem box12112_26_gram431_run : box12112_26_gram429_right.bind (run row12112Orientation.signs 10 0x9184849393829182438184219286428586328132) = box12112_26_gram431_run0 :=
  box12112_26_gram431_run0_eq

def box12112_26_gram431 : Tree 12 := .close 10 0x9184849393829182438184219286428586328132
private theorem box12112_26_gram431_checked : box12112_26_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram429_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram431_run (by decide +kernel)

def box12112_26_gram429 : Tree 12 := .split 4 0x9562928393626532 2 8 (-84273847033509) box12112_26_gram430 box12112_26_gram431
private theorem box12112_26_gram429_checked : box12112_26_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram428_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram429_run box12112_26_gram429_left_eq box12112_26_gram429_right_eq box12112_26_gram430_checked box12112_26_gram431_checked

private def box12112_26_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram428_right.bind (run row12112Orientation.signs 4 0x9362928393626132))).map Grid.toRows)
private def box12112_26_gram432_run0 : Option (Grid 12) := box12112_26_gram432_run0Rows.map Grid.ofRows
private theorem box12112_26_gram432_run0_eq : (box12112_26_gram428_right.bind (run row12112Orientation.signs 4 0x9362928393626132)) = box12112_26_gram432_run0 := by decide +kernel

private theorem box12112_26_gram432_run : box12112_26_gram428_right.bind (run row12112Orientation.signs 4 0x9362928393626132) = box12112_26_gram432_run0 :=
  box12112_26_gram432_run0_eq

private def box12112_26_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram432_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram432_left : Option (Grid 12) := box12112_26_gram432_leftRows.map Grid.ofRows
private theorem box12112_26_gram432_left_eq : splitChild? row12112Orientation.signs box12112_26_gram432_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram432_left := by decide +kernel

private def box12112_26_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram432_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram432_right : Option (Grid 12) := box12112_26_gram432_rightRows.map Grid.ofRows
private theorem box12112_26_gram432_right_eq : splitChild? row12112Orientation.signs box12112_26_gram432_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram432_right := by decide +kernel

private def box12112_26_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram432_left.bind (run row12112Orientation.signs 15 0x619464828491425154969563958293829182928665825382518286328132))).map Grid.toRows)
private def box12112_26_gram433_run0 : Option (Grid 12) := box12112_26_gram433_run0Rows.map Grid.ofRows
private theorem box12112_26_gram433_run0_eq : (box12112_26_gram432_left.bind (run row12112Orientation.signs 15 0x619464828491425154969563958293829182928665825382518286328132)) = box12112_26_gram433_run0 := by decide +kernel

private theorem box12112_26_gram433_run : box12112_26_gram432_left.bind (run row12112Orientation.signs 15 0x619464828491425154969563958293829182928665825382518286328132) = box12112_26_gram433_run0 :=
  box12112_26_gram433_run0_eq

def box12112_26_gram433 : Tree 12 := .close 15 0x619464828491425154969563958293829182928665825382518286328132
private theorem box12112_26_gram433_checked : box12112_26_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram432_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram433_run (by decide +kernel)

private def box12112_26_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram432_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658253829182518286328132))).map Grid.toRows)
private def box12112_26_gram434_run0 : Option (Grid 12) := box12112_26_gram434_run0Rows.map Grid.ofRows
private theorem box12112_26_gram434_run0_eq : (box12112_26_gram432_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658253829182518286328132)) = box12112_26_gram434_run0 := by decide +kernel

private theorem box12112_26_gram434_run : box12112_26_gram432_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658253829182518286328132) = box12112_26_gram434_run0 :=
  box12112_26_gram434_run0_eq

def box12112_26_gram434 : Tree 12 := .close 17 0x61949184645354824381425184215496428595639582658253829182518286328132
private theorem box12112_26_gram434_checked : box12112_26_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram432_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram434_run (by decide +kernel)

def box12112_26_gram432 : Tree 12 := .split 4 0x9362928393626132 2 8 (-84273847033509) box12112_26_gram433 box12112_26_gram434
private theorem box12112_26_gram432_checked : box12112_26_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram428_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram432_run box12112_26_gram432_left_eq box12112_26_gram432_right_eq box12112_26_gram433_checked box12112_26_gram434_checked

def box12112_26_gram428 : Tree 12 := .split 12 0x927142107283718351635382516265328132613251322130 3 6 (-62435248829904) box12112_26_gram429 box12112_26_gram432
private theorem box12112_26_gram428_checked : box12112_26_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram427_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram428_run box12112_26_gram428_left_eq box12112_26_gram428_right_eq box12112_26_gram429_checked box12112_26_gram432_checked

private def box12112_26_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram427_right.bind (run row12112Orientation.signs 19 0x9271902191828132927181527132513270325120928672835063538286326532803260322130))).map Grid.toRows)
private def box12112_26_gram435_run0 : Option (Grid 12) := box12112_26_gram435_run0Rows.map Grid.ofRows
private theorem box12112_26_gram435_run0_eq : (box12112_26_gram427_right.bind (run row12112Orientation.signs 19 0x9271902191828132927181527132513270325120928672835063538286326532803260322130)) = box12112_26_gram435_run0 := by decide +kernel

private theorem box12112_26_gram435_run : box12112_26_gram427_right.bind (run row12112Orientation.signs 19 0x9271902191828132927181527132513270325120928672835063538286326532803260322130) = box12112_26_gram435_run0 :=
  box12112_26_gram435_run0_eq

private def box12112_26_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram435_run0 0 0 3 6 (-62435248829904) false).map Grid.toRows)
private def box12112_26_gram435_left : Option (Grid 12) := box12112_26_gram435_leftRows.map Grid.ofRows
private theorem box12112_26_gram435_left_eq : splitChild? row12112Orientation.signs box12112_26_gram435_run0 0 0 3 6 (-62435248829904) false = box12112_26_gram435_left := by decide +kernel

private def box12112_26_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram435_run0 0 0 3 6 (-62435248829904) true).map Grid.toRows)
private def box12112_26_gram435_right : Option (Grid 12) := box12112_26_gram435_rightRows.map Grid.ofRows
private theorem box12112_26_gram435_right_eq : splitChild? row12112Orientation.signs box12112_26_gram435_run0 0 0 3 6 (-62435248829904) true = box12112_26_gram435_right := by decide +kernel

private def box12112_26_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram435_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_26_gram436_run0 : Option (Grid 12) := box12112_26_gram436_run0Rows.map Grid.ofRows
private theorem box12112_26_gram436_run0_eq : (box12112_26_gram435_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_26_gram436_run0 := by decide +kernel

private theorem box12112_26_gram436_run : box12112_26_gram435_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_26_gram436_run0 :=
  box12112_26_gram436_run0_eq

def box12112_26_gram436 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_26_gram436_checked : box12112_26_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram435_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram436_run (by decide +kernel)

private def box12112_26_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram435_right.bind (run row12112Orientation.signs 26 0x82969285956395828652659853988296928595636582936286909286956292719071869095829182906290719286863286736032))).map Grid.toRows)
private def box12112_26_gram437_run0 : Option (Grid 12) := box12112_26_gram437_run0Rows.map Grid.ofRows
private theorem box12112_26_gram437_run0_eq : (box12112_26_gram435_right.bind (run row12112Orientation.signs 26 0x82969285956395828652659853988296928595636582936286909286956292719071869095829182906290719286863286736032)) = box12112_26_gram437_run0 := by decide +kernel

private theorem box12112_26_gram437_run : box12112_26_gram435_right.bind (run row12112Orientation.signs 26 0x82969285956395828652659853988296928595636582936286909286956292719071869095829182906290719286863286736032) = box12112_26_gram437_run0 :=
  box12112_26_gram437_run0_eq

def box12112_26_gram437 : Tree 12 := .close 26 0x82969285956395828652659853988296928595636582936286909286956292719071869095829182906290719286863286736032
private theorem box12112_26_gram437_checked : box12112_26_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram435_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram437_run (by decide +kernel)

def box12112_26_gram435 : Tree 12 := .split 19 0x9271902191828132927181527132513270325120928672835063538286326532803260322130 3 6 (-62435248829904) box12112_26_gram436 box12112_26_gram437
private theorem box12112_26_gram435_checked : box12112_26_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram427_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram435_run box12112_26_gram435_left_eq box12112_26_gram435_right_eq box12112_26_gram436_checked box12112_26_gram437_checked

def box12112_26_gram427 : Tree 12 := .split 1 0x4285 2 3 (75319725583181) box12112_26_gram428 box12112_26_gram435
private theorem box12112_26_gram427_checked : box12112_26_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram421_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram427_run box12112_26_gram427_left_eq box12112_26_gram427_right_eq box12112_26_gram428_checked box12112_26_gram435_checked

def box12112_26_gram421 : Tree 12 := .split 4 0x6130867372636032 2 8 (-95592158019745) box12112_26_gram422 box12112_26_gram427
private theorem box12112_26_gram421_checked : box12112_26_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram420_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram421_run box12112_26_gram421_left_eq box12112_26_gram421_right_eq box12112_26_gram422_checked box12112_26_gram427_checked

private def box12112_26_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram420_right.bind (run row12112Orientation.signs 4 0x6130867372636032))).map Grid.toRows)
private def box12112_26_gram438_run0 : Option (Grid 12) := box12112_26_gram438_run0Rows.map Grid.ofRows
private theorem box12112_26_gram438_run0_eq : (box12112_26_gram420_right.bind (run row12112Orientation.signs 4 0x6130867372636032)) = box12112_26_gram438_run0 := by decide +kernel

private theorem box12112_26_gram438_run : box12112_26_gram420_right.bind (run row12112Orientation.signs 4 0x6130867372636032) = box12112_26_gram438_run0 :=
  box12112_26_gram438_run0_eq

private def box12112_26_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram438_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram438_left : Option (Grid 12) := box12112_26_gram438_leftRows.map Grid.ofRows
private theorem box12112_26_gram438_left_eq : splitChild? row12112Orientation.signs box12112_26_gram438_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram438_left := by decide +kernel

private def box12112_26_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram438_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram438_right : Option (Grid 12) := box12112_26_gram438_rightRows.map Grid.ofRows
private theorem box12112_26_gram438_right_eq : splitChild? row12112Orientation.signs box12112_26_gram438_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram438_right := by decide +kernel

private theorem box12112_26_gram439_run : box12112_26_gram438_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram438_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram438_left

private def box12112_26_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram438_left 0 0 2 3 (75319725583181) false).map Grid.toRows)
private def box12112_26_gram439_left : Option (Grid 12) := box12112_26_gram439_leftRows.map Grid.ofRows
private theorem box12112_26_gram439_left_eq : splitChild? row12112Orientation.signs box12112_26_gram438_left 0 0 2 3 (75319725583181) false = box12112_26_gram439_left := by decide +kernel

private def box12112_26_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram438_left 0 0 2 3 (75319725583181) true).map Grid.toRows)
private def box12112_26_gram439_right : Option (Grid 12) := box12112_26_gram439_rightRows.map Grid.ofRows
private theorem box12112_26_gram439_right_eq : splitChild? row12112Orientation.signs box12112_26_gram438_left 0 0 2 3 (75319725583181) true = box12112_26_gram439_right := by decide +kernel

private def box12112_26_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram439_left.bind (run row12112Orientation.signs 11 0x81737132513242107283506351626532613260322130))).map Grid.toRows)
private def box12112_26_gram440_run0 : Option (Grid 12) := box12112_26_gram440_run0Rows.map Grid.ofRows
private theorem box12112_26_gram440_run0_eq : (box12112_26_gram439_left.bind (run row12112Orientation.signs 11 0x81737132513242107283506351626532613260322130)) = box12112_26_gram440_run0 := by decide +kernel

private theorem box12112_26_gram440_run : box12112_26_gram439_left.bind (run row12112Orientation.signs 11 0x81737132513242107283506351626532613260322130) = box12112_26_gram440_run0 :=
  box12112_26_gram440_run0_eq

private def box12112_26_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram440_run0 0 0 3 6 (-38851725637556) false).map Grid.toRows)
private def box12112_26_gram440_left : Option (Grid 12) := box12112_26_gram440_leftRows.map Grid.ofRows
private theorem box12112_26_gram440_left_eq : splitChild? row12112Orientation.signs box12112_26_gram440_run0 0 0 3 6 (-38851725637556) false = box12112_26_gram440_left := by decide +kernel

private def box12112_26_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram440_run0 0 0 3 6 (-38851725637556) true).map Grid.toRows)
private def box12112_26_gram440_right : Option (Grid 12) := box12112_26_gram440_rightRows.map Grid.ofRows
private theorem box12112_26_gram440_right_eq : splitChild? row12112Orientation.signs box12112_26_gram440_run0 0 0 3 6 (-38851725637556) true = box12112_26_gram440_right := by decide +kernel

private def box12112_26_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram440_left.bind (run row12112Orientation.signs 4 0x9362927186736532))).map Grid.toRows)
private def box12112_26_gram441_run0 : Option (Grid 12) := box12112_26_gram441_run0Rows.map Grid.ofRows
private theorem box12112_26_gram441_run0_eq : (box12112_26_gram440_left.bind (run row12112Orientation.signs 4 0x9362927186736532)) = box12112_26_gram441_run0 := by decide +kernel

private theorem box12112_26_gram441_run : box12112_26_gram440_left.bind (run row12112Orientation.signs 4 0x9362927186736532) = box12112_26_gram441_run0 :=
  box12112_26_gram441_run0_eq

private def box12112_26_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram441_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram441_left : Option (Grid 12) := box12112_26_gram441_leftRows.map Grid.ofRows
private theorem box12112_26_gram441_left_eq : splitChild? row12112Orientation.signs box12112_26_gram441_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram441_left := by decide +kernel

private def box12112_26_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram441_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram441_right : Option (Grid 12) := box12112_26_gram441_rightRows.map Grid.ofRows
private theorem box12112_26_gram441_right_eq : splitChild? row12112Orientation.signs box12112_26_gram441_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram441_right := by decide +kernel

private def box12112_26_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram441_left.bind (run row12112Orientation.signs 28 0x9286869592856593956365929582936292715398729693869286768386929582918295629362813271329271928672839183816386328132))).map Grid.toRows)
private def box12112_26_gram442_run0 : Option (Grid 12) := box12112_26_gram442_run0Rows.map Grid.ofRows
private theorem box12112_26_gram442_run0_eq : (box12112_26_gram441_left.bind (run row12112Orientation.signs 28 0x9286869592856593956365929582936292715398729693869286768386929582918295629362813271329271928672839183816386328132)) = box12112_26_gram442_run0 := by decide +kernel

private theorem box12112_26_gram442_run : box12112_26_gram441_left.bind (run row12112Orientation.signs 28 0x9286869592856593956365929582936292715398729693869286768386929582918295629362813271329271928672839183816386328132) = box12112_26_gram442_run0 :=
  box12112_26_gram442_run0_eq

def box12112_26_gram442 : Tree 12 := .close 28 0x9286869592856593956365929582936292715398729693869286768386929582918295629362813271329271928672839183816386328132
private theorem box12112_26_gram442_checked : box12112_26_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram441_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram442_run (by decide +kernel)

private def box12112_26_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram441_right.bind (run row12112Orientation.signs 10 0x6194648343218491439191829286428586328132))).map Grid.toRows)
private def box12112_26_gram443_run0 : Option (Grid 12) := box12112_26_gram443_run0Rows.map Grid.ofRows
private theorem box12112_26_gram443_run0_eq : (box12112_26_gram441_right.bind (run row12112Orientation.signs 10 0x6194648343218491439191829286428586328132)) = box12112_26_gram443_run0 := by decide +kernel

private theorem box12112_26_gram443_run : box12112_26_gram441_right.bind (run row12112Orientation.signs 10 0x6194648343218491439191829286428586328132) = box12112_26_gram443_run0 :=
  box12112_26_gram443_run0_eq

def box12112_26_gram443 : Tree 12 := .close 10 0x6194648343218491439191829286428586328132
private theorem box12112_26_gram443_checked : box12112_26_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram441_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram443_run (by decide +kernel)

def box12112_26_gram441 : Tree 12 := .split 4 0x9362927186736532 2 8 (-106910469005981) box12112_26_gram442 box12112_26_gram443
private theorem box12112_26_gram441_checked : box12112_26_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram440_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram441_run box12112_26_gram441_left_eq box12112_26_gram441_right_eq box12112_26_gram442_checked box12112_26_gram443_checked

private def box12112_26_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram440_right.bind (run row12112Orientation.signs 4 0x8673763261326032))).map Grid.toRows)
private def box12112_26_gram444_run0 : Option (Grid 12) := box12112_26_gram444_run0Rows.map Grid.ofRows
private theorem box12112_26_gram444_run0_eq : (box12112_26_gram440_right.bind (run row12112Orientation.signs 4 0x8673763261326032)) = box12112_26_gram444_run0 := by decide +kernel

private theorem box12112_26_gram444_run : box12112_26_gram440_right.bind (run row12112Orientation.signs 4 0x8673763261326032) = box12112_26_gram444_run0 :=
  box12112_26_gram444_run0_eq

private def box12112_26_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram444_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram444_left : Option (Grid 12) := box12112_26_gram444_leftRows.map Grid.ofRows
private theorem box12112_26_gram444_left_eq : splitChild? row12112Orientation.signs box12112_26_gram444_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram444_left := by decide +kernel

private def box12112_26_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram444_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram444_right : Option (Grid 12) := box12112_26_gram444_rightRows.map Grid.ofRows
private theorem box12112_26_gram444_right_eq : splitChild? row12112Orientation.signs box12112_26_gram444_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram444_right := by decide +kernel

private def box12112_26_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram444_left.bind (run row12112Orientation.signs 32 0x806464838463806340636082648140818641843143218690648061984296819692869086918286906480421092869086806340318690905284914391927190719582918295629362905281327132703250329271928672838163806353828632))).map Grid.toRows)
private def box12112_26_gram445_run0 : Option (Grid 12) := box12112_26_gram445_run0Rows.map Grid.ofRows
private theorem box12112_26_gram445_run0_eq : (box12112_26_gram444_left.bind (run row12112Orientation.signs 32 0x806464838463806340636082648140818641843143218690648061984296819692869086918286906480421092869086806340318690905284914391927190719582918295629362905281327132703250329271928672838163806353828632)) = box12112_26_gram445_run0 := by decide +kernel

private def box12112_26_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram445_run0.bind (run row12112Orientation.signs 16 0x8064648384638063406360826481408186418431432186906480619842968196))).map Grid.toRows)
private def box12112_26_gram445_run32 : Option (Grid 12) := box12112_26_gram445_run32Rows.map Grid.ofRows
private theorem box12112_26_gram445_run32_eq : (box12112_26_gram445_run0.bind (run row12112Orientation.signs 16 0x8064648384638063406360826481408186418431432186906480619842968196)) = box12112_26_gram445_run32 := by decide +kernel

private theorem box12112_26_gram445_run : box12112_26_gram444_left.bind (run row12112Orientation.signs 48 0x806464838463806340636082648140818641843143218690648061984296819692869086918286906480421092869086806340318690905284914391927190719582918295629362905281327132703250329271928672838163806353828632) = box12112_26_gram445_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x806464838463806340636082648140818641843143218690648061984296819692869086918286906480421092869086806340318690905284914391927190719582918295629362905281327132703250329271928672838163806353828632 box12112_26_gram445_run0_eq (box12112_26_gram445_run32_eq)

def box12112_26_gram445 : Tree 12 := .close 48 0x806464838463806340636082648140818641843143218690648061984296819692869086918286906480421092869086806340318690905284914391927190719582918295629362905281327132703250329271928672838163806353828632
private theorem box12112_26_gram445_checked : box12112_26_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram444_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram445_run (by decide +kernel)

private def box12112_26_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram444_right.bind (run row12112Orientation.signs 32 0xa3b6a653a253b372a321a3b7b263b372a352a285b263b372a821a285b263b372a821a285b263b372a821a285b263b372a821a285b263a821a285a821a285b372a821a251a194b2639182b3729286b276b1657683728365825382518286328132))).map Grid.toRows)
private def box12112_26_gram446_run0 : Option (Grid 12) := box12112_26_gram446_run0Rows.map Grid.ofRows
private theorem box12112_26_gram446_run0_eq : (box12112_26_gram444_right.bind (run row12112Orientation.signs 32 0xa3b6a653a253b372a321a3b7b263b372a352a285b263b372a821a285b263b372a821a285b263b372a821a285b263b372a821a285b263a821a285a821a285b372a821a251a194b2639182b3729286b276b1657683728365825382518286328132)) = box12112_26_gram446_run0 := by decide +kernel

private def box12112_26_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram446_run0.bind (run row12112Orientation.signs 16 0xa3b6a653a253b372a321a3b7b263b372a352a285b263b372a821a285b263b372))).map Grid.toRows)
private def box12112_26_gram446_run32 : Option (Grid 12) := box12112_26_gram446_run32Rows.map Grid.ofRows
private theorem box12112_26_gram446_run32_eq : (box12112_26_gram446_run0.bind (run row12112Orientation.signs 16 0xa3b6a653a253b372a321a3b7b263b372a352a285b263b372a821a285b263b372)) = box12112_26_gram446_run32 := by decide +kernel

private theorem box12112_26_gram446_run : box12112_26_gram444_right.bind (run row12112Orientation.signs 48 0xa3b6a653a253b372a321a3b7b263b372a352a285b263b372a821a285b263b372a821a285b263b372a821a285b263b372a821a285b263a821a285a821a285b372a821a251a194b2639182b3729286b276b1657683728365825382518286328132) = box12112_26_gram446_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xa3b6a653a253b372a321a3b7b263b372a352a285b263b372a821a285b263b372a821a285b263b372a821a285b263b372a821a285b263a821a285a821a285b372a821a251a194b2639182b3729286b276b1657683728365825382518286328132 box12112_26_gram446_run0_eq (box12112_26_gram446_run32_eq)

private def box12112_26_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram446_run32 0 0 2 3 (67380153336372) false).map Grid.toRows)
private def box12112_26_gram446_left : Option (Grid 12) := box12112_26_gram446_leftRows.map Grid.ofRows
private theorem box12112_26_gram446_left_eq : splitChild? row12112Orientation.signs box12112_26_gram446_run32 0 0 2 3 (67380153336372) false = box12112_26_gram446_left := by decide +kernel

private def box12112_26_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram446_run32 0 0 2 3 (67380153336372) true).map Grid.toRows)
private def box12112_26_gram446_right : Option (Grid 12) := box12112_26_gram446_rightRows.map Grid.ofRows
private theorem box12112_26_gram446_right_eq : splitChild? row12112Orientation.signs box12112_26_gram446_run32 0 0 2 3 (67380153336372) true = box12112_26_gram446_right := by decide +kernel

private def box12112_26_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram446_left.bind (run row12112Orientation.signs 25 0x71b6b1a561a4a194a6b3b5a376837183b563a653a153a9826582538291825182b3728632b132a132813261325132a3212130))).map Grid.toRows)
private def box12112_26_gram447_run0 : Option (Grid 12) := box12112_26_gram447_run0Rows.map Grid.ofRows
private theorem box12112_26_gram447_run0_eq : (box12112_26_gram446_left.bind (run row12112Orientation.signs 25 0x71b6b1a561a4a194a6b3b5a376837183b563a653a153a9826582538291825182b3728632b132a132813261325132a3212130)) = box12112_26_gram447_run0 := by decide +kernel

private theorem box12112_26_gram447_run : box12112_26_gram446_left.bind (run row12112Orientation.signs 25 0x71b6b1a561a4a194a6b3b5a376837183b563a653a153a9826582538291825182b3728632b132a132813261325132a3212130) = box12112_26_gram447_run0 :=
  box12112_26_gram447_run0_eq

def box12112_26_gram447 : Tree 12 := .close 25 0x71b6b1a561a4a194a6b3b5a376837183b563a653a153a9826582538291825182b3728632b132a132813261325132a3212130
private theorem box12112_26_gram447_checked : box12112_26_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram446_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram447_run (by decide +kernel)

private def box12112_26_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram446_right.bind (run row12112Orientation.signs 30 0x825151baa1b7a7b6a196b1a5a194a6b3b5a376837183b563a653a982538291825182b372b1728632a13281327132613251329271a821a721a3212130))).map Grid.toRows)
private def box12112_26_gram448_run0 : Option (Grid 12) := box12112_26_gram448_run0Rows.map Grid.ofRows
private theorem box12112_26_gram448_run0_eq : (box12112_26_gram446_right.bind (run row12112Orientation.signs 30 0x825151baa1b7a7b6a196b1a5a194a6b3b5a376837183b563a653a982538291825182b372b1728632a13281327132613251329271a821a721a3212130)) = box12112_26_gram448_run0 := by decide +kernel

private theorem box12112_26_gram448_run : box12112_26_gram446_right.bind (run row12112Orientation.signs 30 0x825151baa1b7a7b6a196b1a5a194a6b3b5a376837183b563a653a982538291825182b372b1728632a13281327132613251329271a821a721a3212130) = box12112_26_gram448_run0 :=
  box12112_26_gram448_run0_eq

def box12112_26_gram448 : Tree 12 := .close 30 0x825151baa1b7a7b6a196b1a5a194a6b3b5a376837183b563a653a982538291825182b372b1728632a13281327132613251329271a821a721a3212130
private theorem box12112_26_gram448_checked : box12112_26_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram446_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram448_run (by decide +kernel)

def box12112_26_gram446 : Tree 12 := .split 48 0xa3b6a653a253b372a321a3b7b263b372a352a285b263b372a821a285b263b372a821a285b263b372a821a285b263b372a821a285b263a821a285a821a285b372a821a251a194b2639182b3729286b276b1657683728365825382518286328132 2 3 (67380153336372) box12112_26_gram447 box12112_26_gram448
private theorem box12112_26_gram446_checked : box12112_26_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram444_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram446_run box12112_26_gram446_left_eq box12112_26_gram446_right_eq box12112_26_gram447_checked box12112_26_gram448_checked

def box12112_26_gram444 : Tree 12 := .split 4 0x8673763261326032 2 8 (-106910469005981) box12112_26_gram445 box12112_26_gram446
private theorem box12112_26_gram444_checked : box12112_26_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram440_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram444_run box12112_26_gram444_left_eq box12112_26_gram444_right_eq box12112_26_gram445_checked box12112_26_gram446_checked

def box12112_26_gram440 : Tree 12 := .split 11 0x81737132513242107283506351626532613260322130 3 6 (-38851725637556) box12112_26_gram441 box12112_26_gram444
private theorem box12112_26_gram440_checked : box12112_26_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram439_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram440_run box12112_26_gram440_left_eq box12112_26_gram440_right_eq box12112_26_gram441_checked box12112_26_gram444_checked

private def box12112_26_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram439_right.bind (run row12112Orientation.signs 9 0x927191839362927192867283863281322130))).map Grid.toRows)
private def box12112_26_gram449_run0 : Option (Grid 12) := box12112_26_gram449_run0Rows.map Grid.ofRows
private theorem box12112_26_gram449_run0_eq : (box12112_26_gram439_right.bind (run row12112Orientation.signs 9 0x927191839362927192867283863281322130)) = box12112_26_gram449_run0 := by decide +kernel

private theorem box12112_26_gram449_run : box12112_26_gram439_right.bind (run row12112Orientation.signs 9 0x927191839362927192867283863281322130) = box12112_26_gram449_run0 :=
  box12112_26_gram449_run0_eq

private def box12112_26_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram449_run0 0 0 3 6 (-38851725637556) false).map Grid.toRows)
private def box12112_26_gram449_left : Option (Grid 12) := box12112_26_gram449_leftRows.map Grid.ofRows
private theorem box12112_26_gram449_left_eq : splitChild? row12112Orientation.signs box12112_26_gram449_run0 0 0 3 6 (-38851725637556) false = box12112_26_gram449_left := by decide +kernel

private def box12112_26_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram449_run0 0 0 3 6 (-38851725637556) true).map Grid.toRows)
private def box12112_26_gram449_right : Option (Grid 12) := box12112_26_gram449_rightRows.map Grid.ofRows
private theorem box12112_26_gram449_right_eq : splitChild? row12112Orientation.signs box12112_26_gram449_run0 0 0 3 6 (-38851725637556) true = box12112_26_gram449_right := by decide +kernel

private def box12112_26_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram449_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_26_gram450_run0 : Option (Grid 12) := box12112_26_gram450_run0Rows.map Grid.ofRows
private theorem box12112_26_gram450_run0_eq : (box12112_26_gram449_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_26_gram450_run0 := by decide +kernel

private theorem box12112_26_gram450_run : box12112_26_gram449_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_26_gram450_run0 :=
  box12112_26_gram450_run0_eq

def box12112_26_gram450 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_26_gram450_checked : box12112_26_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram449_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram450_run (by decide +kernel)

private def box12112_26_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram449_right.bind (run row12112Orientation.signs 21 0x829692859562863292718296728391839362863281329271829691839362927192869183867393626532))).map Grid.toRows)
private def box12112_26_gram451_run0 : Option (Grid 12) := box12112_26_gram451_run0Rows.map Grid.ofRows
private theorem box12112_26_gram451_run0_eq : (box12112_26_gram449_right.bind (run row12112Orientation.signs 21 0x829692859562863292718296728391839362863281329271829691839362927192869183867393626532)) = box12112_26_gram451_run0 := by decide +kernel

private theorem box12112_26_gram451_run : box12112_26_gram449_right.bind (run row12112Orientation.signs 21 0x829692859562863292718296728391839362863281329271829691839362927192869183867393626532) = box12112_26_gram451_run0 :=
  box12112_26_gram451_run0_eq

def box12112_26_gram451 : Tree 12 := .close 21 0x829692859562863292718296728391839362863281329271829691839362927192869183867393626532
private theorem box12112_26_gram451_checked : box12112_26_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram449_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram451_run (by decide +kernel)

def box12112_26_gram449 : Tree 12 := .split 9 0x927191839362927192867283863281322130 3 6 (-38851725637556) box12112_26_gram450 box12112_26_gram451
private theorem box12112_26_gram449_checked : box12112_26_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram439_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram449_run box12112_26_gram449_left_eq box12112_26_gram449_right_eq box12112_26_gram450_checked box12112_26_gram451_checked

def box12112_26_gram439 : Tree 12 := .split 0 0x0 2 3 (75319725583181) box12112_26_gram440 box12112_26_gram449
private theorem box12112_26_gram439_checked : box12112_26_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram438_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram439_run box12112_26_gram439_left_eq box12112_26_gram439_right_eq box12112_26_gram440_checked box12112_26_gram449_checked

private def box12112_26_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram438_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_26_gram452_run0 : Option (Grid 12) := box12112_26_gram452_run0Rows.map Grid.ofRows
private theorem box12112_26_gram452_run0_eq : (box12112_26_gram438_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_26_gram452_run0 := by decide +kernel

private theorem box12112_26_gram452_run : box12112_26_gram438_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_26_gram452_run0 :=
  box12112_26_gram452_run0_eq

private def box12112_26_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram452_run0 0 0 2 3 (75319725583181) false).map Grid.toRows)
private def box12112_26_gram452_left : Option (Grid 12) := box12112_26_gram452_leftRows.map Grid.ofRows
private theorem box12112_26_gram452_left_eq : splitChild? row12112Orientation.signs box12112_26_gram452_run0 0 0 2 3 (75319725583181) false = box12112_26_gram452_left := by decide +kernel

private def box12112_26_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram452_run0 0 0 2 3 (75319725583181) true).map Grid.toRows)
private def box12112_26_gram452_right : Option (Grid 12) := box12112_26_gram452_rightRows.map Grid.ofRows
private theorem box12112_26_gram452_right_eq : splitChild? row12112Orientation.signs box12112_26_gram452_run0 0 0 2 3 (75319725583181) true = box12112_26_gram452_right := by decide +kernel

private def box12112_26_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram452_left.bind (run row12112Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box12112_26_gram453_run0 : Option (Grid 12) := box12112_26_gram453_run0Rows.map Grid.ofRows
private theorem box12112_26_gram453_run0_eq : (box12112_26_gram452_left.bind (run row12112Orientation.signs 2 0x42102130)) = box12112_26_gram453_run0 := by decide +kernel

private theorem box12112_26_gram453_run : box12112_26_gram452_left.bind (run row12112Orientation.signs 2 0x42102130) = box12112_26_gram453_run0 :=
  box12112_26_gram453_run0_eq

private def box12112_26_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram453_run0 0 0 3 6 (-38851725637556) false).map Grid.toRows)
private def box12112_26_gram453_left : Option (Grid 12) := box12112_26_gram453_leftRows.map Grid.ofRows
private theorem box12112_26_gram453_left_eq : splitChild? row12112Orientation.signs box12112_26_gram453_run0 0 0 3 6 (-38851725637556) false = box12112_26_gram453_left := by decide +kernel

private def box12112_26_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram453_run0 0 0 3 6 (-38851725637556) true).map Grid.toRows)
private def box12112_26_gram453_right : Option (Grid 12) := box12112_26_gram453_rightRows.map Grid.ofRows
private theorem box12112_26_gram453_right_eq : splitChild? row12112Orientation.signs box12112_26_gram453_run0 0 0 3 6 (-38851725637556) true = box12112_26_gram453_right := by decide +kernel

private theorem box12112_26_gram454_run : box12112_26_gram453_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram453_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram453_left

private def box12112_26_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram453_left 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram454_left : Option (Grid 12) := box12112_26_gram454_leftRows.map Grid.ofRows
private theorem box12112_26_gram454_left_eq : splitChild? row12112Orientation.signs box12112_26_gram453_left 0 0 2 8 (-84273847033509) false = box12112_26_gram454_left := by decide +kernel

private def box12112_26_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram453_left 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram454_right : Option (Grid 12) := box12112_26_gram454_rightRows.map Grid.ofRows
private theorem box12112_26_gram454_right_eq : splitChild? row12112Orientation.signs box12112_26_gram453_left 0 0 2 8 (-84273847033509) true = box12112_26_gram454_right := by decide +kernel

private def box12112_26_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram454_left.bind (run row12112Orientation.signs 12 0x864242818431432143104210408184919182928686328132))).map Grid.toRows)
private def box12112_26_gram455_run0 : Option (Grid 12) := box12112_26_gram455_run0Rows.map Grid.ofRows
private theorem box12112_26_gram455_run0_eq : (box12112_26_gram454_left.bind (run row12112Orientation.signs 12 0x864242818431432143104210408184919182928686328132)) = box12112_26_gram455_run0 := by decide +kernel

private theorem box12112_26_gram455_run : box12112_26_gram454_left.bind (run row12112Orientation.signs 12 0x864242818431432143104210408184919182928686328132) = box12112_26_gram455_run0 :=
  box12112_26_gram455_run0_eq

def box12112_26_gram455 : Tree 12 := .close 12 0x864242818431432143104210408184919182928686328132
private theorem box12112_26_gram455_checked : box12112_26_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram454_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram455_run (by decide +kernel)

private def box12112_26_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram454_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_26_gram456_run0 : Option (Grid 12) := box12112_26_gram456_run0Rows.map Grid.ofRows
private theorem box12112_26_gram456_run0_eq : (box12112_26_gram454_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_26_gram456_run0 := by decide +kernel

private theorem box12112_26_gram456_run : box12112_26_gram454_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_26_gram456_run0 :=
  box12112_26_gram456_run0_eq

def box12112_26_gram456 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_26_gram456_checked : box12112_26_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram454_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram456_run (by decide +kernel)

def box12112_26_gram454 : Tree 12 := .split 0 0x0 2 8 (-84273847033509) box12112_26_gram455 box12112_26_gram456
private theorem box12112_26_gram454_checked : box12112_26_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram453_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram454_run box12112_26_gram454_left_eq box12112_26_gram454_right_eq box12112_26_gram455_checked box12112_26_gram456_checked

private theorem box12112_26_gram457_run : box12112_26_gram453_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram453_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram453_right

private def box12112_26_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram453_right 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram457_left : Option (Grid 12) := box12112_26_gram457_leftRows.map Grid.ofRows
private theorem box12112_26_gram457_left_eq : splitChild? row12112Orientation.signs box12112_26_gram453_right 0 0 2 8 (-84273847033509) false = box12112_26_gram457_left := by decide +kernel

private def box12112_26_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram453_right 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram457_right : Option (Grid 12) := box12112_26_gram457_rightRows.map Grid.ofRows
private theorem box12112_26_gram457_right_eq : splitChild? row12112Orientation.signs box12112_26_gram453_right 0 0 2 8 (-84273847033509) true = box12112_26_gram457_right := by decide +kernel

private theorem box12112_26_gram458_run : box12112_26_gram457_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram457_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram457_left

private def box12112_26_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram457_left 0 0 2 3 (67380153336372) false).map Grid.toRows)
private def box12112_26_gram458_left : Option (Grid 12) := box12112_26_gram458_leftRows.map Grid.ofRows
private theorem box12112_26_gram458_left_eq : splitChild? row12112Orientation.signs box12112_26_gram457_left 0 0 2 3 (67380153336372) false = box12112_26_gram458_left := by decide +kernel

private def box12112_26_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram457_left 0 0 2 3 (67380153336372) true).map Grid.toRows)
private def box12112_26_gram458_right : Option (Grid 12) := box12112_26_gram458_rightRows.map Grid.ofRows
private theorem box12112_26_gram458_right_eq : splitChild? row12112Orientation.signs box12112_26_gram457_left 0 0 2 3 (67380153336372) true = box12112_26_gram458_right := by decide +kernel

private def box12112_26_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram458_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130))).map Grid.toRows)
private def box12112_26_gram459_run0 : Option (Grid 12) := box12112_26_gram459_run0Rows.map Grid.ofRows
private theorem box12112_26_gram459_run0_eq : (box12112_26_gram458_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130)) = box12112_26_gram459_run0 := by decide +kernel

private theorem box12112_26_gram459_run : box12112_26_gram458_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130) = box12112_26_gram459_run0 :=
  box12112_26_gram459_run0_eq

def box12112_26_gram459 : Tree 12 := .close 12 0x619491846483845343818461538291828632813261322130
private theorem box12112_26_gram459_checked : box12112_26_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram458_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram459_run (by decide +kernel)

private def box12112_26_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram458_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130))).map Grid.toRows)
private def box12112_26_gram460_run0 : Option (Grid 12) := box12112_26_gram460_run0Rows.map Grid.ofRows
private theorem box12112_26_gram460_run0_eq : (box12112_26_gram458_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130)) = box12112_26_gram460_run0 := by decide +kernel

private theorem box12112_26_gram460_run : box12112_26_gram458_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130) = box12112_26_gram460_run0 :=
  box12112_26_gram460_run0_eq

def box12112_26_gram460 : Tree 12 := .close 8 0x91849182846192868632813261322130
private theorem box12112_26_gram460_checked : box12112_26_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram458_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram460_run (by decide +kernel)

def box12112_26_gram458 : Tree 12 := .split 0 0x0 2 3 (67380153336372) box12112_26_gram459 box12112_26_gram460
private theorem box12112_26_gram458_checked : box12112_26_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram457_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram458_run box12112_26_gram458_left_eq box12112_26_gram458_right_eq box12112_26_gram459_checked box12112_26_gram460_checked

private def box12112_26_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram457_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_26_gram461_run0 : Option (Grid 12) := box12112_26_gram461_run0Rows.map Grid.ofRows
private theorem box12112_26_gram461_run0_eq : (box12112_26_gram457_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_26_gram461_run0 := by decide +kernel

private theorem box12112_26_gram461_run : box12112_26_gram457_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_26_gram461_run0 :=
  box12112_26_gram461_run0_eq

def box12112_26_gram461 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_26_gram461_checked : box12112_26_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram457_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram461_run (by decide +kernel)

def box12112_26_gram457 : Tree 12 := .split 0 0x0 2 8 (-84273847033509) box12112_26_gram458 box12112_26_gram461
private theorem box12112_26_gram457_checked : box12112_26_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram453_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram457_run box12112_26_gram457_left_eq box12112_26_gram457_right_eq box12112_26_gram458_checked box12112_26_gram461_checked

def box12112_26_gram453 : Tree 12 := .split 2 0x42102130 3 6 (-38851725637556) box12112_26_gram454 box12112_26_gram457
private theorem box12112_26_gram453_checked : box12112_26_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram452_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram453_run box12112_26_gram453_left_eq box12112_26_gram453_right_eq box12112_26_gram454_checked box12112_26_gram457_checked

private def box12112_26_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram452_right.bind (run row12112Orientation.signs 11 0x81737132513270325120421072835063653260322130))).map Grid.toRows)
private def box12112_26_gram462_run0 : Option (Grid 12) := box12112_26_gram462_run0Rows.map Grid.ofRows
private theorem box12112_26_gram462_run0_eq : (box12112_26_gram452_right.bind (run row12112Orientation.signs 11 0x81737132513270325120421072835063653260322130)) = box12112_26_gram462_run0 := by decide +kernel

private theorem box12112_26_gram462_run : box12112_26_gram452_right.bind (run row12112Orientation.signs 11 0x81737132513270325120421072835063653260322130) = box12112_26_gram462_run0 :=
  box12112_26_gram462_run0_eq

private def box12112_26_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram462_run0 0 0 3 6 (-38851725637556) false).map Grid.toRows)
private def box12112_26_gram462_left : Option (Grid 12) := box12112_26_gram462_leftRows.map Grid.ofRows
private theorem box12112_26_gram462_left_eq : splitChild? row12112Orientation.signs box12112_26_gram462_run0 0 0 3 6 (-38851725637556) false = box12112_26_gram462_left := by decide +kernel

private def box12112_26_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram462_run0 0 0 3 6 (-38851725637556) true).map Grid.toRows)
private def box12112_26_gram462_right : Option (Grid 12) := box12112_26_gram462_rightRows.map Grid.ofRows
private theorem box12112_26_gram462_right_eq : splitChild? row12112Orientation.signs box12112_26_gram462_run0 0 0 3 6 (-38851725637556) true = box12112_26_gram462_right := by decide +kernel

private def box12112_26_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram462_left.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_26_gram463_run0 : Option (Grid 12) := box12112_26_gram463_run0Rows.map Grid.ofRows
private theorem box12112_26_gram463_run0_eq : (box12112_26_gram462_left.bind (run row12112Orientation.signs 1 0x6130)) = box12112_26_gram463_run0 := by decide +kernel

private theorem box12112_26_gram463_run : box12112_26_gram462_left.bind (run row12112Orientation.signs 1 0x6130) = box12112_26_gram463_run0 :=
  box12112_26_gram463_run0_eq

private def box12112_26_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram463_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram463_left : Option (Grid 12) := box12112_26_gram463_leftRows.map Grid.ofRows
private theorem box12112_26_gram463_left_eq : splitChild? row12112Orientation.signs box12112_26_gram463_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram463_left := by decide +kernel

private def box12112_26_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram463_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram463_right : Option (Grid 12) := box12112_26_gram463_rightRows.map Grid.ofRows
private theorem box12112_26_gram463_right_eq : splitChild? row12112Orientation.signs box12112_26_gram463_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram463_right := by decide +kernel

private def box12112_26_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram463_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132))).map Grid.toRows)
private def box12112_26_gram464_run0 : Option (Grid 12) := box12112_26_gram464_run0Rows.map Grid.ofRows
private theorem box12112_26_gram464_run0_eq : (box12112_26_gram463_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132)) = box12112_26_gram464_run0 := by decide +kernel

private theorem box12112_26_gram464_run : box12112_26_gram463_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132) = box12112_26_gram464_run0 :=
  box12112_26_gram464_run0_eq

def box12112_26_gram464 : Tree 12 := .close 13 0x6321619881968692918292716198928672837183918286328132
private theorem box12112_26_gram464_checked : box12112_26_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram463_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram464_run (by decide +kernel)

private def box12112_26_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram463_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_26_gram465_run0 : Option (Grid 12) := box12112_26_gram465_run0Rows.map Grid.ofRows
private theorem box12112_26_gram465_run0_eq : (box12112_26_gram463_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_26_gram465_run0 := by decide +kernel

private theorem box12112_26_gram465_run : box12112_26_gram463_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_26_gram465_run0 :=
  box12112_26_gram465_run0_eq

def box12112_26_gram465 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_26_gram465_checked : box12112_26_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram463_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram465_run (by decide +kernel)

def box12112_26_gram463 : Tree 12 := .split 1 0x6130 2 8 (-84273847033509) box12112_26_gram464 box12112_26_gram465
private theorem box12112_26_gram463_checked : box12112_26_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram462_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram463_run box12112_26_gram463_left_eq box12112_26_gram463_right_eq box12112_26_gram464_checked box12112_26_gram465_checked

private def box12112_26_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram462_right.bind (run row12112Orientation.signs 4 0x9271867361326032))).map Grid.toRows)
private def box12112_26_gram466_run0 : Option (Grid 12) := box12112_26_gram466_run0Rows.map Grid.ofRows
private theorem box12112_26_gram466_run0_eq : (box12112_26_gram462_right.bind (run row12112Orientation.signs 4 0x9271867361326032)) = box12112_26_gram466_run0 := by decide +kernel

private theorem box12112_26_gram466_run : box12112_26_gram462_right.bind (run row12112Orientation.signs 4 0x9271867361326032) = box12112_26_gram466_run0 :=
  box12112_26_gram466_run0_eq

private def box12112_26_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram466_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram466_left : Option (Grid 12) := box12112_26_gram466_leftRows.map Grid.ofRows
private theorem box12112_26_gram466_left_eq : splitChild? row12112Orientation.signs box12112_26_gram466_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram466_left := by decide +kernel

private def box12112_26_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram466_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram466_right : Option (Grid 12) := box12112_26_gram466_rightRows.map Grid.ofRows
private theorem box12112_26_gram466_right_eq : splitChild? row12112Orientation.signs box12112_26_gram466_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram466_right := by decide +kernel

private def box12112_26_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram466_left.bind (run row12112Orientation.signs 32 0x438284624362845264814281425143218690648061985496908665829562849143919271907186909182908293629062703292719071902192867283718391825182863281328032))).map Grid.toRows)
private def box12112_26_gram467_run0 : Option (Grid 12) := box12112_26_gram467_run0Rows.map Grid.ofRows
private theorem box12112_26_gram467_run0_eq : (box12112_26_gram466_left.bind (run row12112Orientation.signs 32 0x438284624362845264814281425143218690648061985496908665829562849143919271907186909182908293629062703292719071902192867283718391825182863281328032)) = box12112_26_gram467_run0 := by decide +kernel

private def box12112_26_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram467_run0.bind (run row12112Orientation.signs 4 0x4382846243628452))).map Grid.toRows)
private def box12112_26_gram467_run32 : Option (Grid 12) := box12112_26_gram467_run32Rows.map Grid.ofRows
private theorem box12112_26_gram467_run32_eq : (box12112_26_gram467_run0.bind (run row12112Orientation.signs 4 0x4382846243628452)) = box12112_26_gram467_run32 := by decide +kernel

private theorem box12112_26_gram467_run : box12112_26_gram466_left.bind (run row12112Orientation.signs 36 0x438284624362845264814281425143218690648061985496908665829562849143919271907186909182908293629062703292719071902192867283718391825182863281328032) = box12112_26_gram467_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x438284624362845264814281425143218690648061985496908665829562849143919271907186909182908293629062703292719071902192867283718391825182863281328032 box12112_26_gram467_run0_eq (box12112_26_gram467_run32_eq)

def box12112_26_gram467 : Tree 12 := .close 36 0x438284624362845264814281425143218690648061985496908665829562849143919271907186909182908293629062703292719071902192867283718391825182863281328032
private theorem box12112_26_gram467_checked : box12112_26_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram466_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram467_run (by decide +kernel)

private def box12112_26_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram466_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_26_gram468_run0 : Option (Grid 12) := box12112_26_gram468_run0Rows.map Grid.ofRows
private theorem box12112_26_gram468_run0_eq : (box12112_26_gram466_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_26_gram468_run0 := by decide +kernel

private theorem box12112_26_gram468_run : box12112_26_gram466_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_26_gram468_run0 :=
  box12112_26_gram468_run0_eq

def box12112_26_gram468 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_26_gram468_checked : box12112_26_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram466_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram468_run (by decide +kernel)

def box12112_26_gram466 : Tree 12 := .split 4 0x9271867361326032 2 8 (-84273847033509) box12112_26_gram467 box12112_26_gram468
private theorem box12112_26_gram466_checked : box12112_26_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram462_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram466_run box12112_26_gram466_left_eq box12112_26_gram466_right_eq box12112_26_gram467_checked box12112_26_gram468_checked

def box12112_26_gram462 : Tree 12 := .split 11 0x81737132513270325120421072835063653260322130 3 6 (-38851725637556) box12112_26_gram463 box12112_26_gram466
private theorem box12112_26_gram462_checked : box12112_26_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram452_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram462_run box12112_26_gram462_left_eq box12112_26_gram462_right_eq box12112_26_gram463_checked box12112_26_gram466_checked

def box12112_26_gram452 : Tree 12 := .split 1 0x4285 2 3 (75319725583181) box12112_26_gram453 box12112_26_gram462
private theorem box12112_26_gram452_checked : box12112_26_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram438_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram452_run box12112_26_gram452_left_eq box12112_26_gram452_right_eq box12112_26_gram453_checked box12112_26_gram462_checked

def box12112_26_gram438 : Tree 12 := .split 4 0x6130867372636032 2 8 (-95592158019745) box12112_26_gram439 box12112_26_gram452
private theorem box12112_26_gram438_checked : box12112_26_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram420_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram438_run box12112_26_gram438_left_eq box12112_26_gram438_right_eq box12112_26_gram439_checked box12112_26_gram452_checked

def box12112_26_gram420 : Tree 12 := .split 0 0x0 3 6 (-50643487233730) box12112_26_gram421 box12112_26_gram438
theorem box12112_26_gram420_checked : box12112_26_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram384_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram420_run box12112_26_gram420_left_eq box12112_26_gram420_right_eq box12112_26_gram421_checked box12112_26_gram438_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
