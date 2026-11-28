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
private def box12112_13_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram400_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
private def box12112_13_gram424_run0 : Option (Grid 12) := box12112_13_gram424_run0Rows.map Grid.ofRows
private theorem box12112_13_gram424_run0_eq : (box12112_13_gram400_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_13_gram424_run0 := by decide +kernel

private theorem box12112_13_gram424_run : box12112_13_gram400_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_13_gram424_run0 :=
  box12112_13_gram424_run0_eq

private def box12112_13_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram424_run0 0 0 3 6 (38655760805523) false).map Grid.toRows)
private def box12112_13_gram424_left : Option (Grid 12) := box12112_13_gram424_leftRows.map Grid.ofRows
private theorem box12112_13_gram424_left_eq : splitChild? row12112Orientation.signs box12112_13_gram424_run0 0 0 3 6 (38655760805523) false = box12112_13_gram424_left := by decide +kernel

private def box12112_13_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram424_run0 0 0 3 6 (38655760805523) true).map Grid.toRows)
private def box12112_13_gram424_right : Option (Grid 12) := box12112_13_gram424_rightRows.map Grid.ofRows
private theorem box12112_13_gram424_right_eq : splitChild? row12112Orientation.signs box12112_13_gram424_run0 0 0 3 6 (38655760805523) true = box12112_13_gram424_right := by decide +kernel

private theorem box12112_13_gram425_run : box12112_13_gram424_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram424_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram424_left

private def box12112_13_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram424_left 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram425_left : Option (Grid 12) := box12112_13_gram425_leftRows.map Grid.ofRows
private theorem box12112_13_gram425_left_eq : splitChild? row12112Orientation.signs box12112_13_gram424_left 0 0 2 8 (-136710626180801) false = box12112_13_gram425_left := by decide +kernel

private def box12112_13_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram424_left 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram425_right : Option (Grid 12) := box12112_13_gram425_rightRows.map Grid.ofRows
private theorem box12112_13_gram425_right_eq : splitChild? row12112Orientation.signs box12112_13_gram424_left 0 0 2 8 (-136710626180801) true = box12112_13_gram425_right := by decide +kernel

private def box12112_13_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram425_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_13_gram426_run0 : Option (Grid 12) := box12112_13_gram426_run0Rows.map Grid.ofRows
private theorem box12112_13_gram426_run0_eq : (box12112_13_gram425_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_13_gram426_run0 := by decide +kernel

private theorem box12112_13_gram426_run : box12112_13_gram425_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_13_gram426_run0 :=
  box12112_13_gram426_run0_eq

private def box12112_13_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram426_run0 0 0 2 3 (63417132814232) false).map Grid.toRows)
private def box12112_13_gram426_left : Option (Grid 12) := box12112_13_gram426_leftRows.map Grid.ofRows
private theorem box12112_13_gram426_left_eq : splitChild? row12112Orientation.signs box12112_13_gram426_run0 0 0 2 3 (63417132814232) false = box12112_13_gram426_left := by decide +kernel

private def box12112_13_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram426_run0 0 0 2 3 (63417132814232) true).map Grid.toRows)
private def box12112_13_gram426_right : Option (Grid 12) := box12112_13_gram426_rightRows.map Grid.ofRows
private theorem box12112_13_gram426_right_eq : splitChild? row12112Orientation.signs box12112_13_gram426_run0 0 0 2 3 (63417132814232) true = box12112_13_gram426_right := by decide +kernel

private def box12112_13_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram426_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372b172a1527132a2b1b1a5b563b263b372b172b263b3727285b263b37275217285a194728391837183b2639362b162815275326532813261325132927175212130))).map Grid.toRows)
private def box12112_13_gram427_run0 : Option (Grid 12) := box12112_13_gram427_run0Rows.map Grid.ofRows
private theorem box12112_13_gram427_run0_eq : (box12112_13_gram426_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372b172a1527132a2b1b1a5b563b263b372b172b263b3727285b263b37275217285a194728391837183b2639362b162815275326532813261325132927175212130)) = box12112_13_gram427_run0 := by decide +kernel

private def box12112_13_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram427_run0.bind (run row12112Orientation.signs 4 0x51bab1a5b563b372))).map Grid.toRows)
private def box12112_13_gram427_run32 : Option (Grid 12) := box12112_13_gram427_run32Rows.map Grid.ofRows
private theorem box12112_13_gram427_run32_eq : (box12112_13_gram427_run0.bind (run row12112Orientation.signs 4 0x51bab1a5b563b372)) = box12112_13_gram427_run32 := by decide +kernel

private theorem box12112_13_gram427_run : box12112_13_gram426_left.bind (run row12112Orientation.signs 36 0x51bab1a5b563b372b172a1527132a2b1b1a5b563b263b372b172b263b3727285b263b37275217285a194728391837183b2639362b162815275326532813261325132927175212130) = box12112_13_gram427_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51bab1a5b563b372b172a1527132a2b1b1a5b563b263b372b172b263b3727285b263b37275217285a194728391837183b2639362b162815275326532813261325132927175212130 box12112_13_gram427_run0_eq (box12112_13_gram427_run32_eq)

def box12112_13_gram427 : Tree 12 := .close 36 0x51bab1a5b563b372b172a1527132a2b1b1a5b563b263b372b172b263b3727285b263b37275217285a194728391837183b2639362b162815275326532813261325132927175212130
private theorem box12112_13_gram427_checked : box12112_13_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram426_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram427_run (by decide +kernel)

private def box12112_13_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram426_right.bind (run row12112Orientation.signs 20 0x80968692927190718231903170217285728391837183936281528632813251326032927175212130))).map Grid.toRows)
private def box12112_13_gram428_run0 : Option (Grid 12) := box12112_13_gram428_run0Rows.map Grid.ofRows
private theorem box12112_13_gram428_run0_eq : (box12112_13_gram426_right.bind (run row12112Orientation.signs 20 0x80968692927190718231903170217285728391837183936281528632813251326032927175212130)) = box12112_13_gram428_run0 := by decide +kernel

private theorem box12112_13_gram428_run : box12112_13_gram426_right.bind (run row12112Orientation.signs 20 0x80968692927190718231903170217285728391837183936281528632813251326032927175212130) = box12112_13_gram428_run0 :=
  box12112_13_gram428_run0_eq

def box12112_13_gram428 : Tree 12 := .close 20 0x80968692927190718231903170217285728391837183936281528632813251326032927175212130
private theorem box12112_13_gram428_checked : box12112_13_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram426_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram428_run (by decide +kernel)

def box12112_13_gram426 : Tree 12 := .split 3 0x728575217283 2 3 (63417132814232) box12112_13_gram427 box12112_13_gram428
private theorem box12112_13_gram426_checked : box12112_13_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram425_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram426_run box12112_13_gram426_left_eq box12112_13_gram426_right_eq box12112_13_gram427_checked box12112_13_gram428_checked

private theorem box12112_13_gram429_run : box12112_13_gram425_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram425_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram425_right

private def box12112_13_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram425_right 0 0 2 3 (63417132814232) false).map Grid.toRows)
private def box12112_13_gram429_left : Option (Grid 12) := box12112_13_gram429_leftRows.map Grid.ofRows
private theorem box12112_13_gram429_left_eq : splitChild? row12112Orientation.signs box12112_13_gram425_right 0 0 2 3 (63417132814232) false = box12112_13_gram429_left := by decide +kernel

private def box12112_13_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram425_right 0 0 2 3 (63417132814232) true).map Grid.toRows)
private def box12112_13_gram429_right : Option (Grid 12) := box12112_13_gram429_rightRows.map Grid.ofRows
private theorem box12112_13_gram429_right_eq : splitChild? row12112Orientation.signs box12112_13_gram425_right 0 0 2 3 (63417132814232) true = box12112_13_gram429_right := by decide +kernel

private def box12112_13_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram429_left.bind (run row12112Orientation.signs 5 0x7283b162813251322130))).map Grid.toRows)
private def box12112_13_gram430_run0 : Option (Grid 12) := box12112_13_gram430_run0Rows.map Grid.ofRows
private theorem box12112_13_gram430_run0_eq : (box12112_13_gram429_left.bind (run row12112Orientation.signs 5 0x7283b162813251322130)) = box12112_13_gram430_run0 := by decide +kernel

private theorem box12112_13_gram430_run : box12112_13_gram429_left.bind (run row12112Orientation.signs 5 0x7283b162813251322130) = box12112_13_gram430_run0 :=
  box12112_13_gram430_run0_eq

private def box12112_13_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram430_run0 0 0 3 6 (26675891256843) false).map Grid.toRows)
private def box12112_13_gram430_left : Option (Grid 12) := box12112_13_gram430_leftRows.map Grid.ofRows
private theorem box12112_13_gram430_left_eq : splitChild? row12112Orientation.signs box12112_13_gram430_run0 0 0 3 6 (26675891256843) false = box12112_13_gram430_left := by decide +kernel

private def box12112_13_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram430_run0 0 0 3 6 (26675891256843) true).map Grid.toRows)
private def box12112_13_gram430_right : Option (Grid 12) := box12112_13_gram430_rightRows.map Grid.ofRows
private theorem box12112_13_gram430_right_eq : splitChild? row12112Orientation.signs box12112_13_gram430_run0 0 0 3 6 (26675891256843) true = box12112_13_gram430_right := by decide +kernel

private def box12112_13_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram430_left.bind (run row12112Orientation.signs 8 0x918393629271728575637683b2636532))).map Grid.toRows)
private def box12112_13_gram431_run0 : Option (Grid 12) := box12112_13_gram431_run0Rows.map Grid.ofRows
private theorem box12112_13_gram431_run0_eq : (box12112_13_gram430_left.bind (run row12112Orientation.signs 8 0x918393629271728575637683b2636532)) = box12112_13_gram431_run0 := by decide +kernel

private theorem box12112_13_gram431_run : box12112_13_gram430_left.bind (run row12112Orientation.signs 8 0x918393629271728575637683b2636532) = box12112_13_gram431_run0 :=
  box12112_13_gram431_run0_eq

private def box12112_13_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram431_run0 0 0 2 8 (-125100074796427) false).map Grid.toRows)
private def box12112_13_gram431_left : Option (Grid 12) := box12112_13_gram431_leftRows.map Grid.ofRows
private theorem box12112_13_gram431_left_eq : splitChild? row12112Orientation.signs box12112_13_gram431_run0 0 0 2 8 (-125100074796427) false = box12112_13_gram431_left := by decide +kernel

private def box12112_13_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram431_run0 0 0 2 8 (-125100074796427) true).map Grid.toRows)
private def box12112_13_gram431_right : Option (Grid 12) := box12112_13_gram431_rightRows.map Grid.ofRows
private theorem box12112_13_gram431_right_eq : splitChild? row12112Orientation.signs box12112_13_gram431_run0 0 0 2 8 (-125100074796427) true = box12112_13_gram431_right := by decide +kernel

private def box12112_13_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram431_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1949183b563b263b3729362713292717283b263b3727285753272838132))).map Grid.toRows)
private def box12112_13_gram432_run0 : Option (Grid 12) := box12112_13_gram432_run0Rows.map Grid.ofRows
private theorem box12112_13_gram432_run0_eq : (box12112_13_gram431_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1949183b563b263b3729362713292717283b263b3727285753272838132)) = box12112_13_gram432_run0 := by decide +kernel

private theorem box12112_13_gram432_run : box12112_13_gram431_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1949183b563b263b3729362713292717283b263b3727285753272838132) = box12112_13_gram432_run0 :=
  box12112_13_gram432_run0_eq

def box12112_13_gram432 : Tree 12 := .close 17 0x21b7b1a5a1949183b563b263b3729362713292717283b263b3727285753272838132
private theorem box12112_13_gram432_checked : box12112_13_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram431_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram432_run (by decide +kernel)

private def box12112_13_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram431_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b372653271325132a19472835382))).map Grid.toRows)
private def box12112_13_gram433_run0 : Option (Grid 12) := box12112_13_gram433_run0Rows.map Grid.ofRows
private theorem box12112_13_gram433_run0_eq : (box12112_13_gram431_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b372653271325132a19472835382)) = box12112_13_gram433_run0 := by decide +kernel

private theorem box12112_13_gram433_run : box12112_13_gram431_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b372653271325132a19472835382) = box12112_13_gram433_run0 :=
  box12112_13_gram433_run0_eq

def box12112_13_gram433 : Tree 12 := .close 11 0x21b7b1a5b563b263b372653271325132a19472835382
private theorem box12112_13_gram433_checked : box12112_13_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram431_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram433_run (by decide +kernel)

def box12112_13_gram431 : Tree 12 := .split 8 0x918393629271728575637683b2636532 2 8 (-125100074796427) box12112_13_gram432 box12112_13_gram433
private theorem box12112_13_gram431_checked : box12112_13_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram430_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram431_run box12112_13_gram431_left_eq box12112_13_gram431_right_eq box12112_13_gram432_checked box12112_13_gram433_checked

private def box12112_13_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram430_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936292719163b3729362927172857563b26376838163865265326132))).map Grid.toRows)
private def box12112_13_gram434_run0 : Option (Grid 12) := box12112_13_gram434_run0Rows.map Grid.ofRows
private theorem box12112_13_gram434_run0_eq : (box12112_13_gram430_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936292719163b3729362927172857563b26376838163865265326132)) = box12112_13_gram434_run0 := by decide +kernel

private theorem box12112_13_gram434_run : box12112_13_gram430_right.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936292719163b3729362927172857563b26376838163865265326132) = box12112_13_gram434_run0 :=
  box12112_13_gram434_run0_eq

private def box12112_13_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram434_run0 0 0 2 8 (-125100074796427) false).map Grid.toRows)
private def box12112_13_gram434_left : Option (Grid 12) := box12112_13_gram434_leftRows.map Grid.ofRows
private theorem box12112_13_gram434_left_eq : splitChild? row12112Orientation.signs box12112_13_gram434_run0 0 0 2 8 (-125100074796427) false = box12112_13_gram434_left := by decide +kernel

private def box12112_13_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram434_run0 0 0 2 8 (-125100074796427) true).map Grid.toRows)
private def box12112_13_gram434_right : Option (Grid 12) := box12112_13_gram434_rightRows.map Grid.ofRows
private theorem box12112_13_gram434_right_eq : splitChild? row12112Orientation.signs box12112_13_gram434_run0 0 0 2 8 (-125100074796427) true = box12112_13_gram434_right := by decide +kernel

private def box12112_13_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram434_left.bind (run row12112Orientation.signs 19 0xb196b1a5a194b9839183b873b563b37293629271b321b1a5a19472839183b563b372b1328132))).map Grid.toRows)
private def box12112_13_gram435_run0 : Option (Grid 12) := box12112_13_gram435_run0Rows.map Grid.ofRows
private theorem box12112_13_gram435_run0_eq : (box12112_13_gram434_left.bind (run row12112Orientation.signs 19 0xb196b1a5a194b9839183b873b563b37293629271b321b1a5a19472839183b563b372b1328132)) = box12112_13_gram435_run0 := by decide +kernel

private theorem box12112_13_gram435_run : box12112_13_gram434_left.bind (run row12112Orientation.signs 19 0xb196b1a5a194b9839183b873b563b37293629271b321b1a5a19472839183b563b372b1328132) = box12112_13_gram435_run0 :=
  box12112_13_gram435_run0_eq

def box12112_13_gram435 : Tree 12 := .close 19 0xb196b1a5a194b9839183b873b563b37293629271b321b1a5a19472839183b563b372b1328132
private theorem box12112_13_gram435_checked : box12112_13_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram434_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram435_run (by decide +kernel)

private def box12112_13_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram434_right.bind (run row12112Orientation.signs 11 0x312021b7b1a5a19472837183b5635382918251828132))).map Grid.toRows)
private def box12112_13_gram436_run0 : Option (Grid 12) := box12112_13_gram436_run0Rows.map Grid.ofRows
private theorem box12112_13_gram436_run0_eq : (box12112_13_gram434_right.bind (run row12112Orientation.signs 11 0x312021b7b1a5a19472837183b5635382918251828132)) = box12112_13_gram436_run0 := by decide +kernel

private theorem box12112_13_gram436_run : box12112_13_gram434_right.bind (run row12112Orientation.signs 11 0x312021b7b1a5a19472837183b5635382918251828132) = box12112_13_gram436_run0 :=
  box12112_13_gram436_run0_eq

def box12112_13_gram436 : Tree 12 := .close 11 0x312021b7b1a5a19472837183b5635382918251828132
private theorem box12112_13_gram436_checked : box12112_13_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram434_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram436_run (by decide +kernel)

def box12112_13_gram434 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936292719163b3729362927172857563b26376838163865265326132 2 8 (-125100074796427) box12112_13_gram435 box12112_13_gram436
private theorem box12112_13_gram434_checked : box12112_13_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram430_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram434_run box12112_13_gram434_left_eq box12112_13_gram434_right_eq box12112_13_gram435_checked box12112_13_gram436_checked

def box12112_13_gram430 : Tree 12 := .split 5 0x7283b162813251322130 3 6 (26675891256843) box12112_13_gram431 box12112_13_gram434
private theorem box12112_13_gram430_checked : box12112_13_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram429_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram430_run box12112_13_gram430_left_eq box12112_13_gram430_right_eq box12112_13_gram431_checked box12112_13_gram434_checked

private def box12112_13_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram429_right.bind (run row12112Orientation.signs 13 0x9271728575217285752172834253b16286528132613251322130))).map Grid.toRows)
private def box12112_13_gram437_run0 : Option (Grid 12) := box12112_13_gram437_run0Rows.map Grid.ofRows
private theorem box12112_13_gram437_run0_eq : (box12112_13_gram429_right.bind (run row12112Orientation.signs 13 0x9271728575217285752172834253b16286528132613251322130)) = box12112_13_gram437_run0 := by decide +kernel

private theorem box12112_13_gram437_run : box12112_13_gram429_right.bind (run row12112Orientation.signs 13 0x9271728575217285752172834253b16286528132613251322130) = box12112_13_gram437_run0 :=
  box12112_13_gram437_run0_eq

private def box12112_13_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram437_run0 0 0 3 6 (26675891256843) false).map Grid.toRows)
private def box12112_13_gram437_left : Option (Grid 12) := box12112_13_gram437_leftRows.map Grid.ofRows
private theorem box12112_13_gram437_left_eq : splitChild? row12112Orientation.signs box12112_13_gram437_run0 0 0 3 6 (26675891256843) false = box12112_13_gram437_left := by decide +kernel

private def box12112_13_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram437_run0 0 0 3 6 (26675891256843) true).map Grid.toRows)
private def box12112_13_gram437_right : Option (Grid 12) := box12112_13_gram437_rightRows.map Grid.ofRows
private theorem box12112_13_gram437_right_eq : splitChild? row12112Orientation.signs box12112_13_gram437_run0 0 0 3 6 (26675891256843) true = box12112_13_gram437_right := by decide +kernel

private def box12112_13_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram437_left.bind (run row12112Orientation.signs 9 0x90717063a194768391839362906286326032))).map Grid.toRows)
private def box12112_13_gram438_run0 : Option (Grid 12) := box12112_13_gram438_run0Rows.map Grid.ofRows
private theorem box12112_13_gram438_run0_eq : (box12112_13_gram437_left.bind (run row12112Orientation.signs 9 0x90717063a194768391839362906286326032)) = box12112_13_gram438_run0 := by decide +kernel

private theorem box12112_13_gram438_run : box12112_13_gram437_left.bind (run row12112Orientation.signs 9 0x90717063a194768391839362906286326032) = box12112_13_gram438_run0 :=
  box12112_13_gram438_run0_eq

private def box12112_13_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram438_run0 0 0 2 8 (-125100074796427) false).map Grid.toRows)
private def box12112_13_gram438_left : Option (Grid 12) := box12112_13_gram438_leftRows.map Grid.ofRows
private theorem box12112_13_gram438_left_eq : splitChild? row12112Orientation.signs box12112_13_gram438_run0 0 0 2 8 (-125100074796427) false = box12112_13_gram438_left := by decide +kernel

private def box12112_13_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram438_run0 0 0 2 8 (-125100074796427) true).map Grid.toRows)
private def box12112_13_gram438_right : Option (Grid 12) := box12112_13_gram438_rightRows.map Grid.ofRows
private theorem box12112_13_gram438_right_eq : splitChild? row12112Orientation.signs box12112_13_gram438_run0 0 0 2 8 (-125100074796427) true = box12112_13_gram438_right := by decide +kernel

private def box12112_13_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram438_left.bind (run row12112Orientation.signs 22 0x6194648384914391869090868193918380638692936290629271907192867283918371838152863281328690))).map Grid.toRows)
private def box12112_13_gram439_run0 : Option (Grid 12) := box12112_13_gram439_run0Rows.map Grid.ofRows
private theorem box12112_13_gram439_run0_eq : (box12112_13_gram438_left.bind (run row12112Orientation.signs 22 0x6194648384914391869090868193918380638692936290629271907192867283918371838152863281328690)) = box12112_13_gram439_run0 := by decide +kernel

private theorem box12112_13_gram439_run : box12112_13_gram438_left.bind (run row12112Orientation.signs 22 0x6194648384914391869090868193918380638692936290629271907192867283918371838152863281328690) = box12112_13_gram439_run0 :=
  box12112_13_gram439_run0_eq

def box12112_13_gram439 : Tree 12 := .close 22 0x6194648384914391869090868193918380638692936290629271907192867283918371838152863281328690
private theorem box12112_13_gram439_checked : box12112_13_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram438_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram439_run (by decide +kernel)

private def box12112_13_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram438_right.bind (run row12112Orientation.signs 23 0xb263b3727683b263b372b263b3728690b2638063b372b263b372b263b3728690b263b372b263b3727285b2638152))).map Grid.toRows)
private def box12112_13_gram440_run0 : Option (Grid 12) := box12112_13_gram440_run0Rows.map Grid.ofRows
private theorem box12112_13_gram440_run0_eq : (box12112_13_gram438_right.bind (run row12112Orientation.signs 23 0xb263b3727683b263b372b263b3728690b2638063b372b263b372b263b3728690b263b372b263b3727285b2638152)) = box12112_13_gram440_run0 := by decide +kernel

private theorem box12112_13_gram440_run : box12112_13_gram438_right.bind (run row12112Orientation.signs 23 0xb263b3727683b263b372b263b3728690b2638063b372b263b372b263b3728690b263b372b263b3727285b2638152) = box12112_13_gram440_run0 :=
  box12112_13_gram440_run0_eq

private def box12112_13_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram440_run0 0 0 2 3 (70552469560427) false).map Grid.toRows)
private def box12112_13_gram440_left : Option (Grid 12) := box12112_13_gram440_leftRows.map Grid.ofRows
private theorem box12112_13_gram440_left_eq : splitChild? row12112Orientation.signs box12112_13_gram440_run0 0 0 2 3 (70552469560427) false = box12112_13_gram440_left := by decide +kernel

private def box12112_13_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram440_run0 0 0 2 3 (70552469560427) true).map Grid.toRows)
private def box12112_13_gram440_right : Option (Grid 12) := box12112_13_gram440_rightRows.map Grid.ofRows
private theorem box12112_13_gram440_right_eq : splitChild? row12112Orientation.signs box12112_13_gram440_run0 0 0 2 3 (70552469560427) true = box12112_13_gram440_right := by decide +kernel

private def box12112_13_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram440_left.bind (run row12112Orientation.signs 15 0x71b6b1a576837183b56353825182b372b172863265328132713261322130))).map Grid.toRows)
private def box12112_13_gram441_run0 : Option (Grid 12) := box12112_13_gram441_run0Rows.map Grid.ofRows
private theorem box12112_13_gram441_run0_eq : (box12112_13_gram440_left.bind (run row12112Orientation.signs 15 0x71b6b1a576837183b56353825182b372b172863265328132713261322130)) = box12112_13_gram441_run0 := by decide +kernel

private theorem box12112_13_gram441_run : box12112_13_gram440_left.bind (run row12112Orientation.signs 15 0x71b6b1a576837183b56353825182b372b172863265328132713261322130) = box12112_13_gram441_run0 :=
  box12112_13_gram441_run0_eq

def box12112_13_gram441 : Tree 12 := .close 15 0x71b6b1a576837183b56353825182b372b172863265328132713261322130
private theorem box12112_13_gram441_checked : box12112_13_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram440_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram441_run (by decide +kernel)

private def box12112_13_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram440_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b372653271325132728372635382))).map Grid.toRows)
private def box12112_13_gram442_run0 : Option (Grid 12) := box12112_13_gram442_run0Rows.map Grid.ofRows
private theorem box12112_13_gram442_run0_eq : (box12112_13_gram440_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b372653271325132728372635382)) = box12112_13_gram442_run0 := by decide +kernel

private theorem box12112_13_gram442_run : box12112_13_gram440_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b372653271325132728372635382) = box12112_13_gram442_run0 :=
  box12112_13_gram442_run0_eq

def box12112_13_gram442 : Tree 12 := .close 11 0x21b7b1a5b563b263b372653271325132728372635382
private theorem box12112_13_gram442_checked : box12112_13_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram440_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram442_run (by decide +kernel)

def box12112_13_gram440 : Tree 12 := .split 23 0xb263b3727683b263b372b263b3728690b2638063b372b263b372b263b3728690b263b372b263b3727285b2638152 2 3 (70552469560427) box12112_13_gram441 box12112_13_gram442
private theorem box12112_13_gram440_checked : box12112_13_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram438_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram440_run box12112_13_gram440_left_eq box12112_13_gram440_right_eq box12112_13_gram441_checked box12112_13_gram442_checked

def box12112_13_gram438 : Tree 12 := .split 9 0x90717063a194768391839362906286326032 2 8 (-125100074796427) box12112_13_gram439 box12112_13_gram440
private theorem box12112_13_gram438_checked : box12112_13_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram437_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram438_run box12112_13_gram438_left_eq box12112_13_gram438_right_eq box12112_13_gram439_checked box12112_13_gram440_checked

private def box12112_13_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram437_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b372936292719183b263936265326032))).map Grid.toRows)
private def box12112_13_gram443_run0 : Option (Grid 12) := box12112_13_gram443_run0Rows.map Grid.ofRows
private theorem box12112_13_gram443_run0_eq : (box12112_13_gram437_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b372936292719183b263936265326032)) = box12112_13_gram443_run0 := by decide +kernel

private theorem box12112_13_gram443_run : box12112_13_gram437_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b372936292719183b263936265326032) = box12112_13_gram443_run0 :=
  box12112_13_gram443_run0_eq

private def box12112_13_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram443_run0 0 0 2 8 (-125100074796427) false).map Grid.toRows)
private def box12112_13_gram443_left : Option (Grid 12) := box12112_13_gram443_leftRows.map Grid.ofRows
private theorem box12112_13_gram443_left_eq : splitChild? row12112Orientation.signs box12112_13_gram443_run0 0 0 2 8 (-125100074796427) false = box12112_13_gram443_left := by decide +kernel

private def box12112_13_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram443_run0 0 0 2 8 (-125100074796427) true).map Grid.toRows)
private def box12112_13_gram443_right : Option (Grid 12) := box12112_13_gram443_rightRows.map Grid.ofRows
private theorem box12112_13_gram443_right_eq : splitChild? row12112Orientation.signs box12112_13_gram443_run0 0 0 2 8 (-125100074796427) true = box12112_13_gram443_right := by decide +kernel

private def box12112_13_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram443_left.bind (run row12112Orientation.signs 32 0x4362643242b143514251b48054ba51bab1a5b873b563b263b063b372b172a152b432a2b143914031b321b1a57285b563b263b372b172936284914391927175217285a194728391837183b263b37281528132))).map Grid.toRows)
private def box12112_13_gram444_run0 : Option (Grid 12) := box12112_13_gram444_run0Rows.map Grid.ofRows
private theorem box12112_13_gram444_run0_eq : (box12112_13_gram443_left.bind (run row12112Orientation.signs 32 0x4362643242b143514251b48054ba51bab1a5b873b563b263b063b372b172a152b432a2b143914031b321b1a57285b563b263b372b172936284914391927175217285a194728391837183b263b37281528132)) = box12112_13_gram444_run0 := by decide +kernel

private def box12112_13_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram444_run0.bind (run row12112Orientation.signs 9 0x4362643242b143514251b48054ba51bab1a5))).map Grid.toRows)
private def box12112_13_gram444_run32 : Option (Grid 12) := box12112_13_gram444_run32Rows.map Grid.ofRows
private theorem box12112_13_gram444_run32_eq : (box12112_13_gram444_run0.bind (run row12112Orientation.signs 9 0x4362643242b143514251b48054ba51bab1a5)) = box12112_13_gram444_run32 := by decide +kernel

private theorem box12112_13_gram444_run : box12112_13_gram443_left.bind (run row12112Orientation.signs 41 0x4362643242b143514251b48054ba51bab1a5b873b563b263b063b372b172a152b432a2b143914031b321b1a57285b563b263b372b172936284914391927175217285a194728391837183b263b37281528132) = box12112_13_gram444_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x4362643242b143514251b48054ba51bab1a5b873b563b263b063b372b172a152b432a2b143914031b321b1a57285b563b263b372b172936284914391927175217285a194728391837183b263b37281528132 box12112_13_gram444_run0_eq (box12112_13_gram444_run32_eq)

def box12112_13_gram444 : Tree 12 := .close 41 0x4362643242b143514251b48054ba51bab1a5b873b563b263b063b372b172a152b432a2b143914031b321b1a57285b563b263b372b172936284914391927175217285a194728391837183b263b37281528132
private theorem box12112_13_gram444_checked : box12112_13_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram443_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram444_run (by decide +kernel)

private def box12112_13_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram443_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a57285b563b263b372a152a2b1b32175bab1a5b563b263b372b172a721b321b1a57285b563b263b372b172a25175217285a19491837183b263b37281528132))).map Grid.toRows)
private def box12112_13_gram445_run0 : Option (Grid 12) := box12112_13_gram445_run0Rows.map Grid.ofRows
private theorem box12112_13_gram445_run0_eq : (box12112_13_gram443_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a57285b563b263b372a152a2b1b32175bab1a5b563b263b372b172a721b321b1a57285b563b263b372b172a25175217285a19491837183b263b37281528132)) = box12112_13_gram445_run0 := by decide +kernel

private def box12112_13_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram445_run0.bind (run row12112Orientation.signs 16 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321))).map Grid.toRows)
private def box12112_13_gram445_run32 : Option (Grid 12) := box12112_13_gram445_run32Rows.map Grid.ofRows
private theorem box12112_13_gram445_run32_eq : (box12112_13_gram445_run0.bind (run row12112Orientation.signs 16 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321)) = box12112_13_gram445_run32 := by decide +kernel

private theorem box12112_13_gram445_run : box12112_13_gram443_right.bind (run row12112Orientation.signs 48 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a57285b563b263b372a152a2b1b32175bab1a5b563b263b372b172a721b321b1a57285b563b263b372b172a25175217285a19491837183b263b37281528132) = box12112_13_gram445_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a57285b563b263b372a152a2b1b32175bab1a5b563b263b372b172a721b321b1a57285b563b263b372b172a25175217285a19491837183b263b37281528132 box12112_13_gram445_run0_eq (box12112_13_gram445_run32_eq)

def box12112_13_gram445 : Tree 12 := .close 48 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a57285b563b263b372a152a2b1b32175bab1a5b563b263b372b172a721b321b1a57285b563b263b372b172a25175217285a19491837183b263b37281528132
private theorem box12112_13_gram445_checked : box12112_13_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram443_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram445_run (by decide +kernel)

def box12112_13_gram443 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b372936292719183b263936265326032 2 8 (-125100074796427) box12112_13_gram444 box12112_13_gram445
private theorem box12112_13_gram443_checked : box12112_13_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram437_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram443_run box12112_13_gram443_left_eq box12112_13_gram443_right_eq box12112_13_gram444_checked box12112_13_gram445_checked

def box12112_13_gram437 : Tree 12 := .split 13 0x9271728575217285752172834253b16286528132613251322130 3 6 (26675891256843) box12112_13_gram438 box12112_13_gram443
private theorem box12112_13_gram437_checked : box12112_13_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram429_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram437_run box12112_13_gram437_left_eq box12112_13_gram437_right_eq box12112_13_gram438_checked box12112_13_gram443_checked

def box12112_13_gram429 : Tree 12 := .split 0 0x0 2 3 (63417132814232) box12112_13_gram430 box12112_13_gram437
private theorem box12112_13_gram429_checked : box12112_13_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram425_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram429_run box12112_13_gram429_left_eq box12112_13_gram429_right_eq box12112_13_gram430_checked box12112_13_gram437_checked

def box12112_13_gram425 : Tree 12 := .split 0 0x0 2 8 (-136710626180801) box12112_13_gram426 box12112_13_gram429
private theorem box12112_13_gram425_checked : box12112_13_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram424_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram425_run box12112_13_gram425_left_eq box12112_13_gram425_right_eq box12112_13_gram426_checked box12112_13_gram429_checked

private def box12112_13_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram424_right.bind (run row12112Orientation.signs 2 0x75637683))).map Grid.toRows)
private def box12112_13_gram446_run0 : Option (Grid 12) := box12112_13_gram446_run0Rows.map Grid.ofRows
private theorem box12112_13_gram446_run0_eq : (box12112_13_gram424_right.bind (run row12112Orientation.signs 2 0x75637683)) = box12112_13_gram446_run0 := by decide +kernel

private theorem box12112_13_gram446_run : box12112_13_gram424_right.bind (run row12112Orientation.signs 2 0x75637683) = box12112_13_gram446_run0 :=
  box12112_13_gram446_run0_eq

private def box12112_13_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram446_run0 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram446_left : Option (Grid 12) := box12112_13_gram446_leftRows.map Grid.ofRows
private theorem box12112_13_gram446_left_eq : splitChild? row12112Orientation.signs box12112_13_gram446_run0 0 0 2 8 (-136710626180801) false = box12112_13_gram446_left := by decide +kernel

private def box12112_13_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram446_run0 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram446_right : Option (Grid 12) := box12112_13_gram446_rightRows.map Grid.ofRows
private theorem box12112_13_gram446_right_eq : splitChild? row12112Orientation.signs box12112_13_gram446_run0 0 0 2 8 (-136710626180801) true = box12112_13_gram446_right := by decide +kernel

private def box12112_13_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram446_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3727285b263b372b263b372b263b372b16275217285b26375217285752172857521a28572857283))).map Grid.toRows)
private def box12112_13_gram447_run0 : Option (Grid 12) := box12112_13_gram447_run0Rows.map Grid.ofRows
private theorem box12112_13_gram447_run0_eq : (box12112_13_gram446_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3727285b263b372b263b372b263b372b16275217285b26375217285752172857521a28572857283)) = box12112_13_gram447_run0 := by decide +kernel

private theorem box12112_13_gram447_run : box12112_13_gram446_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3727285b263b372b263b372b263b372b16275217285b26375217285752172857521a28572857283) = box12112_13_gram447_run0 :=
  box12112_13_gram447_run0_eq

private def box12112_13_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram447_run0 0 0 2 3 (63417132814232) false).map Grid.toRows)
private def box12112_13_gram447_left : Option (Grid 12) := box12112_13_gram447_leftRows.map Grid.ofRows
private theorem box12112_13_gram447_left_eq : splitChild? row12112Orientation.signs box12112_13_gram447_run0 0 0 2 3 (63417132814232) false = box12112_13_gram447_left := by decide +kernel

private def box12112_13_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram447_run0 0 0 2 3 (63417132814232) true).map Grid.toRows)
private def box12112_13_gram447_right : Option (Grid 12) := box12112_13_gram447_rightRows.map Grid.ofRows
private theorem box12112_13_gram447_right_eq : splitChild? row12112Orientation.signs box12112_13_gram447_run0 0 0 2 3 (63417132814232) true = box12112_13_gram447_right := by decide +kernel

private def box12112_13_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram447_left.bind (run row12112Orientation.signs 32 0xb1a5a194b583b1839183b8738173b56371b2b3729362a1527132a2b172b1b321b1a57285a194b563b263b372917271327521b321b1a57285a194b563b263b372b172917292717521728572837183b263b372815275326532813251322130))).map Grid.toRows)
private def box12112_13_gram448_run0 : Option (Grid 12) := box12112_13_gram448_run0Rows.map Grid.ofRows
private theorem box12112_13_gram448_run0_eq : (box12112_13_gram447_left.bind (run row12112Orientation.signs 32 0xb1a5a194b583b1839183b8738173b56371b2b3729362a1527132a2b172b1b321b1a57285a194b563b263b372917271327521b321b1a57285a194b563b263b372b172917292717521728572837183b263b372815275326532813251322130)) = box12112_13_gram448_run0 := by decide +kernel

private def box12112_13_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram448_run0.bind (run row12112Orientation.signs 15 0xb1a5a194b583b1839183b8738173b56371b2b3729362a1527132a2b172b1))).map Grid.toRows)
private def box12112_13_gram448_run32 : Option (Grid 12) := box12112_13_gram448_run32Rows.map Grid.ofRows
private theorem box12112_13_gram448_run32_eq : (box12112_13_gram448_run0.bind (run row12112Orientation.signs 15 0xb1a5a194b583b1839183b8738173b56371b2b3729362a1527132a2b172b1)) = box12112_13_gram448_run32 := by decide +kernel

private theorem box12112_13_gram448_run : box12112_13_gram447_left.bind (run row12112Orientation.signs 47 0xb1a5a194b583b1839183b8738173b56371b2b3729362a1527132a2b172b1b321b1a57285a194b563b263b372917271327521b321b1a57285a194b563b263b372b172917292717521728572837183b263b372815275326532813251322130) = box12112_13_gram448_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a5a194b583b1839183b8738173b56371b2b3729362a1527132a2b172b1b321b1a57285a194b563b263b372917271327521b321b1a57285a194b563b263b372b172917292717521728572837183b263b372815275326532813251322130 box12112_13_gram448_run0_eq (box12112_13_gram448_run32_eq)

def box12112_13_gram448 : Tree 12 := .close 47 0xb1a5a194b583b1839183b8738173b56371b2b3729362a1527132a2b172b1b321b1a57285a194b563b263b372917271327521b321b1a57285a194b563b263b372b172917292717521728572837183b263b372815275326532813251322130
private theorem box12112_13_gram448_checked : box12112_13_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram447_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram448_run (by decide +kernel)

private def box12112_13_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram447_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a194b563b263a653a253b372b172a941a321a3b7a3877285b263b372a172a2518231a72175217285a194728391837183b263b372936281527532653281326132513292712130))).map Grid.toRows)
private def box12112_13_gram449_run0 : Option (Grid 12) := box12112_13_gram449_run0Rows.map Grid.ofRows
private theorem box12112_13_gram449_run0_eq : (box12112_13_gram447_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a194b563b263a653a253b372b172a941a321a3b7a3877285b263b372a172a2518231a72175217285a194728391837183b263b372936281527532653281326132513292712130)) = box12112_13_gram449_run0 := by decide +kernel

private def box12112_13_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram449_run0.bind (run row12112Orientation.signs 6 0x21baa1b6b1a5a194b563b263))).map Grid.toRows)
private def box12112_13_gram449_run32 : Option (Grid 12) := box12112_13_gram449_run32Rows.map Grid.ofRows
private theorem box12112_13_gram449_run32_eq : (box12112_13_gram449_run0.bind (run row12112Orientation.signs 6 0x21baa1b6b1a5a194b563b263)) = box12112_13_gram449_run32 := by decide +kernel

private theorem box12112_13_gram449_run : box12112_13_gram447_right.bind (run row12112Orientation.signs 38 0x21baa1b6b1a5a194b563b263a653a253b372b172a941a321a3b7a3877285b263b372a172a2518231a72175217285a194728391837183b263b372936281527532653281326132513292712130) = box12112_13_gram449_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x21baa1b6b1a5a194b563b263a653a253b372b172a941a321a3b7a3877285b263b372a172a2518231a72175217285a194728391837183b263b372936281527532653281326132513292712130 box12112_13_gram449_run0_eq (box12112_13_gram449_run32_eq)

def box12112_13_gram449 : Tree 12 := .close 38 0x21baa1b6b1a5a194b563b263a653a253b372b172a941a321a3b7a3877285b263b372a172a2518231a72175217285a194728391837183b263b372936281527532653281326132513292712130
private theorem box12112_13_gram449_checked : box12112_13_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram447_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram449_run (by decide +kernel)

def box12112_13_gram447 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b3727285b263b372b263b372b263b372b16275217285b26375217285752172857521a28572857283 2 3 (63417132814232) box12112_13_gram448 box12112_13_gram449
private theorem box12112_13_gram447_checked : box12112_13_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram446_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram447_run box12112_13_gram447_left_eq box12112_13_gram447_right_eq box12112_13_gram448_checked box12112_13_gram449_checked

private def box12112_13_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram446_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_13_gram450_run0 : Option (Grid 12) := box12112_13_gram450_run0Rows.map Grid.ofRows
private theorem box12112_13_gram450_run0_eq : (box12112_13_gram446_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_13_gram450_run0 := by decide +kernel

private theorem box12112_13_gram450_run : box12112_13_gram446_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_13_gram450_run0 :=
  box12112_13_gram450_run0_eq

private def box12112_13_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram450_run0 0 0 2 3 (63417132814232) false).map Grid.toRows)
private def box12112_13_gram450_left : Option (Grid 12) := box12112_13_gram450_leftRows.map Grid.ofRows
private theorem box12112_13_gram450_left_eq : splitChild? row12112Orientation.signs box12112_13_gram450_run0 0 0 2 3 (63417132814232) false = box12112_13_gram450_left := by decide +kernel

private def box12112_13_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram450_run0 0 0 2 3 (63417132814232) true).map Grid.toRows)
private def box12112_13_gram450_right : Option (Grid 12) := box12112_13_gram450_rightRows.map Grid.ofRows
private theorem box12112_13_gram450_right_eq : splitChild? row12112Orientation.signs box12112_13_gram450_run0 0 0 2 3 (63417132814232) true = box12112_13_gram450_right := by decide +kernel

private def box12112_13_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram450_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b263b1626532513292712130))).map Grid.toRows)
private def box12112_13_gram451_run0 : Option (Grid 12) := box12112_13_gram451_run0Rows.map Grid.ofRows
private theorem box12112_13_gram451_run0_eq : (box12112_13_gram450_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b263b1626532513292712130)) = box12112_13_gram451_run0 := by decide +kernel

private theorem box12112_13_gram451_run : box12112_13_gram450_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b263b1626532513292712130) = box12112_13_gram451_run0 :=
  box12112_13_gram451_run0_eq

private def box12112_13_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram451_run0 0 0 3 6 (50635630354203) false).map Grid.toRows)
private def box12112_13_gram451_left : Option (Grid 12) := box12112_13_gram451_leftRows.map Grid.ofRows
private theorem box12112_13_gram451_left_eq : splitChild? row12112Orientation.signs box12112_13_gram451_run0 0 0 3 6 (50635630354203) false = box12112_13_gram451_left := by decide +kernel

private def box12112_13_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram451_run0 0 0 3 6 (50635630354203) true).map Grid.toRows)
private def box12112_13_gram451_right : Option (Grid 12) := box12112_13_gram451_rightRows.map Grid.ofRows
private theorem box12112_13_gram451_right_eq : splitChild? row12112Orientation.signs box12112_13_gram451_run0 0 0 3 6 (50635630354203) true = box12112_13_gram451_right := by decide +kernel

private def box12112_13_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram451_left.bind (run row12112Orientation.signs 32 0xb196b1a591a4b983b873b563b3729362a152a2b19271b321b1a5b563b263b372b172b13271327283b263b37272857563b2637263b3727285a19476837563b263b372916265326132))).map Grid.toRows)
private def box12112_13_gram452_run0 : Option (Grid 12) := box12112_13_gram452_run0Rows.map Grid.ofRows
private theorem box12112_13_gram452_run0_eq : (box12112_13_gram451_left.bind (run row12112Orientation.signs 32 0xb196b1a591a4b983b873b563b3729362a152a2b19271b321b1a5b563b263b372b172b13271327283b263b37272857563b2637263b3727285a19476837563b263b372916265326132)) = box12112_13_gram452_run0 := by decide +kernel

private def box12112_13_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram452_run0.bind (run row12112Orientation.signs 4 0xb196b1a591a4b983))).map Grid.toRows)
private def box12112_13_gram452_run32 : Option (Grid 12) := box12112_13_gram452_run32Rows.map Grid.ofRows
private theorem box12112_13_gram452_run32_eq : (box12112_13_gram452_run0.bind (run row12112Orientation.signs 4 0xb196b1a591a4b983)) = box12112_13_gram452_run32 := by decide +kernel

private theorem box12112_13_gram452_run : box12112_13_gram451_left.bind (run row12112Orientation.signs 36 0xb196b1a591a4b983b873b563b3729362a152a2b19271b321b1a5b563b263b372b172b13271327283b263b37272857563b2637263b3727285a19476837563b263b372916265326132) = box12112_13_gram452_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb196b1a591a4b983b873b563b3729362a152a2b19271b321b1a5b563b263b372b172b13271327283b263b37272857563b2637263b3727285a19476837563b263b372916265326132 box12112_13_gram452_run0_eq (box12112_13_gram452_run32_eq)

def box12112_13_gram452 : Tree 12 := .close 36 0xb196b1a591a4b983b873b563b3729362a152a2b19271b321b1a5b563b263b372b172b13271327283b263b37272857563b2637263b3727285a19476837563b263b372916265326132
private theorem box12112_13_gram452_checked : box12112_13_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram451_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram452_run (by decide +kernel)

private def box12112_13_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram451_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b37271327283b26372637285a1947683756391626132))).map Grid.toRows)
private def box12112_13_gram453_run0 : Option (Grid 12) := box12112_13_gram453_run0Rows.map Grid.ofRows
private theorem box12112_13_gram453_run0_eq : (box12112_13_gram451_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b37271327283b26372637285a1947683756391626132)) = box12112_13_gram453_run0 := by decide +kernel

private theorem box12112_13_gram453_run : box12112_13_gram451_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b37271327283b26372637285a1947683756391626132) = box12112_13_gram453_run0 :=
  box12112_13_gram453_run0_eq

def box12112_13_gram453 : Tree 12 := .close 15 0x21b7b1a5b563b263b37271327283b26372637285a1947683756391626132
private theorem box12112_13_gram453_checked : box12112_13_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram451_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram453_run (by decide +kernel)

def box12112_13_gram451 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b263b1626532513292712130 3 6 (50635630354203) box12112_13_gram452 box12112_13_gram453
private theorem box12112_13_gram451_checked : box12112_13_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram450_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram451_run box12112_13_gram451_left_eq box12112_13_gram451_right_eq box12112_13_gram452_checked box12112_13_gram453_checked

private def box12112_13_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram450_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372927175217285752172837183b263b16281528132613251322130))).map Grid.toRows)
private def box12112_13_gram454_run0 : Option (Grid 12) := box12112_13_gram454_run0Rows.map Grid.ofRows
private theorem box12112_13_gram454_run0_eq : (box12112_13_gram450_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372927175217285752172837183b263b16281528132613251322130)) = box12112_13_gram454_run0 := by decide +kernel

private def box12112_13_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram454_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_13_gram454_run32 : Option (Grid 12) := box12112_13_gram454_run32Rows.map Grid.ofRows
private theorem box12112_13_gram454_run32_eq : (box12112_13_gram454_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_13_gram454_run32 := by decide +kernel

private theorem box12112_13_gram454_run : box12112_13_gram450_right.bind (run row12112Orientation.signs 34 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372927175217285752172837183b263b16281528132613251322130) = box12112_13_gram454_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372927175217285752172837183b263b16281528132613251322130 box12112_13_gram454_run0_eq (box12112_13_gram454_run32_eq)

private def box12112_13_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram454_run32 0 0 3 6 (50635630354203) false).map Grid.toRows)
private def box12112_13_gram454_left : Option (Grid 12) := box12112_13_gram454_leftRows.map Grid.ofRows
private theorem box12112_13_gram454_left_eq : splitChild? row12112Orientation.signs box12112_13_gram454_run32 0 0 3 6 (50635630354203) false = box12112_13_gram454_left := by decide +kernel

private def box12112_13_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram454_run32 0 0 3 6 (50635630354203) true).map Grid.toRows)
private def box12112_13_gram454_right : Option (Grid 12) := box12112_13_gram454_rightRows.map Grid.ofRows
private theorem box12112_13_gram454_right_eq : splitChild? row12112Orientation.signs box12112_13_gram454_run32 0 0 3 6 (50635630354203) true = box12112_13_gram454_right := by decide +kernel

private def box12112_13_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram454_left.bind (run row12112Orientation.signs 2 0x93626532))).map Grid.toRows)
private def box12112_13_gram455_run0 : Option (Grid 12) := box12112_13_gram455_run0Rows.map Grid.ofRows
private theorem box12112_13_gram455_run0_eq : (box12112_13_gram454_left.bind (run row12112Orientation.signs 2 0x93626532)) = box12112_13_gram455_run0 := by decide +kernel

private theorem box12112_13_gram455_run : box12112_13_gram454_left.bind (run row12112Orientation.signs 2 0x93626532) = box12112_13_gram455_run0 :=
  box12112_13_gram455_run0_eq

private def box12112_13_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram455_run0 0 0 2 8 (-125100074796427) false).map Grid.toRows)
private def box12112_13_gram455_left : Option (Grid 12) := box12112_13_gram455_leftRows.map Grid.ofRows
private theorem box12112_13_gram455_left_eq : splitChild? row12112Orientation.signs box12112_13_gram455_run0 0 0 2 8 (-125100074796427) false = box12112_13_gram455_left := by decide +kernel

private def box12112_13_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram455_run0 0 0 2 8 (-125100074796427) true).map Grid.toRows)
private def box12112_13_gram455_right : Option (Grid 12) := box12112_13_gram455_rightRows.map Grid.ofRows
private theorem box12112_13_gram455_right_eq : splitChild? row12112Orientation.signs box12112_13_gram455_run0 0 0 2 8 (-125100074796427) true = box12112_13_gram455_right := by decide +kernel

private def box12112_13_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram455_left.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285a19472839183b563b263b1728132))).map Grid.toRows)
private def box12112_13_gram456_run0 : Option (Grid 12) := box12112_13_gram456_run0Rows.map Grid.ofRows
private theorem box12112_13_gram456_run0_eq : (box12112_13_gram455_left.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285a19472839183b563b263b1728132)) = box12112_13_gram456_run0 := by decide +kernel

private theorem box12112_13_gram456_run : box12112_13_gram455_left.bind (run row12112Orientation.signs 21 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285a19472839183b563b263b1728132) = box12112_13_gram456_run0 :=
  box12112_13_gram456_run0_eq

def box12112_13_gram456 : Tree 12 := .close 21 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285a19472839183b563b263b1728132
private theorem box12112_13_gram456_checked : box12112_13_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram455_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram456_run (by decide +kernel)

private def box12112_13_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram455_right.bind (run row12112Orientation.signs 32 0xa152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b3727285a1949183b263b372936292717521728591837183b26381528132))).map Grid.toRows)
private def box12112_13_gram457_run0 : Option (Grid 12) := box12112_13_gram457_run0Rows.map Grid.ofRows
private theorem box12112_13_gram457_run0_eq : (box12112_13_gram455_right.bind (run row12112Orientation.signs 32 0xa152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b3727285a1949183b263b372936292717521728591837183b26381528132)) = box12112_13_gram457_run0 := by decide +kernel

private def box12112_13_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram457_run0.bind (run row12112Orientation.signs 24 0xa152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b263b372b172a152a2b1b1a5b563b263))).map Grid.toRows)
private def box12112_13_gram457_run32 : Option (Grid 12) := box12112_13_gram457_run32Rows.map Grid.ofRows
private theorem box12112_13_gram457_run32_eq : (box12112_13_gram457_run0.bind (run row12112Orientation.signs 24 0xa152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b263b372b172a152a2b1b1a5b563b263)) = box12112_13_gram457_run32 := by decide +kernel

private theorem box12112_13_gram457_run : box12112_13_gram455_right.bind (run row12112Orientation.signs 56 0xa152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b3727285a1949183b263b372936292717521728591837183b26381528132) = box12112_13_gram457_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xa152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b3727285a1949183b263b372936292717521728591837183b26381528132 box12112_13_gram457_run0_eq (box12112_13_gram457_run32_eq)

private def box12112_13_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram457_run32 0 0 2 3 (70552469560427) false).map Grid.toRows)
private def box12112_13_gram457_left : Option (Grid 12) := box12112_13_gram457_leftRows.map Grid.ofRows
private theorem box12112_13_gram457_left_eq : splitChild? row12112Orientation.signs box12112_13_gram457_run32 0 0 2 3 (70552469560427) false = box12112_13_gram457_left := by decide +kernel

private def box12112_13_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram457_run32 0 0 2 3 (70552469560427) true).map Grid.toRows)
private def box12112_13_gram457_right : Option (Grid 12) := box12112_13_gram457_rightRows.map Grid.ofRows
private theorem box12112_13_gram457_right_eq : splitChild? row12112Orientation.signs box12112_13_gram457_run32 0 0 2 3 (70552469560427) true = box12112_13_gram457_right := by decide +kernel

private def box12112_13_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram457_left.bind (run row12112Orientation.signs 9 0xb1a5a1949183b56353825182936265328132))).map Grid.toRows)
private def box12112_13_gram458_run0 : Option (Grid 12) := box12112_13_gram458_run0Rows.map Grid.ofRows
private theorem box12112_13_gram458_run0_eq : (box12112_13_gram457_left.bind (run row12112Orientation.signs 9 0xb1a5a1949183b56353825182936265328132)) = box12112_13_gram458_run0 := by decide +kernel

private theorem box12112_13_gram458_run : box12112_13_gram457_left.bind (run row12112Orientation.signs 9 0xb1a5a1949183b56353825182936265328132) = box12112_13_gram458_run0 :=
  box12112_13_gram458_run0_eq

def box12112_13_gram458 : Tree 12 := .close 9 0xb1a5a1949183b56353825182936265328132
private theorem box12112_13_gram458_checked : box12112_13_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram457_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram458_run (by decide +kernel)

private def box12112_13_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram457_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194728391837183b563b26353828152653281325132a941b3212130))).map Grid.toRows)
private def box12112_13_gram459_run0 : Option (Grid 12) := box12112_13_gram459_run0Rows.map Grid.ofRows
private theorem box12112_13_gram459_run0_eq : (box12112_13_gram457_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194728391837183b563b26353828152653281325132a941b3212130)) = box12112_13_gram459_run0 := by decide +kernel

private theorem box12112_13_gram459_run : box12112_13_gram457_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194728391837183b563b26353828152653281325132a941b3212130) = box12112_13_gram459_run0 :=
  box12112_13_gram459_run0_eq

def box12112_13_gram459 : Tree 12 := .close 16 0x21b7b1a5a194728391837183b563b26353828152653281325132a941b3212130
private theorem box12112_13_gram459_checked : box12112_13_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram457_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram459_run (by decide +kernel)

def box12112_13_gram457 : Tree 12 := .split 56 0xa152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b3727285a1949183b263b372936292717521728591837183b26381528132 2 3 (70552469560427) box12112_13_gram458 box12112_13_gram459
private theorem box12112_13_gram457_checked : box12112_13_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram455_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram457_run box12112_13_gram457_left_eq box12112_13_gram457_right_eq box12112_13_gram458_checked box12112_13_gram459_checked

def box12112_13_gram455 : Tree 12 := .split 2 0x93626532 2 8 (-125100074796427) box12112_13_gram456 box12112_13_gram457
private theorem box12112_13_gram455_checked : box12112_13_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram454_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram455_run box12112_13_gram455_left_eq box12112_13_gram455_right_eq box12112_13_gram456_checked box12112_13_gram457_checked

private def box12112_13_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram454_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b5637563b263b372b172a152a2b1b321b1a5a1947683b563b263b372b172916265326132))).map Grid.toRows)
private def box12112_13_gram460_run0 : Option (Grid 12) := box12112_13_gram460_run0Rows.map Grid.ofRows
private theorem box12112_13_gram460_run0_eq : (box12112_13_gram454_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b5637563b263b372b172a152a2b1b321b1a5a1947683b563b263b372b172916265326132)) = box12112_13_gram460_run0 := by decide +kernel

private def box12112_13_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram460_run0.bind (run row12112Orientation.signs 3 0xa1b2b1a2b172))).map Grid.toRows)
private def box12112_13_gram460_run32 : Option (Grid 12) := box12112_13_gram460_run32Rows.map Grid.ofRows
private theorem box12112_13_gram460_run32_eq : (box12112_13_gram460_run0.bind (run row12112Orientation.signs 3 0xa1b2b1a2b172)) = box12112_13_gram460_run32 := by decide +kernel

private theorem box12112_13_gram460_run : box12112_13_gram454_right.bind (run row12112Orientation.signs 35 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b5637563b263b372b172a152a2b1b321b1a5a1947683b563b263b372b172916265326132) = box12112_13_gram460_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b5637563b263b372b172a152a2b1b321b1a5a1947683b563b263b372b172916265326132 box12112_13_gram460_run0_eq (box12112_13_gram460_run32_eq)

def box12112_13_gram460 : Tree 12 := .close 35 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b5637563b263b372b172a152a2b1b321b1a5a1947683b563b263b372b172916265326132
private theorem box12112_13_gram460_checked : box12112_13_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram454_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram460_run (by decide +kernel)

def box12112_13_gram454 : Tree 12 := .split 34 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372927175217285752172837183b263b16281528132613251322130 3 6 (50635630354203) box12112_13_gram455 box12112_13_gram460
private theorem box12112_13_gram454_checked : box12112_13_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram450_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram454_run box12112_13_gram454_left_eq box12112_13_gram454_right_eq box12112_13_gram455_checked box12112_13_gram460_checked

def box12112_13_gram450 : Tree 12 := .split 2 0x91727285 2 3 (63417132814232) box12112_13_gram451 box12112_13_gram454
private theorem box12112_13_gram450_checked : box12112_13_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram446_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram450_run box12112_13_gram450_left_eq box12112_13_gram450_right_eq box12112_13_gram451_checked box12112_13_gram454_checked

def box12112_13_gram446 : Tree 12 := .split 2 0x75637683 2 8 (-136710626180801) box12112_13_gram447 box12112_13_gram450
private theorem box12112_13_gram446_checked : box12112_13_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram424_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram446_run box12112_13_gram446_left_eq box12112_13_gram446_right_eq box12112_13_gram447_checked box12112_13_gram450_checked

def box12112_13_gram424 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (38655760805523) box12112_13_gram425 box12112_13_gram446
theorem box12112_13_gram424_checked : box12112_13_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram400_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram424_run box12112_13_gram424_left_eq box12112_13_gram424_right_eq box12112_13_gram425_checked box12112_13_gram446_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
