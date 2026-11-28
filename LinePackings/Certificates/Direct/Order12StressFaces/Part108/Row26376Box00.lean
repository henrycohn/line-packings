module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26376 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26376_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26376Pattern row26376Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box26376_0_start : Option (Grid 12) := box26376_0_startRows.map Grid.ofRows
private theorem box26376_0_start_eq : (some (angleStart row26376Pattern row26376Cuts (203787883138514, 204157319045446))) = box26376_0_start := by decide +kernel

private def box26376_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_start.bind (run row26376Orientation.signs 6 0x321091b5b165216090436031))).map Grid.toRows)
private def box26376_0_gram0_run0 : Option (Grid 12) := box26376_0_gram0_run0Rows.map Grid.ofRows
private theorem box26376_0_gram0_run0_eq : (box26376_0_start.bind (run row26376Orientation.signs 6 0x321091b5b165216090436031)) = box26376_0_gram0_run0 := by decide +kernel

private theorem box26376_0_gram0_run : box26376_0_start.bind (run row26376Orientation.signs 6 0x321091b5b165216090436031) = box26376_0_gram0_run0 :=
  box26376_0_gram0_run0_eq

private def box26376_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram0_run0 0 0 3 11 (-102885833355853) false).map Grid.toRows)
private def box26376_0_gram0_left : Option (Grid 12) := box26376_0_gram0_leftRows.map Grid.ofRows
private theorem box26376_0_gram0_left_eq : splitChild? row26376Orientation.signs box26376_0_gram0_run0 0 0 3 11 (-102885833355853) false = box26376_0_gram0_left := by decide +kernel

private def box26376_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram0_run0 0 0 3 11 (-102885833355853) true).map Grid.toRows)
private def box26376_0_gram0_right : Option (Grid 12) := box26376_0_gram0_rightRows.map Grid.ofRows
private theorem box26376_0_gram0_right_eq : splitChild? row26376Orientation.signs box26376_0_gram0_run0 0 0 3 11 (-102885833355853) true = box26376_0_gram0_right := by decide +kernel

private def box26376_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box26376_0_gram1_run0 : Option (Grid 12) := box26376_0_gram1_run0Rows.map Grid.ofRows
private theorem box26376_0_gram1_run0_eq : (box26376_0_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53)) = box26376_0_gram1_run0 := by decide +kernel

private theorem box26376_0_gram1_run : box26376_0_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53) = box26376_0_gram1_run0 :=
  box26376_0_gram1_run0_eq

private def box26376_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram1_run0 0 0 1 11 (80761807883180) false).map Grid.toRows)
private def box26376_0_gram1_left : Option (Grid 12) := box26376_0_gram1_leftRows.map Grid.ofRows
private theorem box26376_0_gram1_left_eq : splitChild? row26376Orientation.signs box26376_0_gram1_run0 0 0 1 11 (80761807883180) false = box26376_0_gram1_left := by decide +kernel

private def box26376_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram1_run0 0 0 1 11 (80761807883180) true).map Grid.toRows)
private def box26376_0_gram1_right : Option (Grid 12) := box26376_0_gram1_rightRows.map Grid.ofRows
private theorem box26376_0_gram1_right_eq : splitChild? row26376Orientation.signs box26376_0_gram1_run0 0 0 1 11 (80761807883180) true = box26376_0_gram1_right := by decide +kernel

private def box26376_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51))).map Grid.toRows)
private def box26376_0_gram2_run0 : Option (Grid 12) := box26376_0_gram2_run0Rows.map Grid.ofRows
private theorem box26376_0_gram2_run0_eq : (box26376_0_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51)) = box26376_0_gram2_run0 := by decide +kernel

private theorem box26376_0_gram2_run : box26376_0_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51) = box26376_0_gram2_run0 :=
  box26376_0_gram2_run0_eq

def box26376_0_gram2 : Tree 12 := .close 4 0xb3a8a395a9b1ba51
private theorem box26376_0_gram2_checked : box26376_0_gram2.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box26376_0_gram2_run (by decide +kernel)

private theorem box26376_0_gram3_run : box26376_0_gram1_right.bind (run row26376Orientation.signs 0 0x0) = box26376_0_gram1_right :=
  run_from_zero row26376Orientation.signs 0 box26376_0_gram1_right

private def box26376_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram1_right 0 0 3 11 (-142892723863667) false).map Grid.toRows)
private def box26376_0_gram3_left : Option (Grid 12) := box26376_0_gram3_leftRows.map Grid.ofRows
private theorem box26376_0_gram3_left_eq : splitChild? row26376Orientation.signs box26376_0_gram1_right 0 0 3 11 (-142892723863667) false = box26376_0_gram3_left := by decide +kernel

private def box26376_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram1_right 0 0 3 11 (-142892723863667) true).map Grid.toRows)
private def box26376_0_gram3_right : Option (Grid 12) := box26376_0_gram3_rightRows.map Grid.ofRows
private theorem box26376_0_gram3_right_eq : splitChild? row26376Orientation.signs box26376_0_gram1_right 0 0 3 11 (-142892723863667) true = box26376_0_gram3_right := by decide +kernel

private def box26376_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram3_left.bind (run row26376Orientation.signs 1 0xb031))).map Grid.toRows)
private def box26376_0_gram4_run0 : Option (Grid 12) := box26376_0_gram4_run0Rows.map Grid.ofRows
private theorem box26376_0_gram4_run0_eq : (box26376_0_gram3_left.bind (run row26376Orientation.signs 1 0xb031)) = box26376_0_gram4_run0 := by decide +kernel

private theorem box26376_0_gram4_run : box26376_0_gram3_left.bind (run row26376Orientation.signs 1 0xb031) = box26376_0_gram4_run0 :=
  box26376_0_gram4_run0_eq

def box26376_0_gram4 : Tree 12 := .close 1 0xb031
private theorem box26376_0_gram4_checked : box26376_0_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box26376_0_gram4_run (by decide +kernel)

private def box26376_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93))).map Grid.toRows)
private def box26376_0_gram5_run0 : Option (Grid 12) := box26376_0_gram5_run0Rows.map Grid.ofRows
private theorem box26376_0_gram5_run0_eq : (box26376_0_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93)) = box26376_0_gram5_run0 := by decide +kernel

private theorem box26376_0_gram5_run : box26376_0_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93) = box26376_0_gram5_run0 :=
  box26376_0_gram5_run0_eq

def box26376_0_gram5 : Tree 12 := .close 4 0xb3a8a395a9b3ba93
private theorem box26376_0_gram5_checked : box26376_0_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box26376_0_gram5_run (by decide +kernel)

def box26376_0_gram3 : Tree 12 := .split 0 0x0 3 11 (-142892723863667) box26376_0_gram4 box26376_0_gram5
private theorem box26376_0_gram3_checked : box26376_0_gram3.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box26376_0_gram3_run box26376_0_gram3_left_eq box26376_0_gram3_right_eq box26376_0_gram4_checked box26376_0_gram5_checked

def box26376_0_gram1 : Tree 12 := .split 2 0xa3b8ba53 1 11 (80761807883180) box26376_0_gram2 box26376_0_gram3
private theorem box26376_0_gram1_checked : box26376_0_gram1.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box26376_0_gram1_run box26376_0_gram1_left_eq box26376_0_gram1_right_eq box26376_0_gram2_checked box26376_0_gram3_checked

private theorem box26376_0_gram6_run : box26376_0_gram0_right.bind (run row26376Orientation.signs 0 0x0) = box26376_0_gram0_right :=
  run_from_zero row26376Orientation.signs 0 box26376_0_gram0_right

private def box26376_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram0_right 0 0 1 11 (80761807883180) false).map Grid.toRows)
private def box26376_0_gram6_left : Option (Grid 12) := box26376_0_gram6_leftRows.map Grid.ofRows
private theorem box26376_0_gram6_left_eq : splitChild? row26376Orientation.signs box26376_0_gram0_right 0 0 1 11 (80761807883180) false = box26376_0_gram6_left := by decide +kernel

private def box26376_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram0_right 0 0 1 11 (80761807883180) true).map Grid.toRows)
private def box26376_0_gram6_right : Option (Grid 12) := box26376_0_gram6_rightRows.map Grid.ofRows
private theorem box26376_0_gram6_right_eq : splitChild? row26376Orientation.signs box26376_0_gram0_right 0 0 1 11 (80761807883180) true = box26376_0_gram6_right := by decide +kernel

private def box26376_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram6_left.bind (run row26376Orientation.signs 32 0x806282a16081a2618261863180316021213081ba80b9a29782b632b698a5b293b093b043a6b186b163b1ba51a9519041b43185ba91baa6b863b8b3a892a7a297a1b5b9a5b1a5a395a9b186b1ba81ba51))).map Grid.toRows)
private def box26376_0_gram7_run0 : Option (Grid 12) := box26376_0_gram7_run0Rows.map Grid.ofRows
private theorem box26376_0_gram7_run0_eq : (box26376_0_gram6_left.bind (run row26376Orientation.signs 32 0x806282a16081a2618261863180316021213081ba80b9a29782b632b698a5b293b093b043a6b186b163b1ba51a9519041b43185ba91baa6b863b8b3a892a7a297a1b5b9a5b1a5a395a9b186b1ba81ba51)) = box26376_0_gram7_run0 := by decide +kernel

private def box26376_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram7_run0.bind (run row26376Orientation.signs 8 0x806282a16081a2618261863180316021))).map Grid.toRows)
private def box26376_0_gram7_run32 : Option (Grid 12) := box26376_0_gram7_run32Rows.map Grid.ofRows
private theorem box26376_0_gram7_run32_eq : (box26376_0_gram7_run0.bind (run row26376Orientation.signs 8 0x806282a16081a2618261863180316021)) = box26376_0_gram7_run32 := by decide +kernel

private theorem box26376_0_gram7_run : box26376_0_gram6_left.bind (run row26376Orientation.signs 40 0x806282a16081a2618261863180316021213081ba80b9a29782b632b698a5b293b093b043a6b186b163b1ba51a9519041b43185ba91baa6b863b8b3a892a7a297a1b5b9a5b1a5a395a9b186b1ba81ba51) = box26376_0_gram7_run32 :=
  run_from_eq row26376Orientation.signs 32 8 0x806282a16081a2618261863180316021213081ba80b9a29782b632b698a5b293b093b043a6b186b163b1ba51a9519041b43185ba91baa6b863b8b3a892a7a297a1b5b9a5b1a5a395a9b186b1ba81ba51 box26376_0_gram7_run0_eq (box26376_0_gram7_run32_eq)

def box26376_0_gram7 : Tree 12 := .close 40 0x806282a16081a2618261863180316021213081ba80b9a29782b632b698a5b293b093b043a6b186b163b1ba51a9519041b43185ba91baa6b863b8b3a892a7a297a1b5b9a5b1a5a395a9b186b1ba81ba51
private theorem box26376_0_gram7_checked : box26376_0_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_0_gram7_run (by decide +kernel)

private def box26376_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram6_right.bind (run row26376Orientation.signs 2 0xb261b041))).map Grid.toRows)
private def box26376_0_gram8_run0 : Option (Grid 12) := box26376_0_gram8_run0Rows.map Grid.ofRows
private theorem box26376_0_gram8_run0_eq : (box26376_0_gram6_right.bind (run row26376Orientation.signs 2 0xb261b041)) = box26376_0_gram8_run0 := by decide +kernel

private theorem box26376_0_gram8_run : box26376_0_gram6_right.bind (run row26376Orientation.signs 2 0xb261b041) = box26376_0_gram8_run0 :=
  box26376_0_gram8_run0_eq

private def box26376_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram8_run0 0 0 3 11 (-58247855714882) false).map Grid.toRows)
private def box26376_0_gram8_left : Option (Grid 12) := box26376_0_gram8_leftRows.map Grid.ofRows
private theorem box26376_0_gram8_left_eq : splitChild? row26376Orientation.signs box26376_0_gram8_run0 0 0 3 11 (-58247855714882) false = box26376_0_gram8_left := by decide +kernel

private def box26376_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram8_run0 0 0 3 11 (-58247855714882) true).map Grid.toRows)
private def box26376_0_gram8_right : Option (Grid 12) := box26376_0_gram8_rightRows.map Grid.ofRows
private theorem box26376_0_gram8_right_eq : splitChild? row26376Orientation.signs box26376_0_gram8_run0 0 0 3 11 (-58247855714882) true = box26376_0_gram8_right := by decide +kernel

private theorem box26376_0_gram9_run : box26376_0_gram8_left.bind (run row26376Orientation.signs 0 0x0) = box26376_0_gram8_left :=
  run_from_zero row26376Orientation.signs 0 box26376_0_gram8_left

private def box26376_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram8_left 0 0 1 11 (109957387105416) false).map Grid.toRows)
private def box26376_0_gram9_left : Option (Grid 12) := box26376_0_gram9_leftRows.map Grid.ofRows
private theorem box26376_0_gram9_left_eq : splitChild? row26376Orientation.signs box26376_0_gram8_left 0 0 1 11 (109957387105416) false = box26376_0_gram9_left := by decide +kernel

private def box26376_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram8_left 0 0 1 11 (109957387105416) true).map Grid.toRows)
private def box26376_0_gram9_right : Option (Grid 12) := box26376_0_gram9_rightRows.map Grid.ofRows
private theorem box26376_0_gram9_right_eq : splitChild? row26376Orientation.signs box26376_0_gram8_left 0 0 1 11 (109957387105416) true = box26376_0_gram9_right := by decide +kernel

private def box26376_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram9_left.bind (run row26376Orientation.signs 16 0xba83ba53a3b9b3a9a3b8b3a8b9a5a9b3ba83ba53a3b8b3a8a395a9b1ba81ba51))).map Grid.toRows)
private def box26376_0_gram10_run0 : Option (Grid 12) := box26376_0_gram10_run0Rows.map Grid.ofRows
private theorem box26376_0_gram10_run0_eq : (box26376_0_gram9_left.bind (run row26376Orientation.signs 16 0xba83ba53a3b9b3a9a3b8b3a8b9a5a9b3ba83ba53a3b8b3a8a395a9b1ba81ba51)) = box26376_0_gram10_run0 := by decide +kernel

private theorem box26376_0_gram10_run : box26376_0_gram9_left.bind (run row26376Orientation.signs 16 0xba83ba53a3b9b3a9a3b8b3a8b9a5a9b3ba83ba53a3b8b3a8a395a9b1ba81ba51) = box26376_0_gram10_run0 :=
  box26376_0_gram10_run0_eq

def box26376_0_gram10 : Tree 12 := .close 16 0xba83ba53a3b9b3a9a3b8b3a8b9a5a9b3ba83ba53a3b8b3a8a395a9b1ba81ba51
private theorem box26376_0_gram10_checked : box26376_0_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box26376_0_gram10_run (by decide +kernel)

private def box26376_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram9_right.bind (run row26376Orientation.signs 12 0xb3a8ba93a3b8b3a8a395a9b3ba83ba53a395a9b3a3b8ba81))).map Grid.toRows)
private def box26376_0_gram11_run0 : Option (Grid 12) := box26376_0_gram11_run0Rows.map Grid.ofRows
private theorem box26376_0_gram11_run0_eq : (box26376_0_gram9_right.bind (run row26376Orientation.signs 12 0xb3a8ba93a3b8b3a8a395a9b3ba83ba53a395a9b3a3b8ba81)) = box26376_0_gram11_run0 := by decide +kernel

private theorem box26376_0_gram11_run : box26376_0_gram9_right.bind (run row26376Orientation.signs 12 0xb3a8ba93a3b8b3a8a395a9b3ba83ba53a395a9b3a3b8ba81) = box26376_0_gram11_run0 :=
  box26376_0_gram11_run0_eq

def box26376_0_gram11 : Tree 12 := .close 12 0xb3a8ba93a3b8b3a8a395a9b3ba83ba53a395a9b3a3b8ba81
private theorem box26376_0_gram11_checked : box26376_0_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box26376_0_gram11_run (by decide +kernel)

def box26376_0_gram9 : Tree 12 := .split 0 0x0 1 11 (109957387105416) box26376_0_gram10 box26376_0_gram11
private theorem box26376_0_gram9_checked : box26376_0_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box26376_0_gram9_run box26376_0_gram9_left_eq box26376_0_gram9_right_eq box26376_0_gram10_checked box26376_0_gram11_checked

private theorem box26376_0_gram12_run : box26376_0_gram8_right.bind (run row26376Orientation.signs 0 0x0) = box26376_0_gram8_right :=
  run_from_zero row26376Orientation.signs 0 box26376_0_gram8_right

private def box26376_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram8_right 0 0 1 11 (109957387105416) false).map Grid.toRows)
private def box26376_0_gram12_left : Option (Grid 12) := box26376_0_gram12_leftRows.map Grid.ofRows
private theorem box26376_0_gram12_left_eq : splitChild? row26376Orientation.signs box26376_0_gram8_right 0 0 1 11 (109957387105416) false = box26376_0_gram12_left := by decide +kernel

private def box26376_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram8_right 0 0 1 11 (109957387105416) true).map Grid.toRows)
private def box26376_0_gram12_right : Option (Grid 12) := box26376_0_gram12_rightRows.map Grid.ofRows
private theorem box26376_0_gram12_right_eq : splitChild? row26376Orientation.signs box26376_0_gram8_right 0 0 1 11 (109957387105416) true = box26376_0_gram12_right := by decide +kernel

private def box26376_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram12_left.bind (run row26376Orientation.signs 10 0x3210216060b1b0939041a3b5a1b591b3ba81b031))).map Grid.toRows)
private def box26376_0_gram13_run0 : Option (Grid 12) := box26376_0_gram13_run0Rows.map Grid.ofRows
private theorem box26376_0_gram13_run0_eq : (box26376_0_gram12_left.bind (run row26376Orientation.signs 10 0x3210216060b1b0939041a3b5a1b591b3ba81b031)) = box26376_0_gram13_run0 := by decide +kernel

private theorem box26376_0_gram13_run : box26376_0_gram12_left.bind (run row26376Orientation.signs 10 0x3210216060b1b0939041a3b5a1b591b3ba81b031) = box26376_0_gram13_run0 :=
  box26376_0_gram13_run0_eq

private def box26376_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram13_run0 0 0 3 11 (-35928866894396) false).map Grid.toRows)
private def box26376_0_gram13_left : Option (Grid 12) := box26376_0_gram13_leftRows.map Grid.ofRows
private theorem box26376_0_gram13_left_eq : splitChild? row26376Orientation.signs box26376_0_gram13_run0 0 0 3 11 (-35928866894396) false = box26376_0_gram13_left := by decide +kernel

private def box26376_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram13_run0 0 0 3 11 (-35928866894396) true).map Grid.toRows)
private def box26376_0_gram13_right : Option (Grid 12) := box26376_0_gram13_rightRows.map Grid.ofRows
private theorem box26376_0_gram13_right_eq : splitChild? row26376Orientation.signs box26376_0_gram13_run0 0 0 3 11 (-35928866894396) true = box26376_0_gram13_right := by decide +kernel

private def box26376_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram13_left.bind (run row26376Orientation.signs 15 0xb29392a7a297a9b33210a3b8ba53ba8121b0a395a9b381b3b093b95353b1))).map Grid.toRows)
private def box26376_0_gram14_run0 : Option (Grid 12) := box26376_0_gram14_run0Rows.map Grid.ofRows
private theorem box26376_0_gram14_run0_eq : (box26376_0_gram13_left.bind (run row26376Orientation.signs 15 0xb29392a7a297a9b33210a3b8ba53ba8121b0a395a9b381b3b093b95353b1)) = box26376_0_gram14_run0 := by decide +kernel

private theorem box26376_0_gram14_run : box26376_0_gram13_left.bind (run row26376Orientation.signs 15 0xb29392a7a297a9b33210a3b8ba53ba8121b0a395a9b381b3b093b95353b1) = box26376_0_gram14_run0 :=
  box26376_0_gram14_run0_eq

private def box26376_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram14_run0 0 0 1 11 (95359597494298) false).map Grid.toRows)
private def box26376_0_gram14_left : Option (Grid 12) := box26376_0_gram14_leftRows.map Grid.ofRows
private theorem box26376_0_gram14_left_eq : splitChild? row26376Orientation.signs box26376_0_gram14_run0 0 0 1 11 (95359597494298) false = box26376_0_gram14_left := by decide +kernel

private def box26376_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram14_run0 0 0 1 11 (95359597494298) true).map Grid.toRows)
private def box26376_0_gram14_right : Option (Grid 12) := box26376_0_gram14_rightRows.map Grid.ofRows
private theorem box26376_0_gram14_right_eq : splitChild? row26376Orientation.signs box26376_0_gram14_run0 0 0 1 11 (95359597494298) true = box26376_0_gram14_right := by decide +kernel

private def box26376_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram14_left.bind (run row26376Orientation.signs 10 0x321032b921b992a7a297a9b1a2b1ba81b26121b0))).map Grid.toRows)
private def box26376_0_gram15_run0 : Option (Grid 12) := box26376_0_gram15_run0Rows.map Grid.ofRows
private theorem box26376_0_gram15_run0_eq : (box26376_0_gram14_left.bind (run row26376Orientation.signs 10 0x321032b921b992a7a297a9b1a2b1ba81b26121b0)) = box26376_0_gram15_run0 := by decide +kernel

private theorem box26376_0_gram15_run : box26376_0_gram14_left.bind (run row26376Orientation.signs 10 0x321032b921b992a7a297a9b1a2b1ba81b26121b0) = box26376_0_gram15_run0 :=
  box26376_0_gram15_run0_eq

def box26376_0_gram15 : Tree 12 := .close 10 0x321032b921b992a7a297a9b1a2b1ba81b26121b0
private theorem box26376_0_gram15_checked : box26376_0_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box26376_0_gram15_run (by decide +kernel)

private def box26376_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram14_right.bind (run row26376Orientation.signs 18 0x21b9b2a992a7a297a9b3a2b192b1ba81b261213032b6a39563b481b3b293b95353b1b431))).map Grid.toRows)
private def box26376_0_gram16_run0 : Option (Grid 12) := box26376_0_gram16_run0Rows.map Grid.ofRows
private theorem box26376_0_gram16_run0_eq : (box26376_0_gram14_right.bind (run row26376Orientation.signs 18 0x21b9b2a992a7a297a9b3a2b192b1ba81b261213032b6a39563b481b3b293b95353b1b431)) = box26376_0_gram16_run0 := by decide +kernel

private theorem box26376_0_gram16_run : box26376_0_gram14_right.bind (run row26376Orientation.signs 18 0x21b9b2a992a7a297a9b3a2b192b1ba81b261213032b6a39563b481b3b293b95353b1b431) = box26376_0_gram16_run0 :=
  box26376_0_gram16_run0_eq

def box26376_0_gram16 : Tree 12 := .close 18 0x21b9b2a992a7a297a9b3a2b192b1ba81b261213032b6a39563b481b3b293b95353b1b431
private theorem box26376_0_gram16_checked : box26376_0_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box26376_0_gram16_run (by decide +kernel)

def box26376_0_gram14 : Tree 12 := .split 15 0xb29392a7a297a9b33210a3b8ba53ba8121b0a395a9b381b3b093b95353b1 1 11 (95359597494298) box26376_0_gram15 box26376_0_gram16
private theorem box26376_0_gram14_checked : box26376_0_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box26376_0_gram14_run box26376_0_gram14_left_eq box26376_0_gram14_right_eq box26376_0_gram15_checked box26376_0_gram16_checked

private def box26376_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram13_right.bind (run row26376Orientation.signs 28 0x804282a18261214042303210a29782b642b632b686b392b382b38043a9b163b1b26121b0b21063b484b391b380b3b093b95353b1b431b031))).map Grid.toRows)
private def box26376_0_gram17_run0 : Option (Grid 12) := box26376_0_gram17_run0Rows.map Grid.ofRows
private theorem box26376_0_gram17_run0_eq : (box26376_0_gram13_right.bind (run row26376Orientation.signs 28 0x804282a18261214042303210a29782b642b632b686b392b382b38043a9b163b1b26121b0b21063b484b391b380b3b093b95353b1b431b031)) = box26376_0_gram17_run0 := by decide +kernel

private theorem box26376_0_gram17_run : box26376_0_gram13_right.bind (run row26376Orientation.signs 28 0x804282a18261214042303210a29782b642b632b686b392b382b38043a9b163b1b26121b0b21063b484b391b380b3b093b95353b1b431b031) = box26376_0_gram17_run0 :=
  box26376_0_gram17_run0_eq

def box26376_0_gram17 : Tree 12 := .close 28 0x804282a18261214042303210a29782b642b632b686b392b382b38043a9b163b1b26121b0b21063b484b391b380b3b093b95353b1b431b031
private theorem box26376_0_gram17_checked : box26376_0_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box26376_0_gram17_run (by decide +kernel)

def box26376_0_gram13 : Tree 12 := .split 10 0x3210216060b1b0939041a3b5a1b591b3ba81b031 3 11 (-35928866894396) box26376_0_gram14 box26376_0_gram17
private theorem box26376_0_gram13_checked : box26376_0_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box26376_0_gram13_run box26376_0_gram13_left_eq box26376_0_gram13_right_eq box26376_0_gram14_checked box26376_0_gram17_checked

private def box26376_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram12_right.bind (run row26376Orientation.signs 8 0xb16565b1a681a6b861b586b1ba81b261))).map Grid.toRows)
private def box26376_0_gram18_run0 : Option (Grid 12) := box26376_0_gram18_run0Rows.map Grid.ofRows
private theorem box26376_0_gram18_run0_eq : (box26376_0_gram12_right.bind (run row26376Orientation.signs 8 0xb16565b1a681a6b861b586b1ba81b261)) = box26376_0_gram18_run0 := by decide +kernel

private theorem box26376_0_gram18_run : box26376_0_gram12_right.bind (run row26376Orientation.signs 8 0xb16565b1a681a6b861b586b1ba81b261) = box26376_0_gram18_run0 :=
  box26376_0_gram18_run0_eq

private def box26376_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram18_run0 0 0 3 11 (-35928866894396) false).map Grid.toRows)
private def box26376_0_gram18_left : Option (Grid 12) := box26376_0_gram18_leftRows.map Grid.ofRows
private theorem box26376_0_gram18_left_eq : splitChild? row26376Orientation.signs box26376_0_gram18_run0 0 0 3 11 (-35928866894396) false = box26376_0_gram18_left := by decide +kernel

private def box26376_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram18_run0 0 0 3 11 (-35928866894396) true).map Grid.toRows)
private def box26376_0_gram18_right : Option (Grid 12) := box26376_0_gram18_rightRows.map Grid.ofRows
private theorem box26376_0_gram18_right_eq : splitChild? row26376Orientation.signs box26376_0_gram18_run0 0 0 3 11 (-35928866894396) true = box26376_0_gram18_right := by decide +kernel

private def box26376_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram18_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_0_gram19_run0 : Option (Grid 12) := box26376_0_gram19_run0Rows.map Grid.ofRows
private theorem box26376_0_gram19_run0_eq : (box26376_0_gram18_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_0_gram19_run0 := by decide +kernel

private theorem box26376_0_gram19_run : box26376_0_gram18_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_0_gram19_run0 :=
  box26376_0_gram19_run0_eq

private def box26376_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram19_run0 0 0 1 11 (122689624120883) false).map Grid.toRows)
private def box26376_0_gram19_left : Option (Grid 12) := box26376_0_gram19_leftRows.map Grid.ofRows
private theorem box26376_0_gram19_left_eq : splitChild? row26376Orientation.signs box26376_0_gram19_run0 0 0 1 11 (122689624120883) false = box26376_0_gram19_left := by decide +kernel

private def box26376_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram19_run0 0 0 1 11 (122689624120883) true).map Grid.toRows)
private def box26376_0_gram19_right : Option (Grid 12) := box26376_0_gram19_rightRows.map Grid.ofRows
private theorem box26376_0_gram19_right_eq : splitChild? row26376Orientation.signs box26376_0_gram19_run0 0 0 1 11 (122689624120883) true = box26376_0_gram19_right := by decide +kernel

private def box26376_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram19_left.bind (run row26376Orientation.signs 32 0xa297928782b698a5a9b3ba83925387a2b2a182a1b261a2618261526121b03210a3b892a7a29782b6a6b5a1b5a9b386b385b381b3ba83ba539253814385b18561b261526121b092a7a39563b4a9b384b3b95365b153b1ba81b431b031))).map Grid.toRows)
private def box26376_0_gram20_run0 : Option (Grid 12) := box26376_0_gram20_run0Rows.map Grid.ofRows
private theorem box26376_0_gram20_run0_eq : (box26376_0_gram19_left.bind (run row26376Orientation.signs 32 0xa297928782b698a5a9b3ba83925387a2b2a182a1b261a2618261526121b03210a3b892a7a29782b6a6b5a1b5a9b386b385b381b3ba83ba539253814385b18561b261526121b092a7a39563b4a9b384b3b95365b153b1ba81b431b031)) = box26376_0_gram20_run0 := by decide +kernel

private def box26376_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram20_run0.bind (run row26376Orientation.signs 14 0xa297928782b698a5a9b3ba83925387a2b2a182a1b261a26182615261))).map Grid.toRows)
private def box26376_0_gram20_run32 : Option (Grid 12) := box26376_0_gram20_run32Rows.map Grid.ofRows
private theorem box26376_0_gram20_run32_eq : (box26376_0_gram20_run0.bind (run row26376Orientation.signs 14 0xa297928782b698a5a9b3ba83925387a2b2a182a1b261a26182615261)) = box26376_0_gram20_run32 := by decide +kernel

private theorem box26376_0_gram20_run : box26376_0_gram19_left.bind (run row26376Orientation.signs 46 0xa297928782b698a5a9b3ba83925387a2b2a182a1b261a2618261526121b03210a3b892a7a29782b6a6b5a1b5a9b386b385b381b3ba83ba539253814385b18561b261526121b092a7a39563b4a9b384b3b95365b153b1ba81b431b031) = box26376_0_gram20_run32 :=
  run_from_eq row26376Orientation.signs 32 14 0xa297928782b698a5a9b3ba83925387a2b2a182a1b261a2618261526121b03210a3b892a7a29782b6a6b5a1b5a9b386b385b381b3ba83ba539253814385b18561b261526121b092a7a39563b4a9b384b3b95365b153b1ba81b431b031 box26376_0_gram20_run0_eq (box26376_0_gram20_run32_eq)

def box26376_0_gram20 : Tree 12 := .close 46 0xa297928782b698a5a9b3ba83925387a2b2a182a1b261a2618261526121b03210a3b892a7a29782b6a6b5a1b5a9b386b385b381b3ba83ba539253814385b18561b261526121b092a7a39563b4a9b384b3b95365b153b1ba81b431b031
private theorem box26376_0_gram20_checked : box26376_0_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box26376_0_gram20_run (by decide +kernel)

private def box26376_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram19_right.bind (run row26376Orientation.signs 31 0x312032b921a892a7a297a9b3ba83b95392535361b261a261826152612160a395a9b386b365b163b153b1a68163416041a3b882b661b5b16586b165b1ba81))).map Grid.toRows)
private def box26376_0_gram21_run0 : Option (Grid 12) := box26376_0_gram21_run0Rows.map Grid.ofRows
private theorem box26376_0_gram21_run0_eq : (box26376_0_gram19_right.bind (run row26376Orientation.signs 31 0x312032b921a892a7a297a9b3ba83b95392535361b261a261826152612160a395a9b386b365b163b153b1a68163416041a3b882b661b5b16586b165b1ba81)) = box26376_0_gram21_run0 := by decide +kernel

private theorem box26376_0_gram21_run : box26376_0_gram19_right.bind (run row26376Orientation.signs 31 0x312032b921a892a7a297a9b3ba83b95392535361b261a261826152612160a395a9b386b365b163b153b1a68163416041a3b882b661b5b16586b165b1ba81) = box26376_0_gram21_run0 :=
  box26376_0_gram21_run0_eq

def box26376_0_gram21 : Tree 12 := .close 31 0x312032b921a892a7a297a9b3ba83b95392535361b261a261826152612160a395a9b386b365b163b153b1a68163416041a3b882b661b5b16586b165b1ba81
private theorem box26376_0_gram21_checked : box26376_0_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box26376_0_gram21_run (by decide +kernel)

def box26376_0_gram19 : Tree 12 := .split 1 0xa3b8 1 11 (122689624120883) box26376_0_gram20 box26376_0_gram21
private theorem box26376_0_gram19_checked : box26376_0_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box26376_0_gram19_run box26376_0_gram19_left_eq box26376_0_gram19_right_eq box26376_0_gram20_checked box26376_0_gram21_checked

private def box26376_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram18_right.bind (run row26376Orientation.signs 6 0x82b3321021b0b093b953b031))).map Grid.toRows)
private def box26376_0_gram22_run0 : Option (Grid 12) := box26376_0_gram22_run0Rows.map Grid.ofRows
private theorem box26376_0_gram22_run0_eq : (box26376_0_gram18_right.bind (run row26376Orientation.signs 6 0x82b3321021b0b093b953b031)) = box26376_0_gram22_run0 := by decide +kernel

private theorem box26376_0_gram22_run : box26376_0_gram18_right.bind (run row26376Orientation.signs 6 0x82b3321021b0b093b953b031) = box26376_0_gram22_run0 :=
  box26376_0_gram22_run0_eq

private def box26376_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram22_run0 0 0 1 11 (122689624120883) false).map Grid.toRows)
private def box26376_0_gram22_left : Option (Grid 12) := box26376_0_gram22_leftRows.map Grid.ofRows
private theorem box26376_0_gram22_left_eq : splitChild? row26376Orientation.signs box26376_0_gram22_run0 0 0 1 11 (122689624120883) false = box26376_0_gram22_left := by decide +kernel

private def box26376_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_0_gram22_run0 0 0 1 11 (122689624120883) true).map Grid.toRows)
private def box26376_0_gram22_right : Option (Grid 12) := box26376_0_gram22_rightRows.map Grid.ofRows
private theorem box26376_0_gram22_right_eq : splitChild? row26376Orientation.signs box26376_0_gram22_run0 0 0 1 11 (122689624120883) true = box26376_0_gram22_right := by decide +kernel

private def box26376_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram22_left.bind (run row26376Orientation.signs 21 0x21a8a29792b3a9b182a1b261a261826121b0a29782b692b391b3b953a9b186b153b1ba81b261b03121b0))).map Grid.toRows)
private def box26376_0_gram23_run0 : Option (Grid 12) := box26376_0_gram23_run0Rows.map Grid.ofRows
private theorem box26376_0_gram23_run0_eq : (box26376_0_gram22_left.bind (run row26376Orientation.signs 21 0x21a8a29792b3a9b182a1b261a261826121b0a29782b692b391b3b953a9b186b153b1ba81b261b03121b0)) = box26376_0_gram23_run0 := by decide +kernel

private theorem box26376_0_gram23_run : box26376_0_gram22_left.bind (run row26376Orientation.signs 21 0x21a8a29792b3a9b182a1b261a261826121b0a29782b692b391b3b953a9b186b153b1ba81b261b03121b0) = box26376_0_gram23_run0 :=
  box26376_0_gram23_run0_eq

def box26376_0_gram23 : Tree 12 := .close 21 0x21a8a29792b3a9b182a1b261a261826121b0a29782b692b391b3b953a9b186b153b1ba81b261b03121b0
private theorem box26376_0_gram23_checked : box26376_0_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box26376_0_gram23_run (by decide +kernel)

private def box26376_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram22_right.bind (run row26376Orientation.signs 32 0x21a8a297a16565b392b3b953a972a9b15361b261a2618261a62121b03210a297b16592b3a9b165b163b1b261a2616341b03121b082b661b5b16591b3b95365b153b1b031))).map Grid.toRows)
private def box26376_0_gram24_run0 : Option (Grid 12) := box26376_0_gram24_run0Rows.map Grid.ofRows
private theorem box26376_0_gram24_run0_eq : (box26376_0_gram22_right.bind (run row26376Orientation.signs 32 0x21a8a297a16565b392b3b953a972a9b15361b261a2618261a62121b03210a297b16592b3a9b165b163b1b261a2616341b03121b082b661b5b16591b3b95365b153b1b031)) = box26376_0_gram24_run0 := by decide +kernel

private def box26376_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_0_gram24_run0.bind (run row26376Orientation.signs 2 0x21a8a297))).map Grid.toRows)
private def box26376_0_gram24_run32 : Option (Grid 12) := box26376_0_gram24_run32Rows.map Grid.ofRows
private theorem box26376_0_gram24_run32_eq : (box26376_0_gram24_run0.bind (run row26376Orientation.signs 2 0x21a8a297)) = box26376_0_gram24_run32 := by decide +kernel

private theorem box26376_0_gram24_run : box26376_0_gram22_right.bind (run row26376Orientation.signs 34 0x21a8a297a16565b392b3b953a972a9b15361b261a2618261a62121b03210a297b16592b3a9b165b163b1b261a2616341b03121b082b661b5b16591b3b95365b153b1b031) = box26376_0_gram24_run32 :=
  run_from_eq row26376Orientation.signs 32 2 0x21a8a297a16565b392b3b953a972a9b15361b261a2618261a62121b03210a297b16592b3a9b165b163b1b261a2616341b03121b082b661b5b16591b3b95365b153b1b031 box26376_0_gram24_run0_eq (box26376_0_gram24_run32_eq)

def box26376_0_gram24 : Tree 12 := .close 34 0x21a8a297a16565b392b3b953a972a9b15361b261a2618261a62121b03210a297b16592b3a9b165b163b1b261a2616341b03121b082b661b5b16591b3b95365b153b1b031
private theorem box26376_0_gram24_checked : box26376_0_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box26376_0_gram24_run (by decide +kernel)

def box26376_0_gram22 : Tree 12 := .split 6 0x82b3321021b0b093b953b031 1 11 (122689624120883) box26376_0_gram23 box26376_0_gram24
private theorem box26376_0_gram22_checked : box26376_0_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box26376_0_gram22_run box26376_0_gram22_left_eq box26376_0_gram22_right_eq box26376_0_gram23_checked box26376_0_gram24_checked

def box26376_0_gram18 : Tree 12 := .split 8 0xb16565b1a681a6b861b586b1ba81b261 3 11 (-35928866894396) box26376_0_gram19 box26376_0_gram22
private theorem box26376_0_gram18_checked : box26376_0_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box26376_0_gram18_run box26376_0_gram18_left_eq box26376_0_gram18_right_eq box26376_0_gram19_checked box26376_0_gram22_checked

def box26376_0_gram12 : Tree 12 := .split 0 0x0 1 11 (109957387105416) box26376_0_gram13 box26376_0_gram18
private theorem box26376_0_gram12_checked : box26376_0_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box26376_0_gram12_run box26376_0_gram12_left_eq box26376_0_gram12_right_eq box26376_0_gram13_checked box26376_0_gram18_checked

def box26376_0_gram8 : Tree 12 := .split 2 0xb261b041 3 11 (-58247855714882) box26376_0_gram9 box26376_0_gram12
private theorem box26376_0_gram8_checked : box26376_0_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box26376_0_gram8_run box26376_0_gram8_left_eq box26376_0_gram8_right_eq box26376_0_gram9_checked box26376_0_gram12_checked

def box26376_0_gram6 : Tree 12 := .split 0 0x0 1 11 (80761807883180) box26376_0_gram7 box26376_0_gram8
private theorem box26376_0_gram6_checked : box26376_0_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_0_gram6_run box26376_0_gram6_left_eq box26376_0_gram6_right_eq box26376_0_gram7_checked box26376_0_gram8_checked

def box26376_0_gram0 : Tree 12 := .split 6 0x321091b5b165216090436031 3 11 (-102885833355853) box26376_0_gram1 box26376_0_gram6
private theorem box26376_0_gram0_checked : box26376_0_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_0_start = true :=
  Tree.checkToFrom_split_eq box26376_0_gram0_run box26376_0_gram0_left_eq box26376_0_gram0_right_eq box26376_0_gram1_checked box26376_0_gram6_checked

def box26376_0 : CoherenceTree 12 := .box box26376_0_gram0

theorem box26376_0_checked : box26376_0.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box26376_0_gram0)
    box26376_0_start_eq box26376_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
