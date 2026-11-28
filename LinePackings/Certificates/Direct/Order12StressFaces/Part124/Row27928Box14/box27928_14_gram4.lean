module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.Bounds

/-! # Gram checks for row 27928 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_14_gram4_run : box27928_14_gram3_left.bind (run row27928Orientation.signs 0 0x0) = box27928_14_gram3_left :=
  run_from_zero row27928Orientation.signs 0 box27928_14_gram3_left

private def box27928_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram3_left 0 0 1 9 (53503242677639) false).map Grid.toRows)
private def box27928_14_gram4_left : Option (Grid 12) := box27928_14_gram4_leftRows.map Grid.ofRows
private theorem box27928_14_gram4_left_eq : splitChild? row27928Orientation.signs box27928_14_gram3_left 0 0 1 9 (53503242677639) false = box27928_14_gram4_left := by decide +kernel

private def box27928_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram3_left 0 0 1 9 (53503242677639) true).map Grid.toRows)
private def box27928_14_gram4_right : Option (Grid 12) := box27928_14_gram4_rightRows.map Grid.ofRows
private theorem box27928_14_gram4_right_eq : splitChild? row27928Orientation.signs box27928_14_gram3_left 0 0 1 9 (53503242677639) true = box27928_14_gram4_right := by decide +kernel

private def box27928_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram4_left.bind (run row27928Orientation.signs 8 0x619363b8b398b986b653869181936391))).map Grid.toRows)
private def box27928_14_gram5_run0 : Option (Grid 12) := box27928_14_gram5_run0Rows.map Grid.ofRows
private theorem box27928_14_gram5_run0_eq : (box27928_14_gram4_left.bind (run row27928Orientation.signs 8 0x619363b8b398b986b653869181936391)) = box27928_14_gram5_run0 := by decide +kernel

private theorem box27928_14_gram5_run : box27928_14_gram4_left.bind (run row27928Orientation.signs 8 0x619363b8b398b986b653869181936391) = box27928_14_gram5_run0 :=
  box27928_14_gram5_run0_eq

def box27928_14_gram5 : Tree 12 := .close 8 0x619363b8b398b986b653869181936391
private theorem box27928_14_gram5_checked : box27928_14_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram5_run (by decide +kernel)

private def box27928_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram4_right.bind (run row27928Orientation.signs 5 0xb398b986819386919031))).map Grid.toRows)
private def box27928_14_gram6_run0 : Option (Grid 12) := box27928_14_gram6_run0Rows.map Grid.ofRows
private theorem box27928_14_gram6_run0_eq : (box27928_14_gram4_right.bind (run row27928Orientation.signs 5 0xb398b986819386919031)) = box27928_14_gram6_run0 := by decide +kernel

private theorem box27928_14_gram6_run : box27928_14_gram4_right.bind (run row27928Orientation.signs 5 0xb398b986819386919031) = box27928_14_gram6_run0 :=
  box27928_14_gram6_run0_eq

private def box27928_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram6_run0 0 0 1 6 (46072873809374) false).map Grid.toRows)
private def box27928_14_gram6_left : Option (Grid 12) := box27928_14_gram6_leftRows.map Grid.ofRows
private theorem box27928_14_gram6_left_eq : splitChild? row27928Orientation.signs box27928_14_gram6_run0 0 0 1 6 (46072873809374) false = box27928_14_gram6_left := by decide +kernel

private def box27928_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram6_run0 0 0 1 6 (46072873809374) true).map Grid.toRows)
private def box27928_14_gram6_right : Option (Grid 12) := box27928_14_gram6_rightRows.map Grid.ofRows
private theorem box27928_14_gram6_right_eq : splitChild? row27928Orientation.signs box27928_14_gram6_run0 0 0 1 6 (46072873809374) true = box27928_14_gram6_right := by decide +kernel

private def box27928_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram6_left.bind (run row27928Orientation.signs 14 0x619363b8b398b986b983b653536163b8b398b986b983b65386915361))).map Grid.toRows)
private def box27928_14_gram7_run0 : Option (Grid 12) := box27928_14_gram7_run0Rows.map Grid.ofRows
private theorem box27928_14_gram7_run0_eq : (box27928_14_gram6_left.bind (run row27928Orientation.signs 14 0x619363b8b398b986b983b653536163b8b398b986b983b65386915361)) = box27928_14_gram7_run0 := by decide +kernel

private theorem box27928_14_gram7_run : box27928_14_gram6_left.bind (run row27928Orientation.signs 14 0x619363b8b398b986b983b653536163b8b398b986b983b65386915361) = box27928_14_gram7_run0 :=
  box27928_14_gram7_run0_eq

def box27928_14_gram7 : Tree 12 := .close 14 0x619363b8b398b986b983b653536163b8b398b986b983b65386915361
private theorem box27928_14_gram7_checked : box27928_14_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram7_run (by decide +kernel)

private def box27928_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram6_right.bind (run row27928Orientation.signs 32 0xb398b986b186b983409194a0b698b398b986b983b698b398b986b983409194a0b698b398b986b983409194a0b698b398b986b983b698b398b986b9834091b698b398b983b398b986b698b98394a1a09192615061a0316031219063b8b398a196b986b9838691))).map Grid.toRows)
private def box27928_14_gram8_run0 : Option (Grid 12) := box27928_14_gram8_run0Rows.map Grid.ofRows
private theorem box27928_14_gram8_run0_eq : (box27928_14_gram6_right.bind (run row27928Orientation.signs 32 0xb398b986b186b983409194a0b698b398b986b983b698b398b986b983409194a0b698b398b986b983409194a0b698b398b986b983b698b398b986b9834091b698b398b983b398b986b698b98394a1a09192615061a0316031219063b8b398a196b986b9838691)) = box27928_14_gram8_run0 := by decide +kernel

private def box27928_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram8_run0.bind (run row27928Orientation.signs 19 0xb398b986b186b983409194a0b698b398b986b983b698b398b986b983409194a0b698b398b986))).map Grid.toRows)
private def box27928_14_gram8_run32 : Option (Grid 12) := box27928_14_gram8_run32Rows.map Grid.ofRows
private theorem box27928_14_gram8_run32_eq : (box27928_14_gram8_run0.bind (run row27928Orientation.signs 19 0xb398b986b186b983409194a0b698b398b986b983b698b398b986b983409194a0b698b398b986)) = box27928_14_gram8_run32 := by decide +kernel

private theorem box27928_14_gram8_run : box27928_14_gram6_right.bind (run row27928Orientation.signs 51 0xb398b986b186b983409194a0b698b398b986b983b698b398b986b983409194a0b698b398b986b983409194a0b698b398b986b983b698b398b986b9834091b698b398b983b398b986b698b98394a1a09192615061a0316031219063b8b398a196b986b9838691) = box27928_14_gram8_run32 :=
  run_from_eq row27928Orientation.signs 32 19 0xb398b986b186b983409194a0b698b398b986b983b698b398b986b983409194a0b698b398b986b983409194a0b698b398b986b983b698b398b986b9834091b698b398b983b398b986b698b98394a1a09192615061a0316031219063b8b398a196b986b9838691 box27928_14_gram8_run0_eq (box27928_14_gram8_run32_eq)

private def box27928_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram8_run32 0 0 1 9 (63896104601122) false).map Grid.toRows)
private def box27928_14_gram8_left : Option (Grid 12) := box27928_14_gram8_leftRows.map Grid.ofRows
private theorem box27928_14_gram8_left_eq : splitChild? row27928Orientation.signs box27928_14_gram8_run32 0 0 1 9 (63896104601122) false = box27928_14_gram8_left := by decide +kernel

private def box27928_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram8_run32 0 0 1 9 (63896104601122) true).map Grid.toRows)
private def box27928_14_gram8_right : Option (Grid 12) := box27928_14_gram8_rightRows.map Grid.ofRows
private theorem box27928_14_gram8_right_eq : splitChild? row27928Orientation.signs box27928_14_gram8_run32 0 0 1 9 (63896104601122) true = box27928_14_gram8_right := by decide +kernel

private def box27928_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram8_left.bind (run row27928Orientation.signs 14 0x42b7b274429194a0b490b2902190b083a091809140919261b0519031))).map Grid.toRows)
private def box27928_14_gram9_run0 : Option (Grid 12) := box27928_14_gram9_run0Rows.map Grid.ofRows
private theorem box27928_14_gram9_run0_eq : (box27928_14_gram8_left.bind (run row27928Orientation.signs 14 0x42b7b274429194a0b490b2902190b083a091809140919261b0519031)) = box27928_14_gram9_run0 := by decide +kernel

private theorem box27928_14_gram9_run : box27928_14_gram8_left.bind (run row27928Orientation.signs 14 0x42b7b274429194a0b490b2902190b083a091809140919261b0519031) = box27928_14_gram9_run0 :=
  box27928_14_gram9_run0_eq

def box27928_14_gram9 : Tree 12 := .close 14 0x42b7b274429194a0b490b2902190b083a091809140919261b0519031
private theorem box27928_14_gram9_checked : box27928_14_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram9_run (by decide +kernel)

private def box27928_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram8_right.bind (run row27928Orientation.signs 29 0x906260424091926142909240942042b7b27464914291409194a0b490b2902190b986b983b0838691a0918091609140919261b051903194a02190))).map Grid.toRows)
private def box27928_14_gram10_run0 : Option (Grid 12) := box27928_14_gram10_run0Rows.map Grid.ofRows
private theorem box27928_14_gram10_run0_eq : (box27928_14_gram8_right.bind (run row27928Orientation.signs 29 0x906260424091926142909240942042b7b27464914291409194a0b490b2902190b986b983b0838691a0918091609140919261b051903194a02190)) = box27928_14_gram10_run0 := by decide +kernel

private theorem box27928_14_gram10_run : box27928_14_gram8_right.bind (run row27928Orientation.signs 29 0x906260424091926142909240942042b7b27464914291409194a0b490b2902190b986b983b0838691a0918091609140919261b051903194a02190) = box27928_14_gram10_run0 :=
  box27928_14_gram10_run0_eq

def box27928_14_gram10 : Tree 12 := .close 29 0x906260424091926142909240942042b7b27464914291409194a0b490b2902190b986b983b0838691a0918091609140919261b051903194a02190
private theorem box27928_14_gram10_checked : box27928_14_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram10_run (by decide +kernel)

def box27928_14_gram8 : Tree 12 := .split 51 0xb398b986b186b983409194a0b698b398b986b983b698b398b986b983409194a0b698b398b986b983409194a0b698b398b986b983b698b398b986b9834091b698b398b983b398b986b698b98394a1a09192615061a0316031219063b8b398a196b986b9838691 1 9 (63896104601122) box27928_14_gram9 box27928_14_gram10
private theorem box27928_14_gram8_checked : box27928_14_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram8_run box27928_14_gram8_left_eq box27928_14_gram8_right_eq box27928_14_gram9_checked box27928_14_gram10_checked

def box27928_14_gram6 : Tree 12 := .split 5 0xb398b986819386919031 1 6 (46072873809374) box27928_14_gram7 box27928_14_gram8
private theorem box27928_14_gram6_checked : box27928_14_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram6_run box27928_14_gram6_left_eq box27928_14_gram6_right_eq box27928_14_gram7_checked box27928_14_gram8_checked

def box27928_14_gram4 : Tree 12 := .split 0 0x0 1 9 (53503242677639) box27928_14_gram5 box27928_14_gram6
theorem box27928_14_gram4_checked : box27928_14_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram4_run box27928_14_gram4_left_eq box27928_14_gram4_right_eq box27928_14_gram5_checked box27928_14_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
