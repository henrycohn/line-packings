module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27928 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27928_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27928Pattern row27928Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27928_2_start : Option (Grid 12) := box27928_2_startRows.map Grid.ofRows
private theorem box27928_2_start_eq : (some (angleStart row27928Pattern row27928Cuts (204526754952379, 204896190859312))) = box27928_2_start := by decide +kernel

private def box27928_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_start.bind (run row27928Orientation.signs 3 0x2130b398b653))).map Grid.toRows)
private def box27928_2_gram0_run0 : Option (Grid 12) := box27928_2_gram0_run0Rows.map Grid.ofRows
private theorem box27928_2_gram0_run0_eq : (box27928_2_start.bind (run row27928Orientation.signs 3 0x2130b398b653)) = box27928_2_gram0_run0 := by decide +kernel

private theorem box27928_2_gram0_run : box27928_2_start.bind (run row27928Orientation.signs 3 0x2130b398b653) = box27928_2_gram0_run0 :=
  box27928_2_gram0_run0_eq

private def box27928_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram0_run0 0 0 1 6 (108368181823509) false).map Grid.toRows)
private def box27928_2_gram0_left : Option (Grid 12) := box27928_2_gram0_leftRows.map Grid.ofRows
private theorem box27928_2_gram0_left_eq : splitChild? row27928Orientation.signs box27928_2_gram0_run0 0 0 1 6 (108368181823509) false = box27928_2_gram0_left := by decide +kernel

private def box27928_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram0_run0 0 0 1 6 (108368181823509) true).map Grid.toRows)
private def box27928_2_gram0_right : Option (Grid 12) := box27928_2_gram0_rightRows.map Grid.ofRows
private theorem box27928_2_gram0_right_eq : splitChild? row27928Orientation.signs box27928_2_gram0_run0 0 0 1 6 (108368181823509) true = box27928_2_gram0_right := by decide +kernel

private theorem box27928_2_gram1_run : box27928_2_gram0_left.bind (run row27928Orientation.signs 0 0x0) = box27928_2_gram0_left :=
  run_from_zero row27928Orientation.signs 0 box27928_2_gram0_left

private def box27928_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram0_left 0 0 1 9 (112690954108126) false).map Grid.toRows)
private def box27928_2_gram1_left : Option (Grid 12) := box27928_2_gram1_leftRows.map Grid.ofRows
private theorem box27928_2_gram1_left_eq : splitChild? row27928Orientation.signs box27928_2_gram0_left 0 0 1 9 (112690954108126) false = box27928_2_gram1_left := by decide +kernel

private def box27928_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram0_left 0 0 1 9 (112690954108126) true).map Grid.toRows)
private def box27928_2_gram1_right : Option (Grid 12) := box27928_2_gram1_rightRows.map Grid.ofRows
private theorem box27928_2_gram1_right_eq : splitChild? row27928Orientation.signs box27928_2_gram0_left 0 0 1 9 (112690954108126) true = box27928_2_gram1_right := by decide +kernel

private def box27928_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram1_left.bind (run row27928Orientation.signs 2 0x82308091))).map Grid.toRows)
private def box27928_2_gram2_run0 : Option (Grid 12) := box27928_2_gram2_run0Rows.map Grid.ofRows
private theorem box27928_2_gram2_run0_eq : (box27928_2_gram1_left.bind (run row27928Orientation.signs 2 0x82308091)) = box27928_2_gram2_run0 := by decide +kernel

private theorem box27928_2_gram2_run : box27928_2_gram1_left.bind (run row27928Orientation.signs 2 0x82308091) = box27928_2_gram2_run0 :=
  box27928_2_gram2_run0_eq

private def box27928_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram2_run0 0 0 1 6 (62060855873697) false).map Grid.toRows)
private def box27928_2_gram2_left : Option (Grid 12) := box27928_2_gram2_leftRows.map Grid.ofRows
private theorem box27928_2_gram2_left_eq : splitChild? row27928Orientation.signs box27928_2_gram2_run0 0 0 1 6 (62060855873697) false = box27928_2_gram2_left := by decide +kernel

private def box27928_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram2_run0 0 0 1 6 (62060855873697) true).map Grid.toRows)
private def box27928_2_gram2_right : Option (Grid 12) := box27928_2_gram2_rightRows.map Grid.ofRows
private theorem box27928_2_gram2_right_eq : splitChild? row27928Orientation.signs box27928_2_gram2_run0 0 0 1 6 (62060855873697) true = box27928_2_gram2_right := by decide +kernel

private theorem box27928_2_gram3_run : box27928_2_gram2_left.bind (run row27928Orientation.signs 0 0x0) = box27928_2_gram2_left :=
  run_from_zero row27928Orientation.signs 0 box27928_2_gram2_left

private def box27928_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram2_left 0 0 1 9 (66588335732533) false).map Grid.toRows)
private def box27928_2_gram3_left : Option (Grid 12) := box27928_2_gram3_leftRows.map Grid.ofRows
private theorem box27928_2_gram3_left_eq : splitChild? row27928Orientation.signs box27928_2_gram2_left 0 0 1 9 (66588335732533) false = box27928_2_gram3_left := by decide +kernel

private def box27928_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram2_left 0 0 1 9 (66588335732533) true).map Grid.toRows)
private def box27928_2_gram3_right : Option (Grid 12) := box27928_2_gram3_rightRows.map Grid.ofRows
private theorem box27928_2_gram3_right_eq : splitChild? row27928Orientation.signs box27928_2_gram2_left 0 0 1 9 (66588335732533) true = box27928_2_gram3_right := by decide +kernel

private def box27928_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram3_left.bind (run row27928Orientation.signs 7 0x3210b398b9832190b398b9868691))).map Grid.toRows)
private def box27928_2_gram4_run0 : Option (Grid 12) := box27928_2_gram4_run0Rows.map Grid.ofRows
private theorem box27928_2_gram4_run0_eq : (box27928_2_gram3_left.bind (run row27928Orientation.signs 7 0x3210b398b9832190b398b9868691)) = box27928_2_gram4_run0 := by decide +kernel

private theorem box27928_2_gram4_run : box27928_2_gram3_left.bind (run row27928Orientation.signs 7 0x3210b398b9832190b398b9868691) = box27928_2_gram4_run0 :=
  box27928_2_gram4_run0_eq

private def box27928_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram4_run0 0 0 1 6 (38907192898791) false).map Grid.toRows)
private def box27928_2_gram4_left : Option (Grid 12) := box27928_2_gram4_leftRows.map Grid.ofRows
private theorem box27928_2_gram4_left_eq : splitChild? row27928Orientation.signs box27928_2_gram4_run0 0 0 1 6 (38907192898791) false = box27928_2_gram4_left := by decide +kernel

private def box27928_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram4_run0 0 0 1 6 (38907192898791) true).map Grid.toRows)
private def box27928_2_gram4_right : Option (Grid 12) := box27928_2_gram4_rightRows.map Grid.ofRows
private theorem box27928_2_gram4_right_eq : splitChild? row27928Orientation.signs box27928_2_gram4_run0 0 0 1 6 (38907192898791) true = box27928_2_gram4_right := by decide +kernel

private def box27928_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram4_left.bind (run row27928Orientation.signs 32 0xb47242919261b25194b0b4a094a021303210ba96a096ba86b186b983b283b083908391638163b653b0538691a09180918261526132618061506160316021213063b8b398b986a186b9838163b6538691536132616351))).map Grid.toRows)
private def box27928_2_gram5_run0 : Option (Grid 12) := box27928_2_gram5_run0Rows.map Grid.ofRows
private theorem box27928_2_gram5_run0_eq : (box27928_2_gram4_left.bind (run row27928Orientation.signs 32 0xb47242919261b25194b0b4a094a021303210ba96a096ba86b186b983b283b083908391638163b653b0538691a09180918261526132618061506160316021213063b8b398b986a186b9838163b6538691536132616351)) = box27928_2_gram5_run0 := by decide +kernel

private def box27928_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram5_run0.bind (run row27928Orientation.signs 11 0xb47242919261b25194b0b4a094a021303210ba96a096))).map Grid.toRows)
private def box27928_2_gram5_run32 : Option (Grid 12) := box27928_2_gram5_run32Rows.map Grid.ofRows
private theorem box27928_2_gram5_run32_eq : (box27928_2_gram5_run0.bind (run row27928Orientation.signs 11 0xb47242919261b25194b0b4a094a021303210ba96a096)) = box27928_2_gram5_run32 := by decide +kernel

private theorem box27928_2_gram5_run : box27928_2_gram4_left.bind (run row27928Orientation.signs 43 0xb47242919261b25194b0b4a094a021303210ba96a096ba86b186b983b283b083908391638163b653b0538691a09180918261526132618061506160316021213063b8b398b986a186b9838163b6538691536132616351) = box27928_2_gram5_run32 :=
  run_from_eq row27928Orientation.signs 32 11 0xb47242919261b25194b0b4a094a021303210ba96a096ba86b186b983b283b083908391638163b653b0538691a09180918261526132618061506160316021213063b8b398b986a186b9838163b6538691536132616351 box27928_2_gram5_run0_eq (box27928_2_gram5_run32_eq)

def box27928_2_gram5 : Tree 12 := .close 43 0xb47242919261b25194b0b4a094a021303210ba96a096ba86b186b983b283b083908391638163b653b0538691a09180918261526132618061506160316021213063b8b398b986a186b9838163b6538691536132616351
private theorem box27928_2_gram5_checked : box27928_2_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_2_gram5_run (by decide +kernel)

private def box27928_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram4_right.bind (run row27928Orientation.signs 32 0xb386b983b653b051b386b186b653b386b653b386b653b386b6533210b386b65394a02190b386b083b65394a18691a09180919261a031b386a1868163b653869150616031))).map Grid.toRows)
private def box27928_2_gram6_run0 : Option (Grid 12) := box27928_2_gram6_run0Rows.map Grid.ofRows
private theorem box27928_2_gram6_run0_eq : (box27928_2_gram4_right.bind (run row27928Orientation.signs 32 0xb386b983b653b051b386b186b653b386b653b386b653b386b6533210b386b65394a02190b386b083b65394a18691a09180919261a031b386a1868163b653869150616031)) = box27928_2_gram6_run0 := by decide +kernel

private def box27928_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram6_run0.bind (run row27928Orientation.signs 2 0xb386b983))).map Grid.toRows)
private def box27928_2_gram6_run32 : Option (Grid 12) := box27928_2_gram6_run32Rows.map Grid.ofRows
private theorem box27928_2_gram6_run32_eq : (box27928_2_gram6_run0.bind (run row27928Orientation.signs 2 0xb386b983)) = box27928_2_gram6_run32 := by decide +kernel

private theorem box27928_2_gram6_run : box27928_2_gram4_right.bind (run row27928Orientation.signs 34 0xb386b983b653b051b386b186b653b386b653b386b653b386b6533210b386b65394a02190b386b083b65394a18691a09180919261a031b386a1868163b653869150616031) = box27928_2_gram6_run32 :=
  run_from_eq row27928Orientation.signs 32 2 0xb386b983b653b051b386b186b653b386b653b386b653b386b6533210b386b65394a02190b386b083b65394a18691a09180919261a031b386a1868163b653869150616031 box27928_2_gram6_run0_eq (box27928_2_gram6_run32_eq)

private def box27928_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram6_run32 0 0 1 9 (43537026544736) false).map Grid.toRows)
private def box27928_2_gram6_left : Option (Grid 12) := box27928_2_gram6_leftRows.map Grid.ofRows
private theorem box27928_2_gram6_left_eq : splitChild? row27928Orientation.signs box27928_2_gram6_run32 0 0 1 9 (43537026544736) false = box27928_2_gram6_left := by decide +kernel

private def box27928_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram6_run32 0 0 1 9 (43537026544736) true).map Grid.toRows)
private def box27928_2_gram6_right : Option (Grid 12) := box27928_2_gram6_rightRows.map Grid.ofRows
private theorem box27928_2_gram6_right_eq : splitChild? row27928Orientation.signs box27928_2_gram6_run32 0 0 1 9 (43537026544736) true = box27928_2_gram6_right := by decide +kernel

private def box27928_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram6_left.bind (run row27928Orientation.signs 10 0x942042b7b28394a18291429192613261b4902190))).map Grid.toRows)
private def box27928_2_gram7_run0 : Option (Grid 12) := box27928_2_gram7_run0Rows.map Grid.ofRows
private theorem box27928_2_gram7_run0_eq : (box27928_2_gram6_left.bind (run row27928Orientation.signs 10 0x942042b7b28394a18291429192613261b4902190)) = box27928_2_gram7_run0 := by decide +kernel

private theorem box27928_2_gram7_run : box27928_2_gram6_left.bind (run row27928Orientation.signs 10 0x942042b7b28394a18291429192613261b4902190) = box27928_2_gram7_run0 :=
  box27928_2_gram7_run0_eq

def box27928_2_gram7 : Tree 12 := .close 10 0x942042b7b28394a18291429192613261b4902190
private theorem box27928_2_gram7_checked : box27928_2_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27928_2_gram7_run (by decide +kernel)

private def box27928_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram6_right.bind (run row27928Orientation.signs 10 0x942194a0219042b7b2838291a0919031b4902190))).map Grid.toRows)
private def box27928_2_gram8_run0 : Option (Grid 12) := box27928_2_gram8_run0Rows.map Grid.ofRows
private theorem box27928_2_gram8_run0_eq : (box27928_2_gram6_right.bind (run row27928Orientation.signs 10 0x942194a0219042b7b2838291a0919031b4902190)) = box27928_2_gram8_run0 := by decide +kernel

private theorem box27928_2_gram8_run : box27928_2_gram6_right.bind (run row27928Orientation.signs 10 0x942194a0219042b7b2838291a0919031b4902190) = box27928_2_gram8_run0 :=
  box27928_2_gram8_run0_eq

def box27928_2_gram8 : Tree 12 := .close 10 0x942194a0219042b7b2838291a0919031b4902190
private theorem box27928_2_gram8_checked : box27928_2_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27928_2_gram8_run (by decide +kernel)

def box27928_2_gram6 : Tree 12 := .split 34 0xb386b983b653b051b386b186b653b386b653b386b653b386b6533210b386b65394a02190b386b083b65394a18691a09180919261a031b386a1868163b653869150616031 1 9 (43537026544736) box27928_2_gram7 box27928_2_gram8
private theorem box27928_2_gram6_checked : box27928_2_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27928_2_gram6_run box27928_2_gram6_left_eq box27928_2_gram6_right_eq box27928_2_gram7_checked box27928_2_gram8_checked

def box27928_2_gram4 : Tree 12 := .split 7 0x3210b398b9832190b398b9868691 1 6 (38907192898791) box27928_2_gram5 box27928_2_gram6
private theorem box27928_2_gram4_checked : box27928_2_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_2_gram4_run box27928_2_gram4_left_eq box27928_2_gram4_right_eq box27928_2_gram5_checked box27928_2_gram6_checked

private def box27928_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram3_right.bind (run row27928Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box27928_2_gram9_run0 : Option (Grid 12) := box27928_2_gram9_run0Rows.map Grid.ofRows
private theorem box27928_2_gram9_run0_eq : (box27928_2_gram3_right.bind (run row27928Orientation.signs 2 0x81939031)) = box27928_2_gram9_run0 := by decide +kernel

private theorem box27928_2_gram9_run : box27928_2_gram3_right.bind (run row27928Orientation.signs 2 0x81939031) = box27928_2_gram9_run0 :=
  box27928_2_gram9_run0_eq

private def box27928_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram9_run0 0 0 1 6 (38907192898791) false).map Grid.toRows)
private def box27928_2_gram9_left : Option (Grid 12) := box27928_2_gram9_leftRows.map Grid.ofRows
private theorem box27928_2_gram9_left_eq : splitChild? row27928Orientation.signs box27928_2_gram9_run0 0 0 1 6 (38907192898791) false = box27928_2_gram9_left := by decide +kernel

private def box27928_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram9_run0 0 0 1 6 (38907192898791) true).map Grid.toRows)
private def box27928_2_gram9_right : Option (Grid 12) := box27928_2_gram9_rightRows.map Grid.ofRows
private theorem box27928_2_gram9_right_eq : splitChild? row27928Orientation.signs box27928_2_gram9_run0 0 0 1 6 (38907192898791) true = box27928_2_gram9_right := by decide +kernel

private def box27928_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram9_left.bind (run row27928Orientation.signs 24 0x21303210326121303210a0963261213032103261213032612130326121303210a1868693b65386915361506163516031))).map Grid.toRows)
private def box27928_2_gram10_run0 : Option (Grid 12) := box27928_2_gram10_run0Rows.map Grid.ofRows
private theorem box27928_2_gram10_run0_eq : (box27928_2_gram9_left.bind (run row27928Orientation.signs 24 0x21303210326121303210a0963261213032103261213032612130326121303210a1868693b65386915361506163516031)) = box27928_2_gram10_run0 := by decide +kernel

private theorem box27928_2_gram10_run : box27928_2_gram9_left.bind (run row27928Orientation.signs 24 0x21303210326121303210a0963261213032103261213032612130326121303210a1868693b65386915361506163516031) = box27928_2_gram10_run0 :=
  box27928_2_gram10_run0_eq

private def box27928_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram10_run0 0 0 1 9 (89639644920329) false).map Grid.toRows)
private def box27928_2_gram10_left : Option (Grid 12) := box27928_2_gram10_leftRows.map Grid.ofRows
private theorem box27928_2_gram10_left_eq : splitChild? row27928Orientation.signs box27928_2_gram10_run0 0 0 1 9 (89639644920329) false = box27928_2_gram10_left := by decide +kernel

private def box27928_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram10_run0 0 0 1 9 (89639644920329) true).map Grid.toRows)
private def box27928_2_gram10_right : Option (Grid 12) := box27928_2_gram10_rightRows.map Grid.ofRows
private theorem box27928_2_gram10_right_eq : splitChild? row27928Orientation.signs box27928_2_gram10_run0 0 0 1 9 (89639644920329) true = box27928_2_gram10_right := by decide +kernel

private def box27928_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram10_left.bind (run row27928Orientation.signs 32 0xb094b074b9837082b47242918261b25194a0b490b398b986b186b685b065b983b283a0628691a2913291a0918091409185619261826152618531602194a02190b398a296b986a186b6858193b08385638691a09180919261903121303210))).map Grid.toRows)
private def box27928_2_gram11_run0 : Option (Grid 12) := box27928_2_gram11_run0Rows.map Grid.ofRows
private theorem box27928_2_gram11_run0_eq : (box27928_2_gram10_left.bind (run row27928Orientation.signs 32 0xb094b074b9837082b47242918261b25194a0b490b398b986b186b685b065b983b283a0628691a2913291a0918091409185619261826152618531602194a02190b398a296b986a186b6858193b08385638691a09180919261903121303210)) = box27928_2_gram11_run0 := by decide +kernel

private def box27928_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram11_run0.bind (run row27928Orientation.signs 15 0xb094b074b9837082b47242918261b25194a0b490b398b986b186b685b065))).map Grid.toRows)
private def box27928_2_gram11_run32 : Option (Grid 12) := box27928_2_gram11_run32Rows.map Grid.ofRows
private theorem box27928_2_gram11_run32_eq : (box27928_2_gram11_run0.bind (run row27928Orientation.signs 15 0xb094b074b9837082b47242918261b25194a0b490b398b986b186b685b065)) = box27928_2_gram11_run32 := by decide +kernel

private theorem box27928_2_gram11_run : box27928_2_gram10_left.bind (run row27928Orientation.signs 47 0xb094b074b9837082b47242918261b25194a0b490b398b986b186b685b065b983b283a0628691a2913291a0918091409185619261826152618531602194a02190b398a296b986a186b6858193b08385638691a09180919261903121303210) = box27928_2_gram11_run32 :=
  run_from_eq row27928Orientation.signs 32 15 0xb094b074b9837082b47242918261b25194a0b490b398b986b186b685b065b983b283a0628691a2913291a0918091409185619261826152618531602194a02190b398a296b986a186b6858193b08385638691a09180919261903121303210 box27928_2_gram11_run0_eq (box27928_2_gram11_run32_eq)

def box27928_2_gram11 : Tree 12 := .close 47 0xb094b074b9837082b47242918261b25194a0b490b398b986b186b685b065b983b283a0628691a2913291a0918091409185619261826152618531602194a02190b398a296b986a186b6858193b08385638691a09180919261903121303210
private theorem box27928_2_gram11_checked : box27928_2_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box27928_2_gram11_run (by decide +kernel)

private def box27928_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram10_right.bind (run row27928Orientation.signs 2 0x31656193))).map Grid.toRows)
private def box27928_2_gram12_run0 : Option (Grid 12) := box27928_2_gram12_run0Rows.map Grid.ofRows
private theorem box27928_2_gram12_run0_eq : (box27928_2_gram10_right.bind (run row27928Orientation.signs 2 0x31656193)) = box27928_2_gram12_run0 := by decide +kernel

private theorem box27928_2_gram12_run : box27928_2_gram10_right.bind (run row27928Orientation.signs 2 0x31656193) = box27928_2_gram12_run0 :=
  box27928_2_gram12_run0_eq

def box27928_2_gram12 : Tree 12 := .close 2 0x31656193
private theorem box27928_2_gram12_checked : box27928_2_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27928_2_gram12_run (by decide +kernel)

def box27928_2_gram10 : Tree 12 := .split 24 0x21303210326121303210a0963261213032103261213032612130326121303210a1868693b65386915361506163516031 1 9 (89639644920329) box27928_2_gram11 box27928_2_gram12
private theorem box27928_2_gram10_checked : box27928_2_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box27928_2_gram10_run box27928_2_gram10_left_eq box27928_2_gram10_right_eq box27928_2_gram11_checked box27928_2_gram12_checked

private theorem box27928_2_gram13_run : box27928_2_gram9_right.bind (run row27928Orientation.signs 0 0x0) = box27928_2_gram9_right :=
  run_from_zero row27928Orientation.signs 0 box27928_2_gram9_right

private def box27928_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram9_right 0 0 1 9 (89639644920329) false).map Grid.toRows)
private def box27928_2_gram13_left : Option (Grid 12) := box27928_2_gram13_leftRows.map Grid.ofRows
private theorem box27928_2_gram13_left_eq : splitChild? row27928Orientation.signs box27928_2_gram9_right 0 0 1 9 (89639644920329) false = box27928_2_gram13_left := by decide +kernel

private def box27928_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram9_right 0 0 1 9 (89639644920329) true).map Grid.toRows)
private def box27928_2_gram13_right : Option (Grid 12) := box27928_2_gram13_rightRows.map Grid.ofRows
private theorem box27928_2_gram13_right_eq : splitChild? row27928Orientation.signs box27928_2_gram9_right 0 0 1 9 (89639644920329) true = box27928_2_gram13_right := by decide +kernel

private def box27928_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram13_left.bind (run row27928Orientation.signs 32 0x827484728742879097b884b742b7b983b2838732b4904290b940b3987364b983b381b05194a0b94097407382b182a0627642849164914391829142913291b051602194a073904290219097403210a296b283b1827082a06282914091b38192618261b2519741602194a0849021903210a296b186b68571a48493b2837182a06294a143a18691a391a29182913291a0918091a08185619261826152615061602121903210a1968193b083a06286918091609190312190))).map Grid.toRows)
private def box27928_2_gram14_run0 : Option (Grid 12) := box27928_2_gram14_run0Rows.map Grid.ofRows
private theorem box27928_2_gram14_run0_eq : (box27928_2_gram13_left.bind (run row27928Orientation.signs 32 0x827484728742879097b884b742b7b983b2838732b4904290b940b3987364b983b381b05194a0b94097407382b182a0627642849164914391829142913291b051602194a073904290219097403210a296b283b1827082a06282914091b38192618261b2519741602194a0849021903210a296b186b68571a48493b2837182a06294a143a18691a391a29182913291a0918091a08185619261826152615061602121903210a1968193b083a06286918091609190312190)) = box27928_2_gram14_run0 := by decide +kernel

private def box27928_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram14_run0.bind (run row27928Orientation.signs 32 0x827484728742879097b884b742b7b983b2838732b4904290b940b3987364b983b381b05194a0b94097407382b182a0627642849164914391829142913291b051602194a073904290219097403210a296b283b1827082a06282914091b38192618261b2519741602194a0849021903210a296b186b685))).map Grid.toRows)
private def box27928_2_gram14_run32 : Option (Grid 12) := box27928_2_gram14_run32Rows.map Grid.ofRows
private theorem box27928_2_gram14_run32_eq : (box27928_2_gram14_run0.bind (run row27928Orientation.signs 32 0x827484728742879097b884b742b7b983b2838732b4904290b940b3987364b983b381b05194a0b94097407382b182a0627642849164914391829142913291b051602194a073904290219097403210a296b283b1827082a06282914091b38192618261b2519741602194a0849021903210a296b186b685)) = box27928_2_gram14_run32 := by decide +kernel

private def box27928_2_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram14_run32.bind (run row27928Orientation.signs 27 0x827484728742879097b884b742b7b983b2838732b4904290b940b3987364b983b381b05194a0b94097407382b182a062764284916491))).map Grid.toRows)
private def box27928_2_gram14_run64 : Option (Grid 12) := box27928_2_gram14_run64Rows.map Grid.ofRows
private theorem box27928_2_gram14_run64_eq : (box27928_2_gram14_run32.bind (run row27928Orientation.signs 27 0x827484728742879097b884b742b7b983b2838732b4904290b940b3987364b983b381b05194a0b94097407382b182a062764284916491)) = box27928_2_gram14_run64 := by decide +kernel

private theorem box27928_2_gram14_run : box27928_2_gram13_left.bind (run row27928Orientation.signs 91 0x827484728742879097b884b742b7b983b2838732b4904290b940b3987364b983b381b05194a0b94097407382b182a0627642849164914391829142913291b051602194a073904290219097403210a296b283b1827082a06282914091b38192618261b2519741602194a0849021903210a296b186b68571a48493b2837182a06294a143a18691a391a29182913291a0918091a08185619261826152615061602121903210a1968193b083a06286918091609190312190) = box27928_2_gram14_run64 :=
  run_from_eq row27928Orientation.signs 32 59 0x827484728742879097b884b742b7b983b2838732b4904290b940b3987364b983b381b05194a0b94097407382b182a0627642849164914391829142913291b051602194a073904290219097403210a296b283b1827082a06282914091b38192618261b2519741602194a0849021903210a296b186b68571a48493b2837182a06294a143a18691a391a29182913291a0918091a08185619261826152615061602121903210a1968193b083a06286918091609190312190 box27928_2_gram14_run0_eq (run_from_eq row27928Orientation.signs 32 27 0x827484728742879097b884b742b7b983b2838732b4904290b940b3987364b983b381b05194a0b94097407382b182a0627642849164914391829142913291b051602194a073904290219097403210a296b283b1827082a06282914091b38192618261b2519741602194a0849021903210a296b186b685 box27928_2_gram14_run32_eq (box27928_2_gram14_run64_eq))

def box27928_2_gram14 : Tree 12 := .close 91 0x827484728742879097b884b742b7b983b2838732b4904290b940b3987364b983b381b05194a0b94097407382b182a0627642849164914391829142913291b051602194a073904290219097403210a296b283b1827082a06282914091b38192618261b2519741602194a0849021903210a296b186b68571a48493b2837182a06294a143a18691a391a29182913291a0918091a08185619261826152615061602121903210a1968193b083a06286918091609190312190
private theorem box27928_2_gram14_checked : box27928_2_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box27928_2_gram14_run (by decide +kernel)

private def box27928_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram13_right.bind (run row27928Orientation.signs 32 0x42b74287b283847287328491829142913291b3818261b4515431213032107364819373927382b18276429132649143918291429132918261b2519741923194a08490213032107182a06294a18691829132918091826152618431602121303210a296a196819386914391a291329160919261903160212190))).map Grid.toRows)
private def box27928_2_gram15_run0 : Option (Grid 12) := box27928_2_gram15_run0Rows.map Grid.ofRows
private theorem box27928_2_gram15_run0_eq : (box27928_2_gram13_right.bind (run row27928Orientation.signs 32 0x42b74287b283847287328491829142913291b3818261b4515431213032107364819373927382b18276429132649143918291429132918261b2519741923194a08490213032107182a06294a18691829132918091826152618431602121303210a296a196819386914391a291329160919261903160212190)) = box27928_2_gram15_run0 := by decide +kernel

private def box27928_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram15_run0.bind (run row27928Orientation.signs 28 0x42b74287b283847287328491829142913291b3818261b4515431213032107364819373927382b18276429132649143918291429132918261))).map Grid.toRows)
private def box27928_2_gram15_run32 : Option (Grid 12) := box27928_2_gram15_run32Rows.map Grid.ofRows
private theorem box27928_2_gram15_run32_eq : (box27928_2_gram15_run0.bind (run row27928Orientation.signs 28 0x42b74287b283847287328491829142913291b3818261b4515431213032107364819373927382b18276429132649143918291429132918261)) = box27928_2_gram15_run32 := by decide +kernel

private theorem box27928_2_gram15_run : box27928_2_gram13_right.bind (run row27928Orientation.signs 60 0x42b74287b283847287328491829142913291b3818261b4515431213032107364819373927382b18276429132649143918291429132918261b2519741923194a08490213032107182a06294a18691829132918091826152618431602121303210a296a196819386914391a291329160919261903160212190) = box27928_2_gram15_run32 :=
  run_from_eq row27928Orientation.signs 32 28 0x42b74287b283847287328491829142913291b3818261b4515431213032107364819373927382b18276429132649143918291429132918261b2519741923194a08490213032107182a06294a18691829132918091826152618431602121303210a296a196819386914391a291329160919261903160212190 box27928_2_gram15_run0_eq (box27928_2_gram15_run32_eq)

def box27928_2_gram15 : Tree 12 := .close 60 0x42b74287b283847287328491829142913291b3818261b4515431213032107364819373927382b18276429132649143918291429132918261b2519741923194a08490213032107182a06294a18691829132918091826152618431602121303210a296a196819386914391a291329160919261903160212190
private theorem box27928_2_gram15_checked : box27928_2_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27928_2_gram15_run (by decide +kernel)

def box27928_2_gram13 : Tree 12 := .split 0 0x0 1 9 (89639644920329) box27928_2_gram14 box27928_2_gram15
private theorem box27928_2_gram13_checked : box27928_2_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box27928_2_gram13_run box27928_2_gram13_left_eq box27928_2_gram13_right_eq box27928_2_gram14_checked box27928_2_gram15_checked

def box27928_2_gram9 : Tree 12 := .split 2 0x81939031 1 6 (38907192898791) box27928_2_gram10 box27928_2_gram13
private theorem box27928_2_gram9_checked : box27928_2_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_2_gram9_run box27928_2_gram9_left_eq box27928_2_gram9_right_eq box27928_2_gram10_checked box27928_2_gram13_checked

def box27928_2_gram3 : Tree 12 := .split 0 0x0 1 9 (66588335732533) box27928_2_gram4 box27928_2_gram9
private theorem box27928_2_gram3_checked : box27928_2_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_2_gram3_run box27928_2_gram3_left_eq box27928_2_gram3_right_eq box27928_2_gram4_checked box27928_2_gram9_checked

private theorem box27928_2_gram16_run : box27928_2_gram2_right.bind (run row27928Orientation.signs 0 0x0) = box27928_2_gram2_right :=
  run_from_zero row27928Orientation.signs 0 box27928_2_gram2_right

private def box27928_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram2_right 0 0 1 9 (66588335732533) false).map Grid.toRows)
private def box27928_2_gram16_left : Option (Grid 12) := box27928_2_gram16_leftRows.map Grid.ofRows
private theorem box27928_2_gram16_left_eq : splitChild? row27928Orientation.signs box27928_2_gram2_right 0 0 1 9 (66588335732533) false = box27928_2_gram16_left := by decide +kernel

private def box27928_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram2_right 0 0 1 9 (66588335732533) true).map Grid.toRows)
private def box27928_2_gram16_right : Option (Grid 12) := box27928_2_gram16_rightRows.map Grid.ofRows
private theorem box27928_2_gram16_right_eq : splitChild? row27928Orientation.signs box27928_2_gram2_right 0 0 1 9 (66588335732533) true = box27928_2_gram16_right := by decide +kernel

private theorem box27928_2_gram17_run : box27928_2_gram16_left.bind (run row27928Orientation.signs 0 0x0) = box27928_2_gram16_left :=
  run_from_zero row27928Orientation.signs 0 box27928_2_gram16_left

private def box27928_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram16_left 0 0 1 6 (85214518848603) false).map Grid.toRows)
private def box27928_2_gram17_left : Option (Grid 12) := box27928_2_gram17_leftRows.map Grid.ofRows
private theorem box27928_2_gram17_left_eq : splitChild? row27928Orientation.signs box27928_2_gram16_left 0 0 1 6 (85214518848603) false = box27928_2_gram17_left := by decide +kernel

private def box27928_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram16_left 0 0 1 6 (85214518848603) true).map Grid.toRows)
private def box27928_2_gram17_right : Option (Grid 12) := box27928_2_gram17_rightRows.map Grid.ofRows
private theorem box27928_2_gram17_right_eq : splitChild? row27928Orientation.signs box27928_2_gram16_left 0 0 1 6 (85214518848603) true = box27928_2_gram17_right := by decide +kernel

private def box27928_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram17_left.bind (run row27928Orientation.signs 3 0x8561a1968691))).map Grid.toRows)
private def box27928_2_gram18_run0 : Option (Grid 12) := box27928_2_gram18_run0Rows.map Grid.ofRows
private theorem box27928_2_gram18_run0_eq : (box27928_2_gram17_left.bind (run row27928Orientation.signs 3 0x8561a1968691)) = box27928_2_gram18_run0 := by decide +kernel

private theorem box27928_2_gram18_run : box27928_2_gram17_left.bind (run row27928Orientation.signs 3 0x8561a1968691) = box27928_2_gram18_run0 :=
  box27928_2_gram18_run0_eq

private def box27928_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram18_run0 0 0 1 9 (43537026544736) false).map Grid.toRows)
private def box27928_2_gram18_left : Option (Grid 12) := box27928_2_gram18_leftRows.map Grid.ofRows
private theorem box27928_2_gram18_left_eq : splitChild? row27928Orientation.signs box27928_2_gram18_run0 0 0 1 9 (43537026544736) false = box27928_2_gram18_left := by decide +kernel

private def box27928_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram18_run0 0 0 1 9 (43537026544736) true).map Grid.toRows)
private def box27928_2_gram18_right : Option (Grid 12) := box27928_2_gram18_rightRows.map Grid.ofRows
private theorem box27928_2_gram18_right_eq : splitChild? row27928Orientation.signs box27928_2_gram18_run0 0 0 1 9 (43537026544736) true = box27928_2_gram18_right := by decide +kernel

private def box27928_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram18_left.bind (run row27928Orientation.signs 32 0x9421942042b7b28390838291429194a0b4903210b398b986b983b083b65380914091b0512190b398b986b186b983b65394a18691a0915061a031603163b8b398a196b986b68581938691))).map Grid.toRows)
private def box27928_2_gram19_run0 : Option (Grid 12) := box27928_2_gram19_run0Rows.map Grid.ofRows
private theorem box27928_2_gram19_run0_eq : (box27928_2_gram18_left.bind (run row27928Orientation.signs 32 0x9421942042b7b28390838291429194a0b4903210b398b986b983b083b65380914091b0512190b398b986b186b983b65394a18691a0915061a031603163b8b398a196b986b68581938691)) = box27928_2_gram19_run0 := by decide +kernel

private def box27928_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram19_run0.bind (run row27928Orientation.signs 5 0x9421942042b7b2839083))).map Grid.toRows)
private def box27928_2_gram19_run32 : Option (Grid 12) := box27928_2_gram19_run32Rows.map Grid.ofRows
private theorem box27928_2_gram19_run32_eq : (box27928_2_gram19_run0.bind (run row27928Orientation.signs 5 0x9421942042b7b2839083)) = box27928_2_gram19_run32 := by decide +kernel

private theorem box27928_2_gram19_run : box27928_2_gram18_left.bind (run row27928Orientation.signs 37 0x9421942042b7b28390838291429194a0b4903210b398b986b983b083b65380914091b0512190b398b986b186b983b65394a18691a0915061a031603163b8b398a196b986b68581938691) = box27928_2_gram19_run32 :=
  run_from_eq row27928Orientation.signs 32 5 0x9421942042b7b28390838291429194a0b4903210b398b986b983b083b65380914091b0512190b398b986b186b983b65394a18691a0915061a031603163b8b398a196b986b68581938691 box27928_2_gram19_run0_eq (box27928_2_gram19_run32_eq)

def box27928_2_gram19 : Tree 12 := .close 37 0x9421942042b7b28390838291429194a0b4903210b398b986b983b083b65380914091b0512190b398b986b186b983b65394a18691a0915061a031603163b8b398a196b986b68581938691
private theorem box27928_2_gram19_checked : box27928_2_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box27928_2_gram19_run (by decide +kernel)

private def box27928_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram18_right.bind (run row27928Orientation.signs 17 0x409194a0a296a0914091926194a02190a1968193a06294a18691a291609190312190))).map Grid.toRows)
private def box27928_2_gram20_run0 : Option (Grid 12) := box27928_2_gram20_run0Rows.map Grid.ofRows
private theorem box27928_2_gram20_run0_eq : (box27928_2_gram18_right.bind (run row27928Orientation.signs 17 0x409194a0a296a0914091926194a02190a1968193a06294a18691a291609190312190)) = box27928_2_gram20_run0 := by decide +kernel

private theorem box27928_2_gram20_run : box27928_2_gram18_right.bind (run row27928Orientation.signs 17 0x409194a0a296a0914091926194a02190a1968193a06294a18691a291609190312190) = box27928_2_gram20_run0 :=
  box27928_2_gram20_run0_eq

private def box27928_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram20_run0 0 0 1 6 (73637687361150) false).map Grid.toRows)
private def box27928_2_gram20_left : Option (Grid 12) := box27928_2_gram20_leftRows.map Grid.ofRows
private theorem box27928_2_gram20_left_eq : splitChild? row27928Orientation.signs box27928_2_gram20_run0 0 0 1 6 (73637687361150) false = box27928_2_gram20_left := by decide +kernel

private def box27928_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram20_run0 0 0 1 6 (73637687361150) true).map Grid.toRows)
private def box27928_2_gram20_right : Option (Grid 12) := box27928_2_gram20_rightRows.map Grid.ofRows
private theorem box27928_2_gram20_right_eq : splitChild? row27928Orientation.signs box27928_2_gram20_run0 0 0 1 6 (73637687361150) true = box27928_2_gram20_right := by decide +kernel

private def box27928_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram20_left.bind (run row27928Orientation.signs 24 0x42b7b463b6536491439142915361b25194a02190b386b186b6859083a062869163918091409185615261603194a02190))).map Grid.toRows)
private def box27928_2_gram21_run0 : Option (Grid 12) := box27928_2_gram21_run0Rows.map Grid.ofRows
private theorem box27928_2_gram21_run0_eq : (box27928_2_gram20_left.bind (run row27928Orientation.signs 24 0x42b7b463b6536491439142915361b25194a02190b386b186b6859083a062869163918091409185615261603194a02190)) = box27928_2_gram21_run0 := by decide +kernel

private theorem box27928_2_gram21_run : box27928_2_gram20_left.bind (run row27928Orientation.signs 24 0x42b7b463b6536491439142915361b25194a02190b386b186b6859083a062869163918091409185615261603194a02190) = box27928_2_gram21_run0 :=
  box27928_2_gram21_run0_eq

def box27928_2_gram21 : Tree 12 := .close 24 0x42b7b463b6536491439142915361b25194a02190b386b186b6859083a062869163918091409185615261603194a02190
private theorem box27928_2_gram21_checked : box27928_2_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box27928_2_gram21_run (by decide +kernel)

private def box27928_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram20_right.bind (run row27928Orientation.signs 22 0x42b7b463b653b25364914391429132915361526194a021903210b386b6859083a06286916391809160918561))).map Grid.toRows)
private def box27928_2_gram22_run0 : Option (Grid 12) := box27928_2_gram22_run0Rows.map Grid.ofRows
private theorem box27928_2_gram22_run0_eq : (box27928_2_gram20_right.bind (run row27928Orientation.signs 22 0x42b7b463b653b25364914391429132915361526194a021903210b386b6859083a06286916391809160918561)) = box27928_2_gram22_run0 := by decide +kernel

private theorem box27928_2_gram22_run : box27928_2_gram20_right.bind (run row27928Orientation.signs 22 0x42b7b463b653b25364914391429132915361526194a021903210b386b6859083a06286916391809160918561) = box27928_2_gram22_run0 :=
  box27928_2_gram22_run0_eq

def box27928_2_gram22 : Tree 12 := .close 22 0x42b7b463b653b25364914391429132915361526194a021903210b386b6859083a06286916391809160918561
private theorem box27928_2_gram22_checked : box27928_2_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box27928_2_gram22_run (by decide +kernel)

def box27928_2_gram20 : Tree 12 := .split 17 0x409194a0a296a0914091926194a02190a1968193a06294a18691a291609190312190 1 6 (73637687361150) box27928_2_gram21 box27928_2_gram22
private theorem box27928_2_gram20_checked : box27928_2_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box27928_2_gram20_run box27928_2_gram20_left_eq box27928_2_gram20_right_eq box27928_2_gram21_checked box27928_2_gram22_checked

def box27928_2_gram18 : Tree 12 := .split 3 0x8561a1968691 1 9 (43537026544736) box27928_2_gram19 box27928_2_gram20
private theorem box27928_2_gram18_checked : box27928_2_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box27928_2_gram18_run box27928_2_gram18_left_eq box27928_2_gram18_right_eq box27928_2_gram19_checked box27928_2_gram20_checked

private def box27928_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram17_right.bind (run row27928Orientation.signs 4 0x94a6a19664316031))).map Grid.toRows)
private def box27928_2_gram23_run0 : Option (Grid 12) := box27928_2_gram23_run0Rows.map Grid.ofRows
private theorem box27928_2_gram23_run0_eq : (box27928_2_gram17_right.bind (run row27928Orientation.signs 4 0x94a6a19664316031)) = box27928_2_gram23_run0 := by decide +kernel

private theorem box27928_2_gram23_run : box27928_2_gram17_right.bind (run row27928Orientation.signs 4 0x94a6a19664316031) = box27928_2_gram23_run0 :=
  box27928_2_gram23_run0_eq

private def box27928_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram23_run0 0 0 1 9 (43537026544736) false).map Grid.toRows)
private def box27928_2_gram23_left : Option (Grid 12) := box27928_2_gram23_leftRows.map Grid.ofRows
private theorem box27928_2_gram23_left_eq : splitChild? row27928Orientation.signs box27928_2_gram23_run0 0 0 1 9 (43537026544736) false = box27928_2_gram23_left := by decide +kernel

private def box27928_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram23_run0 0 0 1 9 (43537026544736) true).map Grid.toRows)
private def box27928_2_gram23_right : Option (Grid 12) := box27928_2_gram23_rightRows.map Grid.ofRows
private theorem box27928_2_gram23_right_eq : splitChild? row27928Orientation.signs box27928_2_gram23_run0 0 0 1 9 (43537026544736) true = box27928_2_gram23_right := by decide +kernel

private def box27928_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram23_left.bind (run row27928Orientation.signs 17 0x8463649184a994a0a06294a1a296a1968193608386914391a2918091609192612190))).map Grid.toRows)
private def box27928_2_gram24_run0 : Option (Grid 12) := box27928_2_gram24_run0Rows.map Grid.ofRows
private theorem box27928_2_gram24_run0_eq : (box27928_2_gram23_left.bind (run row27928Orientation.signs 17 0x8463649184a994a0a06294a1a296a1968193608386914391a2918091609192612190)) = box27928_2_gram24_run0 := by decide +kernel

private theorem box27928_2_gram24_run : box27928_2_gram23_left.bind (run row27928Orientation.signs 17 0x8463649184a994a0a06294a1a296a1968193608386914391a2918091609192612190) = box27928_2_gram24_run0 :=
  box27928_2_gram24_run0_eq

private def box27928_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram24_run0 0 0 1 6 (96791350336056) false).map Grid.toRows)
private def box27928_2_gram24_left : Option (Grid 12) := box27928_2_gram24_leftRows.map Grid.ofRows
private theorem box27928_2_gram24_left_eq : splitChild? row27928Orientation.signs box27928_2_gram24_run0 0 0 1 6 (96791350336056) false = box27928_2_gram24_left := by decide +kernel

private def box27928_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram24_run0 0 0 1 6 (96791350336056) true).map Grid.toRows)
private def box27928_2_gram24_right : Option (Grid 12) := box27928_2_gram24_rightRows.map Grid.ofRows
private theorem box27928_2_gram24_right_eq : splitChild? row27928Orientation.signs box27928_2_gram24_run0 0 0 1 6 (96791350336056) true = box27928_2_gram24_right := by decide +kernel

private def box27928_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram24_left.bind (run row27928Orientation.signs 19 0x42b7b486b653b253849164914291b386b65394a1a196b386b685856386918561536152613261))).map Grid.toRows)
private def box27928_2_gram25_run0 : Option (Grid 12) := box27928_2_gram25_run0Rows.map Grid.ofRows
private theorem box27928_2_gram25_run0_eq : (box27928_2_gram24_left.bind (run row27928Orientation.signs 19 0x42b7b486b653b253849164914291b386b65394a1a196b386b685856386918561536152613261)) = box27928_2_gram25_run0 := by decide +kernel

private theorem box27928_2_gram25_run : box27928_2_gram24_left.bind (run row27928Orientation.signs 19 0x42b7b486b653b253849164914291b386b65394a1a196b386b685856386918561536152613261) = box27928_2_gram25_run0 :=
  box27928_2_gram25_run0_eq

def box27928_2_gram25 : Tree 12 := .close 19 0x42b7b486b653b253849164914291b386b65394a1a196b386b685856386918561536152613261
private theorem box27928_2_gram25_checked : box27928_2_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box27928_2_gram25_run (by decide +kernel)

private def box27928_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram24_right.bind (run row27928Orientation.signs 24 0x6421642042b7b486b653b2538491649142914091b386b65394a1a196b386b68585638691609185615361526132616031))).map Grid.toRows)
private def box27928_2_gram26_run0 : Option (Grid 12) := box27928_2_gram26_run0Rows.map Grid.ofRows
private theorem box27928_2_gram26_run0_eq : (box27928_2_gram24_right.bind (run row27928Orientation.signs 24 0x6421642042b7b486b653b2538491649142914091b386b65394a1a196b386b68585638691609185615361526132616031)) = box27928_2_gram26_run0 := by decide +kernel

private theorem box27928_2_gram26_run : box27928_2_gram24_right.bind (run row27928Orientation.signs 24 0x6421642042b7b486b653b2538491649142914091b386b65394a1a196b386b68585638691609185615361526132616031) = box27928_2_gram26_run0 :=
  box27928_2_gram26_run0_eq

def box27928_2_gram26 : Tree 12 := .close 24 0x6421642042b7b486b653b2538491649142914091b386b65394a1a196b386b68585638691609185615361526132616031
private theorem box27928_2_gram26_checked : box27928_2_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box27928_2_gram26_run (by decide +kernel)

def box27928_2_gram24 : Tree 12 := .split 17 0x8463649184a994a0a06294a1a296a1968193608386914391a2918091609192612190 1 6 (96791350336056) box27928_2_gram25 box27928_2_gram26
private theorem box27928_2_gram24_checked : box27928_2_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box27928_2_gram24_run box27928_2_gram24_left_eq box27928_2_gram24_right_eq box27928_2_gram25_checked box27928_2_gram26_checked

private def box27928_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram23_right.bind (run row27928Orientation.signs 32 0x942042b7b486b685b2839083b4638472849164918291429132918091409185619261326194a02190b386b68590838463a0628691649143918091409185618621852194a021908410a29681935263a0626391a2918291329180916091926190312190))).map Grid.toRows)
private def box27928_2_gram27_run0 : Option (Grid 12) := box27928_2_gram27_run0Rows.map Grid.ofRows
private theorem box27928_2_gram27_run0_eq : (box27928_2_gram23_right.bind (run row27928Orientation.signs 32 0x942042b7b486b685b2839083b4638472849164918291429132918091409185619261326194a02190b386b68590838463a0628691649143918091409185618621852194a021908410a29681935263a0626391a2918291329180916091926190312190)) = box27928_2_gram27_run0 := by decide +kernel

private def box27928_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram27_run0.bind (run row27928Orientation.signs 17 0x942042b7b486b685b2839083b4638472849164918291429132918091409185619261))).map Grid.toRows)
private def box27928_2_gram27_run32 : Option (Grid 12) := box27928_2_gram27_run32Rows.map Grid.ofRows
private theorem box27928_2_gram27_run32_eq : (box27928_2_gram27_run0.bind (run row27928Orientation.signs 17 0x942042b7b486b685b2839083b4638472849164918291429132918091409185619261)) = box27928_2_gram27_run32 := by decide +kernel

private theorem box27928_2_gram27_run : box27928_2_gram23_right.bind (run row27928Orientation.signs 49 0x942042b7b486b685b2839083b4638472849164918291429132918091409185619261326194a02190b386b68590838463a0628691649143918091409185618621852194a021908410a29681935263a0626391a2918291329180916091926190312190) = box27928_2_gram27_run32 :=
  run_from_eq row27928Orientation.signs 32 17 0x942042b7b486b685b2839083b4638472849164918291429132918091409185619261326194a02190b386b68590838463a0628691649143918091409185618621852194a021908410a29681935263a0626391a2918291329180916091926190312190 box27928_2_gram27_run0_eq (box27928_2_gram27_run32_eq)

def box27928_2_gram27 : Tree 12 := .close 49 0x942042b7b486b685b2839083b4638472849164918291429132918091409185619261326194a02190b386b68590838463a0628691649143918091409185618621852194a021908410a29681935263a0626391a2918291329180916091926190312190
private theorem box27928_2_gram27_checked : box27928_2_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box27928_2_gram27_run (by decide +kernel)

def box27928_2_gram23 : Tree 12 := .split 4 0x94a6a19664316031 1 9 (43537026544736) box27928_2_gram24 box27928_2_gram27
private theorem box27928_2_gram23_checked : box27928_2_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box27928_2_gram23_run box27928_2_gram23_left_eq box27928_2_gram23_right_eq box27928_2_gram24_checked box27928_2_gram27_checked

def box27928_2_gram17 : Tree 12 := .split 0 0x0 1 6 (85214518848603) box27928_2_gram18 box27928_2_gram23
private theorem box27928_2_gram17_checked : box27928_2_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box27928_2_gram17_run box27928_2_gram17_left_eq box27928_2_gram17_right_eq box27928_2_gram18_checked box27928_2_gram23_checked

private def box27928_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram16_right.bind (run row27928Orientation.signs 5 0xa2912190a19681939031))).map Grid.toRows)
private def box27928_2_gram28_run0 : Option (Grid 12) := box27928_2_gram28_run0Rows.map Grid.ofRows
private theorem box27928_2_gram28_run0_eq : (box27928_2_gram16_right.bind (run row27928Orientation.signs 5 0xa2912190a19681939031)) = box27928_2_gram28_run0 := by decide +kernel

private theorem box27928_2_gram28_run : box27928_2_gram16_right.bind (run row27928Orientation.signs 5 0xa2912190a19681939031) = box27928_2_gram28_run0 :=
  box27928_2_gram28_run0_eq

private def box27928_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram28_run0 0 0 1 6 (85214518848603) false).map Grid.toRows)
private def box27928_2_gram28_left : Option (Grid 12) := box27928_2_gram28_leftRows.map Grid.ofRows
private theorem box27928_2_gram28_left_eq : splitChild? row27928Orientation.signs box27928_2_gram28_run0 0 0 1 6 (85214518848603) false = box27928_2_gram28_left := by decide +kernel

private def box27928_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram28_run0 0 0 1 6 (85214518848603) true).map Grid.toRows)
private def box27928_2_gram28_right : Option (Grid 12) := box27928_2_gram28_rightRows.map Grid.ofRows
private theorem box27928_2_gram28_right_eq : splitChild? row27928Orientation.signs box27928_2_gram28_run0 0 0 1 6 (85214518848603) true = box27928_2_gram28_right := by decide +kernel

private def box27928_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram28_left.bind (run row27928Orientation.signs 7 0x94a0a091a162a062a29692616031))).map Grid.toRows)
private def box27928_2_gram29_run0 : Option (Grid 12) := box27928_2_gram29_run0Rows.map Grid.ofRows
private theorem box27928_2_gram29_run0_eq : (box27928_2_gram28_left.bind (run row27928Orientation.signs 7 0x94a0a091a162a062a29692616031)) = box27928_2_gram29_run0 := by decide +kernel

private theorem box27928_2_gram29_run : box27928_2_gram28_left.bind (run row27928Orientation.signs 7 0x94a0a091a162a062a29692616031) = box27928_2_gram29_run0 :=
  box27928_2_gram29_run0_eq

private def box27928_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram29_run0 0 0 1 9 (89639644920329) false).map Grid.toRows)
private def box27928_2_gram29_left : Option (Grid 12) := box27928_2_gram29_leftRows.map Grid.ofRows
private theorem box27928_2_gram29_left_eq : splitChild? row27928Orientation.signs box27928_2_gram29_run0 0 0 1 9 (89639644920329) false = box27928_2_gram29_left := by decide +kernel

private def box27928_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram29_run0 0 0 1 9 (89639644920329) true).map Grid.toRows)
private def box27928_2_gram29_right : Option (Grid 12) := box27928_2_gram29_rightRows.map Grid.ofRows
private theorem box27928_2_gram29_right_eq : splitChild? row27928Orientation.signs box27928_2_gram29_run0 0 0 1 9 (89639644920329) true = box27928_2_gram29_right := by decide +kernel

private def box27928_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram29_left.bind (run row27928Orientation.signs 31 0x942042b7b283b463b65364914391829194a03210b386b685a0628691409185618621852194a02190a2968193526386916391829132914091926190312190))).map Grid.toRows)
private def box27928_2_gram30_run0 : Option (Grid 12) := box27928_2_gram30_run0Rows.map Grid.ofRows
private theorem box27928_2_gram30_run0_eq : (box27928_2_gram29_left.bind (run row27928Orientation.signs 31 0x942042b7b283b463b65364914391829194a03210b386b685a0628691409185618621852194a02190a2968193526386916391829132914091926190312190)) = box27928_2_gram30_run0 := by decide +kernel

private theorem box27928_2_gram30_run : box27928_2_gram29_left.bind (run row27928Orientation.signs 31 0x942042b7b283b463b65364914391829194a03210b386b685a0628691409185618621852194a02190a2968193526386916391829132914091926190312190) = box27928_2_gram30_run0 :=
  box27928_2_gram30_run0_eq

def box27928_2_gram30 : Tree 12 := .close 31 0x942042b7b283b463b65364914391829194a03210b386b685a0628691409185618621852194a02190a2968193526386916391829132914091926190312190
private theorem box27928_2_gram30_checked : box27928_2_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box27928_2_gram30_run (by decide +kernel)

private def box27928_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram29_right.bind (run row27928Orientation.signs 3 0x321021963291))).map Grid.toRows)
private def box27928_2_gram31_run0 : Option (Grid 12) := box27928_2_gram31_run0Rows.map Grid.ofRows
private theorem box27928_2_gram31_run0_eq : (box27928_2_gram29_right.bind (run row27928Orientation.signs 3 0x321021963291)) = box27928_2_gram31_run0 := by decide +kernel

private theorem box27928_2_gram31_run : box27928_2_gram29_right.bind (run row27928Orientation.signs 3 0x321021963291) = box27928_2_gram31_run0 :=
  box27928_2_gram31_run0_eq

def box27928_2_gram31 : Tree 12 := .close 3 0x321021963291
private theorem box27928_2_gram31_checked : box27928_2_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box27928_2_gram31_run (by decide +kernel)

def box27928_2_gram29 : Tree 12 := .split 7 0x94a0a091a162a062a29692616031 1 9 (89639644920329) box27928_2_gram30 box27928_2_gram31
private theorem box27928_2_gram29_checked : box27928_2_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box27928_2_gram29_run box27928_2_gram29_left_eq box27928_2_gram29_right_eq box27928_2_gram30_checked box27928_2_gram31_checked

private def box27928_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram28_right.bind (run row27928Orientation.signs 2 0x92102196))).map Grid.toRows)
private def box27928_2_gram32_run0 : Option (Grid 12) := box27928_2_gram32_run0Rows.map Grid.ofRows
private theorem box27928_2_gram32_run0_eq : (box27928_2_gram28_right.bind (run row27928Orientation.signs 2 0x92102196)) = box27928_2_gram32_run0 := by decide +kernel

private theorem box27928_2_gram32_run : box27928_2_gram28_right.bind (run row27928Orientation.signs 2 0x92102196) = box27928_2_gram32_run0 :=
  box27928_2_gram32_run0_eq

def box27928_2_gram32 : Tree 12 := .close 2 0x92102196
private theorem box27928_2_gram32_checked : box27928_2_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box27928_2_gram32_run (by decide +kernel)

def box27928_2_gram28 : Tree 12 := .split 5 0xa2912190a19681939031 1 6 (85214518848603) box27928_2_gram29 box27928_2_gram32
private theorem box27928_2_gram28_checked : box27928_2_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box27928_2_gram28_run box27928_2_gram28_left_eq box27928_2_gram28_right_eq box27928_2_gram29_checked box27928_2_gram32_checked

def box27928_2_gram16 : Tree 12 := .split 0 0x0 1 9 (66588335732533) box27928_2_gram17 box27928_2_gram28
private theorem box27928_2_gram16_checked : box27928_2_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_2_gram16_run box27928_2_gram16_left_eq box27928_2_gram16_right_eq box27928_2_gram17_checked box27928_2_gram28_checked

def box27928_2_gram2 : Tree 12 := .split 2 0x82308091 1 6 (62060855873697) box27928_2_gram3 box27928_2_gram16
private theorem box27928_2_gram2_checked : box27928_2_gram2.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27928_2_gram2_run box27928_2_gram2_left_eq box27928_2_gram2_right_eq box27928_2_gram3_checked box27928_2_gram16_checked

private theorem box27928_2_gram33_run : box27928_2_gram1_right.bind (run row27928Orientation.signs 0 0x0) = box27928_2_gram1_right :=
  run_from_zero row27928Orientation.signs 0 box27928_2_gram1_right

private def box27928_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram1_right 0 0 1 6 (62060855873697) false).map Grid.toRows)
private def box27928_2_gram33_left : Option (Grid 12) := box27928_2_gram33_leftRows.map Grid.ofRows
private theorem box27928_2_gram33_left_eq : splitChild? row27928Orientation.signs box27928_2_gram1_right 0 0 1 6 (62060855873697) false = box27928_2_gram33_left := by decide +kernel

private def box27928_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram1_right 0 0 1 6 (62060855873697) true).map Grid.toRows)
private def box27928_2_gram33_right : Option (Grid 12) := box27928_2_gram33_rightRows.map Grid.ofRows
private theorem box27928_2_gram33_right_eq : splitChild? row27928Orientation.signs box27928_2_gram1_right 0 0 1 6 (62060855873697) true = box27928_2_gram33_right := by decide +kernel

private def box27928_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram33_left.bind (run row27928Orientation.signs 2 0x21606031))).map Grid.toRows)
private def box27928_2_gram34_run0 : Option (Grid 12) := box27928_2_gram34_run0Rows.map Grid.ofRows
private theorem box27928_2_gram34_run0_eq : (box27928_2_gram33_left.bind (run row27928Orientation.signs 2 0x21606031)) = box27928_2_gram34_run0 := by decide +kernel

private theorem box27928_2_gram34_run : box27928_2_gram33_left.bind (run row27928Orientation.signs 2 0x21606031) = box27928_2_gram34_run0 :=
  box27928_2_gram34_run0_eq

private def box27928_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram34_run0 0 0 1 9 (158793572483719) false).map Grid.toRows)
private def box27928_2_gram34_left : Option (Grid 12) := box27928_2_gram34_leftRows.map Grid.ofRows
private theorem box27928_2_gram34_left_eq : splitChild? row27928Orientation.signs box27928_2_gram34_run0 0 0 1 9 (158793572483719) false = box27928_2_gram34_left := by decide +kernel

private def box27928_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram34_run0 0 0 1 9 (158793572483719) true).map Grid.toRows)
private def box27928_2_gram34_right : Option (Grid 12) := box27928_2_gram34_rightRows.map Grid.ofRows
private theorem box27928_2_gram34_right_eq : splitChild? row27928Orientation.signs box27928_2_gram34_run0 0 0 1 9 (158793572483719) true = box27928_2_gram34_right := by decide +kernel

private def box27928_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram34_left.bind (run row27928Orientation.signs 9 0x913232919231321021939132329132102190))).map Grid.toRows)
private def box27928_2_gram35_run0 : Option (Grid 12) := box27928_2_gram35_run0Rows.map Grid.ofRows
private theorem box27928_2_gram35_run0_eq : (box27928_2_gram34_left.bind (run row27928Orientation.signs 9 0x913232919231321021939132329132102190)) = box27928_2_gram35_run0 := by decide +kernel

private theorem box27928_2_gram35_run : box27928_2_gram34_left.bind (run row27928Orientation.signs 9 0x913232919231321021939132329132102190) = box27928_2_gram35_run0 :=
  box27928_2_gram35_run0_eq

def box27928_2_gram35 : Tree 12 := .close 9 0x913232919231321021939132329132102190
private theorem box27928_2_gram35_checked : box27928_2_gram35.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram34_left = true :=
  Tree.checkToFrom_close_eq box27928_2_gram35_run (by decide +kernel)

private def box27928_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram34_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531))).map Grid.toRows)
private def box27928_2_gram36_run0 : Option (Grid 12) := box27928_2_gram36_run0Rows.map Grid.ofRows
private theorem box27928_2_gram36_run0_eq : (box27928_2_gram34_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531)) = box27928_2_gram36_run0 := by decide +kernel

private theorem box27928_2_gram36_run : box27928_2_gram34_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531) = box27928_2_gram36_run0 :=
  box27928_2_gram36_run0_eq

def box27928_2_gram36 : Tree 12 := .close 6 0x321032a62196a395a2959531
private theorem box27928_2_gram36_checked : box27928_2_gram36.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box27928_2_gram36_run (by decide +kernel)

def box27928_2_gram34 : Tree 12 := .split 2 0x21606031 1 9 (158793572483719) box27928_2_gram35 box27928_2_gram36
private theorem box27928_2_gram34_checked : box27928_2_gram34.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box27928_2_gram34_run box27928_2_gram34_left_eq box27928_2_gram34_right_eq box27928_2_gram35_checked box27928_2_gram36_checked

private def box27928_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram33_right.bind (run row27928Orientation.signs 5 0x92312130321021969163))).map Grid.toRows)
private def box27928_2_gram37_run0 : Option (Grid 12) := box27928_2_gram37_run0Rows.map Grid.ofRows
private theorem box27928_2_gram37_run0_eq : (box27928_2_gram33_right.bind (run row27928Orientation.signs 5 0x92312130321021969163)) = box27928_2_gram37_run0 := by decide +kernel

private theorem box27928_2_gram37_run : box27928_2_gram33_right.bind (run row27928Orientation.signs 5 0x92312130321021969163) = box27928_2_gram37_run0 :=
  box27928_2_gram37_run0_eq

def box27928_2_gram37 : Tree 12 := .close 5 0x92312130321021969163
private theorem box27928_2_gram37_checked : box27928_2_gram37.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box27928_2_gram37_run (by decide +kernel)

def box27928_2_gram33 : Tree 12 := .split 0 0x0 1 6 (62060855873697) box27928_2_gram34 box27928_2_gram37
private theorem box27928_2_gram33_checked : box27928_2_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_2_gram33_run box27928_2_gram33_left_eq box27928_2_gram33_right_eq box27928_2_gram34_checked box27928_2_gram37_checked

def box27928_2_gram1 : Tree 12 := .split 0 0x0 1 9 (112690954108126) box27928_2_gram2 box27928_2_gram33
private theorem box27928_2_gram1_checked : box27928_2_gram1.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27928_2_gram1_run box27928_2_gram1_left_eq box27928_2_gram1_right_eq box27928_2_gram2_checked box27928_2_gram33_checked

private def box27928_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram0_right.bind (run row27928Orientation.signs 32 0x6192829192615261219084a961929162926194a021909162a062926194a6a2966192926164316021219061929162a29121908230a1965263916221902130321021969162))).map Grid.toRows)
private def box27928_2_gram38_run0 : Option (Grid 12) := box27928_2_gram38_run0Rows.map Grid.ofRows
private theorem box27928_2_gram38_run0_eq : (box27928_2_gram0_right.bind (run row27928Orientation.signs 32 0x6192829192615261219084a961929162926194a021909162a062926194a6a2966192926164316021219061929162a29121908230a1965263916221902130321021969162)) = box27928_2_gram38_run0 := by decide +kernel

private def box27928_2_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram38_run0.bind (run row27928Orientation.signs 2 0x61928291))).map Grid.toRows)
private def box27928_2_gram38_run32 : Option (Grid 12) := box27928_2_gram38_run32Rows.map Grid.ofRows
private theorem box27928_2_gram38_run32_eq : (box27928_2_gram38_run0.bind (run row27928Orientation.signs 2 0x61928291)) = box27928_2_gram38_run32 := by decide +kernel

private theorem box27928_2_gram38_run : box27928_2_gram0_right.bind (run row27928Orientation.signs 34 0x6192829192615261219084a961929162926194a021909162a062926194a6a2966192926164316021219061929162a29121908230a1965263916221902130321021969162) = box27928_2_gram38_run32 :=
  run_from_eq row27928Orientation.signs 32 2 0x6192829192615261219084a961929162926194a021909162a062926194a6a2966192926164316021219061929162a29121908230a1965263916221902130321021969162 box27928_2_gram38_run0_eq (box27928_2_gram38_run32_eq)

private def box27928_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram38_run32 0 0 1 9 (38815028249184) false).map Grid.toRows)
private def box27928_2_gram38_left : Option (Grid 12) := box27928_2_gram38_leftRows.map Grid.ofRows
private theorem box27928_2_gram38_left_eq : splitChild? row27928Orientation.signs box27928_2_gram38_run32 0 0 1 9 (38815028249184) false = box27928_2_gram38_left := by decide +kernel

private def box27928_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_2_gram38_run32 0 0 1 9 (38815028249184) true).map Grid.toRows)
private def box27928_2_gram38_right : Option (Grid 12) := box27928_2_gram38_rightRows.map Grid.ofRows
private theorem box27928_2_gram38_right_eq : splitChild? row27928Orientation.signs box27928_2_gram38_run32 0 0 1 9 (38815028249184) true = box27928_2_gram38_right := by decide +kernel

private def box27928_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram38_left.bind (run row27928Orientation.signs 32 0x42b7b486b283b65384916491829142918621532194a021903210b3869083b6536192a0628291809152618621532121903210b398a29681938463b95361926092649143918291926152619031862195212190))).map Grid.toRows)
private def box27928_2_gram39_run0 : Option (Grid 12) := box27928_2_gram39_run0Rows.map Grid.ofRows
private theorem box27928_2_gram39_run0_eq : (box27928_2_gram38_left.bind (run row27928Orientation.signs 32 0x42b7b486b283b65384916491829142918621532194a021903210b3869083b6536192a0628291809152618621532121903210b398a29681938463b95361926092649143918291926152619031862195212190)) = box27928_2_gram39_run0 := by decide +kernel

private def box27928_2_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram39_run0.bind (run row27928Orientation.signs 9 0x42b7b486b283b65384916491829142918621))).map Grid.toRows)
private def box27928_2_gram39_run32 : Option (Grid 12) := box27928_2_gram39_run32Rows.map Grid.ofRows
private theorem box27928_2_gram39_run32_eq : (box27928_2_gram39_run0.bind (run row27928Orientation.signs 9 0x42b7b486b283b65384916491829142918621)) = box27928_2_gram39_run32 := by decide +kernel

private theorem box27928_2_gram39_run : box27928_2_gram38_left.bind (run row27928Orientation.signs 41 0x42b7b486b283b65384916491829142918621532194a021903210b3869083b6536192a0628291809152618621532121903210b398a29681938463b95361926092649143918291926152619031862195212190) = box27928_2_gram39_run32 :=
  run_from_eq row27928Orientation.signs 32 9 0x42b7b486b283b65384916491829142918621532194a021903210b3869083b6536192a0628291809152618621532121903210b398a29681938463b95361926092649143918291926152619031862195212190 box27928_2_gram39_run0_eq (box27928_2_gram39_run32_eq)

def box27928_2_gram39 : Tree 12 := .close 41 0x42b7b486b283b65384916491829142918621532194a021903210b3869083b6536192a0628291809152618621532121903210b398a29681938463b95361926092649143918291926152619031862195212190
private theorem box27928_2_gram39_checked : box27928_2_gram39.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box27928_2_gram39_run (by decide +kernel)

private def box27928_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_2_gram38_right.bind (run row27928Orientation.signs 3 0x321021963291))).map Grid.toRows)
private def box27928_2_gram40_run0 : Option (Grid 12) := box27928_2_gram40_run0Rows.map Grid.ofRows
private theorem box27928_2_gram40_run0_eq : (box27928_2_gram38_right.bind (run row27928Orientation.signs 3 0x321021963291)) = box27928_2_gram40_run0 := by decide +kernel

private theorem box27928_2_gram40_run : box27928_2_gram38_right.bind (run row27928Orientation.signs 3 0x321021963291) = box27928_2_gram40_run0 :=
  box27928_2_gram40_run0_eq

def box27928_2_gram40 : Tree 12 := .close 3 0x321021963291
private theorem box27928_2_gram40_checked : box27928_2_gram40.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box27928_2_gram40_run (by decide +kernel)

def box27928_2_gram38 : Tree 12 := .split 34 0x6192829192615261219084a961929162926194a021909162a062926194a6a2966192926164316021219061929162a29121908230a1965263916221902130321021969162 1 9 (38815028249184) box27928_2_gram39 box27928_2_gram40
private theorem box27928_2_gram38_checked : box27928_2_gram38.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_2_gram38_run box27928_2_gram38_left_eq box27928_2_gram38_right_eq box27928_2_gram39_checked box27928_2_gram40_checked

def box27928_2_gram0 : Tree 12 := .split 3 0x2130b398b653 1 6 (108368181823509) box27928_2_gram1 box27928_2_gram38
private theorem box27928_2_gram0_checked : box27928_2_gram0.checkToFrom row27928Orientation.signs (fun _ => false) box27928_2_start = true :=
  Tree.checkToFrom_split_eq box27928_2_gram0_run box27928_2_gram0_left_eq box27928_2_gram0_right_eq box27928_2_gram1_checked box27928_2_gram38_checked

def box27928_2 : CoherenceTree 12 := .box box27928_2_gram0

theorem box27928_2_checked : box27928_2.withAngles row27928Pattern row27928Orientation.signs row27928Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27928Pattern) (s := row27928Orientation.signs) (cuts := row27928Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27928_2_gram0)
    box27928_2_start_eq box27928_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
