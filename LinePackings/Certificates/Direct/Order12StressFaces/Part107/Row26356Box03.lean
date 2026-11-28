module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26356_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box26356_3_start : Option (Grid 12) := box26356_3_startRows.map Grid.ofRows
private theorem box26356_3_start_eq : (some (angleStart row26356Pattern row26356Cuts (204896190859312, 205265626766245))) = box26356_3_start := by decide +kernel

private def box26356_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_start.bind (run row26356Orientation.signs 6 0x54935093b043904352618531))).map Grid.toRows)
private def box26356_3_gram0_run0 : Option (Grid 12) := box26356_3_gram0_run0Rows.map Grid.ofRows
private theorem box26356_3_gram0_run0_eq : (box26356_3_start.bind (run row26356Orientation.signs 6 0x54935093b043904352618531)) = box26356_3_gram0_run0 := by decide +kernel

private theorem box26356_3_gram0_run : box26356_3_start.bind (run row26356Orientation.signs 6 0x54935093b043904352618531) = box26356_3_gram0_run0 :=
  box26356_3_gram0_run0_eq

private def box26356_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram0_run0 0 0 0 7 (111046945961443) false).map Grid.toRows)
private def box26356_3_gram0_left : Option (Grid 12) := box26356_3_gram0_leftRows.map Grid.ofRows
private theorem box26356_3_gram0_left_eq : splitChild? row26356Orientation.signs box26356_3_gram0_run0 0 0 0 7 (111046945961443) false = box26356_3_gram0_left := by decide +kernel

private def box26356_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram0_run0 0 0 0 7 (111046945961443) true).map Grid.toRows)
private def box26356_3_gram0_right : Option (Grid 12) := box26356_3_gram0_rightRows.map Grid.ofRows
private theorem box26356_3_gram0_right_eq : splitChild? row26356Orientation.signs box26356_3_gram0_run0 0 0 0 7 (111046945961443) true = box26356_3_gram0_right := by decide +kernel

private theorem box26356_3_gram1_run : box26356_3_gram0_left.bind (run row26356Orientation.signs 0 0x0) = box26356_3_gram0_left :=
  run_from_zero row26356Orientation.signs 0 box26356_3_gram0_left

private def box26356_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram0_left 0 0 4 7 (-113378073571005) false).map Grid.toRows)
private def box26356_3_gram1_left : Option (Grid 12) := box26356_3_gram1_leftRows.map Grid.ofRows
private theorem box26356_3_gram1_left_eq : splitChild? row26356Orientation.signs box26356_3_gram0_left 0 0 4 7 (-113378073571005) false = box26356_3_gram1_left := by decide +kernel

private def box26356_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram0_left 0 0 4 7 (-113378073571005) true).map Grid.toRows)
private def box26356_3_gram1_right : Option (Grid 12) := box26356_3_gram1_rightRows.map Grid.ofRows
private theorem box26356_3_gram1_right_eq : splitChild? row26356Orientation.signs box26356_3_gram0_left 0 0 4 7 (-113378073571005) true = box26356_3_gram1_right := by decide +kernel

private def box26356_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram1_left.bind (run row26356Orientation.signs 7 0x7043749073907094905350737340))).map Grid.toRows)
private def box26356_3_gram2_run0 : Option (Grid 12) := box26356_3_gram2_run0Rows.map Grid.ofRows
private theorem box26356_3_gram2_run0_eq : (box26356_3_gram1_left.bind (run row26356Orientation.signs 7 0x7043749073907094905350737340)) = box26356_3_gram2_run0 := by decide +kernel

private theorem box26356_3_gram2_run : box26356_3_gram1_left.bind (run row26356Orientation.signs 7 0x7043749073907094905350737340) = box26356_3_gram2_run0 :=
  box26356_3_gram2_run0_eq

def box26356_3_gram2 : Tree 12 := .close 7 0x7043749073907094905350737340
private theorem box26356_3_gram2_checked : box26356_3_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_3_gram2_run (by decide +kernel)

private def box26356_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470))).map Grid.toRows)
private def box26356_3_gram3_run0 : Option (Grid 12) := box26356_3_gram3_run0Rows.map Grid.ofRows
private theorem box26356_3_gram3_run0_eq : (box26356_3_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470)) = box26356_3_gram3_run0 := by decide +kernel

private theorem box26356_3_gram3_run : box26356_3_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470) = box26356_3_gram3_run0 :=
  box26356_3_gram3_run0_eq

def box26356_3_gram3 : Tree 12 := .close 3 0x507450415470
private theorem box26356_3_gram3_checked : box26356_3_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box26356_3_gram3_run (by decide +kernel)

def box26356_3_gram1 : Tree 12 := .split 0 0x0 4 7 (-113378073571005) box26356_3_gram2 box26356_3_gram3
private theorem box26356_3_gram1_checked : box26356_3_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_3_gram1_run box26356_3_gram1_left_eq box26356_3_gram1_right_eq box26356_3_gram2_checked box26356_3_gram3_checked

private theorem box26356_3_gram4_run : box26356_3_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_3_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_3_gram0_right

private def box26356_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram0_right 0 0 4 7 (-113378073571005) false).map Grid.toRows)
private def box26356_3_gram4_left : Option (Grid 12) := box26356_3_gram4_leftRows.map Grid.ofRows
private theorem box26356_3_gram4_left_eq : splitChild? row26356Orientation.signs box26356_3_gram0_right 0 0 4 7 (-113378073571005) false = box26356_3_gram4_left := by decide +kernel

private def box26356_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram0_right 0 0 4 7 (-113378073571005) true).map Grid.toRows)
private def box26356_3_gram4_right : Option (Grid 12) := box26356_3_gram4_rightRows.map Grid.ofRows
private theorem box26356_3_gram4_right_eq : splitChild? row26356Orientation.signs box26356_3_gram0_right 0 0 4 7 (-113378073571005) true = box26356_3_gram4_right := by decide +kernel

private def box26356_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram4_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_3_gram5_run0 : Option (Grid 12) := box26356_3_gram5_run0Rows.map Grid.ofRows
private theorem box26356_3_gram5_run0_eq : (box26356_3_gram4_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_3_gram5_run0 := by decide +kernel

private theorem box26356_3_gram5_run : box26356_3_gram4_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_3_gram5_run0 :=
  box26356_3_gram5_run0_eq

private def box26356_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram5_run0 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box26356_3_gram5_left : Option (Grid 12) := box26356_3_gram5_leftRows.map Grid.ofRows
private theorem box26356_3_gram5_left_eq : splitChild? row26356Orientation.signs box26356_3_gram5_run0 0 0 0 7 (158156286363844) false = box26356_3_gram5_left := by decide +kernel

private def box26356_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram5_run0 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box26356_3_gram5_right : Option (Grid 12) := box26356_3_gram5_rightRows.map Grid.ofRows
private theorem box26356_3_gram5_right_eq : splitChild? row26356Orientation.signs box26356_3_gram5_run0 0 0 0 7 (158156286363844) true = box26356_3_gram5_right := by decide +kernel

private def box26356_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340))).map Grid.toRows)
private def box26356_3_gram6_run0 : Option (Grid 12) := box26356_3_gram6_run0Rows.map Grid.ofRows
private theorem box26356_3_gram6_run0_eq : (box26356_3_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340)) = box26356_3_gram6_run0 := by decide +kernel

private theorem box26356_3_gram6_run : box26356_3_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340) = box26356_3_gram6_run0 :=
  box26356_3_gram6_run0_eq

private def box26356_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram6_run0 0 0 4 7 (-159321850168625) false).map Grid.toRows)
private def box26356_3_gram6_left : Option (Grid 12) := box26356_3_gram6_leftRows.map Grid.ofRows
private theorem box26356_3_gram6_left_eq : splitChild? row26356Orientation.signs box26356_3_gram6_run0 0 0 4 7 (-159321850168625) false = box26356_3_gram6_left := by decide +kernel

private def box26356_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram6_run0 0 0 4 7 (-159321850168625) true).map Grid.toRows)
private def box26356_3_gram6_right : Option (Grid 12) := box26356_3_gram6_rightRows.map Grid.ofRows
private theorem box26356_3_gram6_right_eq : splitChild? row26356Orientation.signs box26356_3_gram6_run0 0 0 4 7 (-159321850168625) true = box26356_3_gram6_right := by decide +kernel

private def box26356_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram6_left.bind (run row26356Orientation.signs 32 0xb083804384b1b041b140b187b195b043914071b8b587b395b19585b9b587b08485b9b083b57380739072984185418497b397b3847364927398413290849776947364927398413290964063409140631090726072847154307694718450939273913284719041329096407194907260729132713021307694b78492735073925332707340))).map Grid.toRows)
private def box26356_3_gram7_run0 : Option (Grid 12) := box26356_3_gram7_run0Rows.map Grid.ofRows
private theorem box26356_3_gram7_run0_eq : (box26356_3_gram6_left.bind (run row26356Orientation.signs 32 0xb083804384b1b041b140b187b195b043914071b8b587b395b19585b9b587b08485b9b083b57380739072984185418497b397b3847364927398413290849776947364927398413290964063409140631090726072847154307694718450939273913284719041329096407194907260729132713021307694b78492735073925332707340)) = box26356_3_gram7_run0 := by decide +kernel

private def box26356_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram7_run0.bind (run row26356Orientation.signs 32 0xb083804384b1b041b140b187b195b043914071b8b587b395b19585b9b587b08485b9b083b57380739072984185418497b397b38473649273984132908497769473649273))).map Grid.toRows)
private def box26356_3_gram7_run32 : Option (Grid 12) := box26356_3_gram7_run32Rows.map Grid.ofRows
private theorem box26356_3_gram7_run32_eq : (box26356_3_gram7_run0.bind (run row26356Orientation.signs 32 0xb083804384b1b041b140b187b195b043914071b8b587b395b19585b9b587b08485b9b083b57380739072984185418497b397b38473649273984132908497769473649273)) = box26356_3_gram7_run32 := by decide +kernel

private def box26356_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram7_run32.bind (run row26356Orientation.signs 2 0xb0838043))).map Grid.toRows)
private def box26356_3_gram7_run64 : Option (Grid 12) := box26356_3_gram7_run64Rows.map Grid.ofRows
private theorem box26356_3_gram7_run64_eq : (box26356_3_gram7_run32.bind (run row26356Orientation.signs 2 0xb0838043)) = box26356_3_gram7_run64 := by decide +kernel

private theorem box26356_3_gram7_run : box26356_3_gram6_left.bind (run row26356Orientation.signs 66 0xb083804384b1b041b140b187b195b043914071b8b587b395b19585b9b587b08485b9b083b57380739072984185418497b397b3847364927398413290849776947364927398413290964063409140631090726072847154307694718450939273913284719041329096407194907260729132713021307694b78492735073925332707340) = box26356_3_gram7_run64 :=
  run_from_eq row26356Orientation.signs 32 34 0xb083804384b1b041b140b187b195b043914071b8b587b395b19585b9b587b08485b9b083b57380739072984185418497b397b3847364927398413290849776947364927398413290964063409140631090726072847154307694718450939273913284719041329096407194907260729132713021307694b78492735073925332707340 box26356_3_gram7_run0_eq (run_from_eq row26356Orientation.signs 32 2 0xb083804384b1b041b140b187b195b043914071b8b587b395b19585b9b587b08485b9b083b57380739072984185418497b397b38473649273984132908497769473649273 box26356_3_gram7_run32_eq (box26356_3_gram7_run64_eq))

def box26356_3_gram7 : Tree 12 := .close 66 0xb083804384b1b041b140b187b195b043914071b8b587b395b19585b9b587b08485b9b083b57380739072984185418497b397b3847364927398413290849776947364927398413290964063409140631090726072847154307694718450939273913284719041329096407194907260729132713021307694b78492735073925332707340
private theorem box26356_3_gram7_checked : box26356_3_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box26356_3_gram7_run (by decide +kernel)

private theorem box26356_3_gram8_run : box26356_3_gram6_right.bind (run row26356Orientation.signs 0 0x0) = box26356_3_gram6_right :=
  run_from_zero row26356Orientation.signs 0 box26356_3_gram6_right

private def box26356_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram6_right 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box26356_3_gram8_left : Option (Grid 12) := box26356_3_gram8_leftRows.map Grid.ofRows
private theorem box26356_3_gram8_left_eq : splitChild? row26356Orientation.signs box26356_3_gram6_right 0 0 0 7 (134601616162643) false = box26356_3_gram8_left := by decide +kernel

private def box26356_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram6_right 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box26356_3_gram8_right : Option (Grid 12) := box26356_3_gram8_rightRows.map Grid.ofRows
private theorem box26356_3_gram8_right_eq : splitChild? row26356Orientation.signs box26356_3_gram6_right 0 0 0 7 (134601616162643) true = box26356_3_gram8_right := by decide +kernel

private def box26356_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130))).map Grid.toRows)
private def box26356_3_gram9_run0 : Option (Grid 12) := box26356_3_gram9_run0Rows.map Grid.ofRows
private theorem box26356_3_gram9_run0_eq : (box26356_3_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130)) = box26356_3_gram9_run0 := by decide +kernel

private theorem box26356_3_gram9_run : box26356_3_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130) = box26356_3_gram9_run0 :=
  box26356_3_gram9_run0_eq

def box26356_3_gram9 : Tree 12 := .close 9 0x709490749054547154305073734071407130
private theorem box26356_3_gram9_checked : box26356_3_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box26356_3_gram9_run (by decide +kernel)

private def box26356_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram8_right.bind (run row26356Orientation.signs 30 0xb05150415490b140b19550b4b574b074b754b054b78154715041b187b087b1957194b574b75491545471719491322130927392533270734071407130))).map Grid.toRows)
private def box26356_3_gram10_run0 : Option (Grid 12) := box26356_3_gram10_run0Rows.map Grid.ofRows
private theorem box26356_3_gram10_run0_eq : (box26356_3_gram8_right.bind (run row26356Orientation.signs 30 0xb05150415490b140b19550b4b574b074b754b054b78154715041b187b087b1957194b574b75491545471719491322130927392533270734071407130)) = box26356_3_gram10_run0 := by decide +kernel

private theorem box26356_3_gram10_run : box26356_3_gram8_right.bind (run row26356Orientation.signs 30 0xb05150415490b140b19550b4b574b074b754b054b78154715041b187b087b1957194b574b75491545471719491322130927392533270734071407130) = box26356_3_gram10_run0 :=
  box26356_3_gram10_run0_eq

def box26356_3_gram10 : Tree 12 := .close 30 0xb05150415490b140b19550b4b574b074b754b054b78154715041b187b087b1957194b574b75491545471719491322130927392533270734071407130
private theorem box26356_3_gram10_checked : box26356_3_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box26356_3_gram10_run (by decide +kernel)

def box26356_3_gram8 : Tree 12 := .split 0 0x0 0 7 (134601616162643) box26356_3_gram9 box26356_3_gram10
private theorem box26356_3_gram8_checked : box26356_3_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box26356_3_gram8_run box26356_3_gram8_left_eq box26356_3_gram8_right_eq box26356_3_gram9_checked box26356_3_gram10_checked

def box26356_3_gram6 : Tree 12 := .split 3 0x527332707340 4 7 (-159321850168625) box26356_3_gram7 box26356_3_gram8
private theorem box26356_3_gram6_checked : box26356_3_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box26356_3_gram6_run box26356_3_gram6_left_eq box26356_3_gram6_right_eq box26356_3_gram7_checked box26356_3_gram8_checked

private def box26356_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram5_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_3_gram11_run0 : Option (Grid 12) := box26356_3_gram11_run0Rows.map Grid.ofRows
private theorem box26356_3_gram11_run0_eq : (box26356_3_gram5_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_3_gram11_run0 := by decide +kernel

private theorem box26356_3_gram11_run : box26356_3_gram5_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_3_gram11_run0 :=
  box26356_3_gram11_run0_eq

private def box26356_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram11_run0 0 0 4 7 (-159321850168625) false).map Grid.toRows)
private def box26356_3_gram11_left : Option (Grid 12) := box26356_3_gram11_leftRows.map Grid.ofRows
private theorem box26356_3_gram11_left_eq : splitChild? row26356Orientation.signs box26356_3_gram11_run0 0 0 4 7 (-159321850168625) false = box26356_3_gram11_left := by decide +kernel

private def box26356_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram11_run0 0 0 4 7 (-159321850168625) true).map Grid.toRows)
private def box26356_3_gram11_right : Option (Grid 12) := box26356_3_gram11_rightRows.map Grid.ofRows
private theorem box26356_3_gram11_right_eq : splitChild? row26356Orientation.signs box26356_3_gram11_run0 0 0 4 7 (-159321850168625) true = box26356_3_gram11_right := by decide +kernel

private def box26356_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram11_left.bind (run row26356Orientation.signs 28 0xb841b195b184b5739173b143913232808270b384718473649273925321606340843082308130841063108074527360723270764073407140))).map Grid.toRows)
private def box26356_3_gram12_run0 : Option (Grid 12) := box26356_3_gram12_run0Rows.map Grid.ofRows
private theorem box26356_3_gram12_run0_eq : (box26356_3_gram11_left.bind (run row26356Orientation.signs 28 0xb841b195b184b5739173b143913232808270b384718473649273925321606340843082308130841063108074527360723270764073407140)) = box26356_3_gram12_run0 := by decide +kernel

private theorem box26356_3_gram12_run : box26356_3_gram11_left.bind (run row26356Orientation.signs 28 0xb841b195b184b5739173b143913232808270b384718473649273925321606340843082308130841063108074527360723270764073407140) = box26356_3_gram12_run0 :=
  box26356_3_gram12_run0_eq

def box26356_3_gram12 : Tree 12 := .close 28 0xb841b195b184b5739173b143913232808270b384718473649273925321606340843082308130841063108074527360723270764073407140
private theorem box26356_3_gram12_checked : box26356_3_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box26356_3_gram12_run (by decide +kernel)

private theorem box26356_3_gram13_run : box26356_3_gram11_right.bind (run row26356Orientation.signs 0 0x0) = box26356_3_gram11_right :=
  run_from_zero row26356Orientation.signs 0 box26356_3_gram11_right

private def box26356_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram11_right 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box26356_3_gram13_left : Option (Grid 12) := box26356_3_gram13_leftRows.map Grid.ofRows
private theorem box26356_3_gram13_left_eq : splitChild? row26356Orientation.signs box26356_3_gram11_right 0 0 0 7 (181710956565044) false = box26356_3_gram13_left := by decide +kernel

private def box26356_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram11_right 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box26356_3_gram13_right : Option (Grid 12) := box26356_3_gram13_rightRows.map Grid.ofRows
private theorem box26356_3_gram13_right_eq : splitChild? row26356Orientation.signs box26356_3_gram11_right 0 0 0 7 (181710956565044) true = box26356_3_gram13_right := by decide +kernel

private def box26356_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram13_left.bind (run row26356Orientation.signs 5 0x92537130527332707340))).map Grid.toRows)
private def box26356_3_gram14_run0 : Option (Grid 12) := box26356_3_gram14_run0Rows.map Grid.ofRows
private theorem box26356_3_gram14_run0_eq : (box26356_3_gram13_left.bind (run row26356Orientation.signs 5 0x92537130527332707340)) = box26356_3_gram14_run0 := by decide +kernel

private theorem box26356_3_gram14_run : box26356_3_gram13_left.bind (run row26356Orientation.signs 5 0x92537130527332707340) = box26356_3_gram14_run0 :=
  box26356_3_gram14_run0_eq

private def box26356_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram14_run0 0 0 4 7 (-136349961869815) false).map Grid.toRows)
private def box26356_3_gram14_left : Option (Grid 12) := box26356_3_gram14_leftRows.map Grid.ofRows
private theorem box26356_3_gram14_left_eq : splitChild? row26356Orientation.signs box26356_3_gram14_run0 0 0 4 7 (-136349961869815) false = box26356_3_gram14_left := by decide +kernel

private def box26356_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram14_run0 0 0 4 7 (-136349961869815) true).map Grid.toRows)
private def box26356_3_gram14_right : Option (Grid 12) := box26356_3_gram14_rightRows.map Grid.ofRows
private theorem box26356_3_gram14_right_eq : splitChild? row26356Orientation.signs box26356_3_gram14_run0 0 0 4 7 (-136349961869815) true = box26356_3_gram14_right := by decide +kernel

private def box26356_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram14_left.bind (run row26356Orientation.signs 15 0xb184b187b195b573b143b38484717194913271302130b784927332707340))).map Grid.toRows)
private def box26356_3_gram15_run0 : Option (Grid 12) := box26356_3_gram15_run0Rows.map Grid.ofRows
private theorem box26356_3_gram15_run0_eq : (box26356_3_gram14_left.bind (run row26356Orientation.signs 15 0xb184b187b195b573b143b38484717194913271302130b784927332707340)) = box26356_3_gram15_run0 := by decide +kernel

private theorem box26356_3_gram15_run : box26356_3_gram14_left.bind (run row26356Orientation.signs 15 0xb184b187b195b573b143b38484717194913271302130b784927332707340) = box26356_3_gram15_run0 :=
  box26356_3_gram15_run0_eq

private def box26356_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram15_run0 0 0 0 7 (169933621464444) false).map Grid.toRows)
private def box26356_3_gram15_left : Option (Grid 12) := box26356_3_gram15_leftRows.map Grid.ofRows
private theorem box26356_3_gram15_left_eq : splitChild? row26356Orientation.signs box26356_3_gram15_run0 0 0 0 7 (169933621464444) false = box26356_3_gram15_left := by decide +kernel

private def box26356_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram15_run0 0 0 0 7 (169933621464444) true).map Grid.toRows)
private def box26356_3_gram15_right : Option (Grid 12) := box26356_3_gram15_rightRows.map Grid.ofRows
private theorem box26356_3_gram15_right_eq : splitChild? row26356Orientation.signs box26356_3_gram15_run0 0 0 0 7 (169933621464444) true = box26356_3_gram15_right := by decide +kernel

private def box26356_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram15_left.bind (run row26356Orientation.signs 8 0xb481847171b8b195b571b75171407130))).map Grid.toRows)
private def box26356_3_gram16_run0 : Option (Grid 12) := box26356_3_gram16_run0Rows.map Grid.ofRows
private theorem box26356_3_gram16_run0_eq : (box26356_3_gram15_left.bind (run row26356Orientation.signs 8 0xb481847171b8b195b571b75171407130)) = box26356_3_gram16_run0 := by decide +kernel

private theorem box26356_3_gram16_run : box26356_3_gram15_left.bind (run row26356Orientation.signs 8 0xb481847171b8b195b571b75171407130) = box26356_3_gram16_run0 :=
  box26356_3_gram16_run0_eq

def box26356_3_gram16 : Tree 12 := .close 8 0xb481847171b8b195b571b75171407130
private theorem box26356_3_gram16_checked : box26356_3_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box26356_3_gram16_run (by decide +kernel)

private def box26356_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram15_right.bind (run row26356Orientation.signs 10 0x74b1b781b48171b8b195b571b751714071307320))).map Grid.toRows)
private def box26356_3_gram17_run0 : Option (Grid 12) := box26356_3_gram17_run0Rows.map Grid.ofRows
private theorem box26356_3_gram17_run0_eq : (box26356_3_gram15_right.bind (run row26356Orientation.signs 10 0x74b1b781b48171b8b195b571b751714071307320)) = box26356_3_gram17_run0 := by decide +kernel

private theorem box26356_3_gram17_run : box26356_3_gram15_right.bind (run row26356Orientation.signs 10 0x74b1b781b48171b8b195b571b751714071307320) = box26356_3_gram17_run0 :=
  box26356_3_gram17_run0_eq

def box26356_3_gram17 : Tree 12 := .close 10 0x74b1b781b48171b8b195b571b751714071307320
private theorem box26356_3_gram17_checked : box26356_3_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box26356_3_gram17_run (by decide +kernel)

def box26356_3_gram15 : Tree 12 := .split 15 0xb184b187b195b573b143b38484717194913271302130b784927332707340 0 7 (169933621464444) box26356_3_gram16 box26356_3_gram17
private theorem box26356_3_gram15_checked : box26356_3_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box26356_3_gram15_run box26356_3_gram15_left_eq box26356_3_gram15_right_eq box26356_3_gram16_checked box26356_3_gram17_checked

private def box26356_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram14_right.bind (run row26356Orientation.signs 13 0x9471743173b871b8b395b1957194b5749174b754915454717140))).map Grid.toRows)
private def box26356_3_gram18_run0 : Option (Grid 12) := box26356_3_gram18_run0Rows.map Grid.ofRows
private theorem box26356_3_gram18_run0_eq : (box26356_3_gram14_right.bind (run row26356Orientation.signs 13 0x9471743173b871b8b395b1957194b5749174b754915454717140)) = box26356_3_gram18_run0 := by decide +kernel

private theorem box26356_3_gram18_run : box26356_3_gram14_right.bind (run row26356Orientation.signs 13 0x9471743173b871b8b395b1957194b5749174b754915454717140) = box26356_3_gram18_run0 :=
  box26356_3_gram18_run0_eq

def box26356_3_gram18 : Tree 12 := .close 13 0x9471743173b871b8b395b1957194b5749174b754915454717140
private theorem box26356_3_gram18_checked : box26356_3_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box26356_3_gram18_run (by decide +kernel)

def box26356_3_gram14 : Tree 12 := .split 5 0x92537130527332707340 4 7 (-136349961869815) box26356_3_gram15 box26356_3_gram18
private theorem box26356_3_gram14_checked : box26356_3_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box26356_3_gram14_run box26356_3_gram14_left_eq box26356_3_gram14_right_eq box26356_3_gram15_checked box26356_3_gram18_checked

private def box26356_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram13_right.bind (run row26356Orientation.signs 16 0xb1436072b38492739253843071302130b0878074527384703270764073407320))).map Grid.toRows)
private def box26356_3_gram19_run0 : Option (Grid 12) := box26356_3_gram19_run0Rows.map Grid.ofRows
private theorem box26356_3_gram19_run0_eq : (box26356_3_gram13_right.bind (run row26356Orientation.signs 16 0xb1436072b38492739253843071302130b0878074527384703270764073407320)) = box26356_3_gram19_run0 := by decide +kernel

private theorem box26356_3_gram19_run : box26356_3_gram13_right.bind (run row26356Orientation.signs 16 0xb1436072b38492739253843071302130b0878074527384703270764073407320) = box26356_3_gram19_run0 :=
  box26356_3_gram19_run0_eq

private def box26356_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram19_run0 0 0 4 7 (-136349961869815) false).map Grid.toRows)
private def box26356_3_gram19_left : Option (Grid 12) := box26356_3_gram19_leftRows.map Grid.ofRows
private theorem box26356_3_gram19_left_eq : splitChild? row26356Orientation.signs box26356_3_gram19_run0 0 0 4 7 (-136349961869815) false = box26356_3_gram19_left := by decide +kernel

private def box26356_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram19_run0 0 0 4 7 (-136349961869815) true).map Grid.toRows)
private def box26356_3_gram19_right : Option (Grid 12) := box26356_3_gram19_rightRows.map Grid.ofRows
private theorem box26356_3_gram19_right_eq : splitChild? row26356Orientation.signs box26356_3_gram19_run0 0 0 4 7 (-136349961869815) true = box26356_3_gram19_right := by decide +kernel

private def box26356_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram19_left.bind (run row26356Orientation.signs 32 0xb084b05484b154b1b48154715061614065ba71b8b195b184b5735473607291325371b64084307620b187b784b3847184b08480749273607284717640734071407620))).map Grid.toRows)
private def box26356_3_gram20_run0 : Option (Grid 12) := box26356_3_gram20_run0Rows.map Grid.ofRows
private theorem box26356_3_gram20_run0_eq : (box26356_3_gram19_left.bind (run row26356Orientation.signs 32 0xb084b05484b154b1b48154715061614065ba71b8b195b184b5735473607291325371b64084307620b187b784b3847184b08480749273607284717640734071407620)) = box26356_3_gram20_run0 := by decide +kernel

private def box26356_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram20_run0.bind (run row26356Orientation.signs 1 0xb084))).map Grid.toRows)
private def box26356_3_gram20_run32 : Option (Grid 12) := box26356_3_gram20_run32Rows.map Grid.ofRows
private theorem box26356_3_gram20_run32_eq : (box26356_3_gram20_run0.bind (run row26356Orientation.signs 1 0xb084)) = box26356_3_gram20_run32 := by decide +kernel

private theorem box26356_3_gram20_run : box26356_3_gram19_left.bind (run row26356Orientation.signs 33 0xb084b05484b154b1b48154715061614065ba71b8b195b184b5735473607291325371b64084307620b187b784b3847184b08480749273607284717640734071407620) = box26356_3_gram20_run32 :=
  run_from_eq row26356Orientation.signs 32 1 0xb084b05484b154b1b48154715061614065ba71b8b195b184b5735473607291325371b64084307620b187b784b3847184b08480749273607284717640734071407620 box26356_3_gram20_run0_eq (box26356_3_gram20_run32_eq)

def box26356_3_gram20 : Tree 12 := .close 33 0xb084b05484b154b1b48154715061614065ba71b8b195b184b5735473607291325371b64084307620b187b784b3847184b08480749273607284717640734071407620
private theorem box26356_3_gram20_checked : box26356_3_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box26356_3_gram20_run (by decide +kernel)

private theorem box26356_3_gram21_run : box26356_3_gram19_right.bind (run row26356Orientation.signs 0 0x0) = box26356_3_gram19_right :=
  run_from_zero row26356Orientation.signs 0 box26356_3_gram19_right

private def box26356_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram19_right 0 0 0 7 (193488291665644) false).map Grid.toRows)
private def box26356_3_gram21_left : Option (Grid 12) := box26356_3_gram21_leftRows.map Grid.ofRows
private theorem box26356_3_gram21_left_eq : splitChild? row26356Orientation.signs box26356_3_gram19_right 0 0 0 7 (193488291665644) false = box26356_3_gram21_left := by decide +kernel

private def box26356_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram19_right 0 0 0 7 (193488291665644) true).map Grid.toRows)
private def box26356_3_gram21_right : Option (Grid 12) := box26356_3_gram21_rightRows.map Grid.ofRows
private theorem box26356_3_gram21_right_eq : splitChild? row26356Orientation.signs box26356_3_gram19_right 0 0 0 7 (193488291665644) true = box26356_3_gram21_right := by decide +kernel

private def box26356_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram21_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130))).map Grid.toRows)
private def box26356_3_gram22_run0 : Option (Grid 12) := box26356_3_gram22_run0Rows.map Grid.ofRows
private theorem box26356_3_gram22_run0_eq : (box26356_3_gram21_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130)) = box26356_3_gram22_run0 := by decide +kernel

private theorem box26356_3_gram22_run : box26356_3_gram21_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130) = box26356_3_gram22_run0 :=
  box26356_3_gram22_run0_eq

def box26356_3_gram22 : Tree 12 := .close 11 0xb781b74171b8b187b195b574b7549154547171407130
private theorem box26356_3_gram22_checked : box26356_3_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box26356_3_gram22_run (by decide +kernel)

private def box26356_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram21_right.bind (run row26356Orientation.signs 25 0xb187b195718585b4b5749174b754b783548185b9b395b384b574983291328571847154715371827132707340714071307320))).map Grid.toRows)
private def box26356_3_gram23_run0 : Option (Grid 12) := box26356_3_gram23_run0Rows.map Grid.ofRows
private theorem box26356_3_gram23_run0_eq : (box26356_3_gram21_right.bind (run row26356Orientation.signs 25 0xb187b195718585b4b5749174b754b783548185b9b395b384b574983291328571847154715371827132707340714071307320)) = box26356_3_gram23_run0 := by decide +kernel

private theorem box26356_3_gram23_run : box26356_3_gram21_right.bind (run row26356Orientation.signs 25 0xb187b195718585b4b5749174b754b783548185b9b395b384b574983291328571847154715371827132707340714071307320) = box26356_3_gram23_run0 :=
  box26356_3_gram23_run0_eq

def box26356_3_gram23 : Tree 12 := .close 25 0xb187b195718585b4b5749174b754b783548185b9b395b384b574983291328571847154715371827132707340714071307320
private theorem box26356_3_gram23_checked : box26356_3_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box26356_3_gram23_run (by decide +kernel)

def box26356_3_gram21 : Tree 12 := .split 0 0x0 0 7 (193488291665644) box26356_3_gram22 box26356_3_gram23
private theorem box26356_3_gram21_checked : box26356_3_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box26356_3_gram21_run box26356_3_gram21_left_eq box26356_3_gram21_right_eq box26356_3_gram22_checked box26356_3_gram23_checked

def box26356_3_gram19 : Tree 12 := .split 16 0xb1436072b38492739253843071302130b0878074527384703270764073407320 4 7 (-136349961869815) box26356_3_gram20 box26356_3_gram21
private theorem box26356_3_gram19_checked : box26356_3_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box26356_3_gram19_run box26356_3_gram19_left_eq box26356_3_gram19_right_eq box26356_3_gram20_checked box26356_3_gram21_checked

def box26356_3_gram13 : Tree 12 := .split 0 0x0 0 7 (181710956565044) box26356_3_gram14 box26356_3_gram19
private theorem box26356_3_gram13_checked : box26356_3_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box26356_3_gram13_run box26356_3_gram13_left_eq box26356_3_gram13_right_eq box26356_3_gram14_checked box26356_3_gram19_checked

def box26356_3_gram11 : Tree 12 := .split 1 0x7320 4 7 (-159321850168625) box26356_3_gram12 box26356_3_gram13
private theorem box26356_3_gram11_checked : box26356_3_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box26356_3_gram11_run box26356_3_gram11_left_eq box26356_3_gram11_right_eq box26356_3_gram12_checked box26356_3_gram13_checked

def box26356_3_gram5 : Tree 12 := .split 1 0xb784 0 7 (158156286363844) box26356_3_gram6 box26356_3_gram11
private theorem box26356_3_gram5_checked : box26356_3_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box26356_3_gram5_run box26356_3_gram5_left_eq box26356_3_gram5_right_eq box26356_3_gram6_checked box26356_3_gram11_checked

private def box26356_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram4_right.bind (run row26356Orientation.signs 1 0x5497))).map Grid.toRows)
private def box26356_3_gram24_run0 : Option (Grid 12) := box26356_3_gram24_run0Rows.map Grid.ofRows
private theorem box26356_3_gram24_run0_eq : (box26356_3_gram4_right.bind (run row26356Orientation.signs 1 0x5497)) = box26356_3_gram24_run0 := by decide +kernel

private theorem box26356_3_gram24_run : box26356_3_gram4_right.bind (run row26356Orientation.signs 1 0x5497) = box26356_3_gram24_run0 :=
  box26356_3_gram24_run0_eq

private def box26356_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram24_run0 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box26356_3_gram24_left : Option (Grid 12) := box26356_3_gram24_leftRows.map Grid.ofRows
private theorem box26356_3_gram24_left_eq : splitChild? row26356Orientation.signs box26356_3_gram24_run0 0 0 0 7 (158156286363844) false = box26356_3_gram24_left := by decide +kernel

private def box26356_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram24_run0 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box26356_3_gram24_right : Option (Grid 12) := box26356_3_gram24_rightRows.map Grid.ofRows
private theorem box26356_3_gram24_right_eq : splitChild? row26356Orientation.signs box26356_3_gram24_run0 0 0 0 7 (158156286363844) true = box26356_3_gram24_right := by decide +kernel

private def box26356_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram24_left.bind (run row26356Orientation.signs 32 0x754171b8b195b574b7549154547171405430507474517140543054975074745171405430549750745043745171405430549750747451714054305074504374517140745171405497745171407451714054977451714071307340))).map Grid.toRows)
private def box26356_3_gram25_run0 : Option (Grid 12) := box26356_3_gram25_run0Rows.map Grid.ofRows
private theorem box26356_3_gram25_run0_eq : (box26356_3_gram24_left.bind (run row26356Orientation.signs 32 0x754171b8b195b574b7549154547171405430507474517140543054975074745171405430549750745043745171405430549750747451714054305074504374517140745171405497745171407451714054977451714071307340)) = box26356_3_gram25_run0 := by decide +kernel

private def box26356_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram25_run0.bind (run row26356Orientation.signs 13 0x754171b8b195b574b75491545471714054305074745171405430))).map Grid.toRows)
private def box26356_3_gram25_run32 : Option (Grid 12) := box26356_3_gram25_run32Rows.map Grid.ofRows
private theorem box26356_3_gram25_run32_eq : (box26356_3_gram25_run0.bind (run row26356Orientation.signs 13 0x754171b8b195b574b75491545471714054305074745171405430)) = box26356_3_gram25_run32 := by decide +kernel

private theorem box26356_3_gram25_run : box26356_3_gram24_left.bind (run row26356Orientation.signs 45 0x754171b8b195b574b7549154547171405430507474517140543054975074745171405430549750745043745171405430549750747451714054305074504374517140745171405497745171407451714054977451714071307340) = box26356_3_gram25_run32 :=
  run_from_eq row26356Orientation.signs 32 13 0x754171b8b195b574b7549154547171405430507474517140543054975074745171405430549750745043745171405430549750747451714054305074504374517140745171405497745171407451714054977451714071307340 box26356_3_gram25_run0_eq (box26356_3_gram25_run32_eq)

def box26356_3_gram25 : Tree 12 := .close 45 0x754171b8b195b574b7549154547171405430507474517140543054975074745171405430549750745043745171405430549750747451714054305074504374517140745171405497745171407451714054977451714071307340
private theorem box26356_3_gram25_checked : box26356_3_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box26356_3_gram25_run (by decide +kernel)

private def box26356_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram24_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_3_gram26_run0 : Option (Grid 12) := box26356_3_gram26_run0Rows.map Grid.ofRows
private theorem box26356_3_gram26_run0_eq : (box26356_3_gram24_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_3_gram26_run0 := by decide +kernel

private theorem box26356_3_gram26_run : box26356_3_gram24_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_3_gram26_run0 :=
  box26356_3_gram26_run0_eq

private def box26356_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram26_run0 0 0 4 7 (-67434296973385) false).map Grid.toRows)
private def box26356_3_gram26_left : Option (Grid 12) := box26356_3_gram26_leftRows.map Grid.ofRows
private theorem box26356_3_gram26_left_eq : splitChild? row26356Orientation.signs box26356_3_gram26_run0 0 0 4 7 (-67434296973385) false = box26356_3_gram26_left := by decide +kernel

private def box26356_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram26_run0 0 0 4 7 (-67434296973385) true).map Grid.toRows)
private def box26356_3_gram26_right : Option (Grid 12) := box26356_3_gram26_rightRows.map Grid.ofRows
private theorem box26356_3_gram26_right_eq : splitChild? row26356Orientation.signs box26356_3_gram26_run0 0 0 4 7 (-67434296973385) true = box26356_3_gram26_right := by decide +kernel

private def box26356_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram26_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_3_gram27_run0 : Option (Grid 12) := box26356_3_gram27_run0Rows.map Grid.ofRows
private theorem box26356_3_gram27_run0_eq : (box26356_3_gram26_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_3_gram27_run0 := by decide +kernel

private theorem box26356_3_gram27_run : box26356_3_gram26_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_3_gram27_run0 :=
  box26356_3_gram27_run0_eq

private def box26356_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram27_run0 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box26356_3_gram27_left : Option (Grid 12) := box26356_3_gram27_leftRows.map Grid.ofRows
private theorem box26356_3_gram27_left_eq : splitChild? row26356Orientation.signs box26356_3_gram27_run0 0 0 0 7 (181710956565044) false = box26356_3_gram27_left := by decide +kernel

private def box26356_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_3_gram27_run0 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box26356_3_gram27_right : Option (Grid 12) := box26356_3_gram27_rightRows.map Grid.ofRows
private theorem box26356_3_gram27_right_eq : splitChild? row26356Orientation.signs box26356_3_gram27_run0 0 0 0 7 (181710956565044) true = box26356_3_gram27_right := by decide +kernel

private def box26356_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram27_left.bind (run row26356Orientation.signs 9 0x73b8b387b395b574b7545471734071407130))).map Grid.toRows)
private def box26356_3_gram28_run0 : Option (Grid 12) := box26356_3_gram28_run0Rows.map Grid.ofRows
private theorem box26356_3_gram28_run0_eq : (box26356_3_gram27_left.bind (run row26356Orientation.signs 9 0x73b8b387b395b574b7545471734071407130)) = box26356_3_gram28_run0 := by decide +kernel

private theorem box26356_3_gram28_run : box26356_3_gram27_left.bind (run row26356Orientation.signs 9 0x73b8b387b395b574b7545471734071407130) = box26356_3_gram28_run0 :=
  box26356_3_gram28_run0_eq

def box26356_3_gram28 : Tree 12 := .close 9 0x73b8b387b395b574b7545471734071407130
private theorem box26356_3_gram28_checked : box26356_3_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box26356_3_gram28_run (by decide +kernel)

private def box26356_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram27_right.bind (run row26356Orientation.signs 19 0x75b47594b574b754b7837453547173b871b8b395b195b574b754915454717140713073407320))).map Grid.toRows)
private def box26356_3_gram29_run0 : Option (Grid 12) := box26356_3_gram29_run0Rows.map Grid.ofRows
private theorem box26356_3_gram29_run0_eq : (box26356_3_gram27_right.bind (run row26356Orientation.signs 19 0x75b47594b574b754b7837453547173b871b8b395b195b574b754915454717140713073407320)) = box26356_3_gram29_run0 := by decide +kernel

private theorem box26356_3_gram29_run : box26356_3_gram27_right.bind (run row26356Orientation.signs 19 0x75b47594b574b754b7837453547173b871b8b395b195b574b754915454717140713073407320) = box26356_3_gram29_run0 :=
  box26356_3_gram29_run0_eq

def box26356_3_gram29 : Tree 12 := .close 19 0x75b47594b574b754b7837453547173b871b8b395b195b574b754915454717140713073407320
private theorem box26356_3_gram29_checked : box26356_3_gram29.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box26356_3_gram29_run (by decide +kernel)

def box26356_3_gram27 : Tree 12 := .split 1 0x7340 0 7 (181710956565044) box26356_3_gram28 box26356_3_gram29
private theorem box26356_3_gram27_checked : box26356_3_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box26356_3_gram27_run box26356_3_gram27_left_eq box26356_3_gram27_right_eq box26356_3_gram28_checked box26356_3_gram29_checked

private def box26356_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_3_gram26_right.bind (run row26356Orientation.signs 7 0x71437340713073b8b395b794b574))).map Grid.toRows)
private def box26356_3_gram30_run0 : Option (Grid 12) := box26356_3_gram30_run0Rows.map Grid.ofRows
private theorem box26356_3_gram30_run0_eq : (box26356_3_gram26_right.bind (run row26356Orientation.signs 7 0x71437340713073b8b395b794b574)) = box26356_3_gram30_run0 := by decide +kernel

private theorem box26356_3_gram30_run : box26356_3_gram26_right.bind (run row26356Orientation.signs 7 0x71437340713073b8b395b794b574) = box26356_3_gram30_run0 :=
  box26356_3_gram30_run0_eq

def box26356_3_gram30 : Tree 12 := .close 7 0x71437340713073b8b395b794b574
private theorem box26356_3_gram30_checked : box26356_3_gram30.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box26356_3_gram30_run (by decide +kernel)

def box26356_3_gram26 : Tree 12 := .split 1 0x7320 4 7 (-67434296973385) box26356_3_gram27 box26356_3_gram30
private theorem box26356_3_gram26_checked : box26356_3_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box26356_3_gram26_run box26356_3_gram26_left_eq box26356_3_gram26_right_eq box26356_3_gram27_checked box26356_3_gram30_checked

def box26356_3_gram24 : Tree 12 := .split 1 0x5497 0 7 (158156286363844) box26356_3_gram25 box26356_3_gram26
private theorem box26356_3_gram24_checked : box26356_3_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box26356_3_gram24_run box26356_3_gram24_left_eq box26356_3_gram24_right_eq box26356_3_gram25_checked box26356_3_gram26_checked

def box26356_3_gram4 : Tree 12 := .split 0 0x0 4 7 (-113378073571005) box26356_3_gram5 box26356_3_gram24
private theorem box26356_3_gram4_checked : box26356_3_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_3_gram4_run box26356_3_gram4_left_eq box26356_3_gram4_right_eq box26356_3_gram5_checked box26356_3_gram24_checked

def box26356_3_gram0 : Tree 12 := .split 6 0x54935093b043904352618531 0 7 (111046945961443) box26356_3_gram1 box26356_3_gram4
private theorem box26356_3_gram0_checked : box26356_3_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_3_start = true :=
  Tree.checkToFrom_split_eq box26356_3_gram0_run box26356_3_gram0_left_eq box26356_3_gram0_right_eq box26356_3_gram1_checked box26356_3_gram4_checked

def box26356_3 : CoherenceTree 12 := .box box26356_3_gram0

theorem box26356_3_checked : box26356_3.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box26356_3_gram0)
    box26356_3_start_eq box26356_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
