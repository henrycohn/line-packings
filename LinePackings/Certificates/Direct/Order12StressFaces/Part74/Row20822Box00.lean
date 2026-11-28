module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20822 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20822_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20822Pattern row20822Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box20822_0_start : Option (Grid 12) := box20822_0_startRows.map Grid.ofRows
private theorem box20822_0_start_eq : (some (angleStart row20822Pattern row20822Cuts (203787883138514, 204526754952379))) = box20822_0_start := by decide +kernel

private def box20822_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_0_start.bind (run row20822Orientation.signs 29 0x84906132648061a4a174615265326032748140818490864074302130321021532130321021536032408121303210b39721538490439032602130))).map Grid.toRows)
private def box20822_0_gram0_run0 : Option (Grid 12) := box20822_0_gram0_run0Rows.map Grid.ofRows
private theorem box20822_0_gram0_run0_eq : (box20822_0_start.bind (run row20822Orientation.signs 29 0x84906132648061a4a174615265326032748140818490864074302130321021532130321021536032408121303210b39721538490439032602130)) = box20822_0_gram0_run0 := by decide +kernel

private theorem box20822_0_gram0_run : box20822_0_start.bind (run row20822Orientation.signs 29 0x84906132648061a4a174615265326032748140818490864074302130321021532130321021536032408121303210b39721538490439032602130) = box20822_0_gram0_run0 :=
  box20822_0_gram0_run0_eq

private def box20822_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_0_gram0_run0 0 0 1 9 (165181869237680) false).map Grid.toRows)
private def box20822_0_gram0_left : Option (Grid 12) := box20822_0_gram0_leftRows.map Grid.ofRows
private theorem box20822_0_gram0_left_eq : splitChild? row20822Orientation.signs box20822_0_gram0_run0 0 0 1 9 (165181869237680) false = box20822_0_gram0_left := by decide +kernel

private def box20822_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_0_gram0_run0 0 0 1 9 (165181869237680) true).map Grid.toRows)
private def box20822_0_gram0_right : Option (Grid 12) := box20822_0_gram0_rightRows.map Grid.ofRows
private theorem box20822_0_gram0_right_eq : splitChild? row20822Orientation.signs box20822_0_gram0_run0 0 0 1 9 (165181869237680) true = box20822_0_gram0_right := by decide +kernel

private def box20822_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_0_gram0_left.bind (run row20822Orientation.signs 17 0x21606130213063206310321061946094216364814081321061948193648190318640))).map Grid.toRows)
private def box20822_0_gram1_run0 : Option (Grid 12) := box20822_0_gram1_run0Rows.map Grid.ofRows
private theorem box20822_0_gram1_run0_eq : (box20822_0_gram0_left.bind (run row20822Orientation.signs 17 0x21606130213063206310321061946094216364814081321061948193648190318640)) = box20822_0_gram1_run0 := by decide +kernel

private theorem box20822_0_gram1_run : box20822_0_gram0_left.bind (run row20822Orientation.signs 17 0x21606130213063206310321061946094216364814081321061948193648190318640) = box20822_0_gram1_run0 :=
  box20822_0_gram1_run0_eq

def box20822_0_gram1 : Tree 12 := .close 17 0x21606130213063206310321061946094216364814081321061948193648190318640
private theorem box20822_0_gram1_checked : box20822_0_gram1.checkToFrom row20822Orientation.signs (fun _ => false) box20822_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box20822_0_gram1_run (by decide +kernel)

private def box20822_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_0_gram0_right.bind (run row20822Orientation.signs 32 0x6132954175b995b8b193b98354636532854150213210b3986194b9835463215365326032648143818490864074302130321075b8b3986194b98321536481438140819541854121303210b3988193b9835463215343919031))).map Grid.toRows)
private def box20822_0_gram2_run0 : Option (Grid 12) := box20822_0_gram2_run0Rows.map Grid.ofRows
private theorem box20822_0_gram2_run0_eq : (box20822_0_gram0_right.bind (run row20822Orientation.signs 32 0x6132954175b995b8b193b98354636532854150213210b3986194b9835463215365326032648143818490864074302130321075b8b3986194b98321536481438140819541854121303210b3988193b9835463215343919031)) = box20822_0_gram2_run0 := by decide +kernel

private def box20822_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_0_gram2_run0.bind (run row20822Orientation.signs 12 0x6132954175b995b8b193b98354636532854150213210b398))).map Grid.toRows)
private def box20822_0_gram2_run32 : Option (Grid 12) := box20822_0_gram2_run32Rows.map Grid.ofRows
private theorem box20822_0_gram2_run32_eq : (box20822_0_gram2_run0.bind (run row20822Orientation.signs 12 0x6132954175b995b8b193b98354636532854150213210b398)) = box20822_0_gram2_run32 := by decide +kernel

private theorem box20822_0_gram2_run : box20822_0_gram0_right.bind (run row20822Orientation.signs 44 0x6132954175b995b8b193b98354636532854150213210b3986194b9835463215365326032648143818490864074302130321075b8b3986194b98321536481438140819541854121303210b3988193b9835463215343919031) = box20822_0_gram2_run32 :=
  run_from_eq row20822Orientation.signs 32 12 0x6132954175b995b8b193b98354636532854150213210b3986194b9835463215365326032648143818490864074302130321075b8b3986194b98321536481438140819541854121303210b3988193b9835463215343919031 box20822_0_gram2_run0_eq (box20822_0_gram2_run32_eq)

private def box20822_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_0_gram2_run32 0 0 1 7 (40648769771135) false).map Grid.toRows)
private def box20822_0_gram2_left : Option (Grid 12) := box20822_0_gram2_leftRows.map Grid.ofRows
private theorem box20822_0_gram2_left_eq : splitChild? row20822Orientation.signs box20822_0_gram2_run32 0 0 1 7 (40648769771135) false = box20822_0_gram2_left := by decide +kernel

private def box20822_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_0_gram2_run32 0 0 1 7 (40648769771135) true).map Grid.toRows)
private def box20822_0_gram2_right : Option (Grid 12) := box20822_0_gram2_rightRows.map Grid.ofRows
private theorem box20822_0_gram2_right_eq : splitChild? row20822Orientation.signs box20822_0_gram2_run32 0 0 1 7 (40648769771135) true = box20822_0_gram2_right := by decide +kernel

private def box20822_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_0_gram2_left.bind (run row20822Orientation.signs 32 0x716576a4618474a186906490648086b975b964a795767695a184b65376a17481957195418490b980743075b9b398a8b7b097b695b09576a461946094a17454637481648143814081ba71a87195718490b980743075b9b197b097b175a174978380737481873175317031))).map Grid.toRows)
private def box20822_0_gram3_run0 : Option (Grid 12) := box20822_0_gram3_run0Rows.map Grid.ofRows
private theorem box20822_0_gram3_run0_eq : (box20822_0_gram2_left.bind (run row20822Orientation.signs 32 0x716576a4618474a186906490648086b975b964a795767695a184b65376a17481957195418490b980743075b9b398a8b7b097b695b09576a461946094a17454637481648143814081ba71a87195718490b980743075b9b197b097b175a174978380737481873175317031)) = box20822_0_gram3_run0 := by decide +kernel

private def box20822_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_0_gram3_run0.bind (run row20822Orientation.signs 21 0x716576a4618474a186906490648086b975b964a795767695a184b65376a17481957195418490b9807430))).map Grid.toRows)
private def box20822_0_gram3_run32 : Option (Grid 12) := box20822_0_gram3_run32Rows.map Grid.ofRows
private theorem box20822_0_gram3_run32_eq : (box20822_0_gram3_run0.bind (run row20822Orientation.signs 21 0x716576a4618474a186906490648086b975b964a795767695a184b65376a17481957195418490b9807430)) = box20822_0_gram3_run32 := by decide +kernel

private theorem box20822_0_gram3_run : box20822_0_gram2_left.bind (run row20822Orientation.signs 53 0x716576a4618474a186906490648086b975b964a795767695a184b65376a17481957195418490b980743075b9b398a8b7b097b695b09576a461946094a17454637481648143814081ba71a87195718490b980743075b9b197b097b175a174978380737481873175317031) = box20822_0_gram3_run32 :=
  run_from_eq row20822Orientation.signs 32 21 0x716576a4618474a186906490648086b975b964a795767695a184b65376a17481957195418490b980743075b9b398a8b7b097b695b09576a461946094a17454637481648143814081ba71a87195718490b980743075b9b197b097b175a174978380737481873175317031 box20822_0_gram3_run0_eq (box20822_0_gram3_run32_eq)

def box20822_0_gram3 : Tree 12 := .close 53 0x716576a4618474a186906490648086b975b964a795767695a184b65376a17481957195418490b980743075b9b398a8b7b097b695b09576a461946094a17454637481648143814081ba71a87195718490b980743075b9b197b097b175a174978380737481873175317031
private theorem box20822_0_gram3_checked : box20822_0_gram3.checkToFrom row20822Orientation.signs (fun _ => false) box20822_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box20822_0_gram3_run (by decide +kernel)

private def box20822_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_0_gram2_right.bind (run row20822Orientation.signs 30 0x61a77695a184a8719571a86186b975b96194a184b65364819571a861b98086b975b9b398a8b7b097b695a184ba71b980b180a8b7b097ba71a8717031))).map Grid.toRows)
private def box20822_0_gram4_run0 : Option (Grid 12) := box20822_0_gram4_run0Rows.map Grid.ofRows
private theorem box20822_0_gram4_run0_eq : (box20822_0_gram2_right.bind (run row20822Orientation.signs 30 0x61a77695a184a8719571a86186b975b96194a184b65364819571a861b98086b975b9b398a8b7b097b695a184ba71b980b180a8b7b097ba71a8717031)) = box20822_0_gram4_run0 := by decide +kernel

private theorem box20822_0_gram4_run : box20822_0_gram2_right.bind (run row20822Orientation.signs 30 0x61a77695a184a8719571a86186b975b96194a184b65364819571a861b98086b975b9b398a8b7b097b695a184ba71b980b180a8b7b097ba71a8717031) = box20822_0_gram4_run0 :=
  box20822_0_gram4_run0_eq

def box20822_0_gram4 : Tree 12 := .close 30 0x61a77695a184a8719571a86186b975b96194a184b65364819571a861b98086b975b9b398a8b7b097b695a184ba71b980b180a8b7b097ba71a8717031
private theorem box20822_0_gram4_checked : box20822_0_gram4.checkToFrom row20822Orientation.signs (fun _ => false) box20822_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box20822_0_gram4_run (by decide +kernel)

def box20822_0_gram2 : Tree 12 := .split 44 0x6132954175b995b8b193b98354636532854150213210b3986194b9835463215365326032648143818490864074302130321075b8b3986194b98321536481438140819541854121303210b3988193b9835463215343919031 1 7 (40648769771135) box20822_0_gram3 box20822_0_gram4
private theorem box20822_0_gram2_checked : box20822_0_gram2.checkToFrom row20822Orientation.signs (fun _ => false) box20822_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box20822_0_gram2_run box20822_0_gram2_left_eq box20822_0_gram2_right_eq box20822_0_gram3_checked box20822_0_gram4_checked

def box20822_0_gram0 : Tree 12 := .split 29 0x84906132648061a4a174615265326032748140818490864074302130321021532130321021536032408121303210b39721538490439032602130 1 9 (165181869237680) box20822_0_gram1 box20822_0_gram2
private theorem box20822_0_gram0_checked : box20822_0_gram0.checkToFrom row20822Orientation.signs (fun _ => false) box20822_0_start = true :=
  Tree.checkToFrom_split_eq box20822_0_gram0_run box20822_0_gram0_left_eq box20822_0_gram0_right_eq box20822_0_gram1_checked box20822_0_gram2_checked

def box20822_0 : CoherenceTree 12 := .box box20822_0_gram0

theorem box20822_0_checked : box20822_0.withAngles row20822Pattern row20822Orientation.signs row20822Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20822Pattern) (s := row20822Orientation.signs) (cuts := row20822Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box20822_0_gram0)
    box20822_0_start_eq box20822_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
