module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23069 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23069_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23069Pattern row23069Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box23069_7_start : Option (Grid 12) := box23069_7_startRows.map Grid.ofRows
private theorem box23069_7_start_eq : (some (angleStart row23069Pattern row23069Cuts (207851678114774, 208221114021707))) = box23069_7_start := by decide +kernel

private def box23069_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_start.bind (run row23069Orientation.signs 17 0x2153213032102153213032102153a9602130321095b7a064b273a2738273a0625481))).map Grid.toRows)
private def box23069_7_gram0_run0 : Option (Grid 12) := box23069_7_gram0_run0Rows.map Grid.ofRows
private theorem box23069_7_gram0_run0_eq : (box23069_7_start.bind (run row23069Orientation.signs 17 0x2153213032102153213032102153a9602130321095b7a064b273a2738273a0625481)) = box23069_7_gram0_run0 := by decide +kernel

private theorem box23069_7_gram0_run : box23069_7_start.bind (run row23069Orientation.signs 17 0x2153213032102153213032102153a9602130321095b7a064b273a2738273a0625481) = box23069_7_gram0_run0 :=
  box23069_7_gram0_run0_eq

private def box23069_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram0_run0 0 0 8 9 (115688162351394) false).map Grid.toRows)
private def box23069_7_gram0_left : Option (Grid 12) := box23069_7_gram0_leftRows.map Grid.ofRows
private theorem box23069_7_gram0_left_eq : splitChild? row23069Orientation.signs box23069_7_gram0_run0 0 0 8 9 (115688162351394) false = box23069_7_gram0_left := by decide +kernel

private def box23069_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram0_run0 0 0 8 9 (115688162351394) true).map Grid.toRows)
private def box23069_7_gram0_right : Option (Grid 12) := box23069_7_gram0_rightRows.map Grid.ofRows
private theorem box23069_7_gram0_right_eq : splitChild? row23069Orientation.signs box23069_7_gram0_run0 0 0 8 9 (115688162351394) true = box23069_7_gram0_right := by decide +kernel

private def box23069_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram0_left.bind (run row23069Orientation.signs 20 0x50216540213032102153703221303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23069_7_gram1_run0 : Option (Grid 12) := box23069_7_gram1_run0Rows.map Grid.ofRows
private theorem box23069_7_gram1_run0_eq : (box23069_7_gram0_left.bind (run row23069Orientation.signs 20 0x50216540213032102153703221303210215321303210215321303210215321303210215321303210)) = box23069_7_gram1_run0 := by decide +kernel

private theorem box23069_7_gram1_run : box23069_7_gram0_left.bind (run row23069Orientation.signs 20 0x50216540213032102153703221303210215321303210215321303210215321303210215321303210) = box23069_7_gram1_run0 :=
  box23069_7_gram1_run0_eq

private def box23069_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram1_run0 0 0 9 10 (98069753922571) false).map Grid.toRows)
private def box23069_7_gram1_left : Option (Grid 12) := box23069_7_gram1_leftRows.map Grid.ofRows
private theorem box23069_7_gram1_left_eq : splitChild? row23069Orientation.signs box23069_7_gram1_run0 0 0 9 10 (98069753922571) false = box23069_7_gram1_left := by decide +kernel

private def box23069_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram1_run0 0 0 9 10 (98069753922571) true).map Grid.toRows)
private def box23069_7_gram1_right : Option (Grid 12) := box23069_7_gram1_rightRows.map Grid.ofRows
private theorem box23069_7_gram1_right_eq : splitChild? row23069Orientation.signs box23069_7_gram1_run0 0 0 9 10 (98069753922571) true = box23069_7_gram1_right := by decide +kernel

private def box23069_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram1_left.bind (run row23069Orientation.signs 1 0x74a9))).map Grid.toRows)
private def box23069_7_gram2_run0 : Option (Grid 12) := box23069_7_gram2_run0Rows.map Grid.ofRows
private theorem box23069_7_gram2_run0_eq : (box23069_7_gram1_left.bind (run row23069Orientation.signs 1 0x74a9)) = box23069_7_gram2_run0 := by decide +kernel

private theorem box23069_7_gram2_run : box23069_7_gram1_left.bind (run row23069Orientation.signs 1 0x74a9) = box23069_7_gram2_run0 :=
  box23069_7_gram2_run0_eq

private def box23069_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram2_run0 0 0 8 9 (72656125637078) false).map Grid.toRows)
private def box23069_7_gram2_left : Option (Grid 12) := box23069_7_gram2_leftRows.map Grid.ofRows
private theorem box23069_7_gram2_left_eq : splitChild? row23069Orientation.signs box23069_7_gram2_run0 0 0 8 9 (72656125637078) false = box23069_7_gram2_left := by decide +kernel

private def box23069_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram2_run0 0 0 8 9 (72656125637078) true).map Grid.toRows)
private def box23069_7_gram2_right : Option (Grid 12) := box23069_7_gram2_rightRows.map Grid.ofRows
private theorem box23069_7_gram2_right_eq : splitChild? row23069Orientation.signs box23069_7_gram2_run0 0 0 8 9 (72656125637078) true = box23069_7_gram2_right := by decide +kernel

private def box23069_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram2_left.bind (run row23069Orientation.signs 13 0x2170213071203210709421732153409153719031719491849183))).map Grid.toRows)
private def box23069_7_gram3_run0 : Option (Grid 12) := box23069_7_gram3_run0Rows.map Grid.ofRows
private theorem box23069_7_gram3_run0_eq : (box23069_7_gram2_left.bind (run row23069Orientation.signs 13 0x2170213071203210709421732153409153719031719491849183)) = box23069_7_gram3_run0 := by decide +kernel

private theorem box23069_7_gram3_run : box23069_7_gram2_left.bind (run row23069Orientation.signs 13 0x2170213071203210709421732153409153719031719491849183) = box23069_7_gram3_run0 :=
  box23069_7_gram3_run0_eq

def box23069_7_gram3 : Tree 12 := .close 13 0x2170213071203210709421732153409153719031719491849183
private theorem box23069_7_gram3_checked : box23069_7_gram3.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box23069_7_gram3_run (by decide +kernel)

private theorem box23069_7_gram4_run : box23069_7_gram2_right.bind (run row23069Orientation.signs 0 0x0) = box23069_7_gram2_right :=
  run_from_zero row23069Orientation.signs 0 box23069_7_gram2_right

private def box23069_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram2_right 0 0 9 10 (61782862163834) false).map Grid.toRows)
private def box23069_7_gram4_left : Option (Grid 12) := box23069_7_gram4_leftRows.map Grid.ofRows
private theorem box23069_7_gram4_left_eq : splitChild? row23069Orientation.signs box23069_7_gram2_right 0 0 9 10 (61782862163834) false = box23069_7_gram4_left := by decide +kernel

private def box23069_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram2_right 0 0 9 10 (61782862163834) true).map Grid.toRows)
private def box23069_7_gram4_right : Option (Grid 12) := box23069_7_gram4_rightRows.map Grid.ofRows
private theorem box23069_7_gram4_right_eq : splitChild? row23069Orientation.signs box23069_7_gram2_right 0 0 9 10 (61782862163834) true = box23069_7_gram4_right := by decide +kernel

private def box23069_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram4_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_7_gram5_run0 : Option (Grid 12) := box23069_7_gram5_run0Rows.map Grid.ofRows
private theorem box23069_7_gram5_run0_eq : (box23069_7_gram4_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_7_gram5_run0 := by decide +kernel

private theorem box23069_7_gram5_run : box23069_7_gram4_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_7_gram5_run0 :=
  box23069_7_gram5_run0_eq

def box23069_7_gram5 : Tree 12 := .close 1 0xa794
private theorem box23069_7_gram5_checked : box23069_7_gram5.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box23069_7_gram5_run (by decide +kernel)

private def box23069_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram4_right.bind (run row23069Orientation.signs 3 0x7120709492a6))).map Grid.toRows)
private def box23069_7_gram6_run0 : Option (Grid 12) := box23069_7_gram6_run0Rows.map Grid.ofRows
private theorem box23069_7_gram6_run0_eq : (box23069_7_gram4_right.bind (run row23069Orientation.signs 3 0x7120709492a6)) = box23069_7_gram6_run0 := by decide +kernel

private theorem box23069_7_gram6_run : box23069_7_gram4_right.bind (run row23069Orientation.signs 3 0x7120709492a6) = box23069_7_gram6_run0 :=
  box23069_7_gram6_run0_eq

private def box23069_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram6_run0 0 0 8 9 (94172143994236) false).map Grid.toRows)
private def box23069_7_gram6_left : Option (Grid 12) := box23069_7_gram6_leftRows.map Grid.ofRows
private theorem box23069_7_gram6_left_eq : splitChild? row23069Orientation.signs box23069_7_gram6_run0 0 0 8 9 (94172143994236) false = box23069_7_gram6_left := by decide +kernel

private def box23069_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram6_run0 0 0 8 9 (94172143994236) true).map Grid.toRows)
private def box23069_7_gram6_right : Option (Grid 12) := box23069_7_gram6_rightRows.map Grid.ofRows
private theorem box23069_7_gram6_right_eq : splitChild? row23069Orientation.signs box23069_7_gram6_run0 0 0 8 9 (94172143994236) true = box23069_7_gram6_right := by decide +kernel

private def box23069_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram6_left.bind (run row23069Orientation.signs 14 0x71949173713232717321213032102173713232102173719491849183))).map Grid.toRows)
private def box23069_7_gram7_run0 : Option (Grid 12) := box23069_7_gram7_run0Rows.map Grid.ofRows
private theorem box23069_7_gram7_run0_eq : (box23069_7_gram6_left.bind (run row23069Orientation.signs 14 0x71949173713232717321213032102173713232102173719491849183)) = box23069_7_gram7_run0 := by decide +kernel

private theorem box23069_7_gram7_run : box23069_7_gram6_left.bind (run row23069Orientation.signs 14 0x71949173713232717321213032102173713232102173719491849183) = box23069_7_gram7_run0 :=
  box23069_7_gram7_run0_eq

def box23069_7_gram7 : Tree 12 := .close 14 0x71949173713232717321213032102173713232102173719491849183
private theorem box23069_7_gram7_checked : box23069_7_gram7.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box23069_7_gram7_run (by decide +kernel)

private def box23069_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram6_right.bind (run row23069Orientation.signs 1 0x9583))).map Grid.toRows)
private def box23069_7_gram8_run0 : Option (Grid 12) := box23069_7_gram8_run0Rows.map Grid.ofRows
private theorem box23069_7_gram8_run0_eq : (box23069_7_gram6_right.bind (run row23069Orientation.signs 1 0x9583)) = box23069_7_gram8_run0 := by decide +kernel

private theorem box23069_7_gram8_run : box23069_7_gram6_right.bind (run row23069Orientation.signs 1 0x9583) = box23069_7_gram8_run0 :=
  box23069_7_gram8_run0_eq

private def box23069_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram8_run0 0 0 9 10 (79926308043202) false).map Grid.toRows)
private def box23069_7_gram8_left : Option (Grid 12) := box23069_7_gram8_leftRows.map Grid.ofRows
private theorem box23069_7_gram8_left_eq : splitChild? row23069Orientation.signs box23069_7_gram8_run0 0 0 9 10 (79926308043202) false = box23069_7_gram8_left := by decide +kernel

private def box23069_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram8_run0 0 0 9 10 (79926308043202) true).map Grid.toRows)
private def box23069_7_gram8_right : Option (Grid 12) := box23069_7_gram8_rightRows.map Grid.ofRows
private theorem box23069_7_gram8_right_eq : splitChild? row23069Orientation.signs box23069_7_gram8_run0 0 0 9 10 (79926308043202) true = box23069_7_gram8_right := by decide +kernel

private def box23069_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram8_left.bind (run row23069Orientation.signs 7 0x7120429795b676a4709474a9b9a8))).map Grid.toRows)
private def box23069_7_gram9_run0 : Option (Grid 12) := box23069_7_gram9_run0Rows.map Grid.ofRows
private theorem box23069_7_gram9_run0_eq : (box23069_7_gram8_left.bind (run row23069Orientation.signs 7 0x7120429795b676a4709474a9b9a8)) = box23069_7_gram9_run0 := by decide +kernel

private theorem box23069_7_gram9_run : box23069_7_gram8_left.bind (run row23069Orientation.signs 7 0x7120429795b676a4709474a9b9a8) = box23069_7_gram9_run0 :=
  box23069_7_gram9_run0_eq

private def box23069_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram9_run0 0 0 8 9 (104930153172815) false).map Grid.toRows)
private def box23069_7_gram9_left : Option (Grid 12) := box23069_7_gram9_leftRows.map Grid.ofRows
private theorem box23069_7_gram9_left_eq : splitChild? row23069Orientation.signs box23069_7_gram9_run0 0 0 8 9 (104930153172815) false = box23069_7_gram9_left := by decide +kernel

private def box23069_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram9_run0 0 0 8 9 (104930153172815) true).map Grid.toRows)
private def box23069_7_gram9_right : Option (Grid 12) := box23069_7_gram9_rightRows.map Grid.ofRows
private theorem box23069_7_gram9_right_eq : splitChild? row23069Orientation.signs box23069_7_gram9_run0 0 0 8 9 (104930153172815) true = box23069_7_gram9_right := by decide +kernel

private def box23069_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram9_left.bind (run row23069Orientation.signs 26 0x432121303210429792a692a4a274a2732173713242312130321043a9a3984398438571949184217384a9a3b8b398719491849183))).map Grid.toRows)
private def box23069_7_gram10_run0 : Option (Grid 12) := box23069_7_gram10_run0Rows.map Grid.ofRows
private theorem box23069_7_gram10_run0_eq : (box23069_7_gram9_left.bind (run row23069Orientation.signs 26 0x432121303210429792a692a4a274a2732173713242312130321043a9a3984398438571949184217384a9a3b8b398719491849183)) = box23069_7_gram10_run0 := by decide +kernel

private theorem box23069_7_gram10_run : box23069_7_gram9_left.bind (run row23069Orientation.signs 26 0x432121303210429792a692a4a274a2732173713242312130321043a9a3984398438571949184217384a9a3b8b398719491849183) = box23069_7_gram10_run0 :=
  box23069_7_gram10_run0_eq

def box23069_7_gram10 : Tree 12 := .close 26 0x432121303210429792a692a4a274a2732173713242312130321043a9a3984398438571949184217384a9a3b8b398719491849183
private theorem box23069_7_gram10_checked : box23069_7_gram10.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box23069_7_gram10_run (by decide +kernel)

private def box23069_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram9_right.bind (run row23069Orientation.signs 32 0x70424031432121303210429792a692a47094a274a27321535341423121303210549742878296879586939583825321536352534192405497429790837562924076a992a780a37640a0944231403143a943a7827365b2a3988795b253a3b8b39895b6b9a865989583))).map Grid.toRows)
private def box23069_7_gram11_run0 : Option (Grid 12) := box23069_7_gram11_run0Rows.map Grid.ofRows
private theorem box23069_7_gram11_run0_eq : (box23069_7_gram9_right.bind (run row23069Orientation.signs 32 0x70424031432121303210429792a692a47094a274a27321535341423121303210549742878296879586939583825321536352534192405497429790837562924076a992a780a37640a0944231403143a943a7827365b2a3988795b253a3b8b39895b6b9a865989583)) = box23069_7_gram11_run0 := by decide +kernel

private def box23069_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram11_run0.bind (run row23069Orientation.signs 20 0x70424031432121303210429792a692a47094a274a273215353414231213032105497428782968795))).map Grid.toRows)
private def box23069_7_gram11_run32 : Option (Grid 12) := box23069_7_gram11_run32Rows.map Grid.ofRows
private theorem box23069_7_gram11_run32_eq : (box23069_7_gram11_run0.bind (run row23069Orientation.signs 20 0x70424031432121303210429792a692a47094a274a273215353414231213032105497428782968795)) = box23069_7_gram11_run32 := by decide +kernel

private theorem box23069_7_gram11_run : box23069_7_gram9_right.bind (run row23069Orientation.signs 52 0x70424031432121303210429792a692a47094a274a27321535341423121303210549742878296879586939583825321536352534192405497429790837562924076a992a780a37640a0944231403143a943a7827365b2a3988795b253a3b8b39895b6b9a865989583) = box23069_7_gram11_run32 :=
  run_from_eq row23069Orientation.signs 32 20 0x70424031432121303210429792a692a47094a274a27321535341423121303210549742878296879586939583825321536352534192405497429790837562924076a992a780a37640a0944231403143a943a7827365b2a3988795b253a3b8b39895b6b9a865989583 box23069_7_gram11_run0_eq (box23069_7_gram11_run32_eq)

def box23069_7_gram11 : Tree 12 := .close 52 0x70424031432121303210429792a692a47094a274a27321535341423121303210549742878296879586939583825321536352534192405497429790837562924076a992a780a37640a0944231403143a943a7827365b2a3988795b253a3b8b39895b6b9a865989583
private theorem box23069_7_gram11_checked : box23069_7_gram11.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box23069_7_gram11_run (by decide +kernel)

def box23069_7_gram9 : Tree 12 := .split 7 0x7120429795b676a4709474a9b9a8 8 9 (104930153172815) box23069_7_gram10 box23069_7_gram11
private theorem box23069_7_gram9_checked : box23069_7_gram9.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box23069_7_gram9_run box23069_7_gram9_left_eq box23069_7_gram9_right_eq box23069_7_gram10_checked box23069_7_gram11_checked

private def box23069_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram8_right.bind (run row23069Orientation.signs 12 0x95626598956271207094654086a974a943a9b9a892a792a6))).map Grid.toRows)
private def box23069_7_gram12_run0 : Option (Grid 12) := box23069_7_gram12_run0Rows.map Grid.ofRows
private theorem box23069_7_gram12_run0_eq : (box23069_7_gram8_right.bind (run row23069Orientation.signs 12 0x95626598956271207094654086a974a943a9b9a892a792a6)) = box23069_7_gram12_run0 := by decide +kernel

private theorem box23069_7_gram12_run : box23069_7_gram8_right.bind (run row23069Orientation.signs 12 0x95626598956271207094654086a974a943a9b9a892a792a6) = box23069_7_gram12_run0 :=
  box23069_7_gram12_run0_eq

private def box23069_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram12_run0 0 0 8 9 (104930153172815) false).map Grid.toRows)
private def box23069_7_gram12_left : Option (Grid 12) := box23069_7_gram12_leftRows.map Grid.ofRows
private theorem box23069_7_gram12_left_eq : splitChild? row23069Orientation.signs box23069_7_gram12_run0 0 0 8 9 (104930153172815) false = box23069_7_gram12_left := by decide +kernel

private def box23069_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram12_run0 0 0 8 9 (104930153172815) true).map Grid.toRows)
private def box23069_7_gram12_right : Option (Grid 12) := box23069_7_gram12_rightRows.map Grid.ofRows
private theorem box23069_7_gram12_right_eq : splitChild? row23069Orientation.signs box23069_7_gram12_run0 0 0 8 9 (104930153172815) true = box23069_7_gram12_right := by decide +kernel

private def box23069_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram12_left.bind (run row23069Orientation.signs 32 0x81b5b17571949184917481938573b1737532713287a15371327173212130321091a7a19471942173753271322130321091a7a1947194217371322130321091a72173713221303210b398217387a9b9a8a194719491849183))).map Grid.toRows)
private def box23069_7_gram13_run0 : Option (Grid 12) := box23069_7_gram13_run0Rows.map Grid.ofRows
private theorem box23069_7_gram13_run0_eq : (box23069_7_gram12_left.bind (run row23069Orientation.signs 32 0x81b5b17571949184917481938573b1737532713287a15371327173212130321091a7a19471942173753271322130321091a7a1947194217371322130321091a72173713221303210b398217387a9b9a8a194719491849183)) = box23069_7_gram13_run0 := by decide +kernel

private def box23069_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram13_run0.bind (run row23069Orientation.signs 12 0x81b5b17571949184917481938573b1737532713287a15371))).map Grid.toRows)
private def box23069_7_gram13_run32 : Option (Grid 12) := box23069_7_gram13_run32Rows.map Grid.ofRows
private theorem box23069_7_gram13_run32_eq : (box23069_7_gram13_run0.bind (run row23069Orientation.signs 12 0x81b5b17571949184917481938573b1737532713287a15371)) = box23069_7_gram13_run32 := by decide +kernel

private theorem box23069_7_gram13_run : box23069_7_gram12_left.bind (run row23069Orientation.signs 44 0x81b5b17571949184917481938573b1737532713287a15371327173212130321091a7a19471942173753271322130321091a7a1947194217371322130321091a72173713221303210b398217387a9b9a8a194719491849183) = box23069_7_gram13_run32 :=
  run_from_eq row23069Orientation.signs 32 12 0x81b5b17571949184917481938573b1737532713287a15371327173212130321091a7a19471942173753271322130321091a7a1947194217371322130321091a72173713221303210b398217387a9b9a8a194719491849183 box23069_7_gram13_run0_eq (box23069_7_gram13_run32_eq)

def box23069_7_gram13 : Tree 12 := .close 44 0x81b5b17571949184917481938573b1737532713287a15371327173212130321091a7a19471942173753271322130321091a7a1947194217371322130321091a72173713221303210b398217387a9b9a8a194719491849183
private theorem box23069_7_gram13_checked : box23069_7_gram13.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box23069_7_gram13_run (by decide +kernel)

private def box23069_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram12_right.bind (run row23069Orientation.signs 32 0x843143212130321084ba81ba43a9b1a842a7a297b4a543a5b1a581a5a385a185a19421848264a5b3a2b3869381939283b2538253914354626352b4325481428143212130321085ba5398a597429792b6a385438521849583b25382535462548142812130321085ba95a792a7a597429782962184a5b3a2b3428195a792a7429792b68296a385a5b3a2b3b253825382b9b398a59792b6a385a5b3b253956286a9b9a8a5986598b398a398a5979583))).map Grid.toRows)
private def box23069_7_gram14_run0 : Option (Grid 12) := box23069_7_gram14_run0Rows.map Grid.ofRows
private theorem box23069_7_gram14_run0_eq : (box23069_7_gram12_right.bind (run row23069Orientation.signs 32 0x843143212130321084ba81ba43a9b1a842a7a297b4a543a5b1a581a5a385a185a19421848264a5b3a2b3869381939283b2538253914354626352b4325481428143212130321085ba5398a597429792b6a385438521849583b25382535462548142812130321085ba95a792a7a597429782962184a5b3a2b3428195a792a7429792b68296a385a5b3a2b3b253825382b9b398a59792b6a385a5b3b253956286a9b9a8a5986598b398a398a5979583)) = box23069_7_gram14_run0 := by decide +kernel

private def box23069_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram14_run0.bind (run row23069Orientation.signs 32 0x843143212130321084ba81ba43a9b1a842a7a297b4a543a5b1a581a5a385a185a19421848264a5b3a2b3869381939283b2538253914354626352b4325481428143212130321085ba5398a597429792b6a385438521849583b25382535462548142812130321085ba95a792a7a597))).map Grid.toRows)
private def box23069_7_gram14_run32 : Option (Grid 12) := box23069_7_gram14_run32Rows.map Grid.ofRows
private theorem box23069_7_gram14_run32_eq : (box23069_7_gram14_run0.bind (run row23069Orientation.signs 32 0x843143212130321084ba81ba43a9b1a842a7a297b4a543a5b1a581a5a385a185a19421848264a5b3a2b3869381939283b2538253914354626352b4325481428143212130321085ba5398a597429792b6a385438521849583b25382535462548142812130321085ba95a792a7a597)) = box23069_7_gram14_run32 := by decide +kernel

private def box23069_7_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram14_run32.bind (run row23069Orientation.signs 23 0x843143212130321084ba81ba43a9b1a842a7a297b4a543a5b1a581a5a385a185a19421848264a5b3a2b386938193))).map Grid.toRows)
private def box23069_7_gram14_run64 : Option (Grid 12) := box23069_7_gram14_run64Rows.map Grid.ofRows
private theorem box23069_7_gram14_run64_eq : (box23069_7_gram14_run32.bind (run row23069Orientation.signs 23 0x843143212130321084ba81ba43a9b1a842a7a297b4a543a5b1a581a5a385a185a19421848264a5b3a2b386938193)) = box23069_7_gram14_run64 := by decide +kernel

private theorem box23069_7_gram14_run : box23069_7_gram12_right.bind (run row23069Orientation.signs 87 0x843143212130321084ba81ba43a9b1a842a7a297b4a543a5b1a581a5a385a185a19421848264a5b3a2b3869381939283b2538253914354626352b4325481428143212130321085ba5398a597429792b6a385438521849583b25382535462548142812130321085ba95a792a7a597429782962184a5b3a2b3428195a792a7429792b68296a385a5b3a2b3b253825382b9b398a59792b6a385a5b3b253956286a9b9a8a5986598b398a398a5979583) = box23069_7_gram14_run64 :=
  run_from_eq row23069Orientation.signs 32 55 0x843143212130321084ba81ba43a9b1a842a7a297b4a543a5b1a581a5a385a185a19421848264a5b3a2b3869381939283b2538253914354626352b4325481428143212130321085ba5398a597429792b6a385438521849583b25382535462548142812130321085ba95a792a7a597429782962184a5b3a2b3428195a792a7429792b68296a385a5b3a2b3b253825382b9b398a59792b6a385a5b3b253956286a9b9a8a5986598b398a398a5979583 box23069_7_gram14_run0_eq (run_from_eq row23069Orientation.signs 32 23 0x843143212130321084ba81ba43a9b1a842a7a297b4a543a5b1a581a5a385a185a19421848264a5b3a2b3869381939283b2538253914354626352b4325481428143212130321085ba5398a597429792b6a385438521849583b25382535462548142812130321085ba95a792a7a597 box23069_7_gram14_run32_eq (box23069_7_gram14_run64_eq))

def box23069_7_gram14 : Tree 12 := .close 87 0x843143212130321084ba81ba43a9b1a842a7a297b4a543a5b1a581a5a385a185a19421848264a5b3a2b3869381939283b2538253914354626352b4325481428143212130321085ba5398a597429792b6a385438521849583b25382535462548142812130321085ba95a792a7a597429782962184a5b3a2b3428195a792a7429792b68296a385a5b3a2b3b253825382b9b398a59792b6a385a5b3b253956286a9b9a8a5986598b398a398a5979583
private theorem box23069_7_gram14_checked : box23069_7_gram14.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box23069_7_gram14_run (by decide +kernel)

def box23069_7_gram12 : Tree 12 := .split 12 0x95626598956271207094654086a974a943a9b9a892a792a6 8 9 (104930153172815) box23069_7_gram13 box23069_7_gram14
private theorem box23069_7_gram12_checked : box23069_7_gram12.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box23069_7_gram12_run box23069_7_gram12_left_eq box23069_7_gram12_right_eq box23069_7_gram13_checked box23069_7_gram14_checked

def box23069_7_gram8 : Tree 12 := .split 1 0x9583 9 10 (79926308043202) box23069_7_gram9 box23069_7_gram12
private theorem box23069_7_gram8_checked : box23069_7_gram8.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box23069_7_gram8_run box23069_7_gram8_left_eq box23069_7_gram8_right_eq box23069_7_gram9_checked box23069_7_gram12_checked

def box23069_7_gram6 : Tree 12 := .split 3 0x7120709492a6 8 9 (94172143994236) box23069_7_gram7 box23069_7_gram8
private theorem box23069_7_gram6_checked : box23069_7_gram6.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box23069_7_gram6_run box23069_7_gram6_left_eq box23069_7_gram6_right_eq box23069_7_gram7_checked box23069_7_gram8_checked

def box23069_7_gram4 : Tree 12 := .split 0 0x0 9 10 (61782862163834) box23069_7_gram5 box23069_7_gram6
private theorem box23069_7_gram4_checked : box23069_7_gram4.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box23069_7_gram4_run box23069_7_gram4_left_eq box23069_7_gram4_right_eq box23069_7_gram5_checked box23069_7_gram6_checked

def box23069_7_gram2 : Tree 12 := .split 1 0x74a9 8 9 (72656125637078) box23069_7_gram3 box23069_7_gram4
private theorem box23069_7_gram2_checked : box23069_7_gram2.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box23069_7_gram2_run box23069_7_gram2_left_eq box23069_7_gram2_right_eq box23069_7_gram3_checked box23069_7_gram4_checked

private def box23069_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram1_right.bind (run row23069Orientation.signs 32 0x32bab3a8a29792b6a385a5b3b9a3b253a532a320a3b8b3a8a29792a6a385a094a573a273a320b3a9a3b8b3a890a7a29792a6a27370a2a372a072a960a320a29792a6a094))).map Grid.toRows)
private def box23069_7_gram15_run0 : Option (Grid 12) := box23069_7_gram15_run0Rows.map Grid.ofRows
private theorem box23069_7_gram15_run0_eq : (box23069_7_gram1_right.bind (run row23069Orientation.signs 32 0x32bab3a8a29792b6a385a5b3b9a3b253a532a320a3b8b3a8a29792a6a385a094a573a273a320b3a9a3b8b3a890a7a29792a6a27370a2a372a072a960a320a29792a6a094)) = box23069_7_gram15_run0 := by decide +kernel

private def box23069_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram15_run0.bind (run row23069Orientation.signs 2 0x32bab3a8))).map Grid.toRows)
private def box23069_7_gram15_run32 : Option (Grid 12) := box23069_7_gram15_run32Rows.map Grid.ofRows
private theorem box23069_7_gram15_run32_eq : (box23069_7_gram15_run0.bind (run row23069Orientation.signs 2 0x32bab3a8)) = box23069_7_gram15_run32 := by decide +kernel

private theorem box23069_7_gram15_run : box23069_7_gram1_right.bind (run row23069Orientation.signs 34 0x32bab3a8a29792b6a385a5b3b9a3b253a532a320a3b8b3a8a29792a6a385a094a573a273a320b3a9a3b8b3a890a7a29792a6a27370a2a372a072a960a320a29792a6a094) = box23069_7_gram15_run32 :=
  run_from_eq row23069Orientation.signs 32 2 0x32bab3a8a29792b6a385a5b3b9a3b253a532a320a3b8b3a8a29792a6a385a094a573a273a320b3a9a3b8b3a890a7a29792a6a27370a2a372a072a960a320a29792a6a094 box23069_7_gram15_run0_eq (box23069_7_gram15_run32_eq)

def box23069_7_gram15 : Tree 12 := .close 34 0x32bab3a8a29792b6a385a5b3b9a3b253a532a320a3b8b3a8a29792a6a385a094a573a273a320b3a9a3b8b3a890a7a29792a6a27370a2a372a072a960a320a29792a6a094
private theorem box23069_7_gram15_checked : box23069_7_gram15.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box23069_7_gram15_run (by decide +kernel)

def box23069_7_gram1 : Tree 12 := .split 20 0x50216540213032102153703221303210215321303210215321303210215321303210215321303210 9 10 (98069753922571) box23069_7_gram2 box23069_7_gram15
private theorem box23069_7_gram1_checked : box23069_7_gram1.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box23069_7_gram1_run box23069_7_gram1_left_eq box23069_7_gram1_right_eq box23069_7_gram2_checked box23069_7_gram15_checked

private def box23069_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram0_right.bind (run row23069Orientation.signs 14 0x65403210215370325021213032102153213032102153213032109184))).map Grid.toRows)
private def box23069_7_gram16_run0 : Option (Grid 12) := box23069_7_gram16_run0Rows.map Grid.ofRows
private theorem box23069_7_gram16_run0_eq : (box23069_7_gram0_right.bind (run row23069Orientation.signs 14 0x65403210215370325021213032102153213032102153213032109184)) = box23069_7_gram16_run0 := by decide +kernel

private theorem box23069_7_gram16_run : box23069_7_gram0_right.bind (run row23069Orientation.signs 14 0x65403210215370325021213032102153213032102153213032109184) = box23069_7_gram16_run0 :=
  box23069_7_gram16_run0_eq

private def box23069_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram16_run0 0 0 9 10 (75440045578625) false).map Grid.toRows)
private def box23069_7_gram16_left : Option (Grid 12) := box23069_7_gram16_leftRows.map Grid.ofRows
private theorem box23069_7_gram16_left_eq : splitChild? row23069Orientation.signs box23069_7_gram16_run0 0 0 9 10 (75440045578625) false = box23069_7_gram16_left := by decide +kernel

private def box23069_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram16_run0 0 0 9 10 (75440045578625) true).map Grid.toRows)
private def box23069_7_gram16_right : Option (Grid 12) := box23069_7_gram16_rightRows.map Grid.ofRows
private theorem box23069_7_gram16_right_eq : splitChild? row23069Orientation.signs box23069_7_gram16_run0 0 0 9 10 (75440045578625) true = box23069_7_gram16_right := by decide +kernel

private def box23069_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram16_left.bind (run row23069Orientation.signs 5 0x9583987474a9a97474a9))).map Grid.toRows)
private def box23069_7_gram17_run0 : Option (Grid 12) := box23069_7_gram17_run0Rows.map Grid.ofRows
private theorem box23069_7_gram17_run0_eq : (box23069_7_gram16_left.bind (run row23069Orientation.signs 5 0x9583987474a9a97474a9)) = box23069_7_gram17_run0 := by decide +kernel

private theorem box23069_7_gram17_run : box23069_7_gram16_left.bind (run row23069Orientation.signs 5 0x9583987474a9a97474a9) = box23069_7_gram17_run0 :=
  box23069_7_gram17_run0_eq

private def box23069_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram17_run0 0 0 8 9 (153290129921336) false).map Grid.toRows)
private def box23069_7_gram17_left : Option (Grid 12) := box23069_7_gram17_leftRows.map Grid.ofRows
private theorem box23069_7_gram17_left_eq : splitChild? row23069Orientation.signs box23069_7_gram17_run0 0 0 8 9 (153290129921336) false = box23069_7_gram17_left := by decide +kernel

private def box23069_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram17_run0 0 0 8 9 (153290129921336) true).map Grid.toRows)
private def box23069_7_gram17_right : Option (Grid 12) := box23069_7_gram17_rightRows.map Grid.ofRows
private theorem box23069_7_gram17_right_eq : splitChild? row23069Orientation.signs box23069_7_gram17_run0 0 0 8 9 (153290129921336) true = box23069_7_gram17_right := by decide +kernel

private def box23069_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram17_left.bind (run row23069Orientation.signs 4 0x76a4a97474a9a974))).map Grid.toRows)
private def box23069_7_gram18_run0 : Option (Grid 12) := box23069_7_gram18_run0Rows.map Grid.ofRows
private theorem box23069_7_gram18_run0_eq : (box23069_7_gram17_left.bind (run row23069Orientation.signs 4 0x76a4a97474a9a974)) = box23069_7_gram18_run0 := by decide +kernel

private theorem box23069_7_gram18_run : box23069_7_gram17_left.bind (run row23069Orientation.signs 4 0x76a4a97474a9a974) = box23069_7_gram18_run0 :=
  box23069_7_gram18_run0_eq

private def box23069_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram18_run0 0 0 8 9 (134489146136365) false).map Grid.toRows)
private def box23069_7_gram18_left : Option (Grid 12) := box23069_7_gram18_leftRows.map Grid.ofRows
private theorem box23069_7_gram18_left_eq : splitChild? row23069Orientation.signs box23069_7_gram18_run0 0 0 8 9 (134489146136365) false = box23069_7_gram18_left := by decide +kernel

private def box23069_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram18_run0 0 0 8 9 (134489146136365) true).map Grid.toRows)
private def box23069_7_gram18_right : Option (Grid 12) := box23069_7_gram18_rightRows.map Grid.ofRows
private theorem box23069_7_gram18_right_eq : splitChild? row23069Orientation.signs box23069_7_gram18_run0 0 0 8 9 (134489146136365) true = box23069_7_gram18_right := by decide +kernel

private def box23069_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram18_left.bind (run row23069Orientation.signs 6 0x6598958454878693635287a9))).map Grid.toRows)
private def box23069_7_gram19_run0 : Option (Grid 12) := box23069_7_gram19_run0Rows.map Grid.ofRows
private theorem box23069_7_gram19_run0_eq : (box23069_7_gram18_left.bind (run row23069Orientation.signs 6 0x6598958454878693635287a9)) = box23069_7_gram19_run0 := by decide +kernel

private theorem box23069_7_gram19_run : box23069_7_gram18_left.bind (run row23069Orientation.signs 6 0x6598958454878693635287a9) = box23069_7_gram19_run0 :=
  box23069_7_gram19_run0_eq

private def box23069_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram19_run0 0 0 9 10 (64250090287537) false).map Grid.toRows)
private def box23069_7_gram19_left : Option (Grid 12) := box23069_7_gram19_leftRows.map Grid.ofRows
private theorem box23069_7_gram19_left_eq : splitChild? row23069Orientation.signs box23069_7_gram19_run0 0 0 9 10 (64250090287537) false = box23069_7_gram19_left := by decide +kernel

private def box23069_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram19_run0 0 0 9 10 (64250090287537) true).map Grid.toRows)
private def box23069_7_gram19_right : Option (Grid 12) := box23069_7_gram19_rightRows.map Grid.ofRows
private theorem box23069_7_gram19_right_eq : splitChild? row23069Orientation.signs box23069_7_gram19_run0 0 0 9 10 (64250090287537) true = box23069_7_gram19_right := by decide +kernel

private def box23069_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram19_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_7_gram20_run0 : Option (Grid 12) := box23069_7_gram20_run0Rows.map Grid.ofRows
private theorem box23069_7_gram20_run0_eq : (box23069_7_gram19_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_7_gram20_run0 := by decide +kernel

private theorem box23069_7_gram20_run : box23069_7_gram19_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_7_gram20_run0 :=
  box23069_7_gram20_run0_eq

def box23069_7_gram20 : Tree 12 := .close 1 0xa794
private theorem box23069_7_gram20_checked : box23069_7_gram20.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box23069_7_gram20_run (by decide +kernel)

private def box23069_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram19_right.bind (run row23069Orientation.signs 31 0xa596a5b39583534185ba43a9a3b8b398a5976597548795a64395b3759584a5b3b98387537562a3b8b398a5976597548795b6b375756287a976a9b9a8a598))).map Grid.toRows)
private def box23069_7_gram21_run0 : Option (Grid 12) := box23069_7_gram21_run0Rows.map Grid.ofRows
private theorem box23069_7_gram21_run0_eq : (box23069_7_gram19_right.bind (run row23069Orientation.signs 31 0xa596a5b39583534185ba43a9a3b8b398a5976597548795a64395b3759584a5b3b98387537562a3b8b398a5976597548795b6b375756287a976a9b9a8a598)) = box23069_7_gram21_run0 := by decide +kernel

private theorem box23069_7_gram21_run : box23069_7_gram19_right.bind (run row23069Orientation.signs 31 0xa596a5b39583534185ba43a9a3b8b398a5976597548795a64395b3759584a5b3b98387537562a3b8b398a5976597548795b6b375756287a976a9b9a8a598) = box23069_7_gram21_run0 :=
  box23069_7_gram21_run0_eq

def box23069_7_gram21 : Tree 12 := .close 31 0xa596a5b39583534185ba43a9a3b8b398a5976597548795a64395b3759584a5b3b98387537562a3b8b398a5976597548795b6b375756287a976a9b9a8a598
private theorem box23069_7_gram21_checked : box23069_7_gram21.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box23069_7_gram21_run (by decide +kernel)

def box23069_7_gram19 : Tree 12 := .split 6 0x6598958454878693635287a9 9 10 (64250090287537) box23069_7_gram20 box23069_7_gram21
private theorem box23069_7_gram19_checked : box23069_7_gram19.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box23069_7_gram19_run box23069_7_gram19_left_eq box23069_7_gram19_right_eq box23069_7_gram20_checked box23069_7_gram21_checked

private def box23069_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram18_right.bind (run row23069Orientation.signs 25 0x7062765270527581508187418031769065a965977185719470949584819390839153805187a9a59854879184879381939583))).map Grid.toRows)
private def box23069_7_gram22_run0 : Option (Grid 12) := box23069_7_gram22_run0Rows.map Grid.ofRows
private theorem box23069_7_gram22_run0_eq : (box23069_7_gram18_right.bind (run row23069Orientation.signs 25 0x7062765270527581508187418031769065a965977185719470949584819390839153805187a9a59854879184879381939583)) = box23069_7_gram22_run0 := by decide +kernel

private theorem box23069_7_gram22_run : box23069_7_gram18_right.bind (run row23069Orientation.signs 25 0x7062765270527581508187418031769065a965977185719470949584819390839153805187a9a59854879184879381939583) = box23069_7_gram22_run0 :=
  box23069_7_gram22_run0_eq

def box23069_7_gram22 : Tree 12 := .close 25 0x7062765270527581508187418031769065a965977185719470949584819390839153805187a9a59854879184879381939583
private theorem box23069_7_gram22_checked : box23069_7_gram22.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box23069_7_gram22_run (by decide +kernel)

def box23069_7_gram18 : Tree 12 := .split 4 0x76a4a97474a9a974 8 9 (134489146136365) box23069_7_gram19 box23069_7_gram22
private theorem box23069_7_gram18_checked : box23069_7_gram18.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box23069_7_gram18_run box23069_7_gram18_left_eq box23069_7_gram18_right_eq box23069_7_gram19_checked box23069_7_gram22_checked

private def box23069_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram17_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_7_gram23_run0 : Option (Grid 12) := box23069_7_gram23_run0Rows.map Grid.ofRows
private theorem box23069_7_gram23_run0_eq : (box23069_7_gram17_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_7_gram23_run0 := by decide +kernel

private theorem box23069_7_gram23_run : box23069_7_gram17_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_7_gram23_run0 :=
  box23069_7_gram23_run0_eq

def box23069_7_gram23 : Tree 12 := .close 1 0xa098
private theorem box23069_7_gram23_checked : box23069_7_gram23.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box23069_7_gram23_run (by decide +kernel)

def box23069_7_gram17 : Tree 12 := .split 5 0x9583987474a9a97474a9 8 9 (153290129921336) box23069_7_gram18 box23069_7_gram23
private theorem box23069_7_gram17_checked : box23069_7_gram17.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box23069_7_gram17_run box23069_7_gram17_left_eq box23069_7_gram17_right_eq box23069_7_gram18_checked box23069_7_gram23_checked

private def box23069_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram16_right.bind (run row23069Orientation.signs 8 0x958398ba86a9a9b8b9a892a792a698a4))).map Grid.toRows)
private def box23069_7_gram24_run0 : Option (Grid 12) := box23069_7_gram24_run0Rows.map Grid.ofRows
private theorem box23069_7_gram24_run0_eq : (box23069_7_gram16_right.bind (run row23069Orientation.signs 8 0x958398ba86a9a9b8b9a892a792a698a4)) = box23069_7_gram24_run0 := by decide +kernel

private theorem box23069_7_gram24_run : box23069_7_gram16_right.bind (run row23069Orientation.signs 8 0x958398ba86a9a9b8b9a892a792a698a4) = box23069_7_gram24_run0 :=
  box23069_7_gram24_run0_eq

private def box23069_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram24_run0 0 0 8 9 (151448432520679) false).map Grid.toRows)
private def box23069_7_gram24_left : Option (Grid 12) := box23069_7_gram24_leftRows.map Grid.ofRows
private theorem box23069_7_gram24_left_eq : splitChild? row23069Orientation.signs box23069_7_gram24_run0 0 0 8 9 (151448432520679) false = box23069_7_gram24_left := by decide +kernel

private def box23069_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram24_run0 0 0 8 9 (151448432520679) true).map Grid.toRows)
private def box23069_7_gram24_right : Option (Grid 12) := box23069_7_gram24_rightRows.map Grid.ofRows
private theorem box23069_7_gram24_right_eq : splitChild? row23069Orientation.signs box23069_7_gram24_run0 0 0 8 9 (151448432520679) true = box23069_7_gram24_right := by decide +kernel

private def box23069_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram24_left.bind (run row23069Orientation.signs 11 0xa385a5b3a385a597956265b2b253a598b398b9a8a398))).map Grid.toRows)
private def box23069_7_gram25_run0 : Option (Grid 12) := box23069_7_gram25_run0Rows.map Grid.ofRows
private theorem box23069_7_gram25_run0_eq : (box23069_7_gram24_left.bind (run row23069Orientation.signs 11 0xa385a5b3a385a597956265b2b253a598b398b9a8a398)) = box23069_7_gram25_run0 := by decide +kernel

private theorem box23069_7_gram25_run : box23069_7_gram24_left.bind (run row23069Orientation.signs 11 0xa385a5b3a385a597956265b2b253a598b398b9a8a398) = box23069_7_gram25_run0 :=
  box23069_7_gram25_run0_eq

private def box23069_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram25_run0 0 0 8 9 (133568297436036) false).map Grid.toRows)
private def box23069_7_gram25_left : Option (Grid 12) := box23069_7_gram25_leftRows.map Grid.ofRows
private theorem box23069_7_gram25_left_eq : splitChild? row23069Orientation.signs box23069_7_gram25_run0 0 0 8 9 (133568297436036) false = box23069_7_gram25_left := by decide +kernel

private def box23069_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_7_gram25_run0 0 0 8 9 (133568297436036) true).map Grid.toRows)
private def box23069_7_gram25_right : Option (Grid 12) := box23069_7_gram25_rightRows.map Grid.ofRows
private theorem box23069_7_gram25_right_eq : splitChild? row23069Orientation.signs box23069_7_gram25_run0 0 0 8 9 (133568297436036) true = box23069_7_gram25_right := by decide +kernel

private def box23069_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram25_left.bind (run row23069Orientation.signs 32 0x85a45493958384535432548143212130321085ba53ba85a943a9a5974297b3a5a985a3852184a5b38593958392838253428185ba82b995a792a742a7a597a29792b695a68296a385a5b3a2b3b25365b29562b39892b6a385a5b3b25374a9a9b8b9a8b398))).map Grid.toRows)
private def box23069_7_gram26_run0 : Option (Grid 12) := box23069_7_gram26_run0Rows.map Grid.ofRows
private theorem box23069_7_gram26_run0_eq : (box23069_7_gram25_left.bind (run row23069Orientation.signs 32 0x85a45493958384535432548143212130321085ba53ba85a943a9a5974297b3a5a985a3852184a5b38593958392838253428185ba82b995a792a742a7a597a29792b695a68296a385a5b3a2b3b25365b29562b39892b6a385a5b3b25374a9a9b8b9a8b398)) = box23069_7_gram26_run0 := by decide +kernel

private def box23069_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram26_run0.bind (run row23069Orientation.signs 18 0x85a45493958384535432548143212130321085ba53ba85a943a9a5974297b3a5a985a385))).map Grid.toRows)
private def box23069_7_gram26_run32 : Option (Grid 12) := box23069_7_gram26_run32Rows.map Grid.ofRows
private theorem box23069_7_gram26_run32_eq : (box23069_7_gram26_run0.bind (run row23069Orientation.signs 18 0x85a45493958384535432548143212130321085ba53ba85a943a9a5974297b3a5a985a385)) = box23069_7_gram26_run32 := by decide +kernel

private theorem box23069_7_gram26_run : box23069_7_gram25_left.bind (run row23069Orientation.signs 50 0x85a45493958384535432548143212130321085ba53ba85a943a9a5974297b3a5a985a3852184a5b38593958392838253428185ba82b995a792a742a7a597a29792b695a68296a385a5b3a2b3b25365b29562b39892b6a385a5b3b25374a9a9b8b9a8b398) = box23069_7_gram26_run32 :=
  run_from_eq row23069Orientation.signs 32 18 0x85a45493958384535432548143212130321085ba53ba85a943a9a5974297b3a5a985a3852184a5b38593958392838253428185ba82b995a792a742a7a597a29792b695a68296a385a5b3a2b3b25365b29562b39892b6a385a5b3b25374a9a9b8b9a8b398 box23069_7_gram26_run0_eq (box23069_7_gram26_run32_eq)

def box23069_7_gram26 : Tree 12 := .close 50 0x85a45493958384535432548143212130321085ba53ba85a943a9a5974297b3a5a985a3852184a5b38593958392838253428185ba82b995a792a742a7a597a29792b695a68296a385a5b3a2b3b25365b29562b39892b6a385a5b3b25374a9a9b8b9a8b398
private theorem box23069_7_gram26_checked : box23069_7_gram26.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box23069_7_gram26_run (by decide +kernel)

private def box23069_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram25_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_7_gram27_run0 : Option (Grid 12) := box23069_7_gram27_run0Rows.map Grid.ofRows
private theorem box23069_7_gram27_run0_eq : (box23069_7_gram25_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_7_gram27_run0 := by decide +kernel

private theorem box23069_7_gram27_run : box23069_7_gram25_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_7_gram27_run0 :=
  box23069_7_gram27_run0_eq

def box23069_7_gram27 : Tree 12 := .close 1 0xa098
private theorem box23069_7_gram27_checked : box23069_7_gram27.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box23069_7_gram27_run (by decide +kernel)

def box23069_7_gram25 : Tree 12 := .split 11 0xa385a5b3a385a597956265b2b253a598b398b9a8a398 8 9 (133568297436036) box23069_7_gram26 box23069_7_gram27
private theorem box23069_7_gram25_checked : box23069_7_gram25.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box23069_7_gram25_run box23069_7_gram25_left_eq box23069_7_gram25_right_eq box23069_7_gram26_checked box23069_7_gram27_checked

private def box23069_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_7_gram24_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_7_gram28_run0 : Option (Grid 12) := box23069_7_gram28_run0Rows.map Grid.ofRows
private theorem box23069_7_gram28_run0_eq : (box23069_7_gram24_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_7_gram28_run0 := by decide +kernel

private theorem box23069_7_gram28_run : box23069_7_gram24_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_7_gram28_run0 :=
  box23069_7_gram28_run0_eq

def box23069_7_gram28 : Tree 12 := .close 1 0xa098
private theorem box23069_7_gram28_checked : box23069_7_gram28.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box23069_7_gram28_run (by decide +kernel)

def box23069_7_gram24 : Tree 12 := .split 8 0x958398ba86a9a9b8b9a892a792a698a4 8 9 (151448432520679) box23069_7_gram25 box23069_7_gram28
private theorem box23069_7_gram24_checked : box23069_7_gram24.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box23069_7_gram24_run box23069_7_gram24_left_eq box23069_7_gram24_right_eq box23069_7_gram25_checked box23069_7_gram28_checked

def box23069_7_gram16 : Tree 12 := .split 14 0x65403210215370325021213032102153213032102153213032109184 9 10 (75440045578625) box23069_7_gram17 box23069_7_gram24
private theorem box23069_7_gram16_checked : box23069_7_gram16.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box23069_7_gram16_run box23069_7_gram16_left_eq box23069_7_gram16_right_eq box23069_7_gram17_checked box23069_7_gram24_checked

def box23069_7_gram0 : Tree 12 := .split 17 0x2153213032102153213032102153a9602130321095b7a064b273a2738273a0625481 8 9 (115688162351394) box23069_7_gram1 box23069_7_gram16
private theorem box23069_7_gram0_checked : box23069_7_gram0.checkToFrom row23069Orientation.signs (fun _ => false) box23069_7_start = true :=
  Tree.checkToFrom_split_eq box23069_7_gram0_run box23069_7_gram0_left_eq box23069_7_gram0_right_eq box23069_7_gram1_checked box23069_7_gram16_checked

def box23069_7 : CoherenceTree 12 := .box box23069_7_gram0

theorem box23069_7_checked : box23069_7.withAngles row23069Pattern row23069Orientation.signs row23069Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23069Pattern) (s := row23069Orientation.signs) (cuts := row23069Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box23069_7_gram0)
    box23069_7_start_eq box23069_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
