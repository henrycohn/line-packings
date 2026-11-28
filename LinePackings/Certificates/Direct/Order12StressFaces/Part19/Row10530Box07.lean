module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10530 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10530_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10530Pattern row10530Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box10530_7_start : Option (Grid 12) := box10530_7_startRows.map Grid.ofRows
private theorem box10530_7_start_eq : (some (angleStart row10530Pattern row10530Cuts (208221114021707, 208590549928640))) = box10530_7_start := by decide +kernel

private def box10530_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_7_start.bind (run row10530Orientation.signs 1 0x9063))).map Grid.toRows)
private def box10530_7_gram0_run0 : Option (Grid 12) := box10530_7_gram0_run0Rows.map Grid.ofRows
private theorem box10530_7_gram0_run0_eq : (box10530_7_start.bind (run row10530Orientation.signs 1 0x9063)) = box10530_7_gram0_run0 := by decide +kernel

private theorem box10530_7_gram0_run : box10530_7_start.bind (run row10530Orientation.signs 1 0x9063) = box10530_7_gram0_run0 :=
  box10530_7_gram0_run0_eq

private def box10530_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_7_gram0_run0 0 0 3 9 (-117589355706549) false).map Grid.toRows)
private def box10530_7_gram0_left : Option (Grid 12) := box10530_7_gram0_leftRows.map Grid.ofRows
private theorem box10530_7_gram0_left_eq : splitChild? row10530Orientation.signs box10530_7_gram0_run0 0 0 3 9 (-117589355706549) false = box10530_7_gram0_left := by decide +kernel

private def box10530_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_7_gram0_run0 0 0 3 9 (-117589355706549) true).map Grid.toRows)
private def box10530_7_gram0_right : Option (Grid 12) := box10530_7_gram0_rightRows.map Grid.ofRows
private theorem box10530_7_gram0_right_eq : splitChild? row10530Orientation.signs box10530_7_gram0_run0 0 0 3 9 (-117589355706549) true = box10530_7_gram0_right := by decide +kernel

private def box10530_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_7_gram0_left.bind (run row10530Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10530_7_gram1_run0 : Option (Grid 12) := box10530_7_gram1_run0Rows.map Grid.ofRows
private theorem box10530_7_gram1_run0_eq : (box10530_7_gram0_left.bind (run row10530Orientation.signs 1 0x6397)) = box10530_7_gram1_run0 := by decide +kernel

private theorem box10530_7_gram1_run : box10530_7_gram0_left.bind (run row10530Orientation.signs 1 0x6397) = box10530_7_gram1_run0 :=
  box10530_7_gram1_run0_eq

def box10530_7_gram1 : Tree 12 := .close 1 0x6397
private theorem box10530_7_gram1_checked : box10530_7_gram1.checkToFrom row10530Orientation.signs (fun _ => false) box10530_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box10530_7_gram1_run (by decide +kernel)

private def box10530_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_7_gram0_right.bind (run row10530Orientation.signs 9 0x403143804310403143804310403143804031))).map Grid.toRows)
private def box10530_7_gram2_run0 : Option (Grid 12) := box10530_7_gram2_run0Rows.map Grid.ofRows
private theorem box10530_7_gram2_run0_eq : (box10530_7_gram0_right.bind (run row10530Orientation.signs 9 0x403143804310403143804310403143804031)) = box10530_7_gram2_run0 := by decide +kernel

private theorem box10530_7_gram2_run : box10530_7_gram0_right.bind (run row10530Orientation.signs 9 0x403143804310403143804310403143804031) = box10530_7_gram2_run0 :=
  box10530_7_gram2_run0_eq

private def box10530_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_7_gram2_run0 0 0 3 4 (98204838751594) false).map Grid.toRows)
private def box10530_7_gram2_left : Option (Grid 12) := box10530_7_gram2_leftRows.map Grid.ofRows
private theorem box10530_7_gram2_left_eq : splitChild? row10530Orientation.signs box10530_7_gram2_run0 0 0 3 4 (98204838751594) false = box10530_7_gram2_left := by decide +kernel

private def box10530_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_7_gram2_run0 0 0 3 4 (98204838751594) true).map Grid.toRows)
private def box10530_7_gram2_right : Option (Grid 12) := box10530_7_gram2_rightRows.map Grid.ofRows
private theorem box10530_7_gram2_right_eq : splitChild? row10530Orientation.signs box10530_7_gram2_run0 0 0 3 4 (98204838751594) true = box10530_7_gram2_right := by decide +kernel

private def box10530_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_7_gram2_left.bind (run row10530Orientation.signs 25 0xb37670b46483b6438143b043a0626032403143803260603240314380b376b0737063b64340314380b384b374648340314380))).map Grid.toRows)
private def box10530_7_gram3_run0 : Option (Grid 12) := box10530_7_gram3_run0Rows.map Grid.ofRows
private theorem box10530_7_gram3_run0_eq : (box10530_7_gram2_left.bind (run row10530Orientation.signs 25 0xb37670b46483b6438143b043a0626032403143803260603240314380b376b0737063b64340314380b384b374648340314380)) = box10530_7_gram3_run0 := by decide +kernel

private theorem box10530_7_gram3_run : box10530_7_gram2_left.bind (run row10530Orientation.signs 25 0xb37670b46483b6438143b043a0626032403143803260603240314380b376b0737063b64340314380b384b374648340314380) = box10530_7_gram3_run0 :=
  box10530_7_gram3_run0_eq

private def box10530_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_7_gram3_run0 0 0 3 9 (-72088758595504) false).map Grid.toRows)
private def box10530_7_gram3_left : Option (Grid 12) := box10530_7_gram3_leftRows.map Grid.ofRows
private theorem box10530_7_gram3_left_eq : splitChild? row10530Orientation.signs box10530_7_gram3_run0 0 0 3 9 (-72088758595504) false = box10530_7_gram3_left := by decide +kernel

private def box10530_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_7_gram3_run0 0 0 3 9 (-72088758595504) true).map Grid.toRows)
private def box10530_7_gram3_right : Option (Grid 12) := box10530_7_gram3_rightRows.map Grid.ofRows
private theorem box10530_7_gram3_right_eq : splitChild? row10530Orientation.signs box10530_7_gram3_run0 0 0 3 9 (-72088758595504) true = box10530_7_gram3_right := by decide +kernel

private def box10530_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_7_gram3_left.bind (run row10530Orientation.signs 5 0xa397a796a39676936493))).map Grid.toRows)
private def box10530_7_gram4_run0 : Option (Grid 12) := box10530_7_gram4_run0Rows.map Grid.ofRows
private theorem box10530_7_gram4_run0_eq : (box10530_7_gram3_left.bind (run row10530Orientation.signs 5 0xa397a796a39676936493)) = box10530_7_gram4_run0 := by decide +kernel

private theorem box10530_7_gram4_run : box10530_7_gram3_left.bind (run row10530Orientation.signs 5 0xa397a796a39676936493) = box10530_7_gram4_run0 :=
  box10530_7_gram4_run0_eq

private def box10530_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_7_gram4_run0 0 0 3 4 (74642141420412) false).map Grid.toRows)
private def box10530_7_gram4_left : Option (Grid 12) := box10530_7_gram4_leftRows.map Grid.ofRows
private theorem box10530_7_gram4_left_eq : splitChild? row10530Orientation.signs box10530_7_gram4_run0 0 0 3 4 (74642141420412) false = box10530_7_gram4_left := by decide +kernel

private def box10530_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_7_gram4_run0 0 0 3 4 (74642141420412) true).map Grid.toRows)
private def box10530_7_gram4_right : Option (Grid 12) := box10530_7_gram4_rightRows.map Grid.ofRows
private theorem box10530_7_gram4_right_eq : splitChild? row10530Orientation.signs box10530_7_gram4_run0 0 0 3 4 (74642141420412) true = box10530_7_gram4_right := by decide +kernel

private def box10530_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_7_gram4_left.bind (run row10530Orientation.signs 6 0x706464a34083607376437043))).map Grid.toRows)
private def box10530_7_gram5_run0 : Option (Grid 12) := box10530_7_gram5_run0Rows.map Grid.ofRows
private theorem box10530_7_gram5_run0_eq : (box10530_7_gram4_left.bind (run row10530Orientation.signs 6 0x706464a34083607376437043)) = box10530_7_gram5_run0 := by decide +kernel

private theorem box10530_7_gram5_run : box10530_7_gram4_left.bind (run row10530Orientation.signs 6 0x706464a34083607376437043) = box10530_7_gram5_run0 :=
  box10530_7_gram5_run0_eq

def box10530_7_gram5 : Tree 12 := .close 6 0x706464a34083607376437043
private theorem box10530_7_gram5_checked : box10530_7_gram5.checkToFrom row10530Orientation.signs (fun _ => false) box10530_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box10530_7_gram5_run (by decide +kernel)

private def box10530_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_7_gram4_right.bind (run row10530Orientation.signs 19 0x7643437663747463647076406320607470637691647061706184607464937063704360434031))).map Grid.toRows)
private def box10530_7_gram6_run0 : Option (Grid 12) := box10530_7_gram6_run0Rows.map Grid.ofRows
private theorem box10530_7_gram6_run0_eq : (box10530_7_gram4_right.bind (run row10530Orientation.signs 19 0x7643437663747463647076406320607470637691647061706184607464937063704360434031)) = box10530_7_gram6_run0 := by decide +kernel

private theorem box10530_7_gram6_run : box10530_7_gram4_right.bind (run row10530Orientation.signs 19 0x7643437663747463647076406320607470637691647061706184607464937063704360434031) = box10530_7_gram6_run0 :=
  box10530_7_gram6_run0_eq

def box10530_7_gram6 : Tree 12 := .close 19 0x7643437663747463647076406320607470637691647061706184607464937063704360434031
private theorem box10530_7_gram6_checked : box10530_7_gram6.checkToFrom row10530Orientation.signs (fun _ => false) box10530_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box10530_7_gram6_run (by decide +kernel)

def box10530_7_gram4 : Tree 12 := .split 5 0xa397a796a39676936493 3 4 (74642141420412) box10530_7_gram5 box10530_7_gram6
private theorem box10530_7_gram4_checked : box10530_7_gram4.checkToFrom row10530Orientation.signs (fun _ => false) box10530_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box10530_7_gram4_run box10530_7_gram4_left_eq box10530_7_gram4_right_eq box10530_7_gram5_checked box10530_7_gram6_checked

private def box10530_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_7_gram3_right.bind (run row10530Orientation.signs 30 0x70646493409364839073607376437043604376914380613064b976b863b8b986b3764073b64360436032326060a8b694a094618464937093b9439031))).map Grid.toRows)
private def box10530_7_gram7_run0 : Option (Grid 12) := box10530_7_gram7_run0Rows.map Grid.ofRows
private theorem box10530_7_gram7_run0_eq : (box10530_7_gram3_right.bind (run row10530Orientation.signs 30 0x70646493409364839073607376437043604376914380613064b976b863b8b986b3764073b64360436032326060a8b694a094618464937093b9439031)) = box10530_7_gram7_run0 := by decide +kernel

private theorem box10530_7_gram7_run : box10530_7_gram3_right.bind (run row10530Orientation.signs 30 0x70646493409364839073607376437043604376914380613064b976b863b8b986b3764073b64360436032326060a8b694a094618464937093b9439031) = box10530_7_gram7_run0 :=
  box10530_7_gram7_run0_eq

def box10530_7_gram7 : Tree 12 := .close 30 0x70646493409364839073607376437043604376914380613064b976b863b8b986b3764073b64360436032326060a8b694a094618464937093b9439031
private theorem box10530_7_gram7_checked : box10530_7_gram7.checkToFrom row10530Orientation.signs (fun _ => false) box10530_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box10530_7_gram7_run (by decide +kernel)

def box10530_7_gram3 : Tree 12 := .split 25 0xb37670b46483b6438143b043a0626032403143803260603240314380b376b0737063b64340314380b384b374648340314380 3 9 (-72088758595504) box10530_7_gram4 box10530_7_gram7
private theorem box10530_7_gram3_checked : box10530_7_gram3.checkToFrom row10530Orientation.signs (fun _ => false) box10530_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box10530_7_gram3_run box10530_7_gram3_left_eq box10530_7_gram3_right_eq box10530_7_gram4_checked box10530_7_gram7_checked

private def box10530_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_7_gram2_right.bind (run row10530Orientation.signs 32 0x6032326160316321216061302130632032102176618460747183726387437643814370436032874140316480647074603260764021306320431060848043704360327691403164706170326076304310618460848143714380437043603240313260431060846032403132604310649340314310))).map Grid.toRows)
private def box10530_7_gram8_run0 : Option (Grid 12) := box10530_7_gram8_run0Rows.map Grid.ofRows
private theorem box10530_7_gram8_run0_eq : (box10530_7_gram2_right.bind (run row10530Orientation.signs 32 0x6032326160316321216061302130632032102176618460747183726387437643814370436032874140316480647074603260764021306320431060848043704360327691403164706170326076304310618460848143714380437043603240313260431060846032403132604310649340314310)) = box10530_7_gram8_run0 := by decide +kernel

private def box10530_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_7_gram8_run0.bind (run row10530Orientation.signs 26 0x60323261603163212160613021306320321021766184607471837263874376438143704360328741403164806470746032607640))).map Grid.toRows)
private def box10530_7_gram8_run32 : Option (Grid 12) := box10530_7_gram8_run32Rows.map Grid.ofRows
private theorem box10530_7_gram8_run32_eq : (box10530_7_gram8_run0.bind (run row10530Orientation.signs 26 0x60323261603163212160613021306320321021766184607471837263874376438143704360328741403164806470746032607640)) = box10530_7_gram8_run32 := by decide +kernel

private theorem box10530_7_gram8_run : box10530_7_gram2_right.bind (run row10530Orientation.signs 58 0x6032326160316321216061302130632032102176618460747183726387437643814370436032874140316480647074603260764021306320431060848043704360327691403164706170326076304310618460848143714380437043603240313260431060846032403132604310649340314310) = box10530_7_gram8_run32 :=
  run_from_eq row10530Orientation.signs 32 26 0x6032326160316321216061302130632032102176618460747183726387437643814370436032874140316480647074603260764021306320431060848043704360327691403164706170326076304310618460848143714380437043603240313260431060846032403132604310649340314310 box10530_7_gram8_run0_eq (box10530_7_gram8_run32_eq)

def box10530_7_gram8 : Tree 12 := .close 58 0x6032326160316321216061302130632032102176618460747183726387437643814370436032874140316480647074603260764021306320431060848043704360327691403164706170326076304310618460848143714380437043603240313260431060846032403132604310649340314310
private theorem box10530_7_gram8_checked : box10530_7_gram8.checkToFrom row10530Orientation.signs (fun _ => false) box10530_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box10530_7_gram8_run (by decide +kernel)

def box10530_7_gram2 : Tree 12 := .split 9 0x403143804310403143804310403143804031 3 4 (98204838751594) box10530_7_gram3 box10530_7_gram8
private theorem box10530_7_gram2_checked : box10530_7_gram2.checkToFrom row10530Orientation.signs (fun _ => false) box10530_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box10530_7_gram2_run box10530_7_gram2_left_eq box10530_7_gram2_right_eq box10530_7_gram3_checked box10530_7_gram8_checked

def box10530_7_gram0 : Tree 12 := .split 1 0x9063 3 9 (-117589355706549) box10530_7_gram1 box10530_7_gram2
private theorem box10530_7_gram0_checked : box10530_7_gram0.checkToFrom row10530Orientation.signs (fun _ => false) box10530_7_start = true :=
  Tree.checkToFrom_split_eq box10530_7_gram0_run box10530_7_gram0_left_eq box10530_7_gram0_right_eq box10530_7_gram1_checked box10530_7_gram2_checked

def box10530_7 : CoherenceTree 12 := .box box10530_7_gram0

theorem box10530_7_checked : box10530_7.withAngles row10530Pattern row10530Orientation.signs row10530Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10530Pattern) (s := row10530Orientation.signs) (cuts := row10530Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box10530_7_gram0)
    box10530_7_start_eq box10530_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
