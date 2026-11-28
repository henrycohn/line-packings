module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27784_3_start : Option (Grid 12) := box27784_3_startRows.map Grid.ofRows
private theorem box27784_3_start_eq : (some (angleStart row27784Pattern row27784Cuts (204896190859312, 205265626766245))) = box27784_3_start := by decide +kernel

private def box27784_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_3_start.bind (run row27784Orientation.signs 9 0x76b254a1547161a571a4a18492b7a187b276))).map Grid.toRows)
private def box27784_3_gram0_run0 : Option (Grid 12) := box27784_3_gram0_run0Rows.map Grid.ofRows
private theorem box27784_3_gram0_run0_eq : (box27784_3_start.bind (run row27784Orientation.signs 9 0x76b254a1547161a571a4a18492b7a187b276)) = box27784_3_gram0_run0 := by decide +kernel

private theorem box27784_3_gram0_run : box27784_3_start.bind (run row27784Orientation.signs 9 0x76b254a1547161a571a4a18492b7a187b276) = box27784_3_gram0_run0 :=
  box27784_3_gram0_run0_eq

private def box27784_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_3_gram0_run0 0 0 3 4 (112406124485005) false).map Grid.toRows)
private def box27784_3_gram0_left : Option (Grid 12) := box27784_3_gram0_leftRows.map Grid.ofRows
private theorem box27784_3_gram0_left_eq : splitChild? row27784Orientation.signs box27784_3_gram0_run0 0 0 3 4 (112406124485005) false = box27784_3_gram0_left := by decide +kernel

private def box27784_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_3_gram0_run0 0 0 3 4 (112406124485005) true).map Grid.toRows)
private def box27784_3_gram0_right : Option (Grid 12) := box27784_3_gram0_rightRows.map Grid.ofRows
private theorem box27784_3_gram0_right_eq : splitChild? row27784Orientation.signs box27784_3_gram0_run0 0 0 3 4 (112406124485005) true = box27784_3_gram0_right := by decide +kernel

private def box27784_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_3_gram0_left.bind (run row27784Orientation.signs 8 0x8271b175a051b193b384914350434351))).map Grid.toRows)
private def box27784_3_gram1_run0 : Option (Grid 12) := box27784_3_gram1_run0Rows.map Grid.ofRows
private theorem box27784_3_gram1_run0_eq : (box27784_3_gram0_left.bind (run row27784Orientation.signs 8 0x8271b175a051b193b384914350434351)) = box27784_3_gram1_run0 := by decide +kernel

private theorem box27784_3_gram1_run : box27784_3_gram0_left.bind (run row27784Orientation.signs 8 0x8271b175a051b193b384914350434351) = box27784_3_gram1_run0 :=
  box27784_3_gram1_run0_eq

private def box27784_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_3_gram1_run0 0 0 3 4 (79499127719946) false).map Grid.toRows)
private def box27784_3_gram1_left : Option (Grid 12) := box27784_3_gram1_leftRows.map Grid.ofRows
private theorem box27784_3_gram1_left_eq : splitChild? row27784Orientation.signs box27784_3_gram1_run0 0 0 3 4 (79499127719946) false = box27784_3_gram1_left := by decide +kernel

private def box27784_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_3_gram1_run0 0 0 3 4 (79499127719946) true).map Grid.toRows)
private def box27784_3_gram1_right : Option (Grid 12) := box27784_3_gram1_rightRows.map Grid.ofRows
private theorem box27784_3_gram1_right_eq : splitChild? row27784Orientation.signs box27784_3_gram1_run0 0 0 3 4 (79499127719946) true = box27784_3_gram1_right := by decide +kernel

private def box27784_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_3_gram1_left.bind (run row27784Orientation.signs 3 0x85a485435431))).map Grid.toRows)
private def box27784_3_gram2_run0 : Option (Grid 12) := box27784_3_gram2_run0Rows.map Grid.ofRows
private theorem box27784_3_gram2_run0_eq : (box27784_3_gram1_left.bind (run row27784Orientation.signs 3 0x85a485435431)) = box27784_3_gram2_run0 := by decide +kernel

private theorem box27784_3_gram2_run : box27784_3_gram1_left.bind (run row27784Orientation.signs 3 0x85a485435431) = box27784_3_gram2_run0 :=
  box27784_3_gram2_run0_eq

def box27784_3_gram2 : Tree 12 := .close 3 0x85a485435431
private theorem box27784_3_gram2_checked : box27784_3_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_3_gram2_run (by decide +kernel)

private def box27784_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_3_gram1_right.bind (run row27784Orientation.signs 32 0xb094b083b453b372b072b56254a1b781b481b2818271b261534132a02180b39852b6b176617575a471a480a470a47384a18454a352a3b1938193b281b57154718271a051762132a021808270984073a471a480a470a4b384a384a184a084b19391438143804353414031))).map Grid.toRows)
private def box27784_3_gram3_run0 : Option (Grid 12) := box27784_3_gram3_run0Rows.map Grid.ofRows
private theorem box27784_3_gram3_run0_eq : (box27784_3_gram1_right.bind (run row27784Orientation.signs 32 0xb094b083b453b372b072b56254a1b781b481b2818271b261534132a02180b39852b6b176617575a471a480a470a47384a18454a352a3b1938193b281b57154718271a051762132a021808270984073a471a480a470a4b384a384a184a084b19391438143804353414031)) = box27784_3_gram3_run0 := by decide +kernel

private def box27784_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_3_gram3_run0.bind (run row27784Orientation.signs 21 0xb094b083b453b372b072b56254a1b781b481b2818271b261534132a02180b39852b6b176617575a471a4))).map Grid.toRows)
private def box27784_3_gram3_run32 : Option (Grid 12) := box27784_3_gram3_run32Rows.map Grid.ofRows
private theorem box27784_3_gram3_run32_eq : (box27784_3_gram3_run0.bind (run row27784Orientation.signs 21 0xb094b083b453b372b072b56254a1b781b481b2818271b261534132a02180b39852b6b176617575a471a4)) = box27784_3_gram3_run32 := by decide +kernel

private theorem box27784_3_gram3_run : box27784_3_gram1_right.bind (run row27784Orientation.signs 53 0xb094b083b453b372b072b56254a1b781b481b2818271b261534132a02180b39852b6b176617575a471a480a470a47384a18454a352a3b1938193b281b57154718271a051762132a021808270984073a471a480a470a4b384a384a184a084b19391438143804353414031) = box27784_3_gram3_run32 :=
  run_from_eq row27784Orientation.signs 32 21 0xb094b083b453b372b072b56254a1b781b481b2818271b261534132a02180b39852b6b176617575a471a480a470a47384a18454a352a3b1938193b281b57154718271a051762132a021808270984073a471a480a470a4b384a384a184a084b19391438143804353414031 box27784_3_gram3_run0_eq (box27784_3_gram3_run32_eq)

def box27784_3_gram3 : Tree 12 := .close 53 0xb094b083b453b372b072b56254a1b781b481b2818271b261534132a02180b39852b6b176617575a471a480a470a47384a18454a352a3b1938193b281b57154718271a051762132a021808270984073a471a480a470a4b384a384a184a084b19391438143804353414031
private theorem box27784_3_gram3_checked : box27784_3_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27784_3_gram3_run (by decide +kernel)

def box27784_3_gram1 : Tree 12 := .split 8 0x8271b175a051b193b384914350434351 3 4 (79499127719946) box27784_3_gram2 box27784_3_gram3
private theorem box27784_3_gram1_checked : box27784_3_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_3_gram1_run box27784_3_gram1_left_eq box27784_3_gram1_right_eq box27784_3_gram2_checked box27784_3_gram3_checked

private def box27784_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_3_gram0_right.bind (run row27784Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27784_3_gram4_run0 : Option (Grid 12) := box27784_3_gram4_run0Rows.map Grid.ofRows
private theorem box27784_3_gram4_run0_eq : (box27784_3_gram0_right.bind (run row27784Orientation.signs 1 0xb384)) = box27784_3_gram4_run0 := by decide +kernel

private theorem box27784_3_gram4_run : box27784_3_gram0_right.bind (run row27784Orientation.signs 1 0xb384) = box27784_3_gram4_run0 :=
  box27784_3_gram4_run0_eq

private def box27784_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_3_gram4_run0 0 0 3 4 (145316783692486) false).map Grid.toRows)
private def box27784_3_gram4_left : Option (Grid 12) := box27784_3_gram4_leftRows.map Grid.ofRows
private theorem box27784_3_gram4_left_eq : splitChild? row27784Orientation.signs box27784_3_gram4_run0 0 0 3 4 (145316783692486) false = box27784_3_gram4_left := by decide +kernel

private def box27784_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_3_gram4_run0 0 0 3 4 (145316783692486) true).map Grid.toRows)
private def box27784_3_gram4_right : Option (Grid 12) := box27784_3_gram4_rightRows.map Grid.ofRows
private theorem box27784_3_gram4_right_eq : splitChild? row27784Orientation.signs box27784_3_gram4_run0 0 0 3 4 (145316783692486) true = box27784_3_gram4_right := by decide +kernel

private def box27784_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_3_gram4_left.bind (run row27784Orientation.signs 7 0xa9409840a0848043a05150414031))).map Grid.toRows)
private def box27784_3_gram5_run0 : Option (Grid 12) := box27784_3_gram5_run0Rows.map Grid.ofRows
private theorem box27784_3_gram5_run0_eq : (box27784_3_gram4_left.bind (run row27784Orientation.signs 7 0xa9409840a0848043a05150414031)) = box27784_3_gram5_run0 := by decide +kernel

private theorem box27784_3_gram5_run : box27784_3_gram4_left.bind (run row27784Orientation.signs 7 0xa9409840a0848043a05150414031) = box27784_3_gram5_run0 :=
  box27784_3_gram5_run0_eq

private def box27784_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_3_gram5_run0 0 0 3 4 (128861454088745) false).map Grid.toRows)
private def box27784_3_gram5_left : Option (Grid 12) := box27784_3_gram5_leftRows.map Grid.ofRows
private theorem box27784_3_gram5_left_eq : splitChild? row27784Orientation.signs box27784_3_gram5_run0 0 0 3 4 (128861454088745) false = box27784_3_gram5_left := by decide +kernel

private def box27784_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_3_gram5_run0 0 0 3 4 (128861454088745) true).map Grid.toRows)
private def box27784_3_gram5_right : Option (Grid 12) := box27784_3_gram5_rightRows.map Grid.ofRows
private theorem box27784_3_gram5_right_eq : splitChild? row27784Orientation.signs box27784_3_gram5_run0 0 0 3 4 (128861454088745) true = box27784_3_gram5_right := by decide +kernel

private def box27784_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_3_gram5_left.bind (run row27784Orientation.signs 13 0x52b652a3b273b57132a0b39873a4a3847384b19398439143a043))).map Grid.toRows)
private def box27784_3_gram6_run0 : Option (Grid 12) := box27784_3_gram6_run0Rows.map Grid.ofRows
private theorem box27784_3_gram6_run0_eq : (box27784_3_gram5_left.bind (run row27784Orientation.signs 13 0x52b652a3b273b57132a0b39873a4a3847384b19398439143a043)) = box27784_3_gram6_run0 := by decide +kernel

private theorem box27784_3_gram6_run : box27784_3_gram5_left.bind (run row27784Orientation.signs 13 0x52b652a3b273b57132a0b39873a4a3847384b19398439143a043) = box27784_3_gram6_run0 :=
  box27784_3_gram6_run0_eq

def box27784_3_gram6 : Tree 12 := .close 13 0x52b652a3b273b57132a0b39873a4a3847384b19398439143a043
private theorem box27784_3_gram6_checked : box27784_3_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box27784_3_gram6_run (by decide +kernel)

private def box27784_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_3_gram5_right.bind (run row27784Orientation.signs 32 0x90b6b064b08396726472607276b16481974192a042a0a940b7a8b175617597b471a470a4ba84b384a08475a3ba93b493b193a1939143a0439043a341734153414031))).map Grid.toRows)
private def box27784_3_gram7_run0 : Option (Grid 12) := box27784_3_gram7_run0Rows.map Grid.ofRows
private theorem box27784_3_gram7_run0_eq : (box27784_3_gram5_right.bind (run row27784Orientation.signs 32 0x90b6b064b08396726472607276b16481974192a042a0a940b7a8b175617597b471a470a4ba84b384a08475a3ba93b493b193a1939143a0439043a341734153414031)) = box27784_3_gram7_run0 := by decide +kernel

private def box27784_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_3_gram7_run0.bind (run row27784Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27784_3_gram7_run32 : Option (Grid 12) := box27784_3_gram7_run32Rows.map Grid.ofRows
private theorem box27784_3_gram7_run32_eq : (box27784_3_gram7_run0.bind (run row27784Orientation.signs 1 0x90b6)) = box27784_3_gram7_run32 := by decide +kernel

private theorem box27784_3_gram7_run : box27784_3_gram5_right.bind (run row27784Orientation.signs 33 0x90b6b064b08396726472607276b16481974192a042a0a940b7a8b175617597b471a470a4ba84b384a08475a3ba93b493b193a1939143a0439043a341734153414031) = box27784_3_gram7_run32 :=
  run_from_eq row27784Orientation.signs 32 1 0x90b6b064b08396726472607276b16481974192a042a0a940b7a8b175617597b471a470a4ba84b384a08475a3ba93b493b193a1939143a0439043a341734153414031 box27784_3_gram7_run0_eq (box27784_3_gram7_run32_eq)

def box27784_3_gram7 : Tree 12 := .close 33 0x90b6b064b08396726472607276b16481974192a042a0a940b7a8b175617597b471a470a4ba84b384a08475a3ba93b493b193a1939143a0439043a341734153414031
private theorem box27784_3_gram7_checked : box27784_3_gram7.checkToFrom row27784Orientation.signs (fun _ => false) box27784_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box27784_3_gram7_run (by decide +kernel)

def box27784_3_gram5 : Tree 12 := .split 7 0xa9409840a0848043a05150414031 3 4 (128861454088745) box27784_3_gram6 box27784_3_gram7
private theorem box27784_3_gram5_checked : box27784_3_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27784_3_gram5_run box27784_3_gram5_left_eq box27784_3_gram5_right_eq box27784_3_gram6_checked box27784_3_gram7_checked

private def box27784_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_3_gram4_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_3_gram8_run0 : Option (Grid 12) := box27784_3_gram8_run0Rows.map Grid.ofRows
private theorem box27784_3_gram8_run0_eq : (box27784_3_gram4_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_3_gram8_run0 := by decide +kernel

private theorem box27784_3_gram8_run : box27784_3_gram4_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_3_gram8_run0 :=
  box27784_3_gram8_run0_eq

def box27784_3_gram8 : Tree 12 := .close 1 0x8043
private theorem box27784_3_gram8_checked : box27784_3_gram8.checkToFrom row27784Orientation.signs (fun _ => false) box27784_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box27784_3_gram8_run (by decide +kernel)

def box27784_3_gram4 : Tree 12 := .split 1 0xb384 3 4 (145316783692486) box27784_3_gram5 box27784_3_gram8
private theorem box27784_3_gram4_checked : box27784_3_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_3_gram4_run box27784_3_gram4_left_eq box27784_3_gram4_right_eq box27784_3_gram5_checked box27784_3_gram8_checked

def box27784_3_gram0 : Tree 12 := .split 9 0x76b254a1547161a571a4a18492b7a187b276 3 4 (112406124485005) box27784_3_gram1 box27784_3_gram4
private theorem box27784_3_gram0_checked : box27784_3_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_3_start = true :=
  Tree.checkToFrom_split_eq box27784_3_gram0_run box27784_3_gram0_left_eq box27784_3_gram0_right_eq box27784_3_gram1_checked box27784_3_gram4_checked

def box27784_3 : CoherenceTree 12 := .box box27784_3_gram0

theorem box27784_3_checked : box27784_3.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27784_3_gram0)
    box27784_3_start_eq box27784_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
