module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16963 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16963_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16963Pattern row16963Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box16963_2_start : Option (Grid 12) := box16963_2_startRows.map Grid.ofRows
private theorem box16963_2_start_eq : (some (angleStart row16963Pattern row16963Cuts (206743370393976, 207482242207841))) = box16963_2_start := by decide +kernel

private def box16963_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_2_start.bind (run row16963Orientation.signs 9 0xa2b5b2a5a742402121403210a2b55142a042))).map Grid.toRows)
private def box16963_2_gram0_run0 : Option (Grid 12) := box16963_2_gram0_run0Rows.map Grid.ofRows
private theorem box16963_2_gram0_run0_eq : (box16963_2_start.bind (run row16963Orientation.signs 9 0xa2b5b2a5a742402121403210a2b55142a042)) = box16963_2_gram0_run0 := by decide +kernel

private theorem box16963_2_gram0_run : box16963_2_start.bind (run row16963Orientation.signs 9 0xa2b5b2a5a742402121403210a2b55142a042) = box16963_2_gram0_run0 :=
  box16963_2_gram0_run0_eq

private def box16963_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_2_gram0_run0 0 0 0 4 (69166126200422) false).map Grid.toRows)
private def box16963_2_gram0_left : Option (Grid 12) := box16963_2_gram0_leftRows.map Grid.ofRows
private theorem box16963_2_gram0_left_eq : splitChild? row16963Orientation.signs box16963_2_gram0_run0 0 0 0 4 (69166126200422) false = box16963_2_gram0_left := by decide +kernel

private def box16963_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_2_gram0_run0 0 0 0 4 (69166126200422) true).map Grid.toRows)
private def box16963_2_gram0_right : Option (Grid 12) := box16963_2_gram0_rightRows.map Grid.ofRows
private theorem box16963_2_gram0_right_eq : splitChild? row16963Orientation.signs box16963_2_gram0_run0 0 0 0 4 (69166126200422) true = box16963_2_gram0_right := by decide +kernel

private def box16963_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_2_gram0_left.bind (run row16963Orientation.signs 7 0x9260607270429460a09670646042))).map Grid.toRows)
private def box16963_2_gram1_run0 : Option (Grid 12) := box16963_2_gram1_run0Rows.map Grid.ofRows
private theorem box16963_2_gram1_run0_eq : (box16963_2_gram0_left.bind (run row16963Orientation.signs 7 0x9260607270429460a09670646042)) = box16963_2_gram1_run0 := by decide +kernel

private theorem box16963_2_gram1_run : box16963_2_gram0_left.bind (run row16963Orientation.signs 7 0x9260607270429460a09670646042) = box16963_2_gram1_run0 :=
  box16963_2_gram1_run0_eq

private def box16963_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_2_gram1_run0 0 0 0 4 (45698580299257) false).map Grid.toRows)
private def box16963_2_gram1_left : Option (Grid 12) := box16963_2_gram1_leftRows.map Grid.ofRows
private theorem box16963_2_gram1_left_eq : splitChild? row16963Orientation.signs box16963_2_gram1_run0 0 0 0 4 (45698580299257) false = box16963_2_gram1_left := by decide +kernel

private def box16963_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_2_gram1_run0 0 0 0 4 (45698580299257) true).map Grid.toRows)
private def box16963_2_gram1_right : Option (Grid 12) := box16963_2_gram1_rightRows.map Grid.ofRows
private theorem box16963_2_gram1_right_eq : splitChild? row16963Orientation.signs box16963_2_gram1_run0 0 0 0 4 (45698580299257) true = box16963_2_gram1_right := by decide +kernel

private def box16963_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_2_gram1_left.bind (run row16963Orientation.signs 32 0x73a973b8b38797a673a6a396b7a57385a794a7627562b742a6426542b342a34273426342534294a04360a9405340a24054ba63a9a2b5b4a5b2a5a094657454a2a042504294a0b490a940a640a2405320a310a2b5b2a5b042a042a140a276a2b5b2a5a794a094b4609460b097b0a6a276a2b5b7a5b2a5a794a294a0946072634270429460924032404310))).map Grid.toRows)
private def box16963_2_gram2_run0 : Option (Grid 12) := box16963_2_gram2_run0Rows.map Grid.ofRows
private theorem box16963_2_gram2_run0_eq : (box16963_2_gram1_left.bind (run row16963Orientation.signs 32 0x73a973b8b38797a673a6a396b7a57385a794a7627562b742a6426542b342a34273426342534294a04360a9405340a24054ba63a9a2b5b4a5b2a5a094657454a2a042504294a0b490a940a640a2405320a310a2b5b2a5b042a042a140a276a2b5b2a5a794a094b4609460b097b0a6a276a2b5b7a5b2a5a794a294a0946072634270429460924032404310)) = box16963_2_gram2_run0 := by decide +kernel

private def box16963_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_2_gram2_run0.bind (run row16963Orientation.signs 32 0x73a973b8b38797a673a6a396b7a57385a794a7627562b742a6426542b342a34273426342534294a04360a9405340a24054ba63a9a2b5b4a5b2a5a094657454a2a042504294a0b490a940))).map Grid.toRows)
private def box16963_2_gram2_run32 : Option (Grid 12) := box16963_2_gram2_run32Rows.map Grid.ofRows
private theorem box16963_2_gram2_run32_eq : (box16963_2_gram2_run0.bind (run row16963Orientation.signs 32 0x73a973b8b38797a673a6a396b7a57385a794a7627562b742a6426542b342a34273426342534294a04360a9405340a24054ba63a9a2b5b4a5b2a5a094657454a2a042504294a0b490a940)) = box16963_2_gram2_run32 := by decide +kernel

private def box16963_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_2_gram2_run32.bind (run row16963Orientation.signs 5 0x73a973b8b38797a673a6))).map Grid.toRows)
private def box16963_2_gram2_run64 : Option (Grid 12) := box16963_2_gram2_run64Rows.map Grid.ofRows
private theorem box16963_2_gram2_run64_eq : (box16963_2_gram2_run32.bind (run row16963Orientation.signs 5 0x73a973b8b38797a673a6)) = box16963_2_gram2_run64 := by decide +kernel

private theorem box16963_2_gram2_run : box16963_2_gram1_left.bind (run row16963Orientation.signs 69 0x73a973b8b38797a673a6a396b7a57385a794a7627562b742a6426542b342a34273426342534294a04360a9405340a24054ba63a9a2b5b4a5b2a5a094657454a2a042504294a0b490a940a640a2405320a310a2b5b2a5b042a042a140a276a2b5b2a5a794a094b4609460b097b0a6a276a2b5b7a5b2a5a794a294a0946072634270429460924032404310) = box16963_2_gram2_run64 :=
  run_from_eq row16963Orientation.signs 32 37 0x73a973b8b38797a673a6a396b7a57385a794a7627562b742a6426542b342a34273426342534294a04360a9405340a24054ba63a9a2b5b4a5b2a5a094657454a2a042504294a0b490a940a640a2405320a310a2b5b2a5b042a042a140a276a2b5b2a5a794a094b4609460b097b0a6a276a2b5b7a5b2a5a794a294a0946072634270429460924032404310 box16963_2_gram2_run0_eq (run_from_eq row16963Orientation.signs 32 5 0x73a973b8b38797a673a6a396b7a57385a794a7627562b742a6426542b342a34273426342534294a04360a9405340a24054ba63a9a2b5b4a5b2a5a094657454a2a042504294a0b490a940 box16963_2_gram2_run32_eq (box16963_2_gram2_run64_eq))

def box16963_2_gram2 : Tree 12 := .close 69 0x73a973b8b38797a673a6a396b7a57385a794a7627562b742a6426542b342a34273426342534294a04360a9405340a24054ba63a9a2b5b4a5b2a5a094657454a2a042504294a0b490a940a640a2405320a310a2b5b2a5b042a042a140a276a2b5b2a5a794a094b4609460b097b0a6a276a2b5b7a5b2a5a794a294a0946072634270429460924032404310
private theorem box16963_2_gram2_checked : box16963_2_gram2.checkToFrom row16963Orientation.signs (fun _ => false) box16963_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box16963_2_gram2_run (by decide +kernel)

private def box16963_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_2_gram1_right.bind (run row16963Orientation.signs 32 0x81b2b172b132b781b2a5b1939143b3a2b1a2b762a342a142a321a276a2b5b2a5a79482719460a340b186a276a2b5b2a5a794a294a0947164924390436142a76094609260a140a0949043617260727042a3419460324021404310))).map Grid.toRows)
private def box16963_2_gram3_run0 : Option (Grid 12) := box16963_2_gram3_run0Rows.map Grid.ofRows
private theorem box16963_2_gram3_run0_eq : (box16963_2_gram1_right.bind (run row16963Orientation.signs 32 0x81b2b172b132b781b2a5b1939143b3a2b1a2b762a342a142a321a276a2b5b2a5a79482719460a340b186a276a2b5b2a5a794a294a0947164924390436142a76094609260a140a0949043617260727042a3419460324021404310)) = box16963_2_gram3_run0 := by decide +kernel

private def box16963_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_2_gram3_run0.bind (run row16963Orientation.signs 13 0x81b2b172b132b781b2a5b1939143b3a2b1a2b762a342a142a321))).map Grid.toRows)
private def box16963_2_gram3_run32 : Option (Grid 12) := box16963_2_gram3_run32Rows.map Grid.ofRows
private theorem box16963_2_gram3_run32_eq : (box16963_2_gram3_run0.bind (run row16963Orientation.signs 13 0x81b2b172b132b781b2a5b1939143b3a2b1a2b762a342a142a321)) = box16963_2_gram3_run32 := by decide +kernel

private theorem box16963_2_gram3_run : box16963_2_gram1_right.bind (run row16963Orientation.signs 45 0x81b2b172b132b781b2a5b1939143b3a2b1a2b762a342a142a321a276a2b5b2a5a79482719460a340b186a276a2b5b2a5a794a294a0947164924390436142a76094609260a140a0949043617260727042a3419460324021404310) = box16963_2_gram3_run32 :=
  run_from_eq row16963Orientation.signs 32 13 0x81b2b172b132b781b2a5b1939143b3a2b1a2b762a342a142a321a276a2b5b2a5a79482719460a340b186a276a2b5b2a5a794a294a0947164924390436142a76094609260a140a0949043617260727042a3419460324021404310 box16963_2_gram3_run0_eq (box16963_2_gram3_run32_eq)

def box16963_2_gram3 : Tree 12 := .close 45 0x81b2b172b132b781b2a5b1939143b3a2b1a2b762a342a142a321a276a2b5b2a5a79482719460a340b186a276a2b5b2a5a794a294a0947164924390436142a76094609260a140a0949043617260727042a3419460324021404310
private theorem box16963_2_gram3_checked : box16963_2_gram3.checkToFrom row16963Orientation.signs (fun _ => false) box16963_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box16963_2_gram3_run (by decide +kernel)

def box16963_2_gram1 : Tree 12 := .split 7 0x9260607270429460a09670646042 0 4 (45698580299257) box16963_2_gram2 box16963_2_gram3
private theorem box16963_2_gram1_checked : box16963_2_gram1.checkToFrom row16963Orientation.signs (fun _ => false) box16963_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box16963_2_gram1_run box16963_2_gram1_left_eq box16963_2_gram1_right_eq box16963_2_gram2_checked box16963_2_gram3_checked

private def box16963_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_2_gram0_right.bind (run row16963Orientation.signs 13 0x5320402151877142324021407064617260425042402121404310))).map Grid.toRows)
private def box16963_2_gram4_run0 : Option (Grid 12) := box16963_2_gram4_run0Rows.map Grid.ofRows
private theorem box16963_2_gram4_run0_eq : (box16963_2_gram0_right.bind (run row16963Orientation.signs 13 0x5320402151877142324021407064617260425042402121404310)) = box16963_2_gram4_run0 := by decide +kernel

private theorem box16963_2_gram4_run : box16963_2_gram0_right.bind (run row16963Orientation.signs 13 0x5320402151877142324021407064617260425042402121404310) = box16963_2_gram4_run0 :=
  box16963_2_gram4_run0_eq

private def box16963_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_2_gram4_run0 0 0 0 4 (86854913338677) false).map Grid.toRows)
private def box16963_2_gram4_left : Option (Grid 12) := box16963_2_gram4_leftRows.map Grid.ofRows
private theorem box16963_2_gram4_left_eq : splitChild? row16963Orientation.signs box16963_2_gram4_run0 0 0 0 4 (86854913338677) false = box16963_2_gram4_left := by decide +kernel

private def box16963_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_2_gram4_run0 0 0 0 4 (86854913338677) true).map Grid.toRows)
private def box16963_2_gram4_right : Option (Grid 12) := box16963_2_gram4_rightRows.map Grid.ofRows
private theorem box16963_2_gram4_right_eq : splitChild? row16963Orientation.signs box16963_2_gram4_run0 0 0 0 4 (86854913338677) true = box16963_2_gram4_right := by decide +kernel

private def box16963_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_2_gram4_left.bind (run row16963Orientation.signs 25 0xb5a4b493b342543254bab4a5b2a5a294a2549243538254328271946053205387716460727342614270425321324021404310))).map Grid.toRows)
private def box16963_2_gram5_run0 : Option (Grid 12) := box16963_2_gram5_run0Rows.map Grid.ofRows
private theorem box16963_2_gram5_run0_eq : (box16963_2_gram4_left.bind (run row16963Orientation.signs 25 0xb5a4b493b342543254bab4a5b2a5a294a2549243538254328271946053205387716460727342614270425321324021404310)) = box16963_2_gram5_run0 := by decide +kernel

private theorem box16963_2_gram5_run : box16963_2_gram4_left.bind (run row16963Orientation.signs 25 0xb5a4b493b342543254bab4a5b2a5a294a2549243538254328271946053205387716460727342614270425321324021404310) = box16963_2_gram5_run0 :=
  box16963_2_gram5_run0_eq

def box16963_2_gram5 : Tree 12 := .close 25 0xb5a4b493b342543254bab4a5b2a5a294a2549243538254328271946053205387716460727342614270425321324021404310
private theorem box16963_2_gram5_checked : box16963_2_gram5.checkToFrom row16963Orientation.signs (fun _ => false) box16963_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box16963_2_gram5_run (by decide +kernel)

private def box16963_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_2_gram4_right.bind (run row16963Orientation.signs 25 0x3275758353827342753282713240214053204310321053877385736471646142504253214021634053403240214054204310))).map Grid.toRows)
private def box16963_2_gram6_run0 : Option (Grid 12) := box16963_2_gram6_run0Rows.map Grid.ofRows
private theorem box16963_2_gram6_run0_eq : (box16963_2_gram4_right.bind (run row16963Orientation.signs 25 0x3275758353827342753282713240214053204310321053877385736471646142504253214021634053403240214054204310)) = box16963_2_gram6_run0 := by decide +kernel

private theorem box16963_2_gram6_run : box16963_2_gram4_right.bind (run row16963Orientation.signs 25 0x3275758353827342753282713240214053204310321053877385736471646142504253214021634053403240214054204310) = box16963_2_gram6_run0 :=
  box16963_2_gram6_run0_eq

def box16963_2_gram6 : Tree 12 := .close 25 0x3275758353827342753282713240214053204310321053877385736471646142504253214021634053403240214054204310
private theorem box16963_2_gram6_checked : box16963_2_gram6.checkToFrom row16963Orientation.signs (fun _ => false) box16963_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box16963_2_gram6_run (by decide +kernel)

def box16963_2_gram4 : Tree 12 := .split 13 0x5320402151877142324021407064617260425042402121404310 0 4 (86854913338677) box16963_2_gram5 box16963_2_gram6
private theorem box16963_2_gram4_checked : box16963_2_gram4.checkToFrom row16963Orientation.signs (fun _ => false) box16963_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box16963_2_gram4_run box16963_2_gram4_left_eq box16963_2_gram4_right_eq box16963_2_gram5_checked box16963_2_gram6_checked

def box16963_2_gram0 : Tree 12 := .split 9 0xa2b5b2a5a742402121403210a2b55142a042 0 4 (69166126200422) box16963_2_gram1 box16963_2_gram4
private theorem box16963_2_gram0_checked : box16963_2_gram0.checkToFrom row16963Orientation.signs (fun _ => false) box16963_2_start = true :=
  Tree.checkToFrom_split_eq box16963_2_gram0_run box16963_2_gram0_left_eq box16963_2_gram0_right_eq box16963_2_gram1_checked box16963_2_gram4_checked

def box16963_2 : CoherenceTree 12 := .box box16963_2_gram0

theorem box16963_2_checked : box16963_2.withAngles row16963Pattern row16963Orientation.signs row16963Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16963Pattern) (s := row16963Orientation.signs) (cuts := row16963Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box16963_2_gram0)
    box16963_2_start_eq box16963_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
