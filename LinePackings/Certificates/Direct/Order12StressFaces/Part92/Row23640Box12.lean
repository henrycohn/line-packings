module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23640 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23640_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23640Pattern row23640Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box23640_12_start : Option (Grid 12) := box23640_12_startRows.map Grid.ofRows
private theorem box23640_12_start_eq : (some (angleStart row23640Pattern row23640Cuts (208959985835573, 209329421742506))) = box23640_12_start := by decide +kernel

private def box23640_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_12_start.bind (run row23640Orientation.signs 32 0x94a7917597a494a797a4635294606420321094a797a494a797a440619460642094a797a49753615275324061946021306420321094a797a4615240612130321094a797a49753615275322130321094a797a45021946021602130321094a72165975343b2615260425371735185312160213064203210))).map Grid.toRows)
private def box23640_12_gram0_run0 : Option (Grid 12) := box23640_12_gram0_run0Rows.map Grid.ofRows
private theorem box23640_12_gram0_run0_eq : (box23640_12_start.bind (run row23640Orientation.signs 32 0x94a7917597a494a797a4635294606420321094a797a494a797a440619460642094a797a49753615275324061946021306420321094a797a4615240612130321094a797a49753615275322130321094a797a45021946021602130321094a72165975343b2615260425371735185312160213064203210)) = box23640_12_gram0_run0 := by decide +kernel

private def box23640_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_12_gram0_run0.bind (run row23640Orientation.signs 27 0x94a7917597a494a797a4635294606420321094a797a494a797a440619460642094a797a49753615275324061946021306420321094a7))).map Grid.toRows)
private def box23640_12_gram0_run32 : Option (Grid 12) := box23640_12_gram0_run32Rows.map Grid.ofRows
private theorem box23640_12_gram0_run32_eq : (box23640_12_gram0_run0.bind (run row23640Orientation.signs 27 0x94a7917597a494a797a4635294606420321094a797a494a797a440619460642094a797a49753615275324061946021306420321094a7)) = box23640_12_gram0_run32 := by decide +kernel

private theorem box23640_12_gram0_run : box23640_12_start.bind (run row23640Orientation.signs 59 0x94a7917597a494a797a4635294606420321094a797a494a797a440619460642094a797a49753615275324061946021306420321094a797a4615240612130321094a797a49753615275322130321094a797a45021946021602130321094a72165975343b2615260425371735185312160213064203210) = box23640_12_gram0_run32 :=
  run_from_eq row23640Orientation.signs 32 27 0x94a7917597a494a797a4635294606420321094a797a494a797a440619460642094a797a49753615275324061946021306420321094a797a4615240612130321094a797a49753615275322130321094a797a45021946021602130321094a72165975343b2615260425371735185312160213064203210 box23640_12_gram0_run0_eq (box23640_12_gram0_run32_eq)

private def box23640_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23640Orientation.signs box23640_12_gram0_run32 0 0 3 4 (97793315353893) false).map Grid.toRows)
private def box23640_12_gram0_left : Option (Grid 12) := box23640_12_gram0_leftRows.map Grid.ofRows
private theorem box23640_12_gram0_left_eq : splitChild? row23640Orientation.signs box23640_12_gram0_run32 0 0 3 4 (97793315353893) false = box23640_12_gram0_left := by decide +kernel

private def box23640_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23640Orientation.signs box23640_12_gram0_run32 0 0 3 4 (97793315353893) true).map Grid.toRows)
private def box23640_12_gram0_right : Option (Grid 12) := box23640_12_gram0_rightRows.map Grid.ofRows
private theorem box23640_12_gram0_right_eq : splitChild? row23640Orientation.signs box23640_12_gram0_run32 0 0 3 4 (97793315353893) true = box23640_12_gram0_right := by decide +kernel

private def box23640_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_12_gram0_left.bind (run row23640Orientation.signs 21 0x94a797a494a797a494a797a494a797a494a797a494a797a494a797a494a797a494606420405154325431))).map Grid.toRows)
private def box23640_12_gram1_run0 : Option (Grid 12) := box23640_12_gram1_run0Rows.map Grid.ofRows
private theorem box23640_12_gram1_run0_eq : (box23640_12_gram0_left.bind (run row23640Orientation.signs 21 0x94a797a494a797a494a797a494a797a494a797a494a797a494a797a494a797a494606420405154325431)) = box23640_12_gram1_run0 := by decide +kernel

private theorem box23640_12_gram1_run : box23640_12_gram0_left.bind (run row23640Orientation.signs 21 0x94a797a494a797a494a797a494a797a494a797a494a797a494a797a494a797a494606420405154325431) = box23640_12_gram1_run0 :=
  box23640_12_gram1_run0_eq

private def box23640_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23640Orientation.signs box23640_12_gram1_run0 0 0 3 4 (65255417092283) false).map Grid.toRows)
private def box23640_12_gram1_left : Option (Grid 12) := box23640_12_gram1_leftRows.map Grid.ofRows
private theorem box23640_12_gram1_left_eq : splitChild? row23640Orientation.signs box23640_12_gram1_run0 0 0 3 4 (65255417092283) false = box23640_12_gram1_left := by decide +kernel

private def box23640_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23640Orientation.signs box23640_12_gram1_run0 0 0 3 4 (65255417092283) true).map Grid.toRows)
private def box23640_12_gram1_right : Option (Grid 12) := box23640_12_gram1_rightRows.map Grid.ofRows
private theorem box23640_12_gram1_right_eq : splitChild? row23640Orientation.signs box23640_12_gram1_run0 0 0 3 4 (65255417092283) true = box23640_12_gram1_right := by decide +kernel

private def box23640_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_12_gram1_left.bind (run row23640Orientation.signs 32 0x6251216061306397739597a4604276906490946094a7709697a47094764390436042649094606340642094a797a4904340519460642094a797a49043543240515431))).map Grid.toRows)
private def box23640_12_gram2_run0 : Option (Grid 12) := box23640_12_gram2_run0Rows.map Grid.ofRows
private theorem box23640_12_gram2_run0_eq : (box23640_12_gram1_left.bind (run row23640Orientation.signs 32 0x6251216061306397739597a4604276906490946094a7709697a47094764390436042649094606340642094a797a4904340519460642094a797a49043543240515431)) = box23640_12_gram2_run0 := by decide +kernel

private def box23640_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_12_gram2_run0.bind (run row23640Orientation.signs 1 0x6251))).map Grid.toRows)
private def box23640_12_gram2_run32 : Option (Grid 12) := box23640_12_gram2_run32Rows.map Grid.ofRows
private theorem box23640_12_gram2_run32_eq : (box23640_12_gram2_run0.bind (run row23640Orientation.signs 1 0x6251)) = box23640_12_gram2_run32 := by decide +kernel

private theorem box23640_12_gram2_run : box23640_12_gram1_left.bind (run row23640Orientation.signs 33 0x6251216061306397739597a4604276906490946094a7709697a47094764390436042649094606340642094a797a4904340519460642094a797a49043543240515431) = box23640_12_gram2_run32 :=
  run_from_eq row23640Orientation.signs 32 1 0x6251216061306397739597a4604276906490946094a7709697a47094764390436042649094606340642094a797a4904340519460642094a797a49043543240515431 box23640_12_gram2_run0_eq (box23640_12_gram2_run32_eq)

def box23640_12_gram2 : Tree 12 := .close 33 0x6251216061306397739597a4604276906490946094a7709697a47094764390436042649094606340642094a797a4904340519460642094a797a49043543240515431
private theorem box23640_12_gram2_checked : box23640_12_gram2.checkToFrom row23640Orientation.signs (fun _ => false) box23640_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box23640_12_gram2_run (by decide +kernel)

private def box23640_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_12_gram1_right.bind (run row23640Orientation.signs 21 0x954343626352649094a75497957697a4549376439043649094603240642094a797a49453904354324031))).map Grid.toRows)
private def box23640_12_gram3_run0 : Option (Grid 12) := box23640_12_gram3_run0Rows.map Grid.ofRows
private theorem box23640_12_gram3_run0_eq : (box23640_12_gram1_right.bind (run row23640Orientation.signs 21 0x954343626352649094a75497957697a4549376439043649094603240642094a797a49453904354324031)) = box23640_12_gram3_run0 := by decide +kernel

private theorem box23640_12_gram3_run : box23640_12_gram1_right.bind (run row23640Orientation.signs 21 0x954343626352649094a75497957697a4549376439043649094603240642094a797a49453904354324031) = box23640_12_gram3_run0 :=
  box23640_12_gram3_run0_eq

def box23640_12_gram3 : Tree 12 := .close 21 0x954343626352649094a75497957697a4549376439043649094603240642094a797a49453904354324031
private theorem box23640_12_gram3_checked : box23640_12_gram3.checkToFrom row23640Orientation.signs (fun _ => false) box23640_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box23640_12_gram3_run (by decide +kernel)

def box23640_12_gram1 : Tree 12 := .split 21 0x94a797a494a797a494a797a494a797a494a797a494a797a494a797a494a797a494606420405154325431 3 4 (65255417092283) box23640_12_gram2 box23640_12_gram3
private theorem box23640_12_gram1_checked : box23640_12_gram1.checkToFrom row23640Orientation.signs (fun _ => false) box23640_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box23640_12_gram1_run box23640_12_gram1_left_eq box23640_12_gram1_right_eq box23640_12_gram2_checked box23640_12_gram3_checked

private def box23640_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_12_gram0_right.bind (run row23640Orientation.signs 18 0x97a497539453954375329431543194a754874376917597a4736454936473764394318430))).map Grid.toRows)
private def box23640_12_gram4_run0 : Option (Grid 12) := box23640_12_gram4_run0Rows.map Grid.ofRows
private theorem box23640_12_gram4_run0_eq : (box23640_12_gram0_right.bind (run row23640Orientation.signs 18 0x97a497539453954375329431543194a754874376917597a4736454936473764394318430)) = box23640_12_gram4_run0 := by decide +kernel

private theorem box23640_12_gram4_run : box23640_12_gram0_right.bind (run row23640Orientation.signs 18 0x97a497539453954375329431543194a754874376917597a4736454936473764394318430) = box23640_12_gram4_run0 :=
  box23640_12_gram4_run0_eq

def box23640_12_gram4 : Tree 12 := .close 18 0x97a497539453954375329431543194a754874376917597a4736454936473764394318430
private theorem box23640_12_gram4_checked : box23640_12_gram4.checkToFrom row23640Orientation.signs (fun _ => false) box23640_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box23640_12_gram4_run (by decide +kernel)

def box23640_12_gram0 : Tree 12 := .split 59 0x94a7917597a494a797a4635294606420321094a797a494a797a440619460642094a797a49753615275324061946021306420321094a797a4615240612130321094a797a49753615275322130321094a797a45021946021602130321094a72165975343b2615260425371735185312160213064203210 3 4 (97793315353893) box23640_12_gram1 box23640_12_gram4
private theorem box23640_12_gram0_checked : box23640_12_gram0.checkToFrom row23640Orientation.signs (fun _ => false) box23640_12_start = true :=
  Tree.checkToFrom_split_eq box23640_12_gram0_run box23640_12_gram0_left_eq box23640_12_gram0_right_eq box23640_12_gram1_checked box23640_12_gram4_checked

def box23640_12 : CoherenceTree 12 := .box box23640_12_gram0

theorem box23640_12_checked : box23640_12.withAngles row23640Pattern row23640Orientation.signs row23640Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23640Pattern) (s := row23640Orientation.signs) (cuts := row23640Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23640_12_gram0)
    box23640_12_start_eq box23640_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
