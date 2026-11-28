module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box18838_2_start : Option (Grid 12) := box18838_2_startRows.map Grid.ofRows
private theorem box18838_2_start_eq : (some (angleStart row18838Pattern row18838Cuts (204526754952379, 204896190859312))) = box18838_2_start := by decide +kernel

private def box18838_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_2_start.bind (run row18838Orientation.signs 17 0x21532130321021532130321021536152653221303210215321303210a38621533260))).map Grid.toRows)
private def box18838_2_gram0_run0 : Option (Grid 12) := box18838_2_gram0_run0Rows.map Grid.ofRows
private theorem box18838_2_gram0_run0_eq : (box18838_2_start.bind (run row18838Orientation.signs 17 0x21532130321021532130321021536152653221303210215321303210a38621533260)) = box18838_2_gram0_run0 := by decide +kernel

private theorem box18838_2_gram0_run : box18838_2_start.bind (run row18838Orientation.signs 17 0x21532130321021532130321021536152653221303210215321303210a38621533260) = box18838_2_gram0_run0 :=
  box18838_2_gram0_run0_eq

private def box18838_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_2_gram0_run0 0 0 8 9 (110324860391599) false).map Grid.toRows)
private def box18838_2_gram0_left : Option (Grid 12) := box18838_2_gram0_leftRows.map Grid.ofRows
private theorem box18838_2_gram0_left_eq : splitChild? row18838Orientation.signs box18838_2_gram0_run0 0 0 8 9 (110324860391599) false = box18838_2_gram0_left := by decide +kernel

private def box18838_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_2_gram0_run0 0 0 8 9 (110324860391599) true).map Grid.toRows)
private def box18838_2_gram0_right : Option (Grid 12) := box18838_2_gram0_rightRows.map Grid.ofRows
private theorem box18838_2_gram0_right_eq : splitChild? row18838Orientation.signs box18838_2_gram0_run0 0 0 8 9 (110324860391599) true = box18838_2_gram0_right := by decide +kernel

private def box18838_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_2_gram0_left.bind (run row18838Orientation.signs 12 0x653261323210a36521536532213032106498215321303210))).map Grid.toRows)
private def box18838_2_gram1_run0 : Option (Grid 12) := box18838_2_gram1_run0Rows.map Grid.ofRows
private theorem box18838_2_gram1_run0_eq : (box18838_2_gram0_left.bind (run row18838Orientation.signs 12 0x653261323210a36521536532213032106498215321303210)) = box18838_2_gram1_run0 := by decide +kernel

private theorem box18838_2_gram1_run : box18838_2_gram0_left.bind (run row18838Orientation.signs 12 0x653261323210a36521536532213032106498215321303210) = box18838_2_gram1_run0 :=
  box18838_2_gram1_run0_eq

private def box18838_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_2_gram1_run0 0 0 7 8 (112690954108126) false).map Grid.toRows)
private def box18838_2_gram1_left : Option (Grid 12) := box18838_2_gram1_leftRows.map Grid.ofRows
private theorem box18838_2_gram1_left_eq : splitChild? row18838Orientation.signs box18838_2_gram1_run0 0 0 7 8 (112690954108126) false = box18838_2_gram1_left := by decide +kernel

private def box18838_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_2_gram1_run0 0 0 7 8 (112690954108126) true).map Grid.toRows)
private def box18838_2_gram1_right : Option (Grid 12) := box18838_2_gram1_rightRows.map Grid.ofRows
private theorem box18838_2_gram1_right_eq : splitChild? row18838Orientation.signs box18838_2_gram1_run0 0 0 7 8 (112690954108126) true = box18838_2_gram1_right := by decide +kernel

private def box18838_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_2_gram1_left.bind (run row18838Orientation.signs 13 0xa631632121303210a3b72163a7617631b387a165618481748173))).map Grid.toRows)
private def box18838_2_gram2_run0 : Option (Grid 12) := box18838_2_gram2_run0Rows.map Grid.ofRows
private theorem box18838_2_gram2_run0_eq : (box18838_2_gram1_left.bind (run row18838Orientation.signs 13 0xa631632121303210a3b72163a7617631b387a165618481748173)) = box18838_2_gram2_run0 := by decide +kernel

private theorem box18838_2_gram2_run : box18838_2_gram1_left.bind (run row18838Orientation.signs 13 0xa631632121303210a3b72163a7617631b387a165618481748173) = box18838_2_gram2_run0 :=
  box18838_2_gram2_run0_eq

def box18838_2_gram2 : Tree 12 := .close 13 0xa631632121303210a3b72163a7617631b387a165618481748173
private theorem box18838_2_gram2_checked : box18838_2_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box18838_2_gram2_run (by decide +kernel)

private def box18838_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_2_gram1_right.bind (run row18838Orientation.signs 5 0xb563b6a8768461848174))).map Grid.toRows)
private def box18838_2_gram3_run0 : Option (Grid 12) := box18838_2_gram3_run0Rows.map Grid.ofRows
private theorem box18838_2_gram3_run0_eq : (box18838_2_gram1_right.bind (run row18838Orientation.signs 5 0xb563b6a8768461848174)) = box18838_2_gram3_run0 := by decide +kernel

private theorem box18838_2_gram3_run : box18838_2_gram1_right.bind (run row18838Orientation.signs 5 0xb563b6a8768461848174) = box18838_2_gram3_run0 :=
  box18838_2_gram3_run0_eq

private def box18838_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_2_gram3_run0 0 0 8 9 (63039195157742) false).map Grid.toRows)
private def box18838_2_gram3_left : Option (Grid 12) := box18838_2_gram3_leftRows.map Grid.ofRows
private theorem box18838_2_gram3_left_eq : splitChild? row18838Orientation.signs box18838_2_gram3_run0 0 0 8 9 (63039195157742) false = box18838_2_gram3_left := by decide +kernel

private def box18838_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_2_gram3_run0 0 0 8 9 (63039195157742) true).map Grid.toRows)
private def box18838_2_gram3_right : Option (Grid 12) := box18838_2_gram3_rightRows.map Grid.ofRows
private theorem box18838_2_gram3_right_eq : splitChild? row18838Orientation.signs box18838_2_gram3_run0 0 0 8 9 (63039195157742) true = box18838_2_gram3_right := by decide +kernel

private def box18838_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_2_gram3_left.bind (run row18838Orientation.signs 27 0x83b7b3a7b3a5b365b574a78354717561b6a87698a8b7a3b775a6b365617498648764a76175baa79876986498a176a165617498646498))).map Grid.toRows)
private def box18838_2_gram4_run0 : Option (Grid 12) := box18838_2_gram4_run0Rows.map Grid.ofRows
private theorem box18838_2_gram4_run0_eq : (box18838_2_gram3_left.bind (run row18838Orientation.signs 27 0x83b7b3a7b3a5b365b574a78354717561b6a87698a8b7a3b775a6b365617498648764a76175baa79876986498a176a165617498646498)) = box18838_2_gram4_run0 := by decide +kernel

private theorem box18838_2_gram4_run : box18838_2_gram3_left.bind (run row18838Orientation.signs 27 0x83b7b3a7b3a5b365b574a78354717561b6a87698a8b7a3b775a6b365617498648764a76175baa79876986498a176a165617498646498) = box18838_2_gram4_run0 :=
  box18838_2_gram4_run0_eq

def box18838_2_gram4 : Tree 12 := .close 27 0x83b7b3a7b3a5b365b574a78354717561b6a87698a8b7a3b775a6b365617498648764a76175baa79876986498a176a165617498646498
private theorem box18838_2_gram4_checked : box18838_2_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box18838_2_gram4_run (by decide +kernel)

private def box18838_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_2_gram3_right.bind (run row18838Orientation.signs 32 0x83b7b3a7b3a5b365a36565a3a783876376536532a8b7a3b775a653a6b365a36576a3a7838763a6537653b6a8a8b7a3b775a6b36576a3a783b56375bab6a8a8b7a3b7b365b6a8a798a897))).map Grid.toRows)
private def box18838_2_gram5_run0 : Option (Grid 12) := box18838_2_gram5_run0Rows.map Grid.ofRows
private theorem box18838_2_gram5_run0_eq : (box18838_2_gram3_right.bind (run row18838Orientation.signs 32 0x83b7b3a7b3a5b365a36565a3a783876376536532a8b7a3b775a653a6b365a36576a3a7838763a6537653b6a8a8b7a3b775a6b36576a3a783b56375bab6a8a8b7a3b7b365b6a8a798a897)) = box18838_2_gram5_run0 := by decide +kernel

private def box18838_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_2_gram5_run0.bind (run row18838Orientation.signs 5 0x83b7b3a7b3a5b365a365))).map Grid.toRows)
private def box18838_2_gram5_run32 : Option (Grid 12) := box18838_2_gram5_run32Rows.map Grid.ofRows
private theorem box18838_2_gram5_run32_eq : (box18838_2_gram5_run0.bind (run row18838Orientation.signs 5 0x83b7b3a7b3a5b365a365)) = box18838_2_gram5_run32 := by decide +kernel

private theorem box18838_2_gram5_run : box18838_2_gram3_right.bind (run row18838Orientation.signs 37 0x83b7b3a7b3a5b365a36565a3a783876376536532a8b7a3b775a653a6b365a36576a3a7838763a6537653b6a8a8b7a3b775a6b36576a3a783b56375bab6a8a8b7a3b7b365b6a8a798a897) = box18838_2_gram5_run32 :=
  run_from_eq row18838Orientation.signs 32 5 0x83b7b3a7b3a5b365a36565a3a783876376536532a8b7a3b775a653a6b365a36576a3a7838763a6537653b6a8a8b7a3b775a6b36576a3a783b56375bab6a8a8b7a3b7b365b6a8a798a897 box18838_2_gram5_run0_eq (box18838_2_gram5_run32_eq)

def box18838_2_gram5 : Tree 12 := .close 37 0x83b7b3a7b3a5b365a36565a3a783876376536532a8b7a3b775a653a6b365a36576a3a7838763a6537653b6a8a8b7a3b775a6b36576a3a783b56375bab6a8a8b7a3b7b365b6a8a798a897
private theorem box18838_2_gram5_checked : box18838_2_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box18838_2_gram5_run (by decide +kernel)

def box18838_2_gram3 : Tree 12 := .split 5 0xb563b6a8768461848174 8 9 (63039195157742) box18838_2_gram4 box18838_2_gram5
private theorem box18838_2_gram3_checked : box18838_2_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_2_gram3_run box18838_2_gram3_left_eq box18838_2_gram3_right_eq box18838_2_gram4_checked box18838_2_gram5_checked

def box18838_2_gram1 : Tree 12 := .split 12 0x653261323210a36521536532213032106498215321303210 7 8 (112690954108126) box18838_2_gram2 box18838_2_gram3
private theorem box18838_2_gram1_checked : box18838_2_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_2_gram1_run box18838_2_gram1_left_eq box18838_2_gram1_right_eq box18838_2_gram2_checked box18838_2_gram3_checked

private def box18838_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_2_gram0_right.bind (run row18838Orientation.signs 18 0x91a8a197819671946194918498748741a798a89681968194619491848163613221303210))).map Grid.toRows)
private def box18838_2_gram6_run0 : Option (Grid 12) := box18838_2_gram6_run0Rows.map Grid.ofRows
private theorem box18838_2_gram6_run0_eq : (box18838_2_gram0_right.bind (run row18838Orientation.signs 18 0x91a8a197819671946194918498748741a798a89681968194619491848163613221303210)) = box18838_2_gram6_run0 := by decide +kernel

private theorem box18838_2_gram6_run : box18838_2_gram0_right.bind (run row18838Orientation.signs 18 0x91a8a197819671946194918498748741a798a89681968194619491848163613221303210) = box18838_2_gram6_run0 :=
  box18838_2_gram6_run0_eq

def box18838_2_gram6 : Tree 12 := .close 18 0x91a8a197819671946194918498748741a798a89681968194619491848163613221303210
private theorem box18838_2_gram6_checked : box18838_2_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_2_gram6_run (by decide +kernel)

def box18838_2_gram0 : Tree 12 := .split 17 0x21532130321021532130321021536152653221303210215321303210a38621533260 8 9 (110324860391599) box18838_2_gram1 box18838_2_gram6
private theorem box18838_2_gram0_checked : box18838_2_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_2_start = true :=
  Tree.checkToFrom_split_eq box18838_2_gram0_run box18838_2_gram0_left_eq box18838_2_gram0_right_eq box18838_2_gram1_checked box18838_2_gram6_checked

def box18838_2 : CoherenceTree 12 := .box box18838_2_gram0

theorem box18838_2_checked : box18838_2.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box18838_2_gram0)
    box18838_2_start_eq box18838_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
