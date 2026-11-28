module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29715 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29715_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29715Pattern row29715Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box29715_1_start : Option (Grid 12) := box29715_1_startRows.map Grid.ofRows
private theorem box29715_1_start_eq : (some (angleStart row29715Pattern row29715Cuts (204526754952379, 204896190859312))) = box29715_1_start := by decide +kernel

private def box29715_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_1_start.bind (run row29715Orientation.signs 12 0x21303210213032102130713085b6948673a550a4b891a470))).map Grid.toRows)
private def box29715_1_gram0_run0 : Option (Grid 12) := box29715_1_gram0_run0Rows.map Grid.ofRows
private theorem box29715_1_gram0_run0_eq : (box29715_1_start.bind (run row29715Orientation.signs 12 0x21303210213032102130713085b6948673a550a4b891a470)) = box29715_1_gram0_run0 := by decide +kernel

private theorem box29715_1_gram0_run : box29715_1_start.bind (run row29715Orientation.signs 12 0x21303210213032102130713085b6948673a550a4b891a470) = box29715_1_gram0_run0 :=
  box29715_1_gram0_run0_eq

private def box29715_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_1_gram0_run0 0 0 2 4 (-110066042488420) false).map Grid.toRows)
private def box29715_1_gram0_left : Option (Grid 12) := box29715_1_gram0_leftRows.map Grid.ofRows
private theorem box29715_1_gram0_left_eq : splitChild? row29715Orientation.signs box29715_1_gram0_run0 0 0 2 4 (-110066042488420) false = box29715_1_gram0_left := by decide +kernel

private def box29715_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_1_gram0_run0 0 0 2 4 (-110066042488420) true).map Grid.toRows)
private def box29715_1_gram0_right : Option (Grid 12) := box29715_1_gram0_rightRows.map Grid.ofRows
private theorem box29715_1_gram0_right_eq : splitChild? row29715Orientation.signs box29715_1_gram0_run0 0 0 2 4 (-110066042488420) true = box29715_1_gram0_right := by decide +kernel

private def box29715_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_1_gram0_left.bind (run row29715Orientation.signs 3 0xb26552842174))).map Grid.toRows)
private def box29715_1_gram1_run0 : Option (Grid 12) := box29715_1_gram1_run0Rows.map Grid.ofRows
private theorem box29715_1_gram1_run0_eq : (box29715_1_gram0_left.bind (run row29715Orientation.signs 3 0xb26552842174)) = box29715_1_gram1_run0 := by decide +kernel

private theorem box29715_1_gram1_run : box29715_1_gram0_left.bind (run row29715Orientation.signs 3 0xb26552842174) = box29715_1_gram1_run0 :=
  box29715_1_gram1_run0_eq

private def box29715_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_1_gram1_run0 0 0 1 2 (74841485712628) false).map Grid.toRows)
private def box29715_1_gram1_left : Option (Grid 12) := box29715_1_gram1_leftRows.map Grid.ofRows
private theorem box29715_1_gram1_left_eq : splitChild? row29715Orientation.signs box29715_1_gram1_run0 0 0 1 2 (74841485712628) false = box29715_1_gram1_left := by decide +kernel

private def box29715_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_1_gram1_run0 0 0 1 2 (74841485712628) true).map Grid.toRows)
private def box29715_1_gram1_right : Option (Grid 12) := box29715_1_gram1_rightRows.map Grid.ofRows
private theorem box29715_1_gram1_right_eq : splitChild? row29715Orientation.signs box29715_1_gram1_run0 0 0 1 2 (74841485712628) true = box29715_1_gram1_right := by decide +kernel

private def box29715_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_1_gram1_left.bind (run row29715Orientation.signs 32 0x75323281832153212130321052b6839673a532a5a275b2657352b29192816321532121306320321052b632a5a275b265b165a253619261526052b291928192302130321052b63275b265b29192812130321052b63275b265b2812130321052b63275b2659064b281213052b63275b26552b6b26552b6b2813210))).map Grid.toRows)
private def box29715_1_gram2_run0 : Option (Grid 12) := box29715_1_gram2_run0Rows.map Grid.ofRows
private theorem box29715_1_gram2_run0_eq : (box29715_1_gram1_left.bind (run row29715Orientation.signs 32 0x75323281832153212130321052b6839673a532a5a275b2657352b29192816321532121306320321052b632a5a275b265b165a253619261526052b291928192302130321052b63275b265b29192812130321052b63275b265b2812130321052b63275b2659064b281213052b63275b26552b6b26552b6b2813210)) = box29715_1_gram2_run0 := by decide +kernel

private def box29715_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_1_gram2_run0.bind (run row29715Orientation.signs 29 0x75323281832153212130321052b6839673a532a5a275b2657352b29192816321532121306320321052b632a5a275b265b165a253619261526052))).map Grid.toRows)
private def box29715_1_gram2_run32 : Option (Grid 12) := box29715_1_gram2_run32Rows.map Grid.ofRows
private theorem box29715_1_gram2_run32_eq : (box29715_1_gram2_run0.bind (run row29715Orientation.signs 29 0x75323281832153212130321052b6839673a532a5a275b2657352b29192816321532121306320321052b632a5a275b265b165a253619261526052)) = box29715_1_gram2_run32 := by decide +kernel

private theorem box29715_1_gram2_run : box29715_1_gram1_left.bind (run row29715Orientation.signs 61 0x75323281832153212130321052b6839673a532a5a275b2657352b29192816321532121306320321052b632a5a275b265b165a253619261526052b291928192302130321052b63275b265b29192812130321052b63275b265b2812130321052b63275b2659064b281213052b63275b26552b6b26552b6b2813210) = box29715_1_gram2_run32 :=
  run_from_eq row29715Orientation.signs 32 29 0x75323281832153212130321052b6839673a532a5a275b2657352b29192816321532121306320321052b632a5a275b265b165a253619261526052b291928192302130321052b63275b265b29192812130321052b63275b265b2812130321052b63275b2659064b281213052b63275b26552b6b26552b6b2813210 box29715_1_gram2_run0_eq (box29715_1_gram2_run32_eq)

def box29715_1_gram2 : Tree 12 := .close 61 0x75323281832153212130321052b6839673a532a5a275b2657352b29192816321532121306320321052b632a5a275b265b165a253619261526052b291928192302130321052b63275b265b29192812130321052b63275b265b2812130321052b63275b2659064b281213052b63275b26552b6b26552b6b2813210
private theorem box29715_1_gram2_checked : box29715_1_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box29715_1_gram2_run (by decide +kernel)

private def box29715_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_1_gram1_right.bind (run row29715Orientation.signs 7 0x8742873242518721832121303210))).map Grid.toRows)
private def box29715_1_gram3_run0 : Option (Grid 12) := box29715_1_gram3_run0Rows.map Grid.ofRows
private theorem box29715_1_gram3_run0_eq : (box29715_1_gram1_right.bind (run row29715Orientation.signs 7 0x8742873242518721832121303210)) = box29715_1_gram3_run0 := by decide +kernel

private theorem box29715_1_gram3_run : box29715_1_gram1_right.bind (run row29715Orientation.signs 7 0x8742873242518721832121303210) = box29715_1_gram3_run0 :=
  box29715_1_gram3_run0_eq

def box29715_1_gram3 : Tree 12 := .close 7 0x8742873242518721832121303210
private theorem box29715_1_gram3_checked : box29715_1_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_1_gram3_run (by decide +kernel)

def box29715_1_gram1 : Tree 12 := .split 3 0xb26552842174 1 2 (74841485712628) box29715_1_gram2 box29715_1_gram3
private theorem box29715_1_gram1_checked : box29715_1_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_1_gram1_run box29715_1_gram1_left_eq box29715_1_gram1_right_eq box29715_1_gram2_checked box29715_1_gram3_checked

private def box29715_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_1_gram0_right.bind (run row29715Orientation.signs 4 0x52b6b29692648742))).map Grid.toRows)
private def box29715_1_gram4_run0 : Option (Grid 12) := box29715_1_gram4_run0Rows.map Grid.ofRows
private theorem box29715_1_gram4_run0_eq : (box29715_1_gram0_right.bind (run row29715Orientation.signs 4 0x52b6b29692648742)) = box29715_1_gram4_run0 := by decide +kernel

private theorem box29715_1_gram4_run : box29715_1_gram0_right.bind (run row29715Orientation.signs 4 0x52b6b29692648742) = box29715_1_gram4_run0 :=
  box29715_1_gram4_run0_eq

private def box29715_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_1_gram4_run0 0 0 1 2 (82651442371114) false).map Grid.toRows)
private def box29715_1_gram4_left : Option (Grid 12) := box29715_1_gram4_leftRows.map Grid.ofRows
private theorem box29715_1_gram4_left_eq : splitChild? row29715Orientation.signs box29715_1_gram4_run0 0 0 1 2 (82651442371114) false = box29715_1_gram4_left := by decide +kernel

private def box29715_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_1_gram4_run0 0 0 1 2 (82651442371114) true).map Grid.toRows)
private def box29715_1_gram4_right : Option (Grid 12) := box29715_1_gram4_rightRows.map Grid.ofRows
private theorem box29715_1_gram4_right_eq : splitChild? row29715Orientation.signs box29715_1_gram4_run0 0 0 1 2 (82651442371114) true = box29715_1_gram4_right := by decide +kernel

private def box29715_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_1_gram4_left.bind (run row29715Orientation.signs 11 0x327552b6b265425152b6b26552b6b26552b6b2819281))).map Grid.toRows)
private def box29715_1_gram5_run0 : Option (Grid 12) := box29715_1_gram5_run0Rows.map Grid.ofRows
private theorem box29715_1_gram5_run0_eq : (box29715_1_gram4_left.bind (run row29715Orientation.signs 11 0x327552b6b265425152b6b26552b6b26552b6b2819281)) = box29715_1_gram5_run0 := by decide +kernel

private theorem box29715_1_gram5_run : box29715_1_gram4_left.bind (run row29715Orientation.signs 11 0x327552b6b265425152b6b26552b6b26552b6b2819281) = box29715_1_gram5_run0 :=
  box29715_1_gram5_run0_eq

private def box29715_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_1_gram5_run0 0 0 1 2 (49202486147500) false).map Grid.toRows)
private def box29715_1_gram5_left : Option (Grid 12) := box29715_1_gram5_leftRows.map Grid.ofRows
private theorem box29715_1_gram5_left_eq : splitChild? row29715Orientation.signs box29715_1_gram5_run0 0 0 1 2 (49202486147500) false = box29715_1_gram5_left := by decide +kernel

private def box29715_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_1_gram5_run0 0 0 1 2 (49202486147500) true).map Grid.toRows)
private def box29715_1_gram5_right : Option (Grid 12) := box29715_1_gram5_rightRows.map Grid.ofRows
private theorem box29715_1_gram5_right_eq : splitChild? row29715Orientation.signs box29715_1_gram5_run0 0 0 1 2 (49202486147500) true = box29715_1_gram5_right := by decide +kernel

private def box29715_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_1_gram5_left.bind (run row29715Orientation.signs 5 0x91626152924152419421))).map Grid.toRows)
private def box29715_1_gram6_run0 : Option (Grid 12) := box29715_1_gram6_run0Rows.map Grid.ofRows
private theorem box29715_1_gram6_run0_eq : (box29715_1_gram5_left.bind (run row29715Orientation.signs 5 0x91626152924152419421)) = box29715_1_gram6_run0 := by decide +kernel

private theorem box29715_1_gram6_run : box29715_1_gram5_left.bind (run row29715Orientation.signs 5 0x91626152924152419421) = box29715_1_gram6_run0 :=
  box29715_1_gram6_run0_eq

def box29715_1_gram6 : Tree 12 := .close 5 0x91626152924152419421
private theorem box29715_1_gram6_checked : box29715_1_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box29715_1_gram6_run (by decide +kernel)

private def box29715_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_1_gram5_right.bind (run row29715Orientation.signs 1 0x3120))).map Grid.toRows)
private def box29715_1_gram7_run0 : Option (Grid 12) := box29715_1_gram7_run0Rows.map Grid.ofRows
private theorem box29715_1_gram7_run0_eq : (box29715_1_gram5_right.bind (run row29715Orientation.signs 1 0x3120)) = box29715_1_gram7_run0 := by decide +kernel

private theorem box29715_1_gram7_run : box29715_1_gram5_right.bind (run row29715Orientation.signs 1 0x3120) = box29715_1_gram7_run0 :=
  box29715_1_gram7_run0_eq

def box29715_1_gram7 : Tree 12 := .close 1 0x3120
private theorem box29715_1_gram7_checked : box29715_1_gram7.checkToFrom row29715Orientation.signs (fun _ => false) box29715_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box29715_1_gram7_run (by decide +kernel)

def box29715_1_gram5 : Tree 12 := .split 11 0x327552b6b265425152b6b26552b6b26552b6b2819281 1 2 (49202486147500) box29715_1_gram6 box29715_1_gram7
private theorem box29715_1_gram5_checked : box29715_1_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box29715_1_gram5_run box29715_1_gram5_left_eq box29715_1_gram5_right_eq box29715_1_gram6_checked box29715_1_gram7_checked

private def box29715_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_1_gram4_right.bind (run row29715Orientation.signs 15 0x312021b9b265926492835283427373824382837283215321213052103210))).map Grid.toRows)
private def box29715_1_gram8_run0 : Option (Grid 12) := box29715_1_gram8_run0Rows.map Grid.ofRows
private theorem box29715_1_gram8_run0_eq : (box29715_1_gram4_right.bind (run row29715Orientation.signs 15 0x312021b9b265926492835283427373824382837283215321213052103210)) = box29715_1_gram8_run0 := by decide +kernel

private theorem box29715_1_gram8_run : box29715_1_gram4_right.bind (run row29715Orientation.signs 15 0x312021b9b265926492835283427373824382837283215321213052103210) = box29715_1_gram8_run0 :=
  box29715_1_gram8_run0_eq

def box29715_1_gram8 : Tree 12 := .close 15 0x312021b9b265926492835283427373824382837283215321213052103210
private theorem box29715_1_gram8_checked : box29715_1_gram8.checkToFrom row29715Orientation.signs (fun _ => false) box29715_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box29715_1_gram8_run (by decide +kernel)

def box29715_1_gram4 : Tree 12 := .split 4 0x52b6b29692648742 1 2 (82651442371114) box29715_1_gram5 box29715_1_gram8
private theorem box29715_1_gram4_checked : box29715_1_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_1_gram4_run box29715_1_gram4_left_eq box29715_1_gram4_right_eq box29715_1_gram5_checked box29715_1_gram8_checked

def box29715_1_gram0 : Tree 12 := .split 12 0x21303210213032102130713085b6948673a550a4b891a470 2 4 (-110066042488420) box29715_1_gram1 box29715_1_gram4
private theorem box29715_1_gram0_checked : box29715_1_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_1_start = true :=
  Tree.checkToFrom_split_eq box29715_1_gram0_run box29715_1_gram0_left_eq box29715_1_gram0_right_eq box29715_1_gram1_checked box29715_1_gram4_checked

def box29715_1 : CoherenceTree 12 := .box box29715_1_gram0

theorem box29715_1_checked : box29715_1.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box29715_1_gram0)
    box29715_1_start_eq box29715_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
