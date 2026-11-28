module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box18838_4_start : Option (Grid 12) := box18838_4_startRows.map Grid.ofRows
private theorem box18838_4_start_eq : (some (angleStart row18838Pattern row18838Cuts (205265626766245, 205635062673177))) = box18838_4_start := by decide +kernel

private def box18838_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_start.bind (run row18838Orientation.signs 23 0x21532130321021532130321021532130321021536152653221303210215321303210a38621537531326021303210))).map Grid.toRows)
private def box18838_4_gram0_run0 : Option (Grid 12) := box18838_4_gram0_run0Rows.map Grid.ofRows
private theorem box18838_4_gram0_run0_eq : (box18838_4_start.bind (run row18838Orientation.signs 23 0x21532130321021532130321021532130321021536152653221303210215321303210a38621537531326021303210)) = box18838_4_gram0_run0 := by decide +kernel

private theorem box18838_4_gram0_run : box18838_4_start.bind (run row18838Orientation.signs 23 0x21532130321021532130321021532130321021536152653221303210215321303210a38621537531326021303210) = box18838_4_gram0_run0 :=
  box18838_4_gram0_run0_eq

private def box18838_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_4_gram0_run0 0 0 8 9 (111770001300543) false).map Grid.toRows)
private def box18838_4_gram0_left : Option (Grid 12) := box18838_4_gram0_leftRows.map Grid.ofRows
private theorem box18838_4_gram0_left_eq : splitChild? row18838Orientation.signs box18838_4_gram0_run0 0 0 8 9 (111770001300543) false = box18838_4_gram0_left := by decide +kernel

private def box18838_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_4_gram0_run0 0 0 8 9 (111770001300543) true).map Grid.toRows)
private def box18838_4_gram0_right : Option (Grid 12) := box18838_4_gram0_rightRows.map Grid.ofRows
private theorem box18838_4_gram0_right_eq : splitChild? row18838Orientation.signs box18838_4_gram0_run0 0 0 8 9 (111770001300543) true = box18838_4_gram0_right := by decide +kernel

private def box18838_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram0_left.bind (run row18838Orientation.signs 4 0x6498a36565326132))).map Grid.toRows)
private def box18838_4_gram1_run0 : Option (Grid 12) := box18838_4_gram1_run0Rows.map Grid.ofRows
private theorem box18838_4_gram1_run0_eq : (box18838_4_gram0_left.bind (run row18838Orientation.signs 4 0x6498a36565326132)) = box18838_4_gram1_run0 := by decide +kernel

private theorem box18838_4_gram1_run : box18838_4_gram0_left.bind (run row18838Orientation.signs 4 0x6498a36565326132) = box18838_4_gram1_run0 :=
  box18838_4_gram1_run0_eq

private def box18838_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_4_gram1_run0 0 0 7 8 (114066519206825) false).map Grid.toRows)
private def box18838_4_gram1_left : Option (Grid 12) := box18838_4_gram1_leftRows.map Grid.ofRows
private theorem box18838_4_gram1_left_eq : splitChild? row18838Orientation.signs box18838_4_gram1_run0 0 0 7 8 (114066519206825) false = box18838_4_gram1_left := by decide +kernel

private def box18838_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_4_gram1_run0 0 0 7 8 (114066519206825) true).map Grid.toRows)
private def box18838_4_gram1_right : Option (Grid 12) := box18838_4_gram1_rightRows.map Grid.ofRows
private theorem box18838_4_gram1_right_eq : splitChild? row18838Orientation.signs box18838_4_gram1_run0 0 0 7 8 (114066519206825) true = box18838_4_gram1_right := by decide +kernel

private def box18838_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram1_left.bind (run row18838Orientation.signs 1 0x8173))).map Grid.toRows)
private def box18838_4_gram2_run0 : Option (Grid 12) := box18838_4_gram2_run0Rows.map Grid.ofRows
private theorem box18838_4_gram2_run0_eq : (box18838_4_gram1_left.bind (run row18838Orientation.signs 1 0x8173)) = box18838_4_gram2_run0 := by decide +kernel

private theorem box18838_4_gram2_run : box18838_4_gram1_left.bind (run row18838Orientation.signs 1 0x8173) = box18838_4_gram2_run0 :=
  box18838_4_gram2_run0_eq

private def box18838_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_4_gram2_run0 0 0 8 9 (64837470614226) false).map Grid.toRows)
private def box18838_4_gram2_left : Option (Grid 12) := box18838_4_gram2_leftRows.map Grid.ofRows
private theorem box18838_4_gram2_left_eq : splitChild? row18838Orientation.signs box18838_4_gram2_run0 0 0 8 9 (64837470614226) false = box18838_4_gram2_left := by decide +kernel

private def box18838_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_4_gram2_run0 0 0 8 9 (64837470614226) true).map Grid.toRows)
private def box18838_4_gram2_right : Option (Grid 12) := box18838_4_gram2_rightRows.map Grid.ofRows
private theorem box18838_4_gram2_right_eq : splitChild? row18838Orientation.signs box18838_4_gram2_run0 0 0 8 9 (64837470614226) true = box18838_4_gram2_right := by decide +kernel

private def box18838_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram2_left.bind (run row18838Orientation.signs 23 0xa176a165618481748764816476918194618491647653653261322130321064989184986421636498618498646498))).map Grid.toRows)
private def box18838_4_gram3_run0 : Option (Grid 12) := box18838_4_gram3_run0Rows.map Grid.ofRows
private theorem box18838_4_gram3_run0_eq : (box18838_4_gram2_left.bind (run row18838Orientation.signs 23 0xa176a165618481748764816476918194618491647653653261322130321064989184986421636498618498646498)) = box18838_4_gram3_run0 := by decide +kernel

private theorem box18838_4_gram3_run : box18838_4_gram2_left.bind (run row18838Orientation.signs 23 0xa176a165618481748764816476918194618491647653653261322130321064989184986421636498618498646498) = box18838_4_gram3_run0 :=
  box18838_4_gram3_run0_eq

def box18838_4_gram3 : Tree 12 := .close 23 0xa176a165618481748764816476918194618491647653653261322130321064989184986421636498618498646498
private theorem box18838_4_gram3_checked : box18838_4_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box18838_4_gram3_run (by decide +kernel)

private def box18838_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram2_right.bind (run row18838Orientation.signs 1 0x6498))).map Grid.toRows)
private def box18838_4_gram4_run0 : Option (Grid 12) := box18838_4_gram4_run0Rows.map Grid.ofRows
private theorem box18838_4_gram4_run0_eq : (box18838_4_gram2_right.bind (run row18838Orientation.signs 1 0x6498)) = box18838_4_gram4_run0 := by decide +kernel

private theorem box18838_4_gram4_run : box18838_4_gram2_right.bind (run row18838Orientation.signs 1 0x6498) = box18838_4_gram4_run0 :=
  box18838_4_gram4_run0_eq

private def box18838_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_4_gram4_run0 0 0 7 8 (68282247473649) false).map Grid.toRows)
private def box18838_4_gram4_left : Option (Grid 12) := box18838_4_gram4_leftRows.map Grid.ofRows
private theorem box18838_4_gram4_left_eq : splitChild? row18838Orientation.signs box18838_4_gram4_run0 0 0 7 8 (68282247473649) false = box18838_4_gram4_left := by decide +kernel

private def box18838_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_4_gram4_run0 0 0 7 8 (68282247473649) true).map Grid.toRows)
private def box18838_4_gram4_right : Option (Grid 12) := box18838_4_gram4_rightRows.map Grid.ofRows
private theorem box18838_4_gram4_right_eq : splitChild? row18838Orientation.signs box18838_4_gram4_run0 0 0 7 8 (68282247473649) true = box18838_4_gram4_right := by decide +kernel

private def box18838_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram4_left.bind (run row18838Orientation.signs 2 0x81748173))).map Grid.toRows)
private def box18838_4_gram5_run0 : Option (Grid 12) := box18838_4_gram5_run0Rows.map Grid.ofRows
private theorem box18838_4_gram5_run0_eq : (box18838_4_gram4_left.bind (run row18838Orientation.signs 2 0x81748173)) = box18838_4_gram5_run0 := by decide +kernel

private theorem box18838_4_gram5_run : box18838_4_gram4_left.bind (run row18838Orientation.signs 2 0x81748173) = box18838_4_gram5_run0 :=
  box18838_4_gram5_run0_eq

def box18838_4_gram5 : Tree 12 := .close 2 0x81748173
private theorem box18838_4_gram5_checked : box18838_4_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box18838_4_gram5_run (by decide +kernel)

private def box18838_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram4_right.bind (run row18838Orientation.signs 17 0x216565a32163653261323261632121303210a3b72163a761b387a165768461848174))).map Grid.toRows)
private def box18838_4_gram6_run0 : Option (Grid 12) := box18838_4_gram6_run0Rows.map Grid.ofRows
private theorem box18838_4_gram6_run0_eq : (box18838_4_gram4_right.bind (run row18838Orientation.signs 17 0x216565a32163653261323261632121303210a3b72163a761b387a165768461848174)) = box18838_4_gram6_run0 := by decide +kernel

private theorem box18838_4_gram6_run : box18838_4_gram4_right.bind (run row18838Orientation.signs 17 0x216565a32163653261323261632121303210a3b72163a761b387a165768461848174) = box18838_4_gram6_run0 :=
  box18838_4_gram6_run0_eq

def box18838_4_gram6 : Tree 12 := .close 17 0x216565a32163653261323261632121303210a3b72163a761b387a165768461848174
private theorem box18838_4_gram6_checked : box18838_4_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box18838_4_gram6_run (by decide +kernel)

def box18838_4_gram4 : Tree 12 := .split 1 0x6498 7 8 (68282247473649) box18838_4_gram5 box18838_4_gram6
private theorem box18838_4_gram4_checked : box18838_4_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box18838_4_gram4_run box18838_4_gram4_left_eq box18838_4_gram4_right_eq box18838_4_gram5_checked box18838_4_gram6_checked

def box18838_4_gram2 : Tree 12 := .split 1 0x8173 8 9 (64837470614226) box18838_4_gram3 box18838_4_gram4
private theorem box18838_4_gram2_checked : box18838_4_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box18838_4_gram2_run box18838_4_gram2_left_eq box18838_4_gram2_right_eq box18838_4_gram3_checked box18838_4_gram4_checked

private def box18838_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram1_right.bind (run row18838Orientation.signs 1 0x6184))).map Grid.toRows)
private def box18838_4_gram7_run0 : Option (Grid 12) := box18838_4_gram7_run0Rows.map Grid.ofRows
private theorem box18838_4_gram7_run0_eq : (box18838_4_gram1_right.bind (run row18838Orientation.signs 1 0x6184)) = box18838_4_gram7_run0 := by decide +kernel

private theorem box18838_4_gram7_run : box18838_4_gram1_right.bind (run row18838Orientation.signs 1 0x6184) = box18838_4_gram7_run0 :=
  box18838_4_gram7_run0_eq

private def box18838_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_4_gram7_run0 0 0 8 9 (64837470614226) false).map Grid.toRows)
private def box18838_4_gram7_left : Option (Grid 12) := box18838_4_gram7_leftRows.map Grid.ofRows
private theorem box18838_4_gram7_left_eq : splitChild? row18838Orientation.signs box18838_4_gram7_run0 0 0 8 9 (64837470614226) false = box18838_4_gram7_left := by decide +kernel

private def box18838_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_4_gram7_run0 0 0 8 9 (64837470614226) true).map Grid.toRows)
private def box18838_4_gram7_right : Option (Grid 12) := box18838_4_gram7_rightRows.map Grid.ofRows
private theorem box18838_4_gram7_right_eq : splitChild? row18838Orientation.signs box18838_4_gram7_run0 0 0 8 9 (64837470614226) true = box18838_4_gram7_right := by decide +kernel

private def box18838_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram7_left.bind (run row18838Orientation.signs 32 0xa23121303210a3b7b38721a6a176b365a165b67461748764a783b563a2637653a253653221303210b6a876986498a8b7a3b7b38775a6b36598648764b563a2632163a761321075bab6a876986498a8b7a165617498648764b563b6a8a79876986498986487646498))).map Grid.toRows)
private def box18838_4_gram8_run0 : Option (Grid 12) := box18838_4_gram8_run0Rows.map Grid.ofRows
private theorem box18838_4_gram8_run0_eq : (box18838_4_gram7_left.bind (run row18838Orientation.signs 32 0xa23121303210a3b7b38721a6a176b365a165b67461748764a783b563a2637653a253653221303210b6a876986498a8b7a3b7b38775a6b36598648764b563a2632163a761321075bab6a876986498a8b7a165617498648764b563b6a8a79876986498986487646498)) = box18838_4_gram8_run0 := by decide +kernel

private def box18838_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram8_run0.bind (run row18838Orientation.signs 20 0xa23121303210a3b7b38721a6a176b365a165b67461748764a783b563a2637653a253653221303210))).map Grid.toRows)
private def box18838_4_gram8_run32 : Option (Grid 12) := box18838_4_gram8_run32Rows.map Grid.ofRows
private theorem box18838_4_gram8_run32_eq : (box18838_4_gram8_run0.bind (run row18838Orientation.signs 20 0xa23121303210a3b7b38721a6a176b365a165b67461748764a783b563a2637653a253653221303210)) = box18838_4_gram8_run32 := by decide +kernel

private theorem box18838_4_gram8_run : box18838_4_gram7_left.bind (run row18838Orientation.signs 52 0xa23121303210a3b7b38721a6a176b365a165b67461748764a783b563a2637653a253653221303210b6a876986498a8b7a3b7b38775a6b36598648764b563a2632163a761321075bab6a876986498a8b7a165617498648764b563b6a8a79876986498986487646498) = box18838_4_gram8_run32 :=
  run_from_eq row18838Orientation.signs 32 20 0xa23121303210a3b7b38721a6a176b365a165b67461748764a783b563a2637653a253653221303210b6a876986498a8b7a3b7b38775a6b36598648764b563a2632163a761321075bab6a876986498a8b7a165617498648764b563b6a8a79876986498986487646498 box18838_4_gram8_run0_eq (box18838_4_gram8_run32_eq)

def box18838_4_gram8 : Tree 12 := .close 52 0xa23121303210a3b7b38721a6a176b365a165b67461748764a783b563a2637653a253653221303210b6a876986498a8b7a3b7b38775a6b36598648764b563a2632163a761321075bab6a876986498a8b7a165617498648764b563b6a8a79876986498986487646498
private theorem box18838_4_gram8_checked : box18838_4_gram8.checkToFrom row18838Orientation.signs (fun _ => false) box18838_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box18838_4_gram8_run (by decide +kernel)

private def box18838_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram7_right.bind (run row18838Orientation.signs 6 0xa3b7b365b563b6a8a8b7a798))).map Grid.toRows)
private def box18838_4_gram9_run0 : Option (Grid 12) := box18838_4_gram9_run0Rows.map Grid.ofRows
private theorem box18838_4_gram9_run0_eq : (box18838_4_gram7_right.bind (run row18838Orientation.signs 6 0xa3b7b365b563b6a8a8b7a798)) = box18838_4_gram9_run0 := by decide +kernel

private theorem box18838_4_gram9_run : box18838_4_gram7_right.bind (run row18838Orientation.signs 6 0xa3b7b365b563b6a8a8b7a798) = box18838_4_gram9_run0 :=
  box18838_4_gram9_run0_eq

private def box18838_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_4_gram9_run0 0 0 7 8 (159850790940001) false).map Grid.toRows)
private def box18838_4_gram9_left : Option (Grid 12) := box18838_4_gram9_leftRows.map Grid.ofRows
private theorem box18838_4_gram9_left_eq : splitChild? row18838Orientation.signs box18838_4_gram9_run0 0 0 7 8 (159850790940001) false = box18838_4_gram9_left := by decide +kernel

private def box18838_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_4_gram9_run0 0 0 7 8 (159850790940001) true).map Grid.toRows)
private def box18838_4_gram9_right : Option (Grid 12) := box18838_4_gram9_rightRows.map Grid.ofRows
private theorem box18838_4_gram9_right_eq : splitChild? row18838Orientation.signs box18838_4_gram9_run0 0 0 7 8 (159850790940001) true = box18838_4_gram9_right := by decide +kernel

private def box18838_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram9_left.bind (run row18838Orientation.signs 8 0x63b8b6a8b3a8a8b7a3b7b387a783a873))).map Grid.toRows)
private def box18838_4_gram10_run0 : Option (Grid 12) := box18838_4_gram10_run0Rows.map Grid.ofRows
private theorem box18838_4_gram10_run0_eq : (box18838_4_gram9_left.bind (run row18838Orientation.signs 8 0x63b8b6a8b3a8a8b7a3b7b387a783a873)) = box18838_4_gram10_run0 := by decide +kernel

private theorem box18838_4_gram10_run : box18838_4_gram9_left.bind (run row18838Orientation.signs 8 0x63b8b6a8b3a8a8b7a3b7b387a783a873) = box18838_4_gram10_run0 :=
  box18838_4_gram10_run0_eq

def box18838_4_gram10 : Tree 12 := .close 8 0x63b8b6a8b3a8a8b7a3b7b387a783a873
private theorem box18838_4_gram10_checked : box18838_4_gram10.checkToFrom row18838Orientation.signs (fun _ => false) box18838_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box18838_4_gram10_run (by decide +kernel)

private def box18838_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram9_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_4_gram11_run0 : Option (Grid 12) := box18838_4_gram11_run0Rows.map Grid.ofRows
private theorem box18838_4_gram11_run0_eq : (box18838_4_gram9_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_4_gram11_run0 := by decide +kernel

private theorem box18838_4_gram11_run : box18838_4_gram9_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_4_gram11_run0 :=
  box18838_4_gram11_run0_eq

def box18838_4_gram11 : Tree 12 := .close 1 0x9087
private theorem box18838_4_gram11_checked : box18838_4_gram11.checkToFrom row18838Orientation.signs (fun _ => false) box18838_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box18838_4_gram11_run (by decide +kernel)

def box18838_4_gram9 : Tree 12 := .split 6 0xa3b7b365b563b6a8a8b7a798 7 8 (159850790940001) box18838_4_gram10 box18838_4_gram11
private theorem box18838_4_gram9_checked : box18838_4_gram9.checkToFrom row18838Orientation.signs (fun _ => false) box18838_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box18838_4_gram9_run box18838_4_gram9_left_eq box18838_4_gram9_right_eq box18838_4_gram10_checked box18838_4_gram11_checked

def box18838_4_gram7 : Tree 12 := .split 1 0x6184 8 9 (64837470614226) box18838_4_gram8 box18838_4_gram9
private theorem box18838_4_gram7_checked : box18838_4_gram7.checkToFrom row18838Orientation.signs (fun _ => false) box18838_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_4_gram7_run box18838_4_gram7_left_eq box18838_4_gram7_right_eq box18838_4_gram8_checked box18838_4_gram9_checked

def box18838_4_gram1 : Tree 12 := .split 4 0x6498a36565326132 7 8 (114066519206825) box18838_4_gram2 box18838_4_gram7
private theorem box18838_4_gram1_checked : box18838_4_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_4_gram1_run box18838_4_gram1_left_eq box18838_4_gram1_right_eq box18838_4_gram2_checked box18838_4_gram7_checked

private def box18838_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram0_right.bind (run row18838Orientation.signs 32 0x61a561747183a673a7636453653254a187917691549143818741321081a991a8a1978196a365a165619491849874a1837653215365326132874121303210a798a397a89681969386a365819461949184816321536532613221303210))).map Grid.toRows)
private def box18838_4_gram12_run0 : Option (Grid 12) := box18838_4_gram12_run0Rows.map Grid.ofRows
private theorem box18838_4_gram12_run0_eq : (box18838_4_gram0_right.bind (run row18838Orientation.signs 32 0x61a561747183a673a7636453653254a187917691549143818741321081a991a8a1978196a365a165619491849874a1837653215365326132874121303210a798a397a89681969386a365819461949184816321536532613221303210)) = box18838_4_gram12_run0 := by decide +kernel

private def box18838_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_4_gram12_run0.bind (run row18838Orientation.signs 14 0x61a561747183a673a7636453653254a1879176915491438187413210))).map Grid.toRows)
private def box18838_4_gram12_run32 : Option (Grid 12) := box18838_4_gram12_run32Rows.map Grid.ofRows
private theorem box18838_4_gram12_run32_eq : (box18838_4_gram12_run0.bind (run row18838Orientation.signs 14 0x61a561747183a673a7636453653254a1879176915491438187413210)) = box18838_4_gram12_run32 := by decide +kernel

private theorem box18838_4_gram12_run : box18838_4_gram0_right.bind (run row18838Orientation.signs 46 0x61a561747183a673a7636453653254a187917691549143818741321081a991a8a1978196a365a165619491849874a1837653215365326132874121303210a798a397a89681969386a365819461949184816321536532613221303210) = box18838_4_gram12_run32 :=
  run_from_eq row18838Orientation.signs 32 14 0x61a561747183a673a7636453653254a187917691549143818741321081a991a8a1978196a365a165619491849874a1837653215365326132874121303210a798a397a89681969386a365819461949184816321536532613221303210 box18838_4_gram12_run0_eq (box18838_4_gram12_run32_eq)

def box18838_4_gram12 : Tree 12 := .close 46 0x61a561747183a673a7636453653254a187917691549143818741321081a991a8a1978196a365a165619491849874a1837653215365326132874121303210a798a397a89681969386a365819461949184816321536532613221303210
private theorem box18838_4_gram12_checked : box18838_4_gram12.checkToFrom row18838Orientation.signs (fun _ => false) box18838_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_4_gram12_run (by decide +kernel)

def box18838_4_gram0 : Tree 12 := .split 23 0x21532130321021532130321021532130321021536152653221303210215321303210a38621537531326021303210 8 9 (111770001300543) box18838_4_gram1 box18838_4_gram12
private theorem box18838_4_gram0_checked : box18838_4_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_4_start = true :=
  Tree.checkToFrom_split_eq box18838_4_gram0_run box18838_4_gram0_left_eq box18838_4_gram0_right_eq box18838_4_gram1_checked box18838_4_gram12_checked

def box18838_4 : CoherenceTree 12 := .box box18838_4_gram0

theorem box18838_4_checked : box18838_4.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box18838_4_gram0)
    box18838_4_start_eq box18838_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
