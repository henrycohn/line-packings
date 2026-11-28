module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box15.Bounds

/-! # Gram checks for row 11987 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram2_left.bind (run row11987Orientation.signs 8 0x42705120421051a4a183407181702170))).map Grid.toRows)
private def box11987_15_gram3_run0 : Option (Grid 12) := box11987_15_gram3_run0Rows.map Grid.ofRows
private theorem box11987_15_gram3_run0_eq : (box11987_15_gram2_left.bind (run row11987Orientation.signs 8 0x42705120421051a4a183407181702170)) = box11987_15_gram3_run0 := by decide +kernel

private theorem box11987_15_gram3_run : box11987_15_gram2_left.bind (run row11987Orientation.signs 8 0x42705120421051a4a183407181702170) = box11987_15_gram3_run0 :=
  box11987_15_gram3_run0_eq

private def box11987_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram3_run0 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box11987_15_gram3_left : Option (Grid 12) := box11987_15_gram3_leftRows.map Grid.ofRows
private theorem box11987_15_gram3_left_eq : splitChild? row11987Orientation.signs box11987_15_gram3_run0 0 0 0 5 (71921929329129) false = box11987_15_gram3_left := by decide +kernel

private def box11987_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram3_run0 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box11987_15_gram3_right : Option (Grid 12) := box11987_15_gram3_rightRows.map Grid.ofRows
private theorem box11987_15_gram3_right_eq : splitChild? row11987Orientation.signs box11987_15_gram3_run0 0 0 0 5 (71921929329129) true = box11987_15_gram3_right := by decide +kernel

private def box11987_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram3_left.bind (run row11987Orientation.signs 2 0x74505420))).map Grid.toRows)
private def box11987_15_gram4_run0 : Option (Grid 12) := box11987_15_gram4_run0Rows.map Grid.ofRows
private theorem box11987_15_gram4_run0_eq : (box11987_15_gram3_left.bind (run row11987Orientation.signs 2 0x74505420)) = box11987_15_gram4_run0 := by decide +kernel

private theorem box11987_15_gram4_run : box11987_15_gram3_left.bind (run row11987Orientation.signs 2 0x74505420) = box11987_15_gram4_run0 :=
  box11987_15_gram4_run0_eq

def box11987_15_gram4 : Tree 12 := .close 2 0x74505420
private theorem box11987_15_gram4_checked : box11987_15_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box11987_15_gram4_run (by decide +kernel)

private def box11987_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram3_right.bind (run row11987Orientation.signs 1 0xa085))).map Grid.toRows)
private def box11987_15_gram5_run0 : Option (Grid 12) := box11987_15_gram5_run0Rows.map Grid.ofRows
private theorem box11987_15_gram5_run0_eq : (box11987_15_gram3_right.bind (run row11987Orientation.signs 1 0xa085)) = box11987_15_gram5_run0 := by decide +kernel

private theorem box11987_15_gram5_run : box11987_15_gram3_right.bind (run row11987Orientation.signs 1 0xa085) = box11987_15_gram5_run0 :=
  box11987_15_gram5_run0_eq

private def box11987_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram5_run0 0 0 0 7 (54958062181847) false).map Grid.toRows)
private def box11987_15_gram5_left : Option (Grid 12) := box11987_15_gram5_leftRows.map Grid.ofRows
private theorem box11987_15_gram5_left_eq : splitChild? row11987Orientation.signs box11987_15_gram5_run0 0 0 0 7 (54958062181847) false = box11987_15_gram5_left := by decide +kernel

private def box11987_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram5_run0 0 0 0 7 (54958062181847) true).map Grid.toRows)
private def box11987_15_gram5_right : Option (Grid 12) := box11987_15_gram5_rightRows.map Grid.ofRows
private theorem box11987_15_gram5_right_eq : splitChild? row11987Orientation.signs box11987_15_gram5_run0 0 0 0 7 (54958062181847) true = box11987_15_gram5_right := by decide +kernel

private def box11987_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram5_left.bind (run row11987Orientation.signs 9 0x54a354834352534242518470547042708730))).map Grid.toRows)
private def box11987_15_gram6_run0 : Option (Grid 12) := box11987_15_gram6_run0Rows.map Grid.ofRows
private theorem box11987_15_gram6_run0_eq : (box11987_15_gram5_left.bind (run row11987Orientation.signs 9 0x54a354834352534242518470547042708730)) = box11987_15_gram6_run0 := by decide +kernel

private theorem box11987_15_gram6_run : box11987_15_gram5_left.bind (run row11987Orientation.signs 9 0x54a354834352534242518470547042708730) = box11987_15_gram6_run0 :=
  box11987_15_gram6_run0_eq

def box11987_15_gram6 : Tree 12 := .close 9 0x54a354834352534242518470547042708730
private theorem box11987_15_gram6_checked : box11987_15_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box11987_15_gram6_run (by decide +kernel)

private def box11987_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram5_right.bind (run row11987Orientation.signs 5 0x54808470407187307130))).map Grid.toRows)
private def box11987_15_gram7_run0 : Option (Grid 12) := box11987_15_gram7_run0Rows.map Grid.ofRows
private theorem box11987_15_gram7_run0_eq : (box11987_15_gram5_right.bind (run row11987Orientation.signs 5 0x54808470407187307130)) = box11987_15_gram7_run0 := by decide +kernel

private theorem box11987_15_gram7_run : box11987_15_gram5_right.bind (run row11987Orientation.signs 5 0x54808470407187307130) = box11987_15_gram7_run0 :=
  box11987_15_gram7_run0_eq

private def box11987_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram7_run0 0 0 0 5 (92944708016892) false).map Grid.toRows)
private def box11987_15_gram7_left : Option (Grid 12) := box11987_15_gram7_leftRows.map Grid.ofRows
private theorem box11987_15_gram7_left_eq : splitChild? row11987Orientation.signs box11987_15_gram7_run0 0 0 0 5 (92944708016892) false = box11987_15_gram7_left := by decide +kernel

private def box11987_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram7_run0 0 0 0 5 (92944708016892) true).map Grid.toRows)
private def box11987_15_gram7_right : Option (Grid 12) := box11987_15_gram7_rightRows.map Grid.ofRows
private theorem box11987_15_gram7_right_eq : splitChild? row11987Orientation.signs box11987_15_gram7_run0 0 0 0 5 (92944708016892) true = box11987_15_gram7_right := by decide +kernel

private def box11987_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram7_left.bind (run row11987Orientation.signs 2 0x54707450))).map Grid.toRows)
private def box11987_15_gram8_run0 : Option (Grid 12) := box11987_15_gram8_run0Rows.map Grid.ofRows
private theorem box11987_15_gram8_run0_eq : (box11987_15_gram7_left.bind (run row11987Orientation.signs 2 0x54707450)) = box11987_15_gram8_run0 := by decide +kernel

private theorem box11987_15_gram8_run : box11987_15_gram7_left.bind (run row11987Orientation.signs 2 0x54707450) = box11987_15_gram8_run0 :=
  box11987_15_gram8_run0_eq

def box11987_15_gram8 : Tree 12 := .close 2 0x54707450
private theorem box11987_15_gram8_checked : box11987_15_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box11987_15_gram8_run (by decide +kernel)

private def box11987_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram7_right.bind (run row11987Orientation.signs 19 0xb15451b787b5b850b450b15090a45174a954b154b0545470745054bab075b450b0a5a0755480))).map Grid.toRows)
private def box11987_15_gram9_run0 : Option (Grid 12) := box11987_15_gram9_run0Rows.map Grid.ofRows
private theorem box11987_15_gram9_run0_eq : (box11987_15_gram7_right.bind (run row11987Orientation.signs 19 0xb15451b787b5b850b450b15090a45174a954b154b0545470745054bab075b450b0a5a0755480)) = box11987_15_gram9_run0 := by decide +kernel

private theorem box11987_15_gram9_run : box11987_15_gram7_right.bind (run row11987Orientation.signs 19 0xb15451b787b5b850b450b15090a45174a954b154b0545470745054bab075b450b0a5a0755480) = box11987_15_gram9_run0 :=
  box11987_15_gram9_run0_eq

private def box11987_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram9_run0 0 0 0 7 (65560151484325) false).map Grid.toRows)
private def box11987_15_gram9_left : Option (Grid 12) := box11987_15_gram9_leftRows.map Grid.ofRows
private theorem box11987_15_gram9_left_eq : splitChild? row11987Orientation.signs box11987_15_gram9_run0 0 0 0 7 (65560151484325) false = box11987_15_gram9_left := by decide +kernel

private def box11987_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram9_run0 0 0 0 7 (65560151484325) true).map Grid.toRows)
private def box11987_15_gram9_right : Option (Grid 12) := box11987_15_gram9_rightRows.map Grid.ofRows
private theorem box11987_15_gram9_right_eq : splitChild? row11987Orientation.signs box11987_15_gram9_run0 0 0 0 7 (65560151484325) true = box11987_15_gram9_right := by decide +kernel

private def box11987_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram9_left.bind (run row11987Orientation.signs 1 0x5470))).map Grid.toRows)
private def box11987_15_gram10_run0 : Option (Grid 12) := box11987_15_gram10_run0Rows.map Grid.ofRows
private theorem box11987_15_gram10_run0_eq : (box11987_15_gram9_left.bind (run row11987Orientation.signs 1 0x5470)) = box11987_15_gram10_run0 := by decide +kernel

private theorem box11987_15_gram10_run : box11987_15_gram9_left.bind (run row11987Orientation.signs 1 0x5470) = box11987_15_gram10_run0 :=
  box11987_15_gram10_run0_eq

def box11987_15_gram10 : Tree 12 := .close 1 0x5470
private theorem box11987_15_gram10_checked : box11987_15_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box11987_15_gram10_run (by decide +kernel)

private def box11987_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram9_right.bind (run row11987Orientation.signs 32 0x907490b2b9629271b2519780974092b690b6b27687b580b5b9a491a4908451745074b154b054978376b260b260724071b451b25184705470b17051702170b85074507250a150a0b7b2768475b07551745074b054407176b074507130))).map Grid.toRows)
private def box11987_15_gram11_run0 : Option (Grid 12) := box11987_15_gram11_run0Rows.map Grid.ofRows
private theorem box11987_15_gram11_run0_eq : (box11987_15_gram9_right.bind (run row11987Orientation.signs 32 0x907490b2b9629271b2519780974092b690b6b27687b580b5b9a491a4908451745074b154b054978376b260b260724071b451b25184705470b17051702170b85074507250a150a0b7b2768475b07551745074b054407176b074507130)) = box11987_15_gram11_run0 := by decide +kernel

private def box11987_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram11_run0.bind (run row11987Orientation.signs 14 0x907490b2b9629271b2519780974092b690b6b27687b580b5b9a491a4))).map Grid.toRows)
private def box11987_15_gram11_run32 : Option (Grid 12) := box11987_15_gram11_run32Rows.map Grid.ofRows
private theorem box11987_15_gram11_run32_eq : (box11987_15_gram11_run0.bind (run row11987Orientation.signs 14 0x907490b2b9629271b2519780974092b690b6b27687b580b5b9a491a4)) = box11987_15_gram11_run32 := by decide +kernel

private theorem box11987_15_gram11_run : box11987_15_gram9_right.bind (run row11987Orientation.signs 46 0x907490b2b9629271b2519780974092b690b6b27687b580b5b9a491a4908451745074b154b054978376b260b260724071b451b25184705470b17051702170b85074507250a150a0b7b2768475b07551745074b054407176b074507130) = box11987_15_gram11_run32 :=
  run_from_eq row11987Orientation.signs 32 14 0x907490b2b9629271b2519780974092b690b6b27687b580b5b9a491a4908451745074b154b054978376b260b260724071b451b25184705470b17051702170b85074507250a150a0b7b2768475b07551745074b054407176b074507130 box11987_15_gram11_run0_eq (box11987_15_gram11_run32_eq)

def box11987_15_gram11 : Tree 12 := .close 46 0x907490b2b9629271b2519780974092b690b6b27687b580b5b9a491a4908451745074b154b054978376b260b260724071b451b25184705470b17051702170b85074507250a150a0b7b2768475b07551745074b054407176b074507130
private theorem box11987_15_gram11_checked : box11987_15_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box11987_15_gram11_run (by decide +kernel)

def box11987_15_gram9 : Tree 12 := .split 19 0xb15451b787b5b850b450b15090a45174a954b154b0545470745054bab075b450b0a5a0755480 0 7 (65560151484325) box11987_15_gram10 box11987_15_gram11
private theorem box11987_15_gram9_checked : box11987_15_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box11987_15_gram9_run box11987_15_gram9_left_eq box11987_15_gram9_right_eq box11987_15_gram10_checked box11987_15_gram11_checked

def box11987_15_gram7 : Tree 12 := .split 5 0x54808470407187307130 0 5 (92944708016892) box11987_15_gram8 box11987_15_gram9
private theorem box11987_15_gram7_checked : box11987_15_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box11987_15_gram7_run box11987_15_gram7_left_eq box11987_15_gram7_right_eq box11987_15_gram8_checked box11987_15_gram9_checked

def box11987_15_gram5 : Tree 12 := .split 1 0xa085 0 7 (54958062181847) box11987_15_gram6 box11987_15_gram7
private theorem box11987_15_gram5_checked : box11987_15_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box11987_15_gram5_run box11987_15_gram5_left_eq box11987_15_gram5_right_eq box11987_15_gram6_checked box11987_15_gram7_checked

def box11987_15_gram3 : Tree 12 := .split 8 0x42705120421051a4a183407181702170 0 5 (71921929329129) box11987_15_gram4 box11987_15_gram5
theorem box11987_15_gram3_checked : box11987_15_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box11987_15_gram3_run box11987_15_gram3_left_eq box11987_15_gram3_right_eq box11987_15_gram4_checked box11987_15_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
