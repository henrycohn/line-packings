module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.Bounds

/-! # Gram checks for row 30502 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30502_15_gram2_run : box30502_15_gram1_left.bind (run row30502Orientation.signs 0 0x0) = box30502_15_gram1_left :=
  run_from_zero row30502Orientation.signs 0 box30502_15_gram1_left

private def box30502_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram1_left 0 0 2 3 (71921929329129) false).map Grid.toRows)
private def box30502_15_gram2_left : Option (Grid 12) := box30502_15_gram2_leftRows.map Grid.ofRows
private theorem box30502_15_gram2_left_eq : splitChild? row30502Orientation.signs box30502_15_gram1_left 0 0 2 3 (71921929329129) false = box30502_15_gram2_left := by decide +kernel

private def box30502_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram1_left 0 0 2 3 (71921929329129) true).map Grid.toRows)
private def box30502_15_gram2_right : Option (Grid 12) := box30502_15_gram2_rightRows.map Grid.ofRows
private theorem box30502_15_gram2_right_eq : splitChild? row30502Orientation.signs box30502_15_gram1_left 0 0 2 3 (71921929329129) true = box30502_15_gram2_right := by decide +kernel

private def box30502_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram2_left.bind (run row30502Orientation.signs 2 0x73207032))).map Grid.toRows)
private def box30502_15_gram3_run0 : Option (Grid 12) := box30502_15_gram3_run0Rows.map Grid.ofRows
private theorem box30502_15_gram3_run0_eq : (box30502_15_gram2_left.bind (run row30502Orientation.signs 2 0x73207032)) = box30502_15_gram3_run0 := by decide +kernel

private theorem box30502_15_gram3_run : box30502_15_gram2_left.bind (run row30502Orientation.signs 2 0x73207032) = box30502_15_gram3_run0 :=
  box30502_15_gram3_run0_eq

def box30502_15_gram3 : Tree 12 := .close 2 0x73207032
private theorem box30502_15_gram3_checked : box30502_15_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box30502_15_gram3_run (by decide +kernel)

private def box30502_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram2_right.bind (run row30502Orientation.signs 5 0x53929276765090757032))).map Grid.toRows)
private def box30502_15_gram4_run0 : Option (Grid 12) := box30502_15_gram4_run0Rows.map Grid.ofRows
private theorem box30502_15_gram4_run0_eq : (box30502_15_gram2_right.bind (run row30502Orientation.signs 5 0x53929276765090757032)) = box30502_15_gram4_run0 := by decide +kernel

private theorem box30502_15_gram4_run : box30502_15_gram2_right.bind (run row30502Orientation.signs 5 0x53929276765090757032) = box30502_15_gram4_run0 :=
  box30502_15_gram4_run0_eq

private def box30502_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram4_run0 0 0 0 5 (95917200064975) false).map Grid.toRows)
private def box30502_15_gram4_left : Option (Grid 12) := box30502_15_gram4_leftRows.map Grid.ofRows
private theorem box30502_15_gram4_left_eq : splitChild? row30502Orientation.signs box30502_15_gram4_run0 0 0 0 5 (95917200064975) false = box30502_15_gram4_left := by decide +kernel

private def box30502_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram4_run0 0 0 0 5 (95917200064975) true).map Grid.toRows)
private def box30502_15_gram4_right : Option (Grid 12) := box30502_15_gram4_rightRows.map Grid.ofRows
private theorem box30502_15_gram4_right_eq : splitChild? row30502Orientation.signs box30502_15_gram4_run0 0 0 0 5 (95917200064975) true = box30502_15_gram4_right := by decide +kernel

private def box30502_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram4_left.bind (run row30502Orientation.signs 11 0x82508230852050868065859398636372605276505320))).map Grid.toRows)
private def box30502_15_gram5_run0 : Option (Grid 12) := box30502_15_gram5_run0Rows.map Grid.ofRows
private theorem box30502_15_gram5_run0_eq : (box30502_15_gram4_left.bind (run row30502Orientation.signs 11 0x82508230852050868065859398636372605276505320)) = box30502_15_gram5_run0 := by decide +kernel

private theorem box30502_15_gram5_run : box30502_15_gram4_left.bind (run row30502Orientation.signs 11 0x82508230852050868065859398636372605276505320) = box30502_15_gram5_run0 :=
  box30502_15_gram5_run0_eq

def box30502_15_gram5 : Tree 12 := .close 11 0x82508230852050868065859398636372605276505320
private theorem box30502_15_gram5_checked : box30502_15_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box30502_15_gram5_run (by decide +kernel)

private def box30502_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram4_right.bind (run row30502Orientation.signs 32 0x2093908398636380328032b8809398636381b3206320312081b582658065b08290526052b0518560b16081602150b086508681b5b685b06580656052856050866052b0518520))).map Grid.toRows)
private def box30502_15_gram6_run0 : Option (Grid 12) := box30502_15_gram6_run0Rows.map Grid.ofRows
private theorem box30502_15_gram6_run0_eq : (box30502_15_gram4_right.bind (run row30502Orientation.signs 32 0x2093908398636380328032b8809398636381b3206320312081b582658065b08290526052b0518560b16081602150b086508681b5b685b06580656052856050866052b0518520)) = box30502_15_gram6_run0 := by decide +kernel

private def box30502_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram6_run0.bind (run row30502Orientation.signs 3 0x209390839863))).map Grid.toRows)
private def box30502_15_gram6_run32 : Option (Grid 12) := box30502_15_gram6_run32Rows.map Grid.ofRows
private theorem box30502_15_gram6_run32_eq : (box30502_15_gram6_run0.bind (run row30502Orientation.signs 3 0x209390839863)) = box30502_15_gram6_run32 := by decide +kernel

private theorem box30502_15_gram6_run : box30502_15_gram4_right.bind (run row30502Orientation.signs 35 0x2093908398636380328032b8809398636381b3206320312081b582658065b08290526052b0518560b16081602150b086508681b5b685b06580656052856050866052b0518520) = box30502_15_gram6_run32 :=
  run_from_eq row30502Orientation.signs 32 3 0x2093908398636380328032b8809398636381b3206320312081b582658065b08290526052b0518560b16081602150b086508681b5b685b06580656052856050866052b0518520 box30502_15_gram6_run0_eq (box30502_15_gram6_run32_eq)

def box30502_15_gram6 : Tree 12 := .close 35 0x2093908398636380328032b8809398636381b3206320312081b582658065b08290526052b0518560b16081602150b086508681b5b685b06580656052856050866052b0518520
private theorem box30502_15_gram6_checked : box30502_15_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box30502_15_gram6_run (by decide +kernel)

def box30502_15_gram4 : Tree 12 := .split 5 0x53929276765090757032 0 5 (95917200064975) box30502_15_gram5 box30502_15_gram6
private theorem box30502_15_gram4_checked : box30502_15_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram4_run box30502_15_gram4_left_eq box30502_15_gram4_right_eq box30502_15_gram5_checked box30502_15_gram6_checked

def box30502_15_gram2 : Tree 12 := .split 0 0x0 2 3 (71921929329129) box30502_15_gram3 box30502_15_gram4
theorem box30502_15_gram2_checked : box30502_15_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box30502_15_gram2_run box30502_15_gram2_left_eq box30502_15_gram2_right_eq box30502_15_gram3_checked box30502_15_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
