module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27704 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27704_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27704Pattern row27704Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27704_2_start : Option (Grid 12) := box27704_2_startRows.map Grid.ofRows
private theorem box27704_2_start_eq : (some (angleStart row27704Pattern row27704Cuts (204526754952379, 204896190859312))) = box27704_2_start := by decide +kernel

private def box27704_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_start.bind (run row27704Orientation.signs 3 0x321065b32130))).map Grid.toRows)
private def box27704_2_gram0_run0 : Option (Grid 12) := box27704_2_gram0_run0Rows.map Grid.ofRows
private theorem box27704_2_gram0_run0_eq : (box27704_2_start.bind (run row27704Orientation.signs 3 0x321065b32130)) = box27704_2_gram0_run0 := by decide +kernel

private theorem box27704_2_gram0_run : box27704_2_start.bind (run row27704Orientation.signs 3 0x321065b32130) = box27704_2_gram0_run0 :=
  box27704_2_gram0_run0_eq

private def box27704_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram0_run0 0 0 0 8 (112690954108126) false).map Grid.toRows)
private def box27704_2_gram0_left : Option (Grid 12) := box27704_2_gram0_leftRows.map Grid.ofRows
private theorem box27704_2_gram0_left_eq : splitChild? row27704Orientation.signs box27704_2_gram0_run0 0 0 0 8 (112690954108126) false = box27704_2_gram0_left := by decide +kernel

private def box27704_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram0_run0 0 0 0 8 (112690954108126) true).map Grid.toRows)
private def box27704_2_gram0_right : Option (Grid 12) := box27704_2_gram0_rightRows.map Grid.ofRows
private theorem box27704_2_gram0_right_eq : splitChild? row27704Orientation.signs box27704_2_gram0_run0 0 0 0 8 (112690954108126) true = box27704_2_gram0_right := by decide +kernel

private theorem box27704_2_gram1_run : box27704_2_gram0_left.bind (run row27704Orientation.signs 0 0x0) = box27704_2_gram0_left :=
  run_from_zero row27704Orientation.signs 0 box27704_2_gram0_left

private def box27704_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram0_left 0 0 2 3 (82651441773904) false).map Grid.toRows)
private def box27704_2_gram1_left : Option (Grid 12) := box27704_2_gram1_leftRows.map Grid.ofRows
private theorem box27704_2_gram1_left_eq : splitChild? row27704Orientation.signs box27704_2_gram0_left 0 0 2 3 (82651441773904) false = box27704_2_gram1_left := by decide +kernel

private def box27704_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram0_left 0 0 2 3 (82651441773904) true).map Grid.toRows)
private def box27704_2_gram1_right : Option (Grid 12) := box27704_2_gram1_rightRows.map Grid.ofRows
private theorem box27704_2_gram1_right_eq : splitChild? row27704Orientation.signs box27704_2_gram0_left 0 0 2 3 (82651441773904) true = box27704_2_gram1_right := by decide +kernel

private def box27704_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram1_left.bind (run row27704Orientation.signs 4 0x526352b6b2632130))).map Grid.toRows)
private def box27704_2_gram2_run0 : Option (Grid 12) := box27704_2_gram2_run0Rows.map Grid.ofRows
private theorem box27704_2_gram2_run0_eq : (box27704_2_gram1_left.bind (run row27704Orientation.signs 4 0x526352b6b2632130)) = box27704_2_gram2_run0 := by decide +kernel

private theorem box27704_2_gram2_run : box27704_2_gram1_left.bind (run row27704Orientation.signs 4 0x526352b6b2632130) = box27704_2_gram2_run0 :=
  box27704_2_gram2_run0_eq

private def box27704_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram2_run0 0 0 0 8 (66588335732533) false).map Grid.toRows)
private def box27704_2_gram2_left : Option (Grid 12) := box27704_2_gram2_leftRows.map Grid.ofRows
private theorem box27704_2_gram2_left_eq : splitChild? row27704Orientation.signs box27704_2_gram2_run0 0 0 0 8 (66588335732533) false = box27704_2_gram2_left := by decide +kernel

private def box27704_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram2_run0 0 0 0 8 (66588335732533) true).map Grid.toRows)
private def box27704_2_gram2_right : Option (Grid 12) := box27704_2_gram2_rightRows.map Grid.ofRows
private theorem box27704_2_gram2_right_eq : splitChild? row27704Orientation.signs box27704_2_gram2_run0 0 0 0 8 (66588335732533) true = box27704_2_gram2_right := by decide +kernel

private def box27704_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram2_left.bind (run row27704Orientation.signs 9 0xba814081954184905410b132408150219180))).map Grid.toRows)
private def box27704_2_gram3_run0 : Option (Grid 12) := box27704_2_gram3_run0Rows.map Grid.ofRows
private theorem box27704_2_gram3_run0_eq : (box27704_2_gram2_left.bind (run row27704Orientation.signs 9 0xba814081954184905410b132408150219180)) = box27704_2_gram3_run0 := by decide +kernel

private theorem box27704_2_gram3_run : box27704_2_gram2_left.bind (run row27704Orientation.signs 9 0xba814081954184905410b132408150219180) = box27704_2_gram3_run0 :=
  box27704_2_gram3_run0_eq

private def box27704_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram3_run0 0 0 2 3 (49202485848895) false).map Grid.toRows)
private def box27704_2_gram3_left : Option (Grid 12) := box27704_2_gram3_leftRows.map Grid.ofRows
private theorem box27704_2_gram3_left_eq : splitChild? row27704Orientation.signs box27704_2_gram3_run0 0 0 2 3 (49202485848895) false = box27704_2_gram3_left := by decide +kernel

private def box27704_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram3_run0 0 0 2 3 (49202485848895) true).map Grid.toRows)
private def box27704_2_gram3_right : Option (Grid 12) := box27704_2_gram3_rightRows.map Grid.ofRows
private theorem box27704_2_gram3_right_eq : splitChild? row27704Orientation.signs box27704_2_gram3_run0 0 0 2 3 (49202485848895) true = box27704_2_gram3_right := by decide +kernel

private def box27704_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram3_left.bind (run row27704Orientation.signs 15 0x42a7a481a25142b8a1b5ba32b481b451a28782b6b2635263b13282302130))).map Grid.toRows)
private def box27704_2_gram4_run0 : Option (Grid 12) := box27704_2_gram4_run0Rows.map Grid.ofRows
private theorem box27704_2_gram4_run0_eq : (box27704_2_gram3_left.bind (run row27704Orientation.signs 15 0x42a7a481a25142b8a1b5ba32b481b451a28782b6b2635263b13282302130)) = box27704_2_gram4_run0 := by decide +kernel

private theorem box27704_2_gram4_run : box27704_2_gram3_left.bind (run row27704Orientation.signs 15 0x42a7a481a25142b8a1b5ba32b481b451a28782b6b2635263b13282302130) = box27704_2_gram4_run0 :=
  box27704_2_gram4_run0_eq

def box27704_2_gram4 : Tree 12 := .close 15 0x42a7a481a25142b8a1b5ba32b481b451a28782b6b2635263b13282302130
private theorem box27704_2_gram4_checked : box27704_2_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box27704_2_gram4_run (by decide +kernel)

private def box27704_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram3_right.bind (run row27704Orientation.signs 32 0x82b482a4a274b482a47282a1a481a25142a7a1b5a274a472a251ba21a1b5a274ba21a49042a7a1b5a274ba81b4814281a081b451a251a490a480a1b5a0958253b132ba81a081a0518541952195405410a1b5b263b1329231502182302130))).map Grid.toRows)
private def box27704_2_gram5_run0 : Option (Grid 12) := box27704_2_gram5_run0Rows.map Grid.ofRows
private theorem box27704_2_gram5_run0_eq : (box27704_2_gram3_right.bind (run row27704Orientation.signs 32 0x82b482a4a274b482a47282a1a481a25142a7a1b5a274a472a251ba21a1b5a274ba21a49042a7a1b5a274ba81b4814281a081b451a251a490a480a1b5a0958253b132ba81a081a0518541952195405410a1b5b263b1329231502182302130)) = box27704_2_gram5_run0 := by decide +kernel

private def box27704_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram5_run0.bind (run row27704Orientation.signs 15 0x82b482a4a274b482a47282a1a481a25142a7a1b5a274a472a251ba21a1b5))).map Grid.toRows)
private def box27704_2_gram5_run32 : Option (Grid 12) := box27704_2_gram5_run32Rows.map Grid.ofRows
private theorem box27704_2_gram5_run32_eq : (box27704_2_gram5_run0.bind (run row27704Orientation.signs 15 0x82b482a4a274b482a47282a1a481a25142a7a1b5a274a472a251ba21a1b5)) = box27704_2_gram5_run32 := by decide +kernel

private theorem box27704_2_gram5_run : box27704_2_gram3_right.bind (run row27704Orientation.signs 47 0x82b482a4a274b482a47282a1a481a25142a7a1b5a274a472a251ba21a1b5a274ba21a49042a7a1b5a274ba81b4814281a081b451a251a490a480a1b5a0958253b132ba81a081a0518541952195405410a1b5b263b1329231502182302130) = box27704_2_gram5_run32 :=
  run_from_eq row27704Orientation.signs 32 15 0x82b482a4a274b482a47282a1a481a25142a7a1b5a274a472a251ba21a1b5a274ba21a49042a7a1b5a274ba81b4814281a081b451a251a490a480a1b5a0958253b132ba81a081a0518541952195405410a1b5b263b1329231502182302130 box27704_2_gram5_run0_eq (box27704_2_gram5_run32_eq)

def box27704_2_gram5 : Tree 12 := .close 47 0x82b482a4a274b482a47282a1a481a25142a7a1b5a274a472a251ba21a1b5a274ba21a49042a7a1b5a274ba81b4814281a081b451a251a490a480a1b5a0958253b132ba81a081a0518541952195405410a1b5b263b1329231502182302130
private theorem box27704_2_gram5_checked : box27704_2_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box27704_2_gram5_run (by decide +kernel)

def box27704_2_gram3 : Tree 12 := .split 9 0xba814081954184905410b132408150219180 2 3 (49202485848895) box27704_2_gram4 box27704_2_gram5
private theorem box27704_2_gram3_checked : box27704_2_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_2_gram3_run box27704_2_gram3_left_eq box27704_2_gram3_right_eq box27704_2_gram4_checked box27704_2_gram5_checked

private def box27704_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram2_right.bind (run row27704Orientation.signs 4 0x9130908391808130))).map Grid.toRows)
private def box27704_2_gram6_run0 : Option (Grid 12) := box27704_2_gram6_run0Rows.map Grid.ofRows
private theorem box27704_2_gram6_run0_eq : (box27704_2_gram2_right.bind (run row27704Orientation.signs 4 0x9130908391808130)) = box27704_2_gram6_run0 := by decide +kernel

private theorem box27704_2_gram6_run : box27704_2_gram2_right.bind (run row27704Orientation.signs 4 0x9130908391808130) = box27704_2_gram6_run0 :=
  box27704_2_gram6_run0_eq

private def box27704_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram6_run0 0 0 2 3 (49202485848895) false).map Grid.toRows)
private def box27704_2_gram6_left : Option (Grid 12) := box27704_2_gram6_leftRows.map Grid.ofRows
private theorem box27704_2_gram6_left_eq : splitChild? row27704Orientation.signs box27704_2_gram6_run0 0 0 2 3 (49202485848895) false = box27704_2_gram6_left := by decide +kernel

private def box27704_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram6_run0 0 0 2 3 (49202485848895) true).map Grid.toRows)
private def box27704_2_gram6_right : Option (Grid 12) := box27704_2_gram6_rightRows.map Grid.ofRows
private theorem box27704_2_gram6_right_eq : splitChild? row27704Orientation.signs box27704_2_gram6_run0 0 0 2 3 (49202485848895) true = box27704_2_gram6_right := by decide +kernel

private def box27704_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram6_left.bind (run row27704Orientation.signs 18 0x42a7a481a251a1b5ba81b053b132b451b05154102153b132b032503252b3b26352302130))).map Grid.toRows)
private def box27704_2_gram7_run0 : Option (Grid 12) := box27704_2_gram7_run0Rows.map Grid.ofRows
private theorem box27704_2_gram7_run0_eq : (box27704_2_gram6_left.bind (run row27704Orientation.signs 18 0x42a7a481a251a1b5ba81b053b132b451b05154102153b132b032503252b3b26352302130)) = box27704_2_gram7_run0 := by decide +kernel

private theorem box27704_2_gram7_run : box27704_2_gram6_left.bind (run row27704Orientation.signs 18 0x42a7a481a251a1b5ba81b053b132b451b05154102153b132b032503252b3b26352302130) = box27704_2_gram7_run0 :=
  box27704_2_gram7_run0_eq

private def box27704_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram7_run0 0 0 0 8 (89639644920329) false).map Grid.toRows)
private def box27704_2_gram7_left : Option (Grid 12) := box27704_2_gram7_leftRows.map Grid.ofRows
private theorem box27704_2_gram7_left_eq : splitChild? row27704Orientation.signs box27704_2_gram7_run0 0 0 0 8 (89639644920329) false = box27704_2_gram7_left := by decide +kernel

private def box27704_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram7_run0 0 0 0 8 (89639644920329) true).map Grid.toRows)
private def box27704_2_gram7_right : Option (Grid 12) := box27704_2_gram7_rightRows.map Grid.ofRows
private theorem box27704_2_gram7_right_eq : splitChild? row27704Orientation.signs box27704_2_gram7_run0 0 0 0 8 (89639644920329) true = box27704_2_gram7_right := by decide +kernel

private def box27704_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram7_left.bind (run row27704Orientation.signs 11 0xb450b42042a7b084b482b481a4814081849082308130))).map Grid.toRows)
private def box27704_2_gram8_run0 : Option (Grid 12) := box27704_2_gram8_run0Rows.map Grid.ofRows
private theorem box27704_2_gram8_run0_eq : (box27704_2_gram7_left.bind (run row27704Orientation.signs 11 0xb450b42042a7b084b482b481a4814081849082308130)) = box27704_2_gram8_run0 := by decide +kernel

private theorem box27704_2_gram8_run : box27704_2_gram7_left.bind (run row27704Orientation.signs 11 0xb450b42042a7b084b482b481a4814081849082308130) = box27704_2_gram8_run0 :=
  box27704_2_gram8_run0_eq

def box27704_2_gram8 : Tree 12 := .close 11 0xb450b42042a7b084b482b481a4814081849082308130
private theorem box27704_2_gram8_checked : box27704_2_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box27704_2_gram8_run (by decide +kernel)

private def box27704_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram7_right.bind (run row27704Orientation.signs 26 0xb450b42040b550b4b05454b3b482b08250824081b451854154b0849043808250824042a79083b482b481a4814081854182308130))).map Grid.toRows)
private def box27704_2_gram9_run0 : Option (Grid 12) := box27704_2_gram9_run0Rows.map Grid.ofRows
private theorem box27704_2_gram9_run0_eq : (box27704_2_gram7_right.bind (run row27704Orientation.signs 26 0xb450b42040b550b4b05454b3b482b08250824081b451854154b0849043808250824042a79083b482b481a4814081854182308130)) = box27704_2_gram9_run0 := by decide +kernel

private theorem box27704_2_gram9_run : box27704_2_gram7_right.bind (run row27704Orientation.signs 26 0xb450b42040b550b4b05454b3b482b08250824081b451854154b0849043808250824042a79083b482b481a4814081854182308130) = box27704_2_gram9_run0 :=
  box27704_2_gram9_run0_eq

def box27704_2_gram9 : Tree 12 := .close 26 0xb450b42040b550b4b05454b3b482b08250824081b451854154b0849043808250824042a79083b482b481a4814081854182308130
private theorem box27704_2_gram9_checked : box27704_2_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27704_2_gram9_run (by decide +kernel)

def box27704_2_gram7 : Tree 12 := .split 18 0x42a7a481a251a1b5ba81b053b132b451b05154102153b132b032503252b3b26352302130 0 8 (89639644920329) box27704_2_gram8 box27704_2_gram9
private theorem box27704_2_gram7_checked : box27704_2_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box27704_2_gram7_run box27704_2_gram7_left_eq box27704_2_gram7_right_eq box27704_2_gram8_checked box27704_2_gram9_checked

private def box27704_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram6_right.bind (run row27704Orientation.signs 22 0x42a7a281824142a7a481a281a490a095a0519540a1b5b132ba81954195215421b263b1324281502182302130))).map Grid.toRows)
private def box27704_2_gram10_run0 : Option (Grid 12) := box27704_2_gram10_run0Rows.map Grid.ofRows
private theorem box27704_2_gram10_run0_eq : (box27704_2_gram6_right.bind (run row27704Orientation.signs 22 0x42a7a281824142a7a481a281a490a095a0519540a1b5b132ba81954195215421b263b1324281502182302130)) = box27704_2_gram10_run0 := by decide +kernel

private theorem box27704_2_gram10_run : box27704_2_gram6_right.bind (run row27704Orientation.signs 22 0x42a7a281824142a7a481a281a490a095a0519540a1b5b132ba81954195215421b263b1324281502182302130) = box27704_2_gram10_run0 :=
  box27704_2_gram10_run0_eq

def box27704_2_gram10 : Tree 12 := .close 22 0x42a7a281824142a7a481a281a490a095a0519540a1b5b132ba81954195215421b263b1324281502182302130
private theorem box27704_2_gram10_checked : box27704_2_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27704_2_gram10_run (by decide +kernel)

def box27704_2_gram6 : Tree 12 := .split 4 0x9130908391808130 2 3 (49202485848895) box27704_2_gram7 box27704_2_gram10
private theorem box27704_2_gram6_checked : box27704_2_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_2_gram6_run box27704_2_gram6_left_eq box27704_2_gram6_right_eq box27704_2_gram7_checked box27704_2_gram10_checked

def box27704_2_gram2 : Tree 12 := .split 4 0x526352b6b2632130 0 8 (66588335732533) box27704_2_gram3 box27704_2_gram6
private theorem box27704_2_gram2_checked : box27704_2_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_2_gram2_run box27704_2_gram2_left_eq box27704_2_gram2_right_eq box27704_2_gram3_checked box27704_2_gram6_checked

private def box27704_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram1_right.bind (run row27704Orientation.signs 23 0xa1b5ba81b132428152613210b26361322130612032106053502121303210b2655263523121303210213032102130))).map Grid.toRows)
private def box27704_2_gram11_run0 : Option (Grid 12) := box27704_2_gram11_run0Rows.map Grid.ofRows
private theorem box27704_2_gram11_run0_eq : (box27704_2_gram1_right.bind (run row27704Orientation.signs 23 0xa1b5ba81b132428152613210b26361322130612032106053502121303210b2655263523121303210213032102130)) = box27704_2_gram11_run0 := by decide +kernel

private theorem box27704_2_gram11_run : box27704_2_gram1_right.bind (run row27704Orientation.signs 23 0xa1b5ba81b132428152613210b26361322130612032106053502121303210b2655263523121303210213032102130) = box27704_2_gram11_run0 :=
  box27704_2_gram11_run0_eq

private def box27704_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram11_run0 0 0 0 8 (66588335732533) false).map Grid.toRows)
private def box27704_2_gram11_left : Option (Grid 12) := box27704_2_gram11_leftRows.map Grid.ofRows
private theorem box27704_2_gram11_left_eq : splitChild? row27704Orientation.signs box27704_2_gram11_run0 0 0 0 8 (66588335732533) false = box27704_2_gram11_left := by decide +kernel

private def box27704_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram11_run0 0 0 0 8 (66588335732533) true).map Grid.toRows)
private def box27704_2_gram11_right : Option (Grid 12) := box27704_2_gram11_rightRows.map Grid.ofRows
private theorem box27704_2_gram11_right_eq : splitChild? row27704Orientation.signs box27704_2_gram11_run0 0 0 0 8 (66588335732533) true = box27704_2_gram11_right := by decide +kernel

private def box27704_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram11_left.bind (run row27704Orientation.signs 32 0xa284a274a47282a1a281a49042a7a1b5a274a472ba21a021a49042a7a27442814081a4908490a480a09540819521849095405410a0814081a251a0519541923154215021849091808230))).map Grid.toRows)
private def box27704_2_gram12_run0 : Option (Grid 12) := box27704_2_gram12_run0Rows.map Grid.ofRows
private theorem box27704_2_gram12_run0_eq : (box27704_2_gram11_left.bind (run row27704Orientation.signs 32 0xa284a274a47282a1a281a49042a7a1b5a274a472ba21a021a49042a7a27442814081a4908490a480a09540819521849095405410a0814081a251a0519541923154215021849091808230)) = box27704_2_gram12_run0 := by decide +kernel

private def box27704_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram12_run0.bind (run row27704Orientation.signs 5 0xa284a274a47282a1a281))).map Grid.toRows)
private def box27704_2_gram12_run32 : Option (Grid 12) := box27704_2_gram12_run32Rows.map Grid.ofRows
private theorem box27704_2_gram12_run32_eq : (box27704_2_gram12_run0.bind (run row27704Orientation.signs 5 0xa284a274a47282a1a281)) = box27704_2_gram12_run32 := by decide +kernel

private theorem box27704_2_gram12_run : box27704_2_gram11_left.bind (run row27704Orientation.signs 37 0xa284a274a47282a1a281a49042a7a1b5a274a472ba21a021a49042a7a27442814081a4908490a480a09540819521849095405410a0814081a251a0519541923154215021849091808230) = box27704_2_gram12_run32 :=
  run_from_eq row27704Orientation.signs 32 5 0xa284a274a47282a1a281a49042a7a1b5a274a472ba21a021a49042a7a27442814081a4908490a480a09540819521849095405410a0814081a251a0519541923154215021849091808230 box27704_2_gram12_run0_eq (box27704_2_gram12_run32_eq)

def box27704_2_gram12 : Tree 12 := .close 37 0xa284a274a47282a1a281a49042a7a1b5a274a472ba21a021a49042a7a27442814081a4908490a480a09540819521849095405410a0814081a251a0519541923154215021849091808230
private theorem box27704_2_gram12_checked : box27704_2_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box27704_2_gram12_run (by decide +kernel)

private def box27704_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram11_right.bind (run row27704Orientation.signs 13 0x954095415421a490913090834281a051a0215021918082308130))).map Grid.toRows)
private def box27704_2_gram13_run0 : Option (Grid 12) := box27704_2_gram13_run0Rows.map Grid.ofRows
private theorem box27704_2_gram13_run0_eq : (box27704_2_gram11_right.bind (run row27704Orientation.signs 13 0x954095415421a490913090834281a051a0215021918082308130)) = box27704_2_gram13_run0 := by decide +kernel

private theorem box27704_2_gram13_run : box27704_2_gram11_right.bind (run row27704Orientation.signs 13 0x954095415421a490913090834281a051a0215021918082308130) = box27704_2_gram13_run0 :=
  box27704_2_gram13_run0_eq

private def box27704_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram13_run0 0 0 0 8 (89639644920329) false).map Grid.toRows)
private def box27704_2_gram13_left : Option (Grid 12) := box27704_2_gram13_leftRows.map Grid.ofRows
private theorem box27704_2_gram13_left_eq : splitChild? row27704Orientation.signs box27704_2_gram13_run0 0 0 0 8 (89639644920329) false = box27704_2_gram13_left := by decide +kernel

private def box27704_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram13_run0 0 0 0 8 (89639644920329) true).map Grid.toRows)
private def box27704_2_gram13_right : Option (Grid 12) := box27704_2_gram13_rightRows.map Grid.ofRows
private theorem box27704_2_gram13_right_eq : splitChild? row27704Orientation.signs box27704_2_gram13_run0 0 0 0 8 (89639644920329) true = box27704_2_gram13_right := by decide +kernel

private def box27704_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram13_left.bind (run row27704Orientation.signs 5 0x42a7a281428182308130))).map Grid.toRows)
private def box27704_2_gram14_run0 : Option (Grid 12) := box27704_2_gram14_run0Rows.map Grid.ofRows
private theorem box27704_2_gram14_run0_eq : (box27704_2_gram13_left.bind (run row27704Orientation.signs 5 0x42a7a281428182308130)) = box27704_2_gram14_run0 := by decide +kernel

private theorem box27704_2_gram14_run : box27704_2_gram13_left.bind (run row27704Orientation.signs 5 0x42a7a281428182308130) = box27704_2_gram14_run0 :=
  box27704_2_gram14_run0_eq

def box27704_2_gram14 : Tree 12 := .close 5 0x42a7a281428182308130
private theorem box27704_2_gram14_checked : box27704_2_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box27704_2_gram14_run (by decide +kernel)

private def box27704_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram13_right.bind (run row27704Orientation.signs 24 0xa0747092a082a472a281a081408197a0a4809740a09592839083a182a08270829742a291928142819521918082308130))).map Grid.toRows)
private def box27704_2_gram15_run0 : Option (Grid 12) := box27704_2_gram15_run0Rows.map Grid.ofRows
private theorem box27704_2_gram15_run0_eq : (box27704_2_gram13_right.bind (run row27704Orientation.signs 24 0xa0747092a082a472a281a081408197a0a4809740a09592839083a182a08270829742a291928142819521918082308130)) = box27704_2_gram15_run0 := by decide +kernel

private theorem box27704_2_gram15_run : box27704_2_gram13_right.bind (run row27704Orientation.signs 24 0xa0747092a082a472a281a081408197a0a4809740a09592839083a182a08270829742a291928142819521918082308130) = box27704_2_gram15_run0 :=
  box27704_2_gram15_run0_eq

def box27704_2_gram15 : Tree 12 := .close 24 0xa0747092a082a472a281a081408197a0a4809740a09592839083a182a08270829742a291928142819521918082308130
private theorem box27704_2_gram15_checked : box27704_2_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27704_2_gram15_run (by decide +kernel)

def box27704_2_gram13 : Tree 12 := .split 13 0x954095415421a490913090834281a051a0215021918082308130 0 8 (89639644920329) box27704_2_gram14 box27704_2_gram15
private theorem box27704_2_gram13_checked : box27704_2_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box27704_2_gram13_run box27704_2_gram13_left_eq box27704_2_gram13_right_eq box27704_2_gram14_checked box27704_2_gram15_checked

def box27704_2_gram11 : Tree 12 := .split 23 0xa1b5ba81b132428152613210b26361322130612032106053502121303210b2655263523121303210213032102130 0 8 (66588335732533) box27704_2_gram12 box27704_2_gram13
private theorem box27704_2_gram11_checked : box27704_2_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_2_gram11_run box27704_2_gram11_left_eq box27704_2_gram11_right_eq box27704_2_gram12_checked box27704_2_gram13_checked

def box27704_2_gram1 : Tree 12 := .split 0 0x0 2 3 (82651441773904) box27704_2_gram2 box27704_2_gram11
private theorem box27704_2_gram1_checked : box27704_2_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_2_gram1_run box27704_2_gram1_left_eq box27704_2_gram1_right_eq box27704_2_gram2_checked box27704_2_gram11_checked

private theorem box27704_2_gram16_run : box27704_2_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_2_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_2_gram0_right

private def box27704_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram0_right 0 0 2 3 (82651441773904) false).map Grid.toRows)
private def box27704_2_gram16_left : Option (Grid 12) := box27704_2_gram16_leftRows.map Grid.ofRows
private theorem box27704_2_gram16_left_eq : splitChild? row27704Orientation.signs box27704_2_gram0_right 0 0 2 3 (82651441773904) false = box27704_2_gram16_left := by decide +kernel

private def box27704_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram0_right 0 0 2 3 (82651441773904) true).map Grid.toRows)
private def box27704_2_gram16_right : Option (Grid 12) := box27704_2_gram16_rightRows.map Grid.ofRows
private theorem box27704_2_gram16_right_eq : splitChild? row27704Orientation.signs box27704_2_gram0_right 0 0 2 3 (82651441773904) true = box27704_2_gram16_right := by decide +kernel

private def box27704_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram16_left.bind (run row27704Orientation.signs 2 0x52b6b263))).map Grid.toRows)
private def box27704_2_gram17_run0 : Option (Grid 12) := box27704_2_gram17_run0Rows.map Grid.ofRows
private theorem box27704_2_gram17_run0_eq : (box27704_2_gram16_left.bind (run row27704Orientation.signs 2 0x52b6b263)) = box27704_2_gram17_run0 := by decide +kernel

private theorem box27704_2_gram17_run : box27704_2_gram16_left.bind (run row27704Orientation.signs 2 0x52b6b263) = box27704_2_gram17_run0 :=
  box27704_2_gram17_run0_eq

private def box27704_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram17_run0 0 0 0 8 (158793572483719) false).map Grid.toRows)
private def box27704_2_gram17_left : Option (Grid 12) := box27704_2_gram17_leftRows.map Grid.ofRows
private theorem box27704_2_gram17_left_eq : splitChild? row27704Orientation.signs box27704_2_gram17_run0 0 0 0 8 (158793572483719) false = box27704_2_gram17_left := by decide +kernel

private def box27704_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram17_run0 0 0 0 8 (158793572483719) true).map Grid.toRows)
private def box27704_2_gram17_right : Option (Grid 12) := box27704_2_gram17_rightRows.map Grid.ofRows
private theorem box27704_2_gram17_right_eq : splitChild? row27704Orientation.signs box27704_2_gram17_run0 0 0 0 8 (158793572483719) true = box27704_2_gram17_right := by decide +kernel

private def box27704_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram17_left.bind (run row27704Orientation.signs 5 0xa490a083908343808130))).map Grid.toRows)
private def box27704_2_gram18_run0 : Option (Grid 12) := box27704_2_gram18_run0Rows.map Grid.ofRows
private theorem box27704_2_gram18_run0_eq : (box27704_2_gram17_left.bind (run row27704Orientation.signs 5 0xa490a083908343808130)) = box27704_2_gram18_run0 := by decide +kernel

private theorem box27704_2_gram18_run : box27704_2_gram17_left.bind (run row27704Orientation.signs 5 0xa490a083908343808130) = box27704_2_gram18_run0 :=
  box27704_2_gram18_run0_eq

private def box27704_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram18_run0 0 0 2 3 (49202485848895) false).map Grid.toRows)
private def box27704_2_gram18_left : Option (Grid 12) := box27704_2_gram18_leftRows.map Grid.ofRows
private theorem box27704_2_gram18_left_eq : splitChild? row27704Orientation.signs box27704_2_gram18_run0 0 0 2 3 (49202485848895) false = box27704_2_gram18_left := by decide +kernel

private def box27704_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram18_run0 0 0 2 3 (49202485848895) true).map Grid.toRows)
private def box27704_2_gram18_right : Option (Grid 12) := box27704_2_gram18_rightRows.map Grid.ofRows
private theorem box27704_2_gram18_right_eq : splitChild? row27704Orientation.signs box27704_2_gram18_run0 0 0 2 3 (49202485848895) true = box27704_2_gram18_right := by decide +kernel

private def box27704_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram18_left.bind (run row27704Orientation.signs 17 0x42a7a481a251a1b5ba81b451b053b132b05154102153b132503252b3b26352302130))).map Grid.toRows)
private def box27704_2_gram19_run0 : Option (Grid 12) := box27704_2_gram19_run0Rows.map Grid.ofRows
private theorem box27704_2_gram19_run0_eq : (box27704_2_gram18_left.bind (run row27704Orientation.signs 17 0x42a7a481a251a1b5ba81b451b053b132b05154102153b132503252b3b26352302130)) = box27704_2_gram19_run0 := by decide +kernel

private theorem box27704_2_gram19_run : box27704_2_gram18_left.bind (run row27704Orientation.signs 17 0x42a7a481a251a1b5ba81b451b053b132b05154102153b132503252b3b26352302130) = box27704_2_gram19_run0 :=
  box27704_2_gram19_run0_eq

private def box27704_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram19_run0 0 0 0 8 (135742263295922) false).map Grid.toRows)
private def box27704_2_gram19_left : Option (Grid 12) := box27704_2_gram19_leftRows.map Grid.ofRows
private theorem box27704_2_gram19_left_eq : splitChild? row27704Orientation.signs box27704_2_gram19_run0 0 0 0 8 (135742263295922) false = box27704_2_gram19_left := by decide +kernel

private def box27704_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram19_run0 0 0 0 8 (135742263295922) true).map Grid.toRows)
private def box27704_2_gram19_right : Option (Grid 12) := box27704_2_gram19_rightRows.map Grid.ofRows
private theorem box27704_2_gram19_right_eq : splitChild? row27704Orientation.signs box27704_2_gram19_run0 0 0 0 8 (135742263295922) true = box27704_2_gram19_right := by decide +kernel

private def box27704_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram19_left.bind (run row27704Orientation.signs 25 0x50b4b05454b340b2b482b382b082824042a7a281849082b4b4504081b45154b0b09842a79083b482b481a481423182308130))).map Grid.toRows)
private def box27704_2_gram20_run0 : Option (Grid 12) := box27704_2_gram20_run0Rows.map Grid.ofRows
private theorem box27704_2_gram20_run0_eq : (box27704_2_gram19_left.bind (run row27704Orientation.signs 25 0x50b4b05454b340b2b482b382b082824042a7a281849082b4b4504081b45154b0b09842a79083b482b481a481423182308130)) = box27704_2_gram20_run0 := by decide +kernel

private theorem box27704_2_gram20_run : box27704_2_gram19_left.bind (run row27704Orientation.signs 25 0x50b4b05454b340b2b482b382b082824042a7a281849082b4b4504081b45154b0b09842a79083b482b481a481423182308130) = box27704_2_gram20_run0 :=
  box27704_2_gram20_run0_eq

def box27704_2_gram20 : Tree 12 := .close 25 0x50b4b05454b340b2b482b382b082824042a7a281849082b4b4504081b45154b0b09842a79083b482b481a481423182308130
private theorem box27704_2_gram20_checked : box27704_2_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box27704_2_gram20_run (by decide +kernel)

private def box27704_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram19_right.bind (run row27704Orientation.signs 32 0x82a582b4a27452747563a4727642a481a281854154b042b0b45082b47394a27464b38193b053b4324391509195b042b0b490b980b4509140913095b8b09842a79083b481a481a28140818541b980918082308130))).map Grid.toRows)
private def box27704_2_gram21_run0 : Option (Grid 12) := box27704_2_gram21_run0Rows.map Grid.ofRows
private theorem box27704_2_gram21_run0_eq : (box27704_2_gram19_right.bind (run row27704Orientation.signs 32 0x82a582b4a27452747563a4727642a481a281854154b042b0b45082b47394a27464b38193b053b4324391509195b042b0b490b980b4509140913095b8b09842a79083b481a481a28140818541b980918082308130)) = box27704_2_gram21_run0 := by decide +kernel

private def box27704_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram21_run0.bind (run row27704Orientation.signs 10 0x82a582b4a27452747563a4727642a481a2818541))).map Grid.toRows)
private def box27704_2_gram21_run32 : Option (Grid 12) := box27704_2_gram21_run32Rows.map Grid.ofRows
private theorem box27704_2_gram21_run32_eq : (box27704_2_gram21_run0.bind (run row27704Orientation.signs 10 0x82a582b4a27452747563a4727642a481a2818541)) = box27704_2_gram21_run32 := by decide +kernel

private theorem box27704_2_gram21_run : box27704_2_gram19_right.bind (run row27704Orientation.signs 42 0x82a582b4a27452747563a4727642a481a281854154b042b0b45082b47394a27464b38193b053b4324391509195b042b0b490b980b4509140913095b8b09842a79083b481a481a28140818541b980918082308130) = box27704_2_gram21_run32 :=
  run_from_eq row27704Orientation.signs 32 10 0x82a582b4a27452747563a4727642a481a281854154b042b0b45082b47394a27464b38193b053b4324391509195b042b0b490b980b4509140913095b8b09842a79083b481a481a28140818541b980918082308130 box27704_2_gram21_run0_eq (box27704_2_gram21_run32_eq)

def box27704_2_gram21 : Tree 12 := .close 42 0x82a582b4a27452747563a4727642a481a281854154b042b0b45082b47394a27464b38193b053b4324391509195b042b0b490b980b4509140913095b8b09842a79083b481a481a28140818541b980918082308130
private theorem box27704_2_gram21_checked : box27704_2_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box27704_2_gram21_run (by decide +kernel)

def box27704_2_gram19 : Tree 12 := .split 17 0x42a7a481a251a1b5ba81b451b053b132b05154102153b132503252b3b26352302130 0 8 (135742263295922) box27704_2_gram20 box27704_2_gram21
private theorem box27704_2_gram19_checked : box27704_2_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box27704_2_gram19_run box27704_2_gram19_left_eq box27704_2_gram19_right_eq box27704_2_gram20_checked box27704_2_gram21_checked

private def box27704_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram18_right.bind (run row27704Orientation.signs 11 0x42a7a481a281a1b5a283ba8182b3b132423182302130))).map Grid.toRows)
private def box27704_2_gram22_run0 : Option (Grid 12) := box27704_2_gram22_run0Rows.map Grid.ofRows
private theorem box27704_2_gram22_run0_eq : (box27704_2_gram18_right.bind (run row27704Orientation.signs 11 0x42a7a481a281a1b5a283ba8182b3b132423182302130)) = box27704_2_gram22_run0 := by decide +kernel

private theorem box27704_2_gram22_run : box27704_2_gram18_right.bind (run row27704Orientation.signs 11 0x42a7a481a281a1b5a283ba8182b3b132423182302130) = box27704_2_gram22_run0 :=
  box27704_2_gram22_run0_eq

def box27704_2_gram22 : Tree 12 := .close 11 0x42a7a481a281a1b5a283ba8182b3b132423182302130
private theorem box27704_2_gram22_checked : box27704_2_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box27704_2_gram22_run (by decide +kernel)

def box27704_2_gram18 : Tree 12 := .split 5 0xa490a083908343808130 2 3 (49202485848895) box27704_2_gram19 box27704_2_gram22
private theorem box27704_2_gram18_checked : box27704_2_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box27704_2_gram18_run box27704_2_gram18_left_eq box27704_2_gram18_right_eq box27704_2_gram19_checked box27704_2_gram22_checked

private def box27704_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram17_right.bind (run row27704Orientation.signs 6 0xa490b083a083908391808130))).map Grid.toRows)
private def box27704_2_gram23_run0 : Option (Grid 12) := box27704_2_gram23_run0Rows.map Grid.ofRows
private theorem box27704_2_gram23_run0_eq : (box27704_2_gram17_right.bind (run row27704Orientation.signs 6 0xa490b083a083908391808130)) = box27704_2_gram23_run0 := by decide +kernel

private theorem box27704_2_gram23_run : box27704_2_gram17_right.bind (run row27704Orientation.signs 6 0xa490b083a083908391808130) = box27704_2_gram23_run0 :=
  box27704_2_gram23_run0_eq

private def box27704_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram23_run0 0 0 2 3 (49202485848895) false).map Grid.toRows)
private def box27704_2_gram23_left : Option (Grid 12) := box27704_2_gram23_leftRows.map Grid.ofRows
private theorem box27704_2_gram23_left_eq : splitChild? row27704Orientation.signs box27704_2_gram23_run0 0 0 2 3 (49202485848895) false = box27704_2_gram23_left := by decide +kernel

private def box27704_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_2_gram23_run0 0 0 2 3 (49202485848895) true).map Grid.toRows)
private def box27704_2_gram23_right : Option (Grid 12) := box27704_2_gram23_rightRows.map Grid.ofRows
private theorem box27704_2_gram23_right_eq : splitChild? row27704Orientation.signs box27704_2_gram23_run0 0 0 2 3 (49202485848895) true = box27704_2_gram23_right := by decide +kernel

private def box27704_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram23_left.bind (run row27704Orientation.signs 32 0x803232b182a1a28182b021b0b240b140b420b41042a7a1b5a2744093b0839083b05343b2a472b132ba81a481a28153b082b042b0b490b450b35021508130541042a7a1b582b352b380b350b3b083b263b053b132ba81a481a251b490b980b3502150a1b550b3b053b132ba81b0512153b132503252b3b26352302130))).map Grid.toRows)
private def box27704_2_gram24_run0 : Option (Grid 12) := box27704_2_gram24_run0Rows.map Grid.ofRows
private theorem box27704_2_gram24_run0_eq : (box27704_2_gram23_left.bind (run row27704Orientation.signs 32 0x803232b182a1a28182b021b0b240b140b420b41042a7a1b5a2744093b0839083b05343b2a472b132ba81a481a28153b082b042b0b490b450b35021508130541042a7a1b582b352b380b350b3b083b263b053b132ba81a481a251b490b980b3502150a1b550b3b053b132ba81b0512153b132503252b3b26352302130)) = box27704_2_gram24_run0 := by decide +kernel

private def box27704_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram24_run0.bind (run row27704Orientation.signs 30 0x803232b182a1a28182b021b0b240b140b420b41042a7a1b5a2744093b0839083b05343b2a472b132ba81a481a28153b082b042b0b490b450b3502150))).map Grid.toRows)
private def box27704_2_gram24_run32 : Option (Grid 12) := box27704_2_gram24_run32Rows.map Grid.ofRows
private theorem box27704_2_gram24_run32_eq : (box27704_2_gram24_run0.bind (run row27704Orientation.signs 30 0x803232b182a1a28182b021b0b240b140b420b41042a7a1b5a2744093b0839083b05343b2a472b132ba81a481a28153b082b042b0b490b450b3502150)) = box27704_2_gram24_run32 := by decide +kernel

private theorem box27704_2_gram24_run : box27704_2_gram23_left.bind (run row27704Orientation.signs 62 0x803232b182a1a28182b021b0b240b140b420b41042a7a1b5a2744093b0839083b05343b2a472b132ba81a481a28153b082b042b0b490b450b35021508130541042a7a1b582b352b380b350b3b083b263b053b132ba81a481a251b490b980b3502150a1b550b3b053b132ba81b0512153b132503252b3b26352302130) = box27704_2_gram24_run32 :=
  run_from_eq row27704Orientation.signs 32 30 0x803232b182a1a28182b021b0b240b140b420b41042a7a1b5a2744093b0839083b05343b2a472b132ba81a481a28153b082b042b0b490b450b35021508130541042a7a1b582b352b380b350b3b083b263b053b132ba81a481a251b490b980b3502150a1b550b3b053b132ba81b0512153b132503252b3b26352302130 box27704_2_gram24_run0_eq (box27704_2_gram24_run32_eq)

def box27704_2_gram24 : Tree 12 := .close 62 0x803232b182a1a28182b021b0b240b140b420b41042a7a1b5a2744093b0839083b05343b2a472b132ba81a481a28153b082b042b0b490b450b35021508130541042a7a1b582b352b380b350b3b083b263b053b132ba81a481a251b490b980b3502150a1b550b3b053b132ba81b0512153b132503252b3b26352302130
private theorem box27704_2_gram24_checked : box27704_2_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box27704_2_gram24_run (by decide +kernel)

private def box27704_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram23_right.bind (run row27704Orientation.signs 7 0x1093914091309132928182302130))).map Grid.toRows)
private def box27704_2_gram25_run0 : Option (Grid 12) := box27704_2_gram25_run0Rows.map Grid.ofRows
private theorem box27704_2_gram25_run0_eq : (box27704_2_gram23_right.bind (run row27704Orientation.signs 7 0x1093914091309132928182302130)) = box27704_2_gram25_run0 := by decide +kernel

private theorem box27704_2_gram25_run : box27704_2_gram23_right.bind (run row27704Orientation.signs 7 0x1093914091309132928182302130) = box27704_2_gram25_run0 :=
  box27704_2_gram25_run0_eq

def box27704_2_gram25 : Tree 12 := .close 7 0x1093914091309132928182302130
private theorem box27704_2_gram25_checked : box27704_2_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box27704_2_gram25_run (by decide +kernel)

def box27704_2_gram23 : Tree 12 := .split 6 0xa490b083a083908391808130 2 3 (49202485848895) box27704_2_gram24 box27704_2_gram25
private theorem box27704_2_gram23_checked : box27704_2_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box27704_2_gram23_run box27704_2_gram23_left_eq box27704_2_gram23_right_eq box27704_2_gram24_checked box27704_2_gram25_checked

def box27704_2_gram17 : Tree 12 := .split 2 0x52b6b263 0 8 (158793572483719) box27704_2_gram18 box27704_2_gram23
private theorem box27704_2_gram17_checked : box27704_2_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box27704_2_gram17_run box27704_2_gram17_left_eq box27704_2_gram17_right_eq box27704_2_gram18_checked box27704_2_gram23_checked

private def box27704_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_2_gram16_right.bind (run row27704Orientation.signs 29 0x42a7a274a472a29142814231a49043803210a1b59283a0839083ba92a082b132913280322130321082b3b283a283928321303210b98282302130))).map Grid.toRows)
private def box27704_2_gram26_run0 : Option (Grid 12) := box27704_2_gram26_run0Rows.map Grid.ofRows
private theorem box27704_2_gram26_run0_eq : (box27704_2_gram16_right.bind (run row27704Orientation.signs 29 0x42a7a274a472a29142814231a49043803210a1b59283a0839083ba92a082b132913280322130321082b3b283a283928321303210b98282302130)) = box27704_2_gram26_run0 := by decide +kernel

private theorem box27704_2_gram26_run : box27704_2_gram16_right.bind (run row27704Orientation.signs 29 0x42a7a274a472a29142814231a49043803210a1b59283a0839083ba92a082b132913280322130321082b3b283a283928321303210b98282302130) = box27704_2_gram26_run0 :=
  box27704_2_gram26_run0_eq

def box27704_2_gram26 : Tree 12 := .close 29 0x42a7a274a472a29142814231a49043803210a1b59283a0839083ba92a082b132913280322130321082b3b283a283928321303210b98282302130
private theorem box27704_2_gram26_checked : box27704_2_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27704_2_gram26_run (by decide +kernel)

def box27704_2_gram16 : Tree 12 := .split 0 0x0 2 3 (82651441773904) box27704_2_gram17 box27704_2_gram26
private theorem box27704_2_gram16_checked : box27704_2_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_2_gram16_run box27704_2_gram16_left_eq box27704_2_gram16_right_eq box27704_2_gram17_checked box27704_2_gram26_checked

def box27704_2_gram0 : Tree 12 := .split 3 0x321065b32130 0 8 (112690954108126) box27704_2_gram1 box27704_2_gram16
private theorem box27704_2_gram0_checked : box27704_2_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_2_start = true :=
  Tree.checkToFrom_split_eq box27704_2_gram0_run box27704_2_gram0_left_eq box27704_2_gram0_right_eq box27704_2_gram1_checked box27704_2_gram16_checked

def box27704_2 : CoherenceTree 12 := .box box27704_2_gram0

theorem box27704_2_checked : box27704_2.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27704_2_gram0)
    box27704_2_start_eq box27704_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
