module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27688_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27688_8_start : Option (Grid 12) := box27688_8_startRows.map Grid.ofRows
private theorem box27688_8_start_eq : (some (angleStart row27688Pattern row27688Cuts (206743370393976, 207112806300908))) = box27688_8_start := by decide +kernel

private def box27688_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_start.bind (run row27688Orientation.signs 9 0x76b2321073a8b276438597b4508480545481))).map Grid.toRows)
private def box27688_8_gram0_run0 : Option (Grid 12) := box27688_8_gram0_run0Rows.map Grid.ofRows
private theorem box27688_8_gram0_run0_eq : (box27688_8_start.bind (run row27688Orientation.signs 9 0x76b2321073a8b276438597b4508480545481)) = box27688_8_gram0_run0 := by decide +kernel

private theorem box27688_8_gram0_run : box27688_8_start.bind (run row27688Orientation.signs 9 0x76b2321073a8b276438597b4508480545481) = box27688_8_gram0_run0 :=
  box27688_8_gram0_run0_eq

private def box27688_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram0_run0 0 0 1 7 (-114671920349500) false).map Grid.toRows)
private def box27688_8_gram0_left : Option (Grid 12) := box27688_8_gram0_leftRows.map Grid.ofRows
private theorem box27688_8_gram0_left_eq : splitChild? row27688Orientation.signs box27688_8_gram0_run0 0 0 1 7 (-114671920349500) false = box27688_8_gram0_left := by decide +kernel

private def box27688_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram0_run0 0 0 1 7 (-114671920349500) true).map Grid.toRows)
private def box27688_8_gram0_right : Option (Grid 12) := box27688_8_gram0_rightRows.map Grid.ofRows
private theorem box27688_8_gram0_right_eq : splitChild? row27688Orientation.signs box27688_8_gram0_run0 0 0 1 7 (-114671920349500) true = box27688_8_gram0_right := by decide +kernel

private def box27688_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram0_left.bind (run row27688Orientation.signs 4 0x3210213032717341))).map Grid.toRows)
private def box27688_8_gram1_run0 : Option (Grid 12) := box27688_8_gram1_run0Rows.map Grid.ofRows
private theorem box27688_8_gram1_run0_eq : (box27688_8_gram0_left.bind (run row27688Orientation.signs 4 0x3210213032717341)) = box27688_8_gram1_run0 := by decide +kernel

private theorem box27688_8_gram1_run : box27688_8_gram0_left.bind (run row27688Orientation.signs 4 0x3210213032717341) = box27688_8_gram1_run0 :=
  box27688_8_gram1_run0_eq

private def box27688_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram1_run0 0 0 3 7 (76815389135828) false).map Grid.toRows)
private def box27688_8_gram1_left : Option (Grid 12) := box27688_8_gram1_leftRows.map Grid.ofRows
private theorem box27688_8_gram1_left_eq : splitChild? row27688Orientation.signs box27688_8_gram1_run0 0 0 3 7 (76815389135828) false = box27688_8_gram1_left := by decide +kernel

private def box27688_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram1_run0 0 0 3 7 (76815389135828) true).map Grid.toRows)
private def box27688_8_gram1_right : Option (Grid 12) := box27688_8_gram1_rightRows.map Grid.ofRows
private theorem box27688_8_gram1_right_eq : splitChild? row27688Orientation.signs box27688_8_gram1_run0 0 0 3 7 (76815389135828) true = box27688_8_gram1_right := by decide +kernel

private theorem box27688_8_gram2_run : box27688_8_gram1_left.bind (run row27688Orientation.signs 0 0x0) = box27688_8_gram1_left :=
  run_from_zero row27688Orientation.signs 0 box27688_8_gram1_left

private def box27688_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram1_left 0 0 1 7 (-152401735587451) false).map Grid.toRows)
private def box27688_8_gram2_left : Option (Grid 12) := box27688_8_gram2_leftRows.map Grid.ofRows
private theorem box27688_8_gram2_left_eq : splitChild? row27688Orientation.signs box27688_8_gram1_left 0 0 1 7 (-152401735587451) false = box27688_8_gram2_left := by decide +kernel

private def box27688_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram1_left 0 0 1 7 (-152401735587451) true).map Grid.toRows)
private def box27688_8_gram2_right : Option (Grid 12) := box27688_8_gram2_rightRows.map Grid.ofRows
private theorem box27688_8_gram2_right_eq : splitChild? row27688Orientation.signs box27688_8_gram1_left 0 0 1 7 (-152401735587451) true = box27688_8_gram2_right := by decide +kernel

private def box27688_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram2_left.bind (run row27688Orientation.signs 10 0x21a5a175527321737382a1727132827132717531))).map Grid.toRows)
private def box27688_8_gram3_run0 : Option (Grid 12) := box27688_8_gram3_run0Rows.map Grid.ofRows
private theorem box27688_8_gram3_run0_eq : (box27688_8_gram2_left.bind (run row27688Orientation.signs 10 0x21a5a175527321737382a1727132827132717531)) = box27688_8_gram3_run0 := by decide +kernel

private theorem box27688_8_gram3_run : box27688_8_gram2_left.bind (run row27688Orientation.signs 10 0x21a5a175527321737382a1727132827132717531) = box27688_8_gram3_run0 :=
  box27688_8_gram3_run0_eq

def box27688_8_gram3 : Tree 12 := .close 10 0x21a5a175527321737382a1727132827132717531
private theorem box27688_8_gram3_checked : box27688_8_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_8_gram3_run (by decide +kernel)

private theorem box27688_8_gram4_run : box27688_8_gram2_right.bind (run row27688Orientation.signs 0 0x0) = box27688_8_gram2_right :=
  run_from_zero row27688Orientation.signs 0 box27688_8_gram2_right

private def box27688_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram2_right 0 0 3 7 (49523211766960) false).map Grid.toRows)
private def box27688_8_gram4_left : Option (Grid 12) := box27688_8_gram4_leftRows.map Grid.ofRows
private theorem box27688_8_gram4_left_eq : splitChild? row27688Orientation.signs box27688_8_gram2_right 0 0 3 7 (49523211766960) false = box27688_8_gram4_left := by decide +kernel

private def box27688_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram2_right 0 0 3 7 (49523211766960) true).map Grid.toRows)
private def box27688_8_gram4_right : Option (Grid 12) := box27688_8_gram4_rightRows.map Grid.ofRows
private theorem box27688_8_gram4_right_eq : splitChild? row27688Orientation.signs box27688_8_gram2_right 0 0 3 7 (49523211766960) true = box27688_8_gram4_right := by decide +kernel

private theorem box27688_8_gram5_run : box27688_8_gram4_left.bind (run row27688Orientation.signs 0 0x0) = box27688_8_gram4_left :=
  run_from_zero row27688Orientation.signs 0 box27688_8_gram4_left

private def box27688_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram4_left 0 0 1 7 (-133536827968476) false).map Grid.toRows)
private def box27688_8_gram5_left : Option (Grid 12) := box27688_8_gram5_leftRows.map Grid.ofRows
private theorem box27688_8_gram5_left_eq : splitChild? row27688Orientation.signs box27688_8_gram4_left 0 0 1 7 (-133536827968476) false = box27688_8_gram5_left := by decide +kernel

private def box27688_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram4_left 0 0 1 7 (-133536827968476) true).map Grid.toRows)
private def box27688_8_gram5_right : Option (Grid 12) := box27688_8_gram5_rightRows.map Grid.ofRows
private theorem box27688_8_gram5_right_eq : splitChild? row27688Orientation.signs box27688_8_gram4_left 0 0 1 7 (-133536827968476) true = box27688_8_gram5_right := by decide +kernel

private def box27688_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram5_left.bind (run row27688Orientation.signs 11 0x97403210213032102130321021734371327175317031))).map Grid.toRows)
private def box27688_8_gram6_run0 : Option (Grid 12) := box27688_8_gram6_run0Rows.map Grid.ofRows
private theorem box27688_8_gram6_run0_eq : (box27688_8_gram5_left.bind (run row27688Orientation.signs 11 0x97403210213032102130321021734371327175317031)) = box27688_8_gram6_run0 := by decide +kernel

private theorem box27688_8_gram6_run : box27688_8_gram5_left.bind (run row27688Orientation.signs 11 0x97403210213032102130321021734371327175317031) = box27688_8_gram6_run0 :=
  box27688_8_gram6_run0_eq

private def box27688_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram6_run0 0 0 3 7 (35877123082526) false).map Grid.toRows)
private def box27688_8_gram6_left : Option (Grid 12) := box27688_8_gram6_leftRows.map Grid.ofRows
private theorem box27688_8_gram6_left_eq : splitChild? row27688Orientation.signs box27688_8_gram6_run0 0 0 3 7 (35877123082526) false = box27688_8_gram6_left := by decide +kernel

private def box27688_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram6_run0 0 0 3 7 (35877123082526) true).map Grid.toRows)
private def box27688_8_gram6_right : Option (Grid 12) := box27688_8_gram6_rightRows.map Grid.ofRows
private theorem box27688_8_gram6_right_eq : splitChild? row27688Orientation.signs box27688_8_gram6_run0 0 0 3 7 (35877123082526) true = box27688_8_gram6_right := by decide +kernel

private def box27688_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram6_left.bind (run row27688Orientation.signs 32 0xb763b75376325321632063b9b397609752b6b37576b3b5a375a39673b573b273907376b275219740632053bab397b27652a3b573b2739073403163219740b397a387907343717031403160214370))).map Grid.toRows)
private def box27688_8_gram7_run0 : Option (Grid 12) := box27688_8_gram7_run0Rows.map Grid.ofRows
private theorem box27688_8_gram7_run0_eq : (box27688_8_gram6_left.bind (run row27688Orientation.signs 32 0xb763b75376325321632063b9b397609752b6b37576b3b5a375a39673b573b273907376b275219740632053bab397b27652a3b573b2739073403163219740b397a387907343717031403160214370)) = box27688_8_gram7_run0 := by decide +kernel

private def box27688_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram7_run0.bind (run row27688Orientation.signs 7 0xb763b75376325321632063b9b397))).map Grid.toRows)
private def box27688_8_gram7_run32 : Option (Grid 12) := box27688_8_gram7_run32Rows.map Grid.ofRows
private theorem box27688_8_gram7_run32_eq : (box27688_8_gram7_run0.bind (run row27688Orientation.signs 7 0xb763b75376325321632063b9b397)) = box27688_8_gram7_run32 := by decide +kernel

private theorem box27688_8_gram7_run : box27688_8_gram6_left.bind (run row27688Orientation.signs 39 0xb763b75376325321632063b9b397609752b6b37576b3b5a375a39673b573b273907376b275219740632053bab397b27652a3b573b2739073403163219740b397a387907343717031403160214370) = box27688_8_gram7_run32 :=
  run_from_eq row27688Orientation.signs 32 7 0xb763b75376325321632063b9b397609752b6b37576b3b5a375a39673b573b273907376b275219740632053bab397b27652a3b573b2739073403163219740b397a387907343717031403160214370 box27688_8_gram7_run0_eq (box27688_8_gram7_run32_eq)

def box27688_8_gram7 : Tree 12 := .close 39 0xb763b75376325321632063b9b397609752b6b37576b3b5a375a39673b573b273907376b275219740632053bab397b27652a3b573b2739073403163219740b397a387907343717031403160214370
private theorem box27688_8_gram7_checked : box27688_8_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27688_8_gram7_run (by decide +kernel)

private def box27688_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram6_right.bind (run row27688Orientation.signs 2 0x53a7a387))).map Grid.toRows)
private def box27688_8_gram8_run0 : Option (Grid 12) := box27688_8_gram8_run0Rows.map Grid.ofRows
private theorem box27688_8_gram8_run0_eq : (box27688_8_gram6_right.bind (run row27688Orientation.signs 2 0x53a7a387)) = box27688_8_gram8_run0 := by decide +kernel

private theorem box27688_8_gram8_run : box27688_8_gram6_right.bind (run row27688Orientation.signs 2 0x53a7a387) = box27688_8_gram8_run0 :=
  box27688_8_gram8_run0_eq

def box27688_8_gram8 : Tree 12 := .close 2 0x53a7a387
private theorem box27688_8_gram8_checked : box27688_8_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram8_run (by decide +kernel)

def box27688_8_gram6 : Tree 12 := .split 11 0x97403210213032102130321021734371327175317031 3 7 (35877123082526) box27688_8_gram7 box27688_8_gram8
private theorem box27688_8_gram6_checked : box27688_8_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram6_run box27688_8_gram6_left_eq box27688_8_gram6_right_eq box27688_8_gram7_checked box27688_8_gram8_checked

private theorem box27688_8_gram9_run : box27688_8_gram5_right.bind (run row27688Orientation.signs 0 0x0) = box27688_8_gram5_right :=
  run_from_zero row27688Orientation.signs 0 box27688_8_gram5_right

private def box27688_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram5_right 0 0 3 7 (35877123082526) false).map Grid.toRows)
private def box27688_8_gram9_left : Option (Grid 12) := box27688_8_gram9_leftRows.map Grid.ofRows
private theorem box27688_8_gram9_left_eq : splitChild? row27688Orientation.signs box27688_8_gram5_right 0 0 3 7 (35877123082526) false = box27688_8_gram9_left := by decide +kernel

private def box27688_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram5_right 0 0 3 7 (35877123082526) true).map Grid.toRows)
private def box27688_8_gram9_right : Option (Grid 12) := box27688_8_gram9_rightRows.map Grid.ofRows
private theorem box27688_8_gram9_right_eq : splitChild? row27688Orientation.signs box27688_8_gram5_right 0 0 3 7 (35877123082526) true = box27688_8_gram9_right := by decide +kernel

private def box27688_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram9_left.bind (run row27688Orientation.signs 8 0xb193b397917397404031a38743717031))).map Grid.toRows)
private def box27688_8_gram10_run0 : Option (Grid 12) := box27688_8_gram10_run0Rows.map Grid.ofRows
private theorem box27688_8_gram10_run0_eq : (box27688_8_gram9_left.bind (run row27688Orientation.signs 8 0xb193b397917397404031a38743717031)) = box27688_8_gram10_run0 := by decide +kernel

private theorem box27688_8_gram10_run : box27688_8_gram9_left.bind (run row27688Orientation.signs 8 0xb193b397917397404031a38743717031) = box27688_8_gram10_run0 :=
  box27688_8_gram10_run0_eq

private def box27688_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram10_run0 0 0 1 7 (-124104374158988) false).map Grid.toRows)
private def box27688_8_gram10_left : Option (Grid 12) := box27688_8_gram10_leftRows.map Grid.ofRows
private theorem box27688_8_gram10_left_eq : splitChild? row27688Orientation.signs box27688_8_gram10_run0 0 0 1 7 (-124104374158988) false = box27688_8_gram10_left := by decide +kernel

private def box27688_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram10_run0 0 0 1 7 (-124104374158988) true).map Grid.toRows)
private def box27688_8_gram10_right : Option (Grid 12) := box27688_8_gram10_rightRows.map Grid.ofRows
private theorem box27688_8_gram10_right_eq : splitChild? row27688Orientation.signs box27688_8_gram10_run0 0 0 1 7 (-124104374158988) true = box27688_8_gram10_right := by decide +kernel

private def box27688_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram10_left.bind (run row27688Orientation.signs 32 0xb431b490b397b1a5a17575b3b5a375a3b573b0739073b0626052b37175315031974053bab39752b6b276b1a552a3b573b273b173907375639740321053ba63b9b397967390734031637097402130632032106097a1875083b573a173217390738073a17263714371327175317031))).map Grid.toRows)
private def box27688_8_gram11_run0 : Option (Grid 12) := box27688_8_gram11_run0Rows.map Grid.ofRows
private theorem box27688_8_gram11_run0_eq : (box27688_8_gram10_left.bind (run row27688Orientation.signs 32 0xb431b490b397b1a5a17575b3b5a375a3b573b0739073b0626052b37175315031974053bab39752b6b276b1a552a3b573b273b173907375639740321053ba63b9b397967390734031637097402130632032106097a1875083b573a173217390738073a17263714371327175317031)) = box27688_8_gram11_run0 := by decide +kernel

private def box27688_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram11_run0.bind (run row27688Orientation.signs 23 0xb431b490b397b1a5a17575b3b5a375a3b573b0739073b0626052b37175315031974053bab39752b6b276b1a552a3))).map Grid.toRows)
private def box27688_8_gram11_run32 : Option (Grid 12) := box27688_8_gram11_run32Rows.map Grid.ofRows
private theorem box27688_8_gram11_run32_eq : (box27688_8_gram11_run0.bind (run row27688Orientation.signs 23 0xb431b490b397b1a5a17575b3b5a375a3b573b0739073b0626052b37175315031974053bab39752b6b276b1a552a3)) = box27688_8_gram11_run32 := by decide +kernel

private theorem box27688_8_gram11_run : box27688_8_gram10_left.bind (run row27688Orientation.signs 55 0xb431b490b397b1a5a17575b3b5a375a3b573b0739073b0626052b37175315031974053bab39752b6b276b1a552a3b573b273b173907375639740321053ba63b9b397967390734031637097402130632032106097a1875083b573a173217390738073a17263714371327175317031) = box27688_8_gram11_run32 :=
  run_from_eq row27688Orientation.signs 32 23 0xb431b490b397b1a5a17575b3b5a375a3b573b0739073b0626052b37175315031974053bab39752b6b276b1a552a3b573b273b173907375639740321053ba63b9b397967390734031637097402130632032106097a1875083b573a173217390738073a17263714371327175317031 box27688_8_gram11_run0_eq (box27688_8_gram11_run32_eq)

def box27688_8_gram11 : Tree 12 := .close 55 0xb431b490b397b1a5a17575b3b5a375a3b573b0739073b0626052b37175315031974053bab39752b6b276b1a552a3b573b273b173907375639740321053ba63b9b397967390734031637097402130632032106097a1875083b573a173217390738073a17263714371327175317031
private theorem box27688_8_gram11_checked : box27688_8_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27688_8_gram11_run (by decide +kernel)

private def box27688_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram10_right.bind (run row27688Orientation.signs 30 0x21a5a15252b6b5a3b573b2737532b3717541543153bab39752b6b1a5b273b37197409073403132709740a187b1a5b573b173a1739073437175417031))).map Grid.toRows)
private def box27688_8_gram12_run0 : Option (Grid 12) := box27688_8_gram12_run0Rows.map Grid.ofRows
private theorem box27688_8_gram12_run0_eq : (box27688_8_gram10_right.bind (run row27688Orientation.signs 30 0x21a5a15252b6b5a3b573b2737532b3717541543153bab39752b6b1a5b273b37197409073403132709740a187b1a5b573b173a1739073437175417031)) = box27688_8_gram12_run0 := by decide +kernel

private theorem box27688_8_gram12_run : box27688_8_gram10_right.bind (run row27688Orientation.signs 30 0x21a5a15252b6b5a3b573b2737532b3717541543153bab39752b6b1a5b273b37197409073403132709740a187b1a5b573b173a1739073437175417031) = box27688_8_gram12_run0 :=
  box27688_8_gram12_run0_eq

def box27688_8_gram12 : Tree 12 := .close 30 0x21a5a15252b6b5a3b573b2737532b3717541543153bab39752b6b1a5b273b37197409073403132709740a187b1a5b573b173a1739073437175417031
private theorem box27688_8_gram12_checked : box27688_8_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram12_run (by decide +kernel)

def box27688_8_gram10 : Tree 12 := .split 8 0xb193b397917397404031a38743717031 1 7 (-124104374158988) box27688_8_gram11 box27688_8_gram12
private theorem box27688_8_gram10_checked : box27688_8_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram10_run box27688_8_gram10_left_eq box27688_8_gram10_right_eq box27688_8_gram11_checked box27688_8_gram12_checked

private def box27688_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram9_right.bind (run row27688Orientation.signs 5 0xa37575a353a7a3877531))).map Grid.toRows)
private def box27688_8_gram13_run0 : Option (Grid 12) := box27688_8_gram13_run0Rows.map Grid.ofRows
private theorem box27688_8_gram13_run0_eq : (box27688_8_gram9_right.bind (run row27688Orientation.signs 5 0xa37575a353a7a3877531)) = box27688_8_gram13_run0 := by decide +kernel

private theorem box27688_8_gram13_run : box27688_8_gram9_right.bind (run row27688Orientation.signs 5 0xa37575a353a7a3877531) = box27688_8_gram13_run0 :=
  box27688_8_gram13_run0_eq

def box27688_8_gram13 : Tree 12 := .close 5 0xa37575a353a7a3877531
private theorem box27688_8_gram13_checked : box27688_8_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram13_run (by decide +kernel)

def box27688_8_gram9 : Tree 12 := .split 0 0x0 3 7 (35877123082526) box27688_8_gram10 box27688_8_gram13
private theorem box27688_8_gram9_checked : box27688_8_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_8_gram9_run box27688_8_gram9_left_eq box27688_8_gram9_right_eq box27688_8_gram10_checked box27688_8_gram13_checked

def box27688_8_gram5 : Tree 12 := .split 0 0x0 1 7 (-133536827968476) box27688_8_gram6 box27688_8_gram9
private theorem box27688_8_gram5_checked : box27688_8_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram5_run box27688_8_gram5_left_eq box27688_8_gram5_right_eq box27688_8_gram6_checked box27688_8_gram9_checked

private def box27688_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531))).map Grid.toRows)
private def box27688_8_gram14_run0 : Option (Grid 12) := box27688_8_gram14_run0Rows.map Grid.ofRows
private theorem box27688_8_gram14_run0_eq : (box27688_8_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531)) = box27688_8_gram14_run0 := by decide +kernel

private theorem box27688_8_gram14_run : box27688_8_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531) = box27688_8_gram14_run0 :=
  box27688_8_gram14_run0_eq

def box27688_8_gram14 : Tree 12 := .close 4 0x53a7a38775837531
private theorem box27688_8_gram14_checked : box27688_8_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram14_run (by decide +kernel)

def box27688_8_gram4 : Tree 12 := .split 0 0x0 3 7 (49523211766960) box27688_8_gram5 box27688_8_gram14
private theorem box27688_8_gram4_checked : box27688_8_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_8_gram4_run box27688_8_gram4_left_eq box27688_8_gram4_right_eq box27688_8_gram5_checked box27688_8_gram14_checked

def box27688_8_gram2 : Tree 12 := .split 0 0x0 1 7 (-152401735587451) box27688_8_gram3 box27688_8_gram4
private theorem box27688_8_gram2_checked : box27688_8_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram2_run box27688_8_gram2_left_eq box27688_8_gram2_right_eq box27688_8_gram3_checked box27688_8_gram4_checked

private def box27688_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram1_right.bind (run row27688Orientation.signs 5 0x20755283827332717531))).map Grid.toRows)
private def box27688_8_gram15_run0 : Option (Grid 12) := box27688_8_gram15_run0Rows.map Grid.ofRows
private theorem box27688_8_gram15_run0_eq : (box27688_8_gram1_right.bind (run row27688Orientation.signs 5 0x20755283827332717531)) = box27688_8_gram15_run0 := by decide +kernel

private theorem box27688_8_gram15_run : box27688_8_gram1_right.bind (run row27688Orientation.signs 5 0x20755283827332717531) = box27688_8_gram15_run0 :=
  box27688_8_gram15_run0_eq

def box27688_8_gram15 : Tree 12 := .close 5 0x20755283827332717531
private theorem box27688_8_gram15_checked : box27688_8_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram15_run (by decide +kernel)

def box27688_8_gram1 : Tree 12 := .split 4 0x3210213032717341 3 7 (76815389135828) box27688_8_gram2 box27688_8_gram15
private theorem box27688_8_gram1_checked : box27688_8_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram1_run box27688_8_gram1_left_eq box27688_8_gram1_right_eq box27688_8_gram2_checked box27688_8_gram15_checked

private def box27688_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram0_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_8_gram16_run0 : Option (Grid 12) := box27688_8_gram16_run0Rows.map Grid.ofRows
private theorem box27688_8_gram16_run0_eq : (box27688_8_gram0_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_8_gram16_run0 := by decide +kernel

private theorem box27688_8_gram16_run : box27688_8_gram0_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_8_gram16_run0 :=
  box27688_8_gram16_run0_eq

private def box27688_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram16_run0 0 0 3 7 (99142224510928) false).map Grid.toRows)
private def box27688_8_gram16_left : Option (Grid 12) := box27688_8_gram16_leftRows.map Grid.ofRows
private theorem box27688_8_gram16_left_eq : splitChild? row27688Orientation.signs box27688_8_gram16_run0 0 0 3 7 (99142224510928) false = box27688_8_gram16_left := by decide +kernel

private def box27688_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram16_run0 0 0 3 7 (99142224510928) true).map Grid.toRows)
private def box27688_8_gram16_right : Option (Grid 12) := box27688_8_gram16_rightRows.map Grid.ofRows
private theorem box27688_8_gram16_right_eq : splitChild? row27688Orientation.signs box27688_8_gram16_run0 0 0 3 7 (99142224510928) true = box27688_8_gram16_right := by decide +kernel

private def box27688_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram16_left.bind (run row27688Orientation.signs 2 0x50838051))).map Grid.toRows)
private def box27688_8_gram17_run0 : Option (Grid 12) := box27688_8_gram17_run0Rows.map Grid.ofRows
private theorem box27688_8_gram17_run0_eq : (box27688_8_gram16_left.bind (run row27688Orientation.signs 2 0x50838051)) = box27688_8_gram17_run0 := by decide +kernel

private theorem box27688_8_gram17_run : box27688_8_gram16_left.bind (run row27688Orientation.signs 2 0x50838051) = box27688_8_gram17_run0 :=
  box27688_8_gram17_run0_eq

private def box27688_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram17_run0 0 0 1 7 (-68451477373796) false).map Grid.toRows)
private def box27688_8_gram17_left : Option (Grid 12) := box27688_8_gram17_leftRows.map Grid.ofRows
private theorem box27688_8_gram17_left_eq : splitChild? row27688Orientation.signs box27688_8_gram17_run0 0 0 1 7 (-68451477373796) false = box27688_8_gram17_left := by decide +kernel

private def box27688_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram17_run0 0 0 1 7 (-68451477373796) true).map Grid.toRows)
private def box27688_8_gram17_right : Option (Grid 12) := box27688_8_gram17_rightRows.map Grid.ofRows
private theorem box27688_8_gram17_right_eq : splitChild? row27688Orientation.signs box27688_8_gram17_run0 0 0 1 7 (-68451477373796) true = box27688_8_gram17_right := by decide +kernel

private theorem box27688_8_gram18_run : box27688_8_gram17_left.bind (run row27688Orientation.signs 0 0x0) = box27688_8_gram17_left :=
  run_from_zero row27688Orientation.signs 0 box27688_8_gram17_left

private def box27688_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram17_left 0 0 3 7 (60686629454510) false).map Grid.toRows)
private def box27688_8_gram18_left : Option (Grid 12) := box27688_8_gram18_leftRows.map Grid.ofRows
private theorem box27688_8_gram18_left_eq : splitChild? row27688Orientation.signs box27688_8_gram17_left 0 0 3 7 (60686629454510) false = box27688_8_gram18_left := by decide +kernel

private def box27688_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram17_left 0 0 3 7 (60686629454510) true).map Grid.toRows)
private def box27688_8_gram18_right : Option (Grid 12) := box27688_8_gram18_rightRows.map Grid.ofRows
private theorem box27688_8_gram18_right_eq : splitChild? row27688Orientation.signs box27688_8_gram17_left 0 0 3 7 (60686629454510) true = box27688_8_gram18_right := by decide +kernel

private theorem box27688_8_gram19_run : box27688_8_gram18_left.bind (run row27688Orientation.signs 0 0x0) = box27688_8_gram18_left :=
  run_from_zero row27688Orientation.signs 0 box27688_8_gram18_left

private def box27688_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram18_left 0 0 1 7 (-91561698861648) false).map Grid.toRows)
private def box27688_8_gram19_left : Option (Grid 12) := box27688_8_gram19_leftRows.map Grid.ofRows
private theorem box27688_8_gram19_left_eq : splitChild? row27688Orientation.signs box27688_8_gram18_left 0 0 1 7 (-91561698861648) false = box27688_8_gram19_left := by decide +kernel

private def box27688_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram18_left 0 0 1 7 (-91561698861648) true).map Grid.toRows)
private def box27688_8_gram19_right : Option (Grid 12) := box27688_8_gram19_rightRows.map Grid.ofRows
private theorem box27688_8_gram19_right_eq : splitChild? row27688Orientation.signs box27688_8_gram18_left 0 0 1 7 (-91561698861648) true = box27688_8_gram19_right := by decide +kernel

private theorem box27688_8_gram20_run : box27688_8_gram19_left.bind (run row27688Orientation.signs 0 0x0) = box27688_8_gram19_left :=
  run_from_zero row27688Orientation.signs 0 box27688_8_gram19_left

private def box27688_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram19_left 0 0 3 7 (41458831926301) false).map Grid.toRows)
private def box27688_8_gram20_left : Option (Grid 12) := box27688_8_gram20_leftRows.map Grid.ofRows
private theorem box27688_8_gram20_left_eq : splitChild? row27688Orientation.signs box27688_8_gram19_left 0 0 3 7 (41458831926301) false = box27688_8_gram20_left := by decide +kernel

private def box27688_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram19_left 0 0 3 7 (41458831926301) true).map Grid.toRows)
private def box27688_8_gram20_right : Option (Grid 12) := box27688_8_gram20_rightRows.map Grid.ofRows
private theorem box27688_8_gram20_right_eq : splitChild? row27688Orientation.signs box27688_8_gram19_left 0 0 3 7 (41458831926301) true = box27688_8_gram20_right := by decide +kernel

private theorem box27688_8_gram21_run : box27688_8_gram20_left.bind (run row27688Orientation.signs 0 0x0) = box27688_8_gram20_left :=
  run_from_zero row27688Orientation.signs 0 box27688_8_gram20_left

private def box27688_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram20_left 0 0 1 7 (-103116809605574) false).map Grid.toRows)
private def box27688_8_gram21_left : Option (Grid 12) := box27688_8_gram21_leftRows.map Grid.ofRows
private theorem box27688_8_gram21_left_eq : splitChild? row27688Orientation.signs box27688_8_gram20_left 0 0 1 7 (-103116809605574) false = box27688_8_gram21_left := by decide +kernel

private def box27688_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram20_left 0 0 1 7 (-103116809605574) true).map Grid.toRows)
private def box27688_8_gram21_right : Option (Grid 12) := box27688_8_gram21_rightRows.map Grid.ofRows
private theorem box27688_8_gram21_right_eq : splitChild? row27688Orientation.signs box27688_8_gram20_left 0 0 1 7 (-103116809605574) true = box27688_8_gram21_right := by decide +kernel

private def box27688_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram21_left.bind (run row27688Orientation.signs 8 0xb193b397917397404031a18743717031))).map Grid.toRows)
private def box27688_8_gram22_run0 : Option (Grid 12) := box27688_8_gram22_run0Rows.map Grid.ofRows
private theorem box27688_8_gram22_run0_eq : (box27688_8_gram21_left.bind (run row27688Orientation.signs 8 0xb193b397917397404031a18743717031)) = box27688_8_gram22_run0 := by decide +kernel

private theorem box27688_8_gram22_run : box27688_8_gram21_left.bind (run row27688Orientation.signs 8 0xb193b397917397404031a18743717031) = box27688_8_gram22_run0 :=
  box27688_8_gram22_run0_eq

private def box27688_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram22_run0 0 0 3 7 (31844933162196) false).map Grid.toRows)
private def box27688_8_gram22_left : Option (Grid 12) := box27688_8_gram22_leftRows.map Grid.ofRows
private theorem box27688_8_gram22_left_eq : splitChild? row27688Orientation.signs box27688_8_gram22_run0 0 0 3 7 (31844933162196) false = box27688_8_gram22_left := by decide +kernel

private def box27688_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram22_run0 0 0 3 7 (31844933162196) true).map Grid.toRows)
private def box27688_8_gram22_right : Option (Grid 12) := box27688_8_gram22_rightRows.map Grid.ofRows
private theorem box27688_8_gram22_right_eq : splitChild? row27688Orientation.signs box27688_8_gram22_run0 0 0 3 7 (31844933162196) true = box27688_8_gram22_right := by decide +kernel

private def box27688_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram22_left.bind (run row27688Orientation.signs 30 0xa25152b621a5b265b573b2735273a1527532b371b397a28752b6b1a575a352a3b573b2738273a1732173b37132709740b397a387b1a5b573b1737031))).map Grid.toRows)
private def box27688_8_gram23_run0 : Option (Grid 12) := box27688_8_gram23_run0Rows.map Grid.ofRows
private theorem box27688_8_gram23_run0_eq : (box27688_8_gram22_left.bind (run row27688Orientation.signs 30 0xa25152b621a5b265b573b2735273a1527532b371b397a28752b6b1a575a352a3b573b2738273a1732173b37132709740b397a387b1a5b573b1737031)) = box27688_8_gram23_run0 := by decide +kernel

private theorem box27688_8_gram23_run : box27688_8_gram22_left.bind (run row27688Orientation.signs 30 0xa25152b621a5b265b573b2735273a1527532b371b397a28752b6b1a575a352a3b573b2738273a1732173b37132709740b397a387b1a5b573b1737031) = box27688_8_gram23_run0 :=
  box27688_8_gram23_run0_eq

def box27688_8_gram23 : Tree 12 := .close 30 0xa25152b621a5b265b573b2735273a1527532b371b397a28752b6b1a575a352a3b573b2738273a1732173b37132709740b397a387b1a5b573b1737031
private theorem box27688_8_gram23_checked : box27688_8_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box27688_8_gram23_run (by decide +kernel)

private def box27688_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram22_right.bind (run row27688Orientation.signs 17 0x52b6b265b5a352a3b273a273b3713270a38752b6b1a5b573b273b173327170313270))).map Grid.toRows)
private def box27688_8_gram24_run0 : Option (Grid 12) := box27688_8_gram24_run0Rows.map Grid.ofRows
private theorem box27688_8_gram24_run0_eq : (box27688_8_gram22_right.bind (run row27688Orientation.signs 17 0x52b6b265b5a352a3b273a273b3713270a38752b6b1a5b573b273b173327170313270)) = box27688_8_gram24_run0 := by decide +kernel

private theorem box27688_8_gram24_run : box27688_8_gram22_right.bind (run row27688Orientation.signs 17 0x52b6b265b5a352a3b273a273b3713270a38752b6b1a5b573b273b173327170313270) = box27688_8_gram24_run0 :=
  box27688_8_gram24_run0_eq

def box27688_8_gram24 : Tree 12 := .close 17 0x52b6b265b5a352a3b273a273b3713270a38752b6b1a5b573b273b173327170313270
private theorem box27688_8_gram24_checked : box27688_8_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram24_run (by decide +kernel)

def box27688_8_gram22 : Tree 12 := .split 8 0xb193b397917397404031a18743717031 3 7 (31844933162196) box27688_8_gram23 box27688_8_gram24
private theorem box27688_8_gram22_checked : box27688_8_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram22_run box27688_8_gram22_left_eq box27688_8_gram22_right_eq box27688_8_gram23_checked box27688_8_gram24_checked

private def box27688_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram21_right.bind (run row27688Orientation.signs 4 0x9740403143717031))).map Grid.toRows)
private def box27688_8_gram25_run0 : Option (Grid 12) := box27688_8_gram25_run0Rows.map Grid.ofRows
private theorem box27688_8_gram25_run0_eq : (box27688_8_gram21_right.bind (run row27688Orientation.signs 4 0x9740403143717031)) = box27688_8_gram25_run0 := by decide +kernel

private theorem box27688_8_gram25_run : box27688_8_gram21_right.bind (run row27688Orientation.signs 4 0x9740403143717031) = box27688_8_gram25_run0 :=
  box27688_8_gram25_run0_eq

private def box27688_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram25_run0 0 0 3 7 (31844933162196) false).map Grid.toRows)
private def box27688_8_gram25_left : Option (Grid 12) := box27688_8_gram25_leftRows.map Grid.ofRows
private theorem box27688_8_gram25_left_eq : splitChild? row27688Orientation.signs box27688_8_gram25_run0 0 0 3 7 (31844933162196) false = box27688_8_gram25_left := by decide +kernel

private def box27688_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram25_run0 0 0 3 7 (31844933162196) true).map Grid.toRows)
private def box27688_8_gram25_right : Option (Grid 12) := box27688_8_gram25_rightRows.map Grid.ofRows
private theorem box27688_8_gram25_right_eq : splitChild? row27688Orientation.signs box27688_8_gram25_run0 0 0 3 7 (31844933162196) true = box27688_8_gram25_right := by decide +kernel

private def box27688_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram25_left.bind (run row27688Orientation.signs 17 0xa15252b6b573b2735273b397a28775a3827332709740a387a1872173907370313270))).map Grid.toRows)
private def box27688_8_gram26_run0 : Option (Grid 12) := box27688_8_gram26_run0Rows.map Grid.ofRows
private theorem box27688_8_gram26_run0_eq : (box27688_8_gram25_left.bind (run row27688Orientation.signs 17 0xa15252b6b573b2735273b397a28775a3827332709740a387a1872173907370313270)) = box27688_8_gram26_run0 := by decide +kernel

private theorem box27688_8_gram26_run : box27688_8_gram25_left.bind (run row27688Orientation.signs 17 0xa15252b6b573b2735273b397a28775a3827332709740a387a1872173907370313270) = box27688_8_gram26_run0 :=
  box27688_8_gram26_run0_eq

def box27688_8_gram26 : Tree 12 := .close 17 0xa15252b6b573b2735273b397a28775a3827332709740a387a1872173907370313270
private theorem box27688_8_gram26_checked : box27688_8_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box27688_8_gram26_run (by decide +kernel)

private def box27688_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram25_right.bind (run row27688Orientation.signs 11 0x52b6b573b2735273b39775a3974040313270a3874371))).map Grid.toRows)
private def box27688_8_gram27_run0 : Option (Grid 12) := box27688_8_gram27_run0Rows.map Grid.ofRows
private theorem box27688_8_gram27_run0_eq : (box27688_8_gram25_right.bind (run row27688Orientation.signs 11 0x52b6b573b2735273b39775a3974040313270a3874371)) = box27688_8_gram27_run0 := by decide +kernel

private theorem box27688_8_gram27_run : box27688_8_gram25_right.bind (run row27688Orientation.signs 11 0x52b6b573b2735273b39775a3974040313270a3874371) = box27688_8_gram27_run0 :=
  box27688_8_gram27_run0_eq

def box27688_8_gram27 : Tree 12 := .close 11 0x52b6b573b2735273b39775a3974040313270a3874371
private theorem box27688_8_gram27_checked : box27688_8_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram27_run (by decide +kernel)

def box27688_8_gram25 : Tree 12 := .split 4 0x9740403143717031 3 7 (31844933162196) box27688_8_gram26 box27688_8_gram27
private theorem box27688_8_gram25_checked : box27688_8_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box27688_8_gram25_run box27688_8_gram25_left_eq box27688_8_gram25_right_eq box27688_8_gram26_checked box27688_8_gram27_checked

def box27688_8_gram21 : Tree 12 := .split 0 0x0 1 7 (-103116809605574) box27688_8_gram22 box27688_8_gram25
private theorem box27688_8_gram21_checked : box27688_8_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram21_run box27688_8_gram21_left_eq box27688_8_gram21_right_eq box27688_8_gram22_checked box27688_8_gram25_checked

private def box27688_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram20_right.bind (run row27688Orientation.signs 6 0x75a35371b3a975a3a973a387))).map Grid.toRows)
private def box27688_8_gram28_run0 : Option (Grid 12) := box27688_8_gram28_run0Rows.map Grid.ofRows
private theorem box27688_8_gram28_run0_eq : (box27688_8_gram20_right.bind (run row27688Orientation.signs 6 0x75a35371b3a975a3a973a387)) = box27688_8_gram28_run0 := by decide +kernel

private theorem box27688_8_gram28_run : box27688_8_gram20_right.bind (run row27688Orientation.signs 6 0x75a35371b3a975a3a973a387) = box27688_8_gram28_run0 :=
  box27688_8_gram28_run0_eq

private def box27688_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram28_run0 0 0 1 7 (-103116809605574) false).map Grid.toRows)
private def box27688_8_gram28_left : Option (Grid 12) := box27688_8_gram28_leftRows.map Grid.ofRows
private theorem box27688_8_gram28_left_eq : splitChild? row27688Orientation.signs box27688_8_gram28_run0 0 0 1 7 (-103116809605574) false = box27688_8_gram28_left := by decide +kernel

private def box27688_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram28_run0 0 0 1 7 (-103116809605574) true).map Grid.toRows)
private def box27688_8_gram28_right : Option (Grid 12) := box27688_8_gram28_rightRows.map Grid.ofRows
private theorem box27688_8_gram28_right_eq : splitChild? row27688Orientation.signs box27688_8_gram28_run0 0 0 1 7 (-103116809605574) true = box27688_8_gram28_right := by decide +kernel

private def box27688_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram28_left.bind (run row27688Orientation.signs 15 0x734143b9b3a973a8a387b3a5b475a375437575a3b5735471537173517531))).map Grid.toRows)
private def box27688_8_gram29_run0 : Option (Grid 12) := box27688_8_gram29_run0Rows.map Grid.ofRows
private theorem box27688_8_gram29_run0_eq : (box27688_8_gram28_left.bind (run row27688Orientation.signs 15 0x734143b9b3a973a8a387b3a5b475a375437575a3b5735471537173517531)) = box27688_8_gram29_run0 := by decide +kernel

private theorem box27688_8_gram29_run : box27688_8_gram28_left.bind (run row27688Orientation.signs 15 0x734143b9b3a973a8a387b3a5b475a375437575a3b5735471537173517531) = box27688_8_gram29_run0 :=
  box27688_8_gram29_run0_eq

def box27688_8_gram29 : Tree 12 := .close 15 0x734143b9b3a973a8a387b3a5b475a375437575a3b5735471537173517531
private theorem box27688_8_gram29_checked : box27688_8_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box27688_8_gram29_run (by decide +kernel)

private def box27688_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram28_right.bind (run row27688Orientation.signs 17 0x735252b675a3b573b273527353713270b397b3a5b573974070515031403143717031))).map Grid.toRows)
private def box27688_8_gram30_run0 : Option (Grid 12) := box27688_8_gram30_run0Rows.map Grid.ofRows
private theorem box27688_8_gram30_run0_eq : (box27688_8_gram28_right.bind (run row27688Orientation.signs 17 0x735252b675a3b573b273527353713270b397b3a5b573974070515031403143717031)) = box27688_8_gram30_run0 := by decide +kernel

private theorem box27688_8_gram30_run : box27688_8_gram28_right.bind (run row27688Orientation.signs 17 0x735252b675a3b573b273527353713270b397b3a5b573974070515031403143717031) = box27688_8_gram30_run0 :=
  box27688_8_gram30_run0_eq

def box27688_8_gram30 : Tree 12 := .close 17 0x735252b675a3b573b273527353713270b397b3a5b573974070515031403143717031
private theorem box27688_8_gram30_checked : box27688_8_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram30_run (by decide +kernel)

def box27688_8_gram28 : Tree 12 := .split 6 0x75a35371b3a975a3a973a387 1 7 (-103116809605574) box27688_8_gram29 box27688_8_gram30
private theorem box27688_8_gram28_checked : box27688_8_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box27688_8_gram28_run box27688_8_gram28_left_eq box27688_8_gram28_right_eq box27688_8_gram29_checked box27688_8_gram30_checked

def box27688_8_gram20 : Tree 12 := .split 0 0x0 3 7 (41458831926301) box27688_8_gram21 box27688_8_gram28
private theorem box27688_8_gram20_checked : box27688_8_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram20_run box27688_8_gram20_left_eq box27688_8_gram20_right_eq box27688_8_gram21_checked box27688_8_gram28_checked

private def box27688_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram19_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_8_gram31_run0 : Option (Grid 12) := box27688_8_gram31_run0Rows.map Grid.ofRows
private theorem box27688_8_gram31_run0_eq : (box27688_8_gram19_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_8_gram31_run0 := by decide +kernel

private theorem box27688_8_gram31_run : box27688_8_gram19_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_8_gram31_run0 :=
  box27688_8_gram31_run0_eq

private def box27688_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram31_run0 0 0 3 7 (41458831926301) false).map Grid.toRows)
private def box27688_8_gram31_left : Option (Grid 12) := box27688_8_gram31_leftRows.map Grid.ofRows
private theorem box27688_8_gram31_left_eq : splitChild? row27688Orientation.signs box27688_8_gram31_run0 0 0 3 7 (41458831926301) false = box27688_8_gram31_left := by decide +kernel

private def box27688_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram31_run0 0 0 3 7 (41458831926301) true).map Grid.toRows)
private def box27688_8_gram31_right : Option (Grid 12) := box27688_8_gram31_rightRows.map Grid.ofRows
private theorem box27688_8_gram31_right_eq : splitChild? row27688Orientation.signs box27688_8_gram31_run0 0 0 3 7 (41458831926301) true = box27688_8_gram31_right := by decide +kernel

private def box27688_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram31_left.bind (run row27688Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27688_8_gram32_run0 : Option (Grid 12) := box27688_8_gram32_run0Rows.map Grid.ofRows
private theorem box27688_8_gram32_run0_eq : (box27688_8_gram31_left.bind (run row27688Orientation.signs 2 0x75a3a387)) = box27688_8_gram32_run0 := by decide +kernel

private theorem box27688_8_gram32_run : box27688_8_gram31_left.bind (run row27688Orientation.signs 2 0x75a3a387) = box27688_8_gram32_run0 :=
  box27688_8_gram32_run0_eq

private def box27688_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram32_run0 0 0 1 7 (-80006588117722) false).map Grid.toRows)
private def box27688_8_gram32_left : Option (Grid 12) := box27688_8_gram32_leftRows.map Grid.ofRows
private theorem box27688_8_gram32_left_eq : splitChild? row27688Orientation.signs box27688_8_gram32_run0 0 0 1 7 (-80006588117722) false = box27688_8_gram32_left := by decide +kernel

private def box27688_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram32_run0 0 0 1 7 (-80006588117722) true).map Grid.toRows)
private def box27688_8_gram32_right : Option (Grid 12) := box27688_8_gram32_rightRows.map Grid.ofRows
private theorem box27688_8_gram32_right_eq : splitChild? row27688Orientation.signs box27688_8_gram32_run0 0 0 1 7 (-80006588117722) true = box27688_8_gram32_right := by decide +kernel

private def box27688_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram32_left.bind (run row27688Orientation.signs 4 0xb0a7a08780737031))).map Grid.toRows)
private def box27688_8_gram33_run0 : Option (Grid 12) := box27688_8_gram33_run0Rows.map Grid.ofRows
private theorem box27688_8_gram33_run0_eq : (box27688_8_gram32_left.bind (run row27688Orientation.signs 4 0xb0a7a08780737031)) = box27688_8_gram33_run0 := by decide +kernel

private theorem box27688_8_gram33_run : box27688_8_gram32_left.bind (run row27688Orientation.signs 4 0xb0a7a08780737031) = box27688_8_gram33_run0 :=
  box27688_8_gram33_run0_eq

private def box27688_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram33_run0 0 0 3 7 (31844933162196) false).map Grid.toRows)
private def box27688_8_gram33_left : Option (Grid 12) := box27688_8_gram33_leftRows.map Grid.ofRows
private theorem box27688_8_gram33_left_eq : splitChild? row27688Orientation.signs box27688_8_gram33_run0 0 0 3 7 (31844933162196) false = box27688_8_gram33_left := by decide +kernel

private def box27688_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram33_run0 0 0 3 7 (31844933162196) true).map Grid.toRows)
private def box27688_8_gram33_right : Option (Grid 12) := box27688_8_gram33_rightRows.map Grid.ofRows
private theorem box27688_8_gram33_right_eq : splitChild? row27688Orientation.signs box27688_8_gram33_run0 0 0 3 7 (31844933162196) true = box27688_8_gram33_right := by decide +kernel

private def box27688_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram33_left.bind (run row27688Orientation.signs 10 0xb493b173b371b1a5a1734031a387a187b5734371))).map Grid.toRows)
private def box27688_8_gram34_run0 : Option (Grid 12) := box27688_8_gram34_run0Rows.map Grid.ofRows
private theorem box27688_8_gram34_run0_eq : (box27688_8_gram33_left.bind (run row27688Orientation.signs 10 0xb493b173b371b1a5a1734031a387a187b5734371)) = box27688_8_gram34_run0 := by decide +kernel

private theorem box27688_8_gram34_run : box27688_8_gram33_left.bind (run row27688Orientation.signs 10 0xb493b173b371b1a5a1734031a387a187b5734371) = box27688_8_gram34_run0 :=
  box27688_8_gram34_run0_eq

private def box27688_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram34_run0 0 0 1 7 (-85784143489685) false).map Grid.toRows)
private def box27688_8_gram34_left : Option (Grid 12) := box27688_8_gram34_leftRows.map Grid.ofRows
private theorem box27688_8_gram34_left_eq : splitChild? row27688Orientation.signs box27688_8_gram34_run0 0 0 1 7 (-85784143489685) false = box27688_8_gram34_left := by decide +kernel

private def box27688_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram34_run0 0 0 1 7 (-85784143489685) true).map Grid.toRows)
private def box27688_8_gram34_right : Option (Grid 12) := box27688_8_gram34_rightRows.map Grid.ofRows
private theorem box27688_8_gram34_right_eq : splitChild? row27688Orientation.signs box27688_8_gram34_run0 0 0 1 7 (-85784143489685) true = box27688_8_gram34_right := by decide +kernel

private def box27688_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram34_left.bind (run row27688Orientation.signs 15 0x52b6b573b2735273b397b39475a1b49032709740a187b073904343717031))).map Grid.toRows)
private def box27688_8_gram35_run0 : Option (Grid 12) := box27688_8_gram35_run0Rows.map Grid.ofRows
private theorem box27688_8_gram35_run0_eq : (box27688_8_gram34_left.bind (run row27688Orientation.signs 15 0x52b6b573b2735273b397b39475a1b49032709740a187b073904343717031)) = box27688_8_gram35_run0 := by decide +kernel

private theorem box27688_8_gram35_run : box27688_8_gram34_left.bind (run row27688Orientation.signs 15 0x52b6b573b2735273b397b39475a1b49032709740a187b073904343717031) = box27688_8_gram35_run0 :=
  box27688_8_gram35_run0_eq

def box27688_8_gram35 : Tree 12 := .close 15 0x52b6b573b2735273b397b39475a1b49032709740a187b073904343717031
private theorem box27688_8_gram35_checked : box27688_8_gram35.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box27688_8_gram35_run (by decide +kernel)

private def box27688_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram34_right.bind (run row27688Orientation.signs 20 0x71a575325371752152b6b573b2735273217375a153713270a187b394b493a1737581b37143717031))).map Grid.toRows)
private def box27688_8_gram36_run0 : Option (Grid 12) := box27688_8_gram36_run0Rows.map Grid.ofRows
private theorem box27688_8_gram36_run0_eq : (box27688_8_gram34_right.bind (run row27688Orientation.signs 20 0x71a575325371752152b6b573b2735273217375a153713270a187b394b493a1737581b37143717031)) = box27688_8_gram36_run0 := by decide +kernel

private theorem box27688_8_gram36_run : box27688_8_gram34_right.bind (run row27688Orientation.signs 20 0x71a575325371752152b6b573b2735273217375a153713270a187b394b493a1737581b37143717031) = box27688_8_gram36_run0 :=
  box27688_8_gram36_run0_eq

def box27688_8_gram36 : Tree 12 := .close 20 0x71a575325371752152b6b573b2735273217375a153713270a187b394b493a1737581b37143717031
private theorem box27688_8_gram36_checked : box27688_8_gram36.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram36_run (by decide +kernel)

def box27688_8_gram34 : Tree 12 := .split 10 0xb493b173b371b1a5a1734031a387a187b5734371 1 7 (-85784143489685) box27688_8_gram35 box27688_8_gram36
private theorem box27688_8_gram34_checked : box27688_8_gram34.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram34_run box27688_8_gram34_left_eq box27688_8_gram34_right_eq box27688_8_gram35_checked box27688_8_gram36_checked

private def box27688_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram33_right.bind (run row27688Orientation.signs 18 0x52b6b573b2735273b397b37575a3b3a9a940a4719740a173a07340313270a38743717031))).map Grid.toRows)
private def box27688_8_gram37_run0 : Option (Grid 12) := box27688_8_gram37_run0Rows.map Grid.ofRows
private theorem box27688_8_gram37_run0_eq : (box27688_8_gram33_right.bind (run row27688Orientation.signs 18 0x52b6b573b2735273b397b37575a3b3a9a940a4719740a173a07340313270a38743717031)) = box27688_8_gram37_run0 := by decide +kernel

private theorem box27688_8_gram37_run : box27688_8_gram33_right.bind (run row27688Orientation.signs 18 0x52b6b573b2735273b397b37575a3b3a9a940a4719740a173a07340313270a38743717031) = box27688_8_gram37_run0 :=
  box27688_8_gram37_run0_eq

def box27688_8_gram37 : Tree 12 := .close 18 0x52b6b573b2735273b397b37575a3b3a9a940a4719740a173a07340313270a38743717031
private theorem box27688_8_gram37_checked : box27688_8_gram37.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram37_run (by decide +kernel)

def box27688_8_gram33 : Tree 12 := .split 4 0xb0a7a08780737031 3 7 (31844933162196) box27688_8_gram34 box27688_8_gram37
private theorem box27688_8_gram33_checked : box27688_8_gram33.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram33_run box27688_8_gram33_left_eq box27688_8_gram33_right_eq box27688_8_gram34_checked box27688_8_gram37_checked

private def box27688_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram32_right.bind (run row27688Orientation.signs 12 0xa47153714031b0a7a187a087b375b175b573758143717031))).map Grid.toRows)
private def box27688_8_gram38_run0 : Option (Grid 12) := box27688_8_gram38_run0Rows.map Grid.ofRows
private theorem box27688_8_gram38_run0_eq : (box27688_8_gram32_right.bind (run row27688Orientation.signs 12 0xa47153714031b0a7a187a087b375b175b573758143717031)) = box27688_8_gram38_run0 := by decide +kernel

private theorem box27688_8_gram38_run : box27688_8_gram32_right.bind (run row27688Orientation.signs 12 0xa47153714031b0a7a187a087b375b175b573758143717031) = box27688_8_gram38_run0 :=
  box27688_8_gram38_run0_eq

private def box27688_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram38_run0 0 0 3 7 (31844933162196) false).map Grid.toRows)
private def box27688_8_gram38_left : Option (Grid 12) := box27688_8_gram38_leftRows.map Grid.ofRows
private theorem box27688_8_gram38_left_eq : splitChild? row27688Orientation.signs box27688_8_gram38_run0 0 0 3 7 (31844933162196) false = box27688_8_gram38_left := by decide +kernel

private def box27688_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram38_run0 0 0 3 7 (31844933162196) true).map Grid.toRows)
private def box27688_8_gram38_right : Option (Grid 12) := box27688_8_gram38_rightRows.map Grid.ofRows
private theorem box27688_8_gram38_right_eq : splitChild? row27688Orientation.signs box27688_8_gram38_run0 0 0 3 7 (31844933162196) true = box27688_8_gram38_right := by decide +kernel

private def box27688_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram38_left.bind (run row27688Orientation.signs 32 0xa7517521a18752b671a521a5a1527532b571537152b6b573b273b1737532b37152b6b394b573b273b173b371b490b394b173b073b371b490a287b1a582735273a1732173b073b371403182703270a387b1a5b493b573b173a1738073537143717031))).map Grid.toRows)
private def box27688_8_gram39_run0 : Option (Grid 12) := box27688_8_gram39_run0Rows.map Grid.ofRows
private theorem box27688_8_gram39_run0_eq : (box27688_8_gram38_left.bind (run row27688Orientation.signs 32 0xa7517521a18752b671a521a5a1527532b571537152b6b573b273b1737532b37152b6b394b573b273b173b371b490b394b173b073b371b490a287b1a582735273a1732173b073b371403182703270a387b1a5b493b573b173a1738073537143717031)) = box27688_8_gram39_run0 := by decide +kernel

private def box27688_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram39_run0.bind (run row27688Orientation.signs 17 0xa7517521a18752b671a521a5a1527532b571537152b6b573b273b1737532b37152b6))).map Grid.toRows)
private def box27688_8_gram39_run32 : Option (Grid 12) := box27688_8_gram39_run32Rows.map Grid.ofRows
private theorem box27688_8_gram39_run32_eq : (box27688_8_gram39_run0.bind (run row27688Orientation.signs 17 0xa7517521a18752b671a521a5a1527532b571537152b6b573b273b1737532b37152b6)) = box27688_8_gram39_run32 := by decide +kernel

private theorem box27688_8_gram39_run : box27688_8_gram38_left.bind (run row27688Orientation.signs 49 0xa7517521a18752b671a521a5a1527532b571537152b6b573b273b1737532b37152b6b394b573b273b173b371b490b394b173b073b371b490a287b1a582735273a1732173b073b371403182703270a387b1a5b493b573b173a1738073537143717031) = box27688_8_gram39_run32 :=
  run_from_eq row27688Orientation.signs 32 17 0xa7517521a18752b671a521a5a1527532b571537152b6b573b273b1737532b37152b6b394b573b273b173b371b490b394b173b073b371b490a287b1a582735273a1732173b073b371403182703270a387b1a5b493b573b173a1738073537143717031 box27688_8_gram39_run0_eq (box27688_8_gram39_run32_eq)

def box27688_8_gram39 : Tree 12 := .close 49 0xa7517521a18752b671a521a5a1527532b571537152b6b573b273b1737532b37152b6b394b573b273b173b371b490b394b173b073b371b490a287b1a582735273a1732173b073b371403182703270a387b1a5b493b573b173a1738073537143717031
private theorem box27688_8_gram39_checked : box27688_8_gram39.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box27688_8_gram39_run (by decide +kernel)

private def box27688_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram38_right.bind (run row27688Orientation.signs 14 0x52b6b573b27352735371b3a9b37575a33270a940a387a08780737031))).map Grid.toRows)
private def box27688_8_gram40_run0 : Option (Grid 12) := box27688_8_gram40_run0Rows.map Grid.ofRows
private theorem box27688_8_gram40_run0_eq : (box27688_8_gram38_right.bind (run row27688Orientation.signs 14 0x52b6b573b27352735371b3a9b37575a33270a940a387a08780737031)) = box27688_8_gram40_run0 := by decide +kernel

private theorem box27688_8_gram40_run : box27688_8_gram38_right.bind (run row27688Orientation.signs 14 0x52b6b573b27352735371b3a9b37575a33270a940a387a08780737031) = box27688_8_gram40_run0 :=
  box27688_8_gram40_run0_eq

def box27688_8_gram40 : Tree 12 := .close 14 0x52b6b573b27352735371b3a9b37575a33270a940a387a08780737031
private theorem box27688_8_gram40_checked : box27688_8_gram40.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram40_run (by decide +kernel)

def box27688_8_gram38 : Tree 12 := .split 12 0xa47153714031b0a7a187a087b375b175b573758143717031 3 7 (31844933162196) box27688_8_gram39 box27688_8_gram40
private theorem box27688_8_gram38_checked : box27688_8_gram38.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box27688_8_gram38_run box27688_8_gram38_left_eq box27688_8_gram38_right_eq box27688_8_gram39_checked box27688_8_gram40_checked

def box27688_8_gram32 : Tree 12 := .split 2 0x75a3a387 1 7 (-80006588117722) box27688_8_gram33 box27688_8_gram38
private theorem box27688_8_gram32_checked : box27688_8_gram32.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram32_run box27688_8_gram32_left_eq box27688_8_gram32_right_eq box27688_8_gram33_checked box27688_8_gram38_checked

private def box27688_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram31_right.bind (run row27688Orientation.signs 3 0xa387a0877031))).map Grid.toRows)
private def box27688_8_gram41_run0 : Option (Grid 12) := box27688_8_gram41_run0Rows.map Grid.ofRows
private theorem box27688_8_gram41_run0_eq : (box27688_8_gram31_right.bind (run row27688Orientation.signs 3 0xa387a0877031)) = box27688_8_gram41_run0 := by decide +kernel

private theorem box27688_8_gram41_run : box27688_8_gram31_right.bind (run row27688Orientation.signs 3 0xa387a0877031) = box27688_8_gram41_run0 :=
  box27688_8_gram41_run0_eq

private def box27688_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram41_run0 0 0 1 7 (-80006588117722) false).map Grid.toRows)
private def box27688_8_gram41_left : Option (Grid 12) := box27688_8_gram41_leftRows.map Grid.ofRows
private theorem box27688_8_gram41_left_eq : splitChild? row27688Orientation.signs box27688_8_gram41_run0 0 0 1 7 (-80006588117722) false = box27688_8_gram41_left := by decide +kernel

private def box27688_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram41_run0 0 0 1 7 (-80006588117722) true).map Grid.toRows)
private def box27688_8_gram41_right : Option (Grid 12) := box27688_8_gram41_rightRows.map Grid.ofRows
private theorem box27688_8_gram41_right_eq : splitChild? row27688Orientation.signs box27688_8_gram41_run0 0 0 1 7 (-80006588117722) true = box27688_8_gram41_right := by decide +kernel

private theorem box27688_8_gram42_run : box27688_8_gram41_left.bind (run row27688Orientation.signs 0 0x0) = box27688_8_gram41_left :=
  run_from_zero row27688Orientation.signs 0 box27688_8_gram41_left

private def box27688_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram41_left 0 0 3 7 (51072730690405) false).map Grid.toRows)
private def box27688_8_gram42_left : Option (Grid 12) := box27688_8_gram42_leftRows.map Grid.ofRows
private theorem box27688_8_gram42_left_eq : splitChild? row27688Orientation.signs box27688_8_gram41_left 0 0 3 7 (51072730690405) false = box27688_8_gram42_left := by decide +kernel

private def box27688_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram41_left 0 0 3 7 (51072730690405) true).map Grid.toRows)
private def box27688_8_gram42_right : Option (Grid 12) := box27688_8_gram42_rightRows.map Grid.ofRows
private theorem box27688_8_gram42_right_eq : splitChild? row27688Orientation.signs box27688_8_gram41_left 0 0 3 7 (51072730690405) true = box27688_8_gram42_right := by decide +kernel

private def box27688_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram42_left.bind (run row27688Orientation.signs 11 0x52b6b573b27352733270b3a9a387b37575a3a9737031))).map Grid.toRows)
private def box27688_8_gram43_run0 : Option (Grid 12) := box27688_8_gram43_run0Rows.map Grid.ofRows
private theorem box27688_8_gram43_run0_eq : (box27688_8_gram42_left.bind (run row27688Orientation.signs 11 0x52b6b573b27352733270b3a9a387b37575a3a9737031)) = box27688_8_gram43_run0 := by decide +kernel

private theorem box27688_8_gram43_run : box27688_8_gram42_left.bind (run row27688Orientation.signs 11 0x52b6b573b27352733270b3a9a387b37575a3a9737031) = box27688_8_gram43_run0 :=
  box27688_8_gram43_run0_eq

def box27688_8_gram43 : Tree 12 := .close 11 0x52b6b573b27352733270b3a9a387b37575a3a9737031
private theorem box27688_8_gram43_checked : box27688_8_gram43.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box27688_8_gram43_run (by decide +kernel)

private def box27688_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram42_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a7a38775a37031))).map Grid.toRows)
private def box27688_8_gram44_run0 : Option (Grid 12) := box27688_8_gram44_run0Rows.map Grid.ofRows
private theorem box27688_8_gram44_run0_eq : (box27688_8_gram42_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a7a38775a37031)) = box27688_8_gram44_run0 := by decide +kernel

private theorem box27688_8_gram44_run : box27688_8_gram42_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a7a38775a37031) = box27688_8_gram44_run0 :=
  box27688_8_gram44_run0_eq

def box27688_8_gram44 : Tree 12 := .close 10 0x52b652a3b573b273a2733270b3a7a38775a37031
private theorem box27688_8_gram44_checked : box27688_8_gram44.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram44_run (by decide +kernel)

def box27688_8_gram42 : Tree 12 := .split 0 0x0 3 7 (51072730690405) box27688_8_gram43 box27688_8_gram44
private theorem box27688_8_gram42_checked : box27688_8_gram42.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram42_run box27688_8_gram42_left_eq box27688_8_gram42_right_eq box27688_8_gram43_checked box27688_8_gram44_checked

private def box27688_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram41_right.bind (run row27688Orientation.signs 14 0xb37575a3b5735371b3a9a940a4714031a18775a38173a07343717031))).map Grid.toRows)
private def box27688_8_gram45_run0 : Option (Grid 12) := box27688_8_gram45_run0Rows.map Grid.ofRows
private theorem box27688_8_gram45_run0_eq : (box27688_8_gram41_right.bind (run row27688Orientation.signs 14 0xb37575a3b5735371b3a9a940a4714031a18775a38173a07343717031)) = box27688_8_gram45_run0 := by decide +kernel

private theorem box27688_8_gram45_run : box27688_8_gram41_right.bind (run row27688Orientation.signs 14 0xb37575a3b5735371b3a9a940a4714031a18775a38173a07343717031) = box27688_8_gram45_run0 :=
  box27688_8_gram45_run0_eq

private def box27688_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram45_run0 0 0 3 7 (51072730690405) false).map Grid.toRows)
private def box27688_8_gram45_left : Option (Grid 12) := box27688_8_gram45_leftRows.map Grid.ofRows
private theorem box27688_8_gram45_left_eq : splitChild? row27688Orientation.signs box27688_8_gram45_run0 0 0 3 7 (51072730690405) false = box27688_8_gram45_left := by decide +kernel

private def box27688_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram45_run0 0 0 3 7 (51072730690405) true).map Grid.toRows)
private def box27688_8_gram45_right : Option (Grid 12) := box27688_8_gram45_rightRows.map Grid.ofRows
private theorem box27688_8_gram45_right_eq : splitChild? row27688Orientation.signs box27688_8_gram45_run0 0 0 3 7 (51072730690405) true = box27688_8_gram45_right := by decide +kernel

private def box27688_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram45_left.bind (run row27688Orientation.signs 18 0xa173715353727352a15275323270a38752b675a3b573b273a27352732173537170313270))).map Grid.toRows)
private def box27688_8_gram46_run0 : Option (Grid 12) := box27688_8_gram46_run0Rows.map Grid.ofRows
private theorem box27688_8_gram46_run0_eq : (box27688_8_gram45_left.bind (run row27688Orientation.signs 18 0xa173715353727352a15275323270a38752b675a3b573b273a27352732173537170313270)) = box27688_8_gram46_run0 := by decide +kernel

private theorem box27688_8_gram46_run : box27688_8_gram45_left.bind (run row27688Orientation.signs 18 0xa173715353727352a15275323270a38752b675a3b573b273a27352732173537170313270) = box27688_8_gram46_run0 :=
  box27688_8_gram46_run0_eq

def box27688_8_gram46 : Tree 12 := .close 18 0xa173715353727352a15275323270a38752b675a3b573b273a27352732173537170313270
private theorem box27688_8_gram46_checked : box27688_8_gram46.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box27688_8_gram46_run (by decide +kernel)

private def box27688_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram45_right.bind (run row27688Orientation.signs 13 0xa273a25353a2a3523270a38752b6b573b273a273527370313270))).map Grid.toRows)
private def box27688_8_gram47_run0 : Option (Grid 12) := box27688_8_gram47_run0Rows.map Grid.ofRows
private theorem box27688_8_gram47_run0_eq : (box27688_8_gram45_right.bind (run row27688Orientation.signs 13 0xa273a25353a2a3523270a38752b6b573b273a273527370313270)) = box27688_8_gram47_run0 := by decide +kernel

private theorem box27688_8_gram47_run : box27688_8_gram45_right.bind (run row27688Orientation.signs 13 0xa273a25353a2a3523270a38752b6b573b273a273527370313270) = box27688_8_gram47_run0 :=
  box27688_8_gram47_run0_eq

def box27688_8_gram47 : Tree 12 := .close 13 0xa273a25353a2a3523270a38752b6b573b273a273527370313270
private theorem box27688_8_gram47_checked : box27688_8_gram47.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram47_run (by decide +kernel)

def box27688_8_gram45 : Tree 12 := .split 14 0xb37575a3b5735371b3a9a940a4714031a18775a38173a07343717031 3 7 (51072730690405) box27688_8_gram46 box27688_8_gram47
private theorem box27688_8_gram45_checked : box27688_8_gram45.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box27688_8_gram45_run box27688_8_gram45_left_eq box27688_8_gram45_right_eq box27688_8_gram46_checked box27688_8_gram47_checked

def box27688_8_gram41 : Tree 12 := .split 3 0xa387a0877031 1 7 (-80006588117722) box27688_8_gram42 box27688_8_gram45
private theorem box27688_8_gram41_checked : box27688_8_gram41.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box27688_8_gram41_run box27688_8_gram41_left_eq box27688_8_gram41_right_eq box27688_8_gram42_checked box27688_8_gram45_checked

def box27688_8_gram31 : Tree 12 := .split 1 0x7541 3 7 (41458831926301) box27688_8_gram32 box27688_8_gram41
private theorem box27688_8_gram31_checked : box27688_8_gram31.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box27688_8_gram31_run box27688_8_gram31_left_eq box27688_8_gram31_right_eq box27688_8_gram32_checked box27688_8_gram41_checked

def box27688_8_gram19 : Tree 12 := .split 0 0x0 1 7 (-91561698861648) box27688_8_gram20 box27688_8_gram31
private theorem box27688_8_gram19_checked : box27688_8_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram19_run box27688_8_gram19_left_eq box27688_8_gram19_right_eq box27688_8_gram20_checked box27688_8_gram31_checked

private def box27688_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram18_right.bind (run row27688Orientation.signs 32 0x7352327032b7b3a7a38752b67385b265b7a3b5a3758385735273705370513210b3a7a387538752b6b3a57385b5a37583b57385732173b3a7a3875387738575a3a387))).map Grid.toRows)
private def box27688_8_gram48_run0 : Option (Grid 12) := box27688_8_gram48_run0Rows.map Grid.ofRows
private theorem box27688_8_gram48_run0_eq : (box27688_8_gram18_right.bind (run row27688Orientation.signs 32 0x7352327032b7b3a7a38752b67385b265b7a3b5a3758385735273705370513210b3a7a387538752b6b3a57385b5a37583b57385732173b3a7a3875387738575a3a387)) = box27688_8_gram48_run0 := by decide +kernel

private def box27688_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram48_run0.bind (run row27688Orientation.signs 1 0x7352))).map Grid.toRows)
private def box27688_8_gram48_run32 : Option (Grid 12) := box27688_8_gram48_run32Rows.map Grid.ofRows
private theorem box27688_8_gram48_run32_eq : (box27688_8_gram48_run0.bind (run row27688Orientation.signs 1 0x7352)) = box27688_8_gram48_run32 := by decide +kernel

private theorem box27688_8_gram48_run : box27688_8_gram18_right.bind (run row27688Orientation.signs 33 0x7352327032b7b3a7a38752b67385b265b7a3b5a3758385735273705370513210b3a7a387538752b6b3a57385b5a37583b57385732173b3a7a3875387738575a3a387) = box27688_8_gram48_run32 :=
  run_from_eq row27688Orientation.signs 32 1 0x7352327032b7b3a7a38752b67385b265b7a3b5a3758385735273705370513210b3a7a387538752b6b3a57385b5a37583b57385732173b3a7a3875387738575a3a387 box27688_8_gram48_run0_eq (box27688_8_gram48_run32_eq)

def box27688_8_gram48 : Tree 12 := .close 33 0x7352327032b7b3a7a38752b67385b265b7a3b5a3758385735273705370513210b3a7a387538752b6b3a57385b5a37583b57385732173b3a7a3875387738575a3a387
private theorem box27688_8_gram48_checked : box27688_8_gram48.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram48_run (by decide +kernel)

def box27688_8_gram18 : Tree 12 := .split 0 0x0 3 7 (60686629454510) box27688_8_gram19 box27688_8_gram48
private theorem box27688_8_gram18_checked : box27688_8_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram18_run box27688_8_gram18_left_eq box27688_8_gram18_right_eq box27688_8_gram19_checked box27688_8_gram48_checked

private def box27688_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram17_right.bind (run row27688Orientation.signs 2 0x73857541))).map Grid.toRows)
private def box27688_8_gram49_run0 : Option (Grid 12) := box27688_8_gram49_run0Rows.map Grid.ofRows
private theorem box27688_8_gram49_run0_eq : (box27688_8_gram17_right.bind (run row27688Orientation.signs 2 0x73857541)) = box27688_8_gram49_run0 := by decide +kernel

private theorem box27688_8_gram49_run : box27688_8_gram17_right.bind (run row27688Orientation.signs 2 0x73857541) = box27688_8_gram49_run0 :=
  box27688_8_gram49_run0_eq

private def box27688_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram49_run0 0 0 3 7 (58477414343956) false).map Grid.toRows)
private def box27688_8_gram49_left : Option (Grid 12) := box27688_8_gram49_leftRows.map Grid.ofRows
private theorem box27688_8_gram49_left_eq : splitChild? row27688Orientation.signs box27688_8_gram49_run0 0 0 3 7 (58477414343956) false = box27688_8_gram49_left := by decide +kernel

private def box27688_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram49_run0 0 0 3 7 (58477414343956) true).map Grid.toRows)
private def box27688_8_gram49_right : Option (Grid 12) := box27688_8_gram49_rightRows.map Grid.ofRows
private theorem box27688_8_gram49_right_eq : splitChild? row27688Orientation.signs box27688_8_gram49_run0 0 0 3 7 (58477414343956) true = box27688_8_gram49_right := by decide +kernel

private def box27688_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram49_left.bind (run row27688Orientation.signs 5 0x32707032327021307031))).map Grid.toRows)
private def box27688_8_gram50_run0 : Option (Grid 12) := box27688_8_gram50_run0Rows.map Grid.ofRows
private theorem box27688_8_gram50_run0_eq : (box27688_8_gram49_left.bind (run row27688Orientation.signs 5 0x32707032327021307031)) = box27688_8_gram50_run0 := by decide +kernel

private theorem box27688_8_gram50_run : box27688_8_gram49_left.bind (run row27688Orientation.signs 5 0x32707032327021307031) = box27688_8_gram50_run0 :=
  box27688_8_gram50_run0_eq

private def box27688_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram50_run0 0 0 1 7 (-45341255885944) false).map Grid.toRows)
private def box27688_8_gram50_left : Option (Grid 12) := box27688_8_gram50_leftRows.map Grid.ofRows
private theorem box27688_8_gram50_left_eq : splitChild? row27688Orientation.signs box27688_8_gram50_run0 0 0 1 7 (-45341255885944) false = box27688_8_gram50_left := by decide +kernel

private def box27688_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram50_run0 0 0 1 7 (-45341255885944) true).map Grid.toRows)
private def box27688_8_gram50_right : Option (Grid 12) := box27688_8_gram50_rightRows.map Grid.ofRows
private theorem box27688_8_gram50_right_eq : splitChild? row27688Orientation.signs box27688_8_gram50_run0 0 0 1 7 (-45341255885944) true = box27688_8_gram50_right := by decide +kernel

private def box27688_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram50_left.bind (run row27688Orientation.signs 2 0xa1877581))).map Grid.toRows)
private def box27688_8_gram51_run0 : Option (Grid 12) := box27688_8_gram51_run0Rows.map Grid.ofRows
private theorem box27688_8_gram51_run0_eq : (box27688_8_gram50_left.bind (run row27688Orientation.signs 2 0xa1877581)) = box27688_8_gram51_run0 := by decide +kernel

private theorem box27688_8_gram51_run : box27688_8_gram50_left.bind (run row27688Orientation.signs 2 0xa1877581) = box27688_8_gram51_run0 :=
  box27688_8_gram51_run0_eq

private def box27688_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram51_run0 0 0 3 7 (40354224371024) false).map Grid.toRows)
private def box27688_8_gram51_left : Option (Grid 12) := box27688_8_gram51_leftRows.map Grid.ofRows
private theorem box27688_8_gram51_left_eq : splitChild? row27688Orientation.signs box27688_8_gram51_run0 0 0 3 7 (40354224371024) false = box27688_8_gram51_left := by decide +kernel

private def box27688_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram51_run0 0 0 3 7 (40354224371024) true).map Grid.toRows)
private def box27688_8_gram51_right : Option (Grid 12) := box27688_8_gram51_rightRows.map Grid.ofRows
private theorem box27688_8_gram51_right_eq : splitChild? row27688Orientation.signs box27688_8_gram51_run0 0 0 3 7 (40354224371024) true = box27688_8_gram51_right := by decide +kernel

private def box27688_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram51_left.bind (run row27688Orientation.signs 9 0x217321303210213032102173213032102173))).map Grid.toRows)
private def box27688_8_gram52_run0 : Option (Grid 12) := box27688_8_gram52_run0Rows.map Grid.ofRows
private theorem box27688_8_gram52_run0_eq : (box27688_8_gram51_left.bind (run row27688Orientation.signs 9 0x217321303210213032102173213032102173)) = box27688_8_gram52_run0 := by decide +kernel

private theorem box27688_8_gram52_run : box27688_8_gram51_left.bind (run row27688Orientation.signs 9 0x217321303210213032102173213032102173) = box27688_8_gram52_run0 :=
  box27688_8_gram52_run0_eq

private def box27688_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram52_run0 0 0 1 7 (-56896366629870) false).map Grid.toRows)
private def box27688_8_gram52_left : Option (Grid 12) := box27688_8_gram52_leftRows.map Grid.ofRows
private theorem box27688_8_gram52_left_eq : splitChild? row27688Orientation.signs box27688_8_gram52_run0 0 0 1 7 (-56896366629870) false = box27688_8_gram52_left := by decide +kernel

private def box27688_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram52_run0 0 0 1 7 (-56896366629870) true).map Grid.toRows)
private def box27688_8_gram52_right : Option (Grid 12) := box27688_8_gram52_rightRows.map Grid.ofRows
private theorem box27688_8_gram52_right_eq : splitChild? row27688Orientation.signs box27688_8_gram52_run0 0 0 1 7 (-56896366629870) true = box27688_8_gram52_right := by decide +kernel

private def box27688_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram52_left.bind (run row27688Orientation.signs 7 0xa940a087b375a073a47153717031))).map Grid.toRows)
private def box27688_8_gram53_run0 : Option (Grid 12) := box27688_8_gram53_run0Rows.map Grid.ofRows
private theorem box27688_8_gram53_run0_eq : (box27688_8_gram52_left.bind (run row27688Orientation.signs 7 0xa940a087b375a073a47153717031)) = box27688_8_gram53_run0 := by decide +kernel

private theorem box27688_8_gram53_run : box27688_8_gram52_left.bind (run row27688Orientation.signs 7 0xa940a087b375a073a47153717031) = box27688_8_gram53_run0 :=
  box27688_8_gram53_run0_eq

private def box27688_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram53_run0 0 0 3 7 (31292629384558) false).map Grid.toRows)
private def box27688_8_gram53_left : Option (Grid 12) := box27688_8_gram53_leftRows.map Grid.ofRows
private theorem box27688_8_gram53_left_eq : splitChild? row27688Orientation.signs box27688_8_gram53_run0 0 0 3 7 (31292629384558) false = box27688_8_gram53_left := by decide +kernel

private def box27688_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram53_run0 0 0 3 7 (31292629384558) true).map Grid.toRows)
private def box27688_8_gram53_right : Option (Grid 12) := box27688_8_gram53_rightRows.map Grid.ofRows
private theorem box27688_8_gram53_right_eq : splitChild? row27688Orientation.signs box27688_8_gram53_run0 0 0 3 7 (31292629384558) true = box27688_8_gram53_right := by decide +kernel

private def box27688_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram53_left.bind (run row27688Orientation.signs 17 0xa152a28752b6b573b273827352732173537182703270a187b3757083b57380737031))).map Grid.toRows)
private def box27688_8_gram54_run0 : Option (Grid 12) := box27688_8_gram54_run0Rows.map Grid.ofRows
private theorem box27688_8_gram54_run0_eq : (box27688_8_gram53_left.bind (run row27688Orientation.signs 17 0xa152a28752b6b573b273827352732173537182703270a187b3757083b57380737031)) = box27688_8_gram54_run0 := by decide +kernel

private theorem box27688_8_gram54_run : box27688_8_gram53_left.bind (run row27688Orientation.signs 17 0xa152a28752b6b573b273827352732173537182703270a187b3757083b57380737031) = box27688_8_gram54_run0 :=
  box27688_8_gram54_run0_eq

def box27688_8_gram54 : Tree 12 := .close 17 0xa152a28752b6b573b273827352732173537182703270a187b3757083b57380737031
private theorem box27688_8_gram54_checked : box27688_8_gram54.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box27688_8_gram54_run (by decide +kernel)

private def box27688_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram53_right.bind (run row27688Orientation.signs 9 0x52b652a3b573b273a2733270b3a9a3877031))).map Grid.toRows)
private def box27688_8_gram55_run0 : Option (Grid 12) := box27688_8_gram55_run0Rows.map Grid.ofRows
private theorem box27688_8_gram55_run0_eq : (box27688_8_gram53_right.bind (run row27688Orientation.signs 9 0x52b652a3b573b273a2733270b3a9a3877031)) = box27688_8_gram55_run0 := by decide +kernel

private theorem box27688_8_gram55_run : box27688_8_gram53_right.bind (run row27688Orientation.signs 9 0x52b652a3b573b273a2733270b3a9a3877031) = box27688_8_gram55_run0 :=
  box27688_8_gram55_run0_eq

def box27688_8_gram55 : Tree 12 := .close 9 0x52b652a3b573b273a2733270b3a9a3877031
private theorem box27688_8_gram55_checked : box27688_8_gram55.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram55_run (by decide +kernel)

def box27688_8_gram53 : Tree 12 := .split 7 0xa940a087b375a073a47153717031 3 7 (31292629384558) box27688_8_gram54 box27688_8_gram55
private theorem box27688_8_gram53_checked : box27688_8_gram53.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram53_run box27688_8_gram53_left_eq box27688_8_gram53_right_eq box27688_8_gram54_checked box27688_8_gram55_checked

private def box27688_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram52_right.bind (run row27688Orientation.signs 16 0x52b6b2735273b571b37153713210b1a7a187b175b57321737581537121303210))).map Grid.toRows)
private def box27688_8_gram56_run0 : Option (Grid 12) := box27688_8_gram56_run0Rows.map Grid.ofRows
private theorem box27688_8_gram56_run0_eq : (box27688_8_gram52_right.bind (run row27688Orientation.signs 16 0x52b6b2735273b571b37153713210b1a7a187b175b57321737581537121303210)) = box27688_8_gram56_run0 := by decide +kernel

private theorem box27688_8_gram56_run : box27688_8_gram52_right.bind (run row27688Orientation.signs 16 0x52b6b2735273b571b37153713210b1a7a187b175b57321737581537121303210) = box27688_8_gram56_run0 :=
  box27688_8_gram56_run0_eq

def box27688_8_gram56 : Tree 12 := .close 16 0x52b6b2735273b571b37153713210b1a7a187b175b57321737581537121303210
private theorem box27688_8_gram56_checked : box27688_8_gram56.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram56_run (by decide +kernel)

def box27688_8_gram52 : Tree 12 := .split 9 0x217321303210213032102173213032102173 1 7 (-56896366629870) box27688_8_gram53 box27688_8_gram56
private theorem box27688_8_gram52_checked : box27688_8_gram52.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram52_run box27688_8_gram52_left_eq box27688_8_gram52_right_eq box27688_8_gram53_checked box27688_8_gram56_checked

private def box27688_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram51_right.bind (run row27688Orientation.signs 20 0xb573b3a95031a940b375a07353717051403143a775a35083a4715371a17575a3a387a08780737031))).map Grid.toRows)
private def box27688_8_gram57_run0 : Option (Grid 12) := box27688_8_gram57_run0Rows.map Grid.ofRows
private theorem box27688_8_gram57_run0_eq : (box27688_8_gram51_right.bind (run row27688Orientation.signs 20 0xb573b3a95031a940b375a07353717051403143a775a35083a4715371a17575a3a387a08780737031)) = box27688_8_gram57_run0 := by decide +kernel

private theorem box27688_8_gram57_run : box27688_8_gram51_right.bind (run row27688Orientation.signs 20 0xb573b3a95031a940b375a07353717051403143a775a35083a4715371a17575a3a387a08780737031) = box27688_8_gram57_run0 :=
  box27688_8_gram57_run0_eq

private def box27688_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram57_run0 0 0 1 7 (-56896366629870) false).map Grid.toRows)
private def box27688_8_gram57_left : Option (Grid 12) := box27688_8_gram57_leftRows.map Grid.ofRows
private theorem box27688_8_gram57_left_eq : splitChild? row27688Orientation.signs box27688_8_gram57_run0 0 0 1 7 (-56896366629870) false = box27688_8_gram57_left := by decide +kernel

private def box27688_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_8_gram57_run0 0 0 1 7 (-56896366629870) true).map Grid.toRows)
private def box27688_8_gram57_right : Option (Grid 12) := box27688_8_gram57_rightRows.map Grid.ofRows
private theorem box27688_8_gram57_right_eq : splitChild? row27688Orientation.signs box27688_8_gram57_run0 0 0 1 7 (-56896366629870) true = box27688_8_gram57_right := by decide +kernel

private def box27688_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram57_left.bind (run row27688Orientation.signs 11 0x52b6b573b273527353713270b37575a3537170517031))).map Grid.toRows)
private def box27688_8_gram58_run0 : Option (Grid 12) := box27688_8_gram58_run0Rows.map Grid.ofRows
private theorem box27688_8_gram58_run0_eq : (box27688_8_gram57_left.bind (run row27688Orientation.signs 11 0x52b6b573b273527353713270b37575a3537170517031)) = box27688_8_gram58_run0 := by decide +kernel

private theorem box27688_8_gram58_run : box27688_8_gram57_left.bind (run row27688Orientation.signs 11 0x52b6b573b273527353713270b37575a3537170517031) = box27688_8_gram58_run0 :=
  box27688_8_gram58_run0_eq

def box27688_8_gram58 : Tree 12 := .close 11 0x52b6b573b273527353713270b37575a3537170517031
private theorem box27688_8_gram58_checked : box27688_8_gram58.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box27688_8_gram58_run (by decide +kernel)

private def box27688_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram57_right.bind (run row27688Orientation.signs 7 0x52b6b27352733270b37553717031))).map Grid.toRows)
private def box27688_8_gram59_run0 : Option (Grid 12) := box27688_8_gram59_run0Rows.map Grid.ofRows
private theorem box27688_8_gram59_run0_eq : (box27688_8_gram57_right.bind (run row27688Orientation.signs 7 0x52b6b27352733270b37553717031)) = box27688_8_gram59_run0 := by decide +kernel

private theorem box27688_8_gram59_run : box27688_8_gram57_right.bind (run row27688Orientation.signs 7 0x52b6b27352733270b37553717031) = box27688_8_gram59_run0 :=
  box27688_8_gram59_run0_eq

def box27688_8_gram59 : Tree 12 := .close 7 0x52b6b27352733270b37553717031
private theorem box27688_8_gram59_checked : box27688_8_gram59.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram59_run (by decide +kernel)

def box27688_8_gram57 : Tree 12 := .split 20 0xb573b3a95031a940b375a07353717051403143a775a35083a4715371a17575a3a387a08780737031 1 7 (-56896366629870) box27688_8_gram58 box27688_8_gram59
private theorem box27688_8_gram57_checked : box27688_8_gram57.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box27688_8_gram57_run box27688_8_gram57_left_eq box27688_8_gram57_right_eq box27688_8_gram58_checked box27688_8_gram59_checked

def box27688_8_gram51 : Tree 12 := .split 2 0xa1877581 3 7 (40354224371024) box27688_8_gram52 box27688_8_gram57
private theorem box27688_8_gram51_checked : box27688_8_gram51.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram51_run box27688_8_gram51_left_eq box27688_8_gram51_right_eq box27688_8_gram52_checked box27688_8_gram57_checked

private def box27688_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram50_right.bind (run row27688Orientation.signs 23 0x52b6b26552735371b27121303210b5a82173b871b571857121303210b1a7a1877185b175b1742173758185717541))).map Grid.toRows)
private def box27688_8_gram60_run0 : Option (Grid 12) := box27688_8_gram60_run0Rows.map Grid.ofRows
private theorem box27688_8_gram60_run0_eq : (box27688_8_gram50_right.bind (run row27688Orientation.signs 23 0x52b6b26552735371b27121303210b5a82173b871b571857121303210b1a7a1877185b175b1742173758185717541)) = box27688_8_gram60_run0 := by decide +kernel

private theorem box27688_8_gram60_run : box27688_8_gram50_right.bind (run row27688Orientation.signs 23 0x52b6b26552735371b27121303210b5a82173b871b571857121303210b1a7a1877185b175b1742173758185717541) = box27688_8_gram60_run0 :=
  box27688_8_gram60_run0_eq

def box27688_8_gram60 : Tree 12 := .close 23 0x52b6b26552735371b27121303210b5a82173b871b571857121303210b1a7a1877185b175b1742173758185717541
private theorem box27688_8_gram60_checked : box27688_8_gram60.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram60_run (by decide +kernel)

def box27688_8_gram50 : Tree 12 := .split 5 0x32707032327021307031 1 7 (-45341255885944) box27688_8_gram51 box27688_8_gram60
private theorem box27688_8_gram50_checked : box27688_8_gram50.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram49_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram50_run box27688_8_gram50_left_eq box27688_8_gram50_right_eq box27688_8_gram51_checked box27688_8_gram60_checked

private def box27688_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram49_right.bind (run row27688Orientation.signs 28 0x312032b721b7b265b5a35273b1733270b3a7a387538752b6b3a57385b175b5a37583b5738573705170315031b3a7a3875387738575a3a387))).map Grid.toRows)
private def box27688_8_gram61_run0 : Option (Grid 12) := box27688_8_gram61_run0Rows.map Grid.ofRows
private theorem box27688_8_gram61_run0_eq : (box27688_8_gram49_right.bind (run row27688Orientation.signs 28 0x312032b721b7b265b5a35273b1733270b3a7a387538752b6b3a57385b175b5a37583b5738573705170315031b3a7a3875387738575a3a387)) = box27688_8_gram61_run0 := by decide +kernel

private theorem box27688_8_gram61_run : box27688_8_gram49_right.bind (run row27688Orientation.signs 28 0x312032b721b7b265b5a35273b1733270b3a7a387538752b6b3a57385b175b5a37583b5738573705170315031b3a7a3875387738575a3a387) = box27688_8_gram61_run0 :=
  box27688_8_gram61_run0_eq

def box27688_8_gram61 : Tree 12 := .close 28 0x312032b721b7b265b5a35273b1733270b3a7a387538752b6b3a57385b175b5a37583b5738573705170315031b3a7a3875387738575a3a387
private theorem box27688_8_gram61_checked : box27688_8_gram61.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram61_run (by decide +kernel)

def box27688_8_gram49 : Tree 12 := .split 2 0x73857541 3 7 (58477414343956) box27688_8_gram50 box27688_8_gram61
private theorem box27688_8_gram49_checked : box27688_8_gram49.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_8_gram49_run box27688_8_gram49_left_eq box27688_8_gram49_right_eq box27688_8_gram50_checked box27688_8_gram61_checked

def box27688_8_gram17 : Tree 12 := .split 2 0x50838051 1 7 (-68451477373796) box27688_8_gram18 box27688_8_gram49
private theorem box27688_8_gram17_checked : box27688_8_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_8_gram17_run box27688_8_gram17_left_eq box27688_8_gram17_right_eq box27688_8_gram18_checked box27688_8_gram49_checked

private def box27688_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_8_gram16_right.bind (run row27688Orientation.signs 6 0x207575a352a3758373a8a387))).map Grid.toRows)
private def box27688_8_gram62_run0 : Option (Grid 12) := box27688_8_gram62_run0Rows.map Grid.ofRows
private theorem box27688_8_gram62_run0_eq : (box27688_8_gram16_right.bind (run row27688Orientation.signs 6 0x207575a352a3758373a8a387)) = box27688_8_gram62_run0 := by decide +kernel

private theorem box27688_8_gram62_run : box27688_8_gram16_right.bind (run row27688Orientation.signs 6 0x207575a352a3758373a8a387) = box27688_8_gram62_run0 :=
  box27688_8_gram62_run0_eq

def box27688_8_gram62 : Tree 12 := .close 6 0x207575a352a3758373a8a387
private theorem box27688_8_gram62_checked : box27688_8_gram62.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box27688_8_gram62_run (by decide +kernel)

def box27688_8_gram16 : Tree 12 := .split 1 0x7541 3 7 (99142224510928) box27688_8_gram17 box27688_8_gram62
private theorem box27688_8_gram16_checked : box27688_8_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_8_gram16_run box27688_8_gram16_left_eq box27688_8_gram16_right_eq box27688_8_gram17_checked box27688_8_gram62_checked

def box27688_8_gram0 : Tree 12 := .split 9 0x76b2321073a8b276438597b4508480545481 1 7 (-114671920349500) box27688_8_gram1 box27688_8_gram16
private theorem box27688_8_gram0_checked : box27688_8_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_8_start = true :=
  Tree.checkToFrom_split_eq box27688_8_gram0_run box27688_8_gram0_left_eq box27688_8_gram0_right_eq box27688_8_gram1_checked box27688_8_gram16_checked

def box27688_8 : CoherenceTree 12 := .box box27688_8_gram0

theorem box27688_8_checked : box27688_8.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27688_8_gram0)
    box27688_8_start_eq box27688_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
