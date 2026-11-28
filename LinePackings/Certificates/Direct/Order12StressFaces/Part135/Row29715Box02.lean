module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29715 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29715_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29715Pattern row29715Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box29715_2_start : Option (Grid 12) := box29715_2_startRows.map Grid.ofRows
private theorem box29715_2_start_eq : (some (angleStart row29715Pattern row29715Cuts (204896190859312, 205265626766245))) = box29715_2_start := by decide +kernel

private def box29715_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_start.bind (run row29715Orientation.signs 10 0x2130321021303210213043a7948673a5b891a470))).map Grid.toRows)
private def box29715_2_gram0_run0 : Option (Grid 12) := box29715_2_gram0_run0Rows.map Grid.ofRows
private theorem box29715_2_gram0_run0_eq : (box29715_2_start.bind (run row29715Orientation.signs 10 0x2130321021303210213043a7948673a5b891a470)) = box29715_2_gram0_run0 := by decide +kernel

private theorem box29715_2_gram0_run : box29715_2_start.bind (run row29715Orientation.signs 10 0x2130321021303210213043a7948673a5b891a470) = box29715_2_gram0_run0 :=
  box29715_2_gram0_run0_eq

private def box29715_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram0_run0 0 0 2 4 (-109906020362080) false).map Grid.toRows)
private def box29715_2_gram0_left : Option (Grid 12) := box29715_2_gram0_leftRows.map Grid.ofRows
private theorem box29715_2_gram0_left_eq : splitChild? row29715Orientation.signs box29715_2_gram0_run0 0 0 2 4 (-109906020362080) false = box29715_2_gram0_left := by decide +kernel

private def box29715_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram0_run0 0 0 2 4 (-109906020362080) true).map Grid.toRows)
private def box29715_2_gram0_right : Option (Grid 12) := box29715_2_gram0_rightRows.map Grid.ofRows
private theorem box29715_2_gram0_right_eq : splitChild? row29715Orientation.signs box29715_2_gram0_run0 0 0 2 4 (-109906020362080) true = box29715_2_gram0_right := by decide +kernel

private def box29715_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram0_left.bind (run row29715Orientation.signs 1 0x2140))).map Grid.toRows)
private def box29715_2_gram1_run0 : Option (Grid 12) := box29715_2_gram1_run0Rows.map Grid.ofRows
private theorem box29715_2_gram1_run0_eq : (box29715_2_gram0_left.bind (run row29715Orientation.signs 1 0x2140)) = box29715_2_gram1_run0 := by decide +kernel

private theorem box29715_2_gram1_run : box29715_2_gram0_left.bind (run row29715Orientation.signs 1 0x2140) = box29715_2_gram1_run0 :=
  box29715_2_gram1_run0_eq

private def box29715_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram1_run0 0 0 1 2 (78327320871715) false).map Grid.toRows)
private def box29715_2_gram1_left : Option (Grid 12) := box29715_2_gram1_leftRows.map Grid.ofRows
private theorem box29715_2_gram1_left_eq : splitChild? row29715Orientation.signs box29715_2_gram1_run0 0 0 1 2 (78327320871715) false = box29715_2_gram1_left := by decide +kernel

private def box29715_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram1_run0 0 0 1 2 (78327320871715) true).map Grid.toRows)
private def box29715_2_gram1_right : Option (Grid 12) := box29715_2_gram1_rightRows.map Grid.ofRows
private theorem box29715_2_gram1_right_eq : splitChild? row29715Orientation.signs box29715_2_gram1_run0 0 0 1 2 (78327320871715) true = box29715_2_gram1_right := by decide +kernel

private def box29715_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram1_left.bind (run row29715Orientation.signs 2 0x52b6b281))).map Grid.toRows)
private def box29715_2_gram2_run0 : Option (Grid 12) := box29715_2_gram2_run0Rows.map Grid.ofRows
private theorem box29715_2_gram2_run0_eq : (box29715_2_gram1_left.bind (run row29715Orientation.signs 2 0x52b6b281)) = box29715_2_gram2_run0 := by decide +kernel

private theorem box29715_2_gram2_run : box29715_2_gram1_left.bind (run row29715Orientation.signs 2 0x52b6b281) = box29715_2_gram2_run0 :=
  box29715_2_gram2_run0_eq

private def box29715_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram2_run0 0 0 2 4 (-145303356818253) false).map Grid.toRows)
private def box29715_2_gram2_left : Option (Grid 12) := box29715_2_gram2_leftRows.map Grid.ofRows
private theorem box29715_2_gram2_left_eq : splitChild? row29715Orientation.signs box29715_2_gram2_run0 0 0 2 4 (-145303356818253) false = box29715_2_gram2_left := by decide +kernel

private def box29715_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram2_run0 0 0 2 4 (-145303356818253) true).map Grid.toRows)
private def box29715_2_gram2_right : Option (Grid 12) := box29715_2_gram2_rightRows.map Grid.ofRows
private theorem box29715_2_gram2_right_eq : splitChild? row29715Orientation.signs box29715_2_gram2_run0 0 0 2 4 (-145303356818253) true = box29715_2_gram2_right := by decide +kernel

private def box29715_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram2_left.bind (run row29715Orientation.signs 7 0x6310a27597848742614260425241))).map Grid.toRows)
private def box29715_2_gram3_run0 : Option (Grid 12) := box29715_2_gram3_run0Rows.map Grid.ofRows
private theorem box29715_2_gram3_run0_eq : (box29715_2_gram2_left.bind (run row29715Orientation.signs 7 0x6310a27597848742614260425241)) = box29715_2_gram3_run0 := by decide +kernel

private theorem box29715_2_gram3_run : box29715_2_gram2_left.bind (run row29715Orientation.signs 7 0x6310a27597848742614260425241) = box29715_2_gram3_run0 :=
  box29715_2_gram3_run0_eq

private def box29715_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram3_run0 0 0 1 2 (47577793014178) false).map Grid.toRows)
private def box29715_2_gram3_left : Option (Grid 12) := box29715_2_gram3_leftRows.map Grid.ofRows
private theorem box29715_2_gram3_left_eq : splitChild? row29715Orientation.signs box29715_2_gram3_run0 0 0 1 2 (47577793014178) false = box29715_2_gram3_left := by decide +kernel

private def box29715_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram3_run0 0 0 1 2 (47577793014178) true).map Grid.toRows)
private def box29715_2_gram3_right : Option (Grid 12) := box29715_2_gram3_rightRows.map Grid.ofRows
private theorem box29715_2_gram3_right_eq : splitChild? row29715Orientation.signs box29715_2_gram3_run0 0 0 1 2 (47577793014178) true = box29715_2_gram3_right := by decide +kernel

private def box29715_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram3_left.bind (run row29715Orientation.signs 32 0x87328791978132819730713083ba73ba8396b3659064815497a3a8727352b781b821852153216320a8b9639752b69786a2753275b265b165768497a3a253619271828572735271526152a94297428742b2919281425152413210))).map Grid.toRows)
private def box29715_2_gram4_run0 : Option (Grid 12) := box29715_2_gram4_run0Rows.map Grid.ofRows
private theorem box29715_2_gram4_run0_eq : (box29715_2_gram3_left.bind (run row29715Orientation.signs 32 0x87328791978132819730713083ba73ba8396b3659064815497a3a8727352b781b821852153216320a8b9639752b69786a2753275b265b165768497a3a253619271828572735271526152a94297428742b2919281425152413210)) = box29715_2_gram4_run0 := by decide +kernel

private def box29715_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram4_run0.bind (run row29715Orientation.signs 13 0x87328791978132819730713083ba73ba8396b3659064815497a3))).map Grid.toRows)
private def box29715_2_gram4_run32 : Option (Grid 12) := box29715_2_gram4_run32Rows.map Grid.ofRows
private theorem box29715_2_gram4_run32_eq : (box29715_2_gram4_run0.bind (run row29715Orientation.signs 13 0x87328791978132819730713083ba73ba8396b3659064815497a3)) = box29715_2_gram4_run32 := by decide +kernel

private theorem box29715_2_gram4_run : box29715_2_gram3_left.bind (run row29715Orientation.signs 45 0x87328791978132819730713083ba73ba8396b3659064815497a3a8727352b781b821852153216320a8b9639752b69786a2753275b265b165768497a3a253619271828572735271526152a94297428742b2919281425152413210) = box29715_2_gram4_run32 :=
  run_from_eq row29715Orientation.signs 32 13 0x87328791978132819730713083ba73ba8396b3659064815497a3a8727352b781b821852153216320a8b9639752b69786a2753275b265b165768497a3a253619271828572735271526152a94297428742b2919281425152413210 box29715_2_gram4_run0_eq (box29715_2_gram4_run32_eq)

def box29715_2_gram4 : Tree 12 := .close 45 0x87328791978132819730713083ba73ba8396b3659064815497a3a8727352b781b821852153216320a8b9639752b69786a2753275b265b165768497a3a253619271828572735271526152a94297428742b2919281425152413210
private theorem box29715_2_gram4_checked : box29715_2_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box29715_2_gram4_run (by decide +kernel)

private def box29715_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram3_right.bind (run row29715Orientation.signs 3 0x753252413210))).map Grid.toRows)
private def box29715_2_gram5_run0 : Option (Grid 12) := box29715_2_gram5_run0Rows.map Grid.ofRows
private theorem box29715_2_gram5_run0_eq : (box29715_2_gram3_right.bind (run row29715Orientation.signs 3 0x753252413210)) = box29715_2_gram5_run0 := by decide +kernel

private theorem box29715_2_gram5_run : box29715_2_gram3_right.bind (run row29715Orientation.signs 3 0x753252413210) = box29715_2_gram5_run0 :=
  box29715_2_gram5_run0_eq

def box29715_2_gram5 : Tree 12 := .close 3 0x753252413210
private theorem box29715_2_gram5_checked : box29715_2_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box29715_2_gram5_run (by decide +kernel)

def box29715_2_gram3 : Tree 12 := .split 7 0x6310a27597848742614260425241 1 2 (47577793014178) box29715_2_gram4 box29715_2_gram5
private theorem box29715_2_gram3_checked : box29715_2_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box29715_2_gram3_run box29715_2_gram3_left_eq box29715_2_gram3_right_eq box29715_2_gram4_checked box29715_2_gram5_checked

private def box29715_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram2_right.bind (run row29715Orientation.signs 6 0xb26552b6b26552b6b2658742))).map Grid.toRows)
private def box29715_2_gram6_run0 : Option (Grid 12) := box29715_2_gram6_run0Rows.map Grid.ofRows
private theorem box29715_2_gram6_run0_eq : (box29715_2_gram2_right.bind (run row29715Orientation.signs 6 0xb26552b6b26552b6b2658742)) = box29715_2_gram6_run0 := by decide +kernel

private theorem box29715_2_gram6_run : box29715_2_gram2_right.bind (run row29715Orientation.signs 6 0xb26552b6b26552b6b2658742) = box29715_2_gram6_run0 :=
  box29715_2_gram6_run0_eq

private def box29715_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram6_run0 0 0 1 2 (47577793014178) false).map Grid.toRows)
private def box29715_2_gram6_left : Option (Grid 12) := box29715_2_gram6_leftRows.map Grid.ofRows
private theorem box29715_2_gram6_left_eq : splitChild? row29715Orientation.signs box29715_2_gram6_run0 0 0 1 2 (47577793014178) false = box29715_2_gram6_left := by decide +kernel

private def box29715_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram6_run0 0 0 1 2 (47577793014178) true).map Grid.toRows)
private def box29715_2_gram6_right : Option (Grid 12) := box29715_2_gram6_rightRows.map Grid.ofRows
private theorem box29715_2_gram6_right_eq : splitChild? row29715Orientation.signs box29715_2_gram6_run0 0 0 1 2 (47577793014178) true = box29715_2_gram6_right := by decide +kernel

private def box29715_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram6_left.bind (run row29715Orientation.signs 31 0x8732328183212130839673a532a5a27581548572735287424251852163215321632052b632a5a275b265b2915321602152b6b1656192b291928161203210))).map Grid.toRows)
private def box29715_2_gram7_run0 : Option (Grid 12) := box29715_2_gram7_run0Rows.map Grid.ofRows
private theorem box29715_2_gram7_run0_eq : (box29715_2_gram6_left.bind (run row29715Orientation.signs 31 0x8732328183212130839673a532a5a27581548572735287424251852163215321632052b632a5a275b265b2915321602152b6b1656192b291928161203210)) = box29715_2_gram7_run0 := by decide +kernel

private theorem box29715_2_gram7_run : box29715_2_gram6_left.bind (run row29715Orientation.signs 31 0x8732328183212130839673a532a5a27581548572735287424251852163215321632052b632a5a275b265b2915321602152b6b1656192b291928161203210) = box29715_2_gram7_run0 :=
  box29715_2_gram7_run0_eq

def box29715_2_gram7 : Tree 12 := .close 31 0x8732328183212130839673a532a5a27581548572735287424251852163215321632052b632a5a275b265b2915321602152b6b1656192b291928161203210
private theorem box29715_2_gram7_checked : box29715_2_gram7.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box29715_2_gram7_run (by decide +kernel)

private def box29715_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram6_right.bind (run row29715Orientation.signs 5 0x43828372437273523210))).map Grid.toRows)
private def box29715_2_gram8_run0 : Option (Grid 12) := box29715_2_gram8_run0Rows.map Grid.ofRows
private theorem box29715_2_gram8_run0_eq : (box29715_2_gram6_right.bind (run row29715Orientation.signs 5 0x43828372437273523210)) = box29715_2_gram8_run0 := by decide +kernel

private theorem box29715_2_gram8_run : box29715_2_gram6_right.bind (run row29715Orientation.signs 5 0x43828372437273523210) = box29715_2_gram8_run0 :=
  box29715_2_gram8_run0_eq

def box29715_2_gram8 : Tree 12 := .close 5 0x43828372437273523210
private theorem box29715_2_gram8_checked : box29715_2_gram8.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box29715_2_gram8_run (by decide +kernel)

def box29715_2_gram6 : Tree 12 := .split 6 0xb26552b6b26552b6b2658742 1 2 (47577793014178) box29715_2_gram7 box29715_2_gram8
private theorem box29715_2_gram6_checked : box29715_2_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box29715_2_gram6_run box29715_2_gram6_left_eq box29715_2_gram6_right_eq box29715_2_gram7_checked box29715_2_gram8_checked

def box29715_2_gram2 : Tree 12 := .split 2 0x52b6b281 2 4 (-145303356818253) box29715_2_gram3 box29715_2_gram6
private theorem box29715_2_gram2_checked : box29715_2_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box29715_2_gram2_run box29715_2_gram2_left_eq box29715_2_gram2_right_eq box29715_2_gram3_checked box29715_2_gram6_checked

private def box29715_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram1_right.bind (run row29715Orientation.signs 6 0x437273524251524121303210))).map Grid.toRows)
private def box29715_2_gram9_run0 : Option (Grid 12) := box29715_2_gram9_run0Rows.map Grid.ofRows
private theorem box29715_2_gram9_run0_eq : (box29715_2_gram1_right.bind (run row29715Orientation.signs 6 0x437273524251524121303210)) = box29715_2_gram9_run0 := by decide +kernel

private theorem box29715_2_gram9_run : box29715_2_gram1_right.bind (run row29715Orientation.signs 6 0x437273524251524121303210) = box29715_2_gram9_run0 :=
  box29715_2_gram9_run0_eq

def box29715_2_gram9 : Tree 12 := .close 6 0x437273524251524121303210
private theorem box29715_2_gram9_checked : box29715_2_gram9.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_2_gram9_run (by decide +kernel)

def box29715_2_gram1 : Tree 12 := .split 1 0x2140 1 2 (78327320871715) box29715_2_gram2 box29715_2_gram9
private theorem box29715_2_gram1_checked : box29715_2_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_2_gram1_run box29715_2_gram1_left_eq box29715_2_gram1_right_eq box29715_2_gram2_checked box29715_2_gram9_checked

private def box29715_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram0_right.bind (run row29715Orientation.signs 4 0x52b6b29692648742))).map Grid.toRows)
private def box29715_2_gram10_run0 : Option (Grid 12) := box29715_2_gram10_run0Rows.map Grid.ofRows
private theorem box29715_2_gram10_run0_eq : (box29715_2_gram0_right.bind (run row29715Orientation.signs 4 0x52b6b29692648742)) = box29715_2_gram10_run0 := by decide +kernel

private theorem box29715_2_gram10_run : box29715_2_gram0_right.bind (run row29715Orientation.signs 4 0x52b6b29692648742) = box29715_2_gram10_run0 :=
  box29715_2_gram10_run0_eq

private def box29715_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram10_run0 0 0 1 2 (83458715433106) false).map Grid.toRows)
private def box29715_2_gram10_left : Option (Grid 12) := box29715_2_gram10_leftRows.map Grid.ofRows
private theorem box29715_2_gram10_left_eq : splitChild? row29715Orientation.signs box29715_2_gram10_run0 0 0 1 2 (83458715433106) false = box29715_2_gram10_left := by decide +kernel

private def box29715_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram10_run0 0 0 1 2 (83458715433106) true).map Grid.toRows)
private def box29715_2_gram10_right : Option (Grid 12) := box29715_2_gram10_rightRows.map Grid.ofRows
private theorem box29715_2_gram10_right_eq : splitChild? row29715Orientation.signs box29715_2_gram10_run0 0 0 1 2 (83458715433106) true = box29715_2_gram10_right := by decide +kernel

private def box29715_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram10_left.bind (run row29715Orientation.signs 4 0x52b6b26552b6b281))).map Grid.toRows)
private def box29715_2_gram11_run0 : Option (Grid 12) := box29715_2_gram11_run0Rows.map Grid.ofRows
private theorem box29715_2_gram11_run0_eq : (box29715_2_gram10_left.bind (run row29715Orientation.signs 4 0x52b6b26552b6b281)) = box29715_2_gram11_run0 := by decide +kernel

private theorem box29715_2_gram11_run : box29715_2_gram10_left.bind (run row29715Orientation.signs 4 0x52b6b26552b6b281) = box29715_2_gram11_run0 :=
  box29715_2_gram11_run0_eq

private def box29715_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram11_run0 0 0 1 2 (50143490294874) false).map Grid.toRows)
private def box29715_2_gram11_left : Option (Grid 12) := box29715_2_gram11_leftRows.map Grid.ofRows
private theorem box29715_2_gram11_left_eq : splitChild? row29715Orientation.signs box29715_2_gram11_run0 0 0 1 2 (50143490294874) false = box29715_2_gram11_left := by decide +kernel

private def box29715_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_2_gram11_run0 0 0 1 2 (50143490294874) true).map Grid.toRows)
private def box29715_2_gram11_right : Option (Grid 12) := box29715_2_gram11_rightRows.map Grid.ofRows
private theorem box29715_2_gram11_right_eq : splitChild? row29715Orientation.signs box29715_2_gram11_run0 0 0 1 2 (50143490294874) true = box29715_2_gram11_right := by decide +kernel

private def box29715_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram11_left.bind (run row29715Orientation.signs 4 0xb562b29192815241))).map Grid.toRows)
private def box29715_2_gram12_run0 : Option (Grid 12) := box29715_2_gram12_run0Rows.map Grid.ofRows
private theorem box29715_2_gram12_run0_eq : (box29715_2_gram11_left.bind (run row29715Orientation.signs 4 0xb562b29192815241)) = box29715_2_gram12_run0 := by decide +kernel

private theorem box29715_2_gram12_run : box29715_2_gram11_left.bind (run row29715Orientation.signs 4 0xb562b29192815241) = box29715_2_gram12_run0 :=
  box29715_2_gram12_run0_eq

def box29715_2_gram12 : Tree 12 := .close 4 0xb562b29192815241
private theorem box29715_2_gram12_checked : box29715_2_gram12.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box29715_2_gram12_run (by decide +kernel)

private def box29715_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram11_right.bind (run row29715Orientation.signs 7 0x52b6b26552737352b28153213210))).map Grid.toRows)
private def box29715_2_gram13_run0 : Option (Grid 12) := box29715_2_gram13_run0Rows.map Grid.ofRows
private theorem box29715_2_gram13_run0_eq : (box29715_2_gram11_right.bind (run row29715Orientation.signs 7 0x52b6b26552737352b28153213210)) = box29715_2_gram13_run0 := by decide +kernel

private theorem box29715_2_gram13_run : box29715_2_gram11_right.bind (run row29715Orientation.signs 7 0x52b6b26552737352b28153213210) = box29715_2_gram13_run0 :=
  box29715_2_gram13_run0_eq

def box29715_2_gram13 : Tree 12 := .close 7 0x52b6b26552737352b28153213210
private theorem box29715_2_gram13_checked : box29715_2_gram13.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box29715_2_gram13_run (by decide +kernel)

def box29715_2_gram11 : Tree 12 := .split 4 0x52b6b26552b6b281 1 2 (50143490294874) box29715_2_gram12 box29715_2_gram13
private theorem box29715_2_gram11_checked : box29715_2_gram11.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box29715_2_gram11_run box29715_2_gram11_left_eq box29715_2_gram11_right_eq box29715_2_gram12_checked box29715_2_gram13_checked

private def box29715_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_2_gram10_right.bind (run row29715Orientation.signs 15 0xb562b29121305210321052b6b26592835273507373828372832121303210))).map Grid.toRows)
private def box29715_2_gram14_run0 : Option (Grid 12) := box29715_2_gram14_run0Rows.map Grid.ofRows
private theorem box29715_2_gram14_run0_eq : (box29715_2_gram10_right.bind (run row29715Orientation.signs 15 0xb562b29121305210321052b6b26592835273507373828372832121303210)) = box29715_2_gram14_run0 := by decide +kernel

private theorem box29715_2_gram14_run : box29715_2_gram10_right.bind (run row29715Orientation.signs 15 0xb562b29121305210321052b6b26592835273507373828372832121303210) = box29715_2_gram14_run0 :=
  box29715_2_gram14_run0_eq

def box29715_2_gram14 : Tree 12 := .close 15 0xb562b29121305210321052b6b26592835273507373828372832121303210
private theorem box29715_2_gram14_checked : box29715_2_gram14.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box29715_2_gram14_run (by decide +kernel)

def box29715_2_gram10 : Tree 12 := .split 4 0x52b6b29692648742 1 2 (83458715433106) box29715_2_gram11 box29715_2_gram14
private theorem box29715_2_gram10_checked : box29715_2_gram10.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_2_gram10_run box29715_2_gram10_left_eq box29715_2_gram10_right_eq box29715_2_gram11_checked box29715_2_gram14_checked

def box29715_2_gram0 : Tree 12 := .split 10 0x2130321021303210213043a7948673a5b891a470 2 4 (-109906020362080) box29715_2_gram1 box29715_2_gram10
private theorem box29715_2_gram0_checked : box29715_2_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_2_start = true :=
  Tree.checkToFrom_split_eq box29715_2_gram0_run box29715_2_gram0_left_eq box29715_2_gram0_right_eq box29715_2_gram1_checked box29715_2_gram10_checked

def box29715_2 : CoherenceTree 12 := .box box29715_2_gram0

theorem box29715_2_checked : box29715_2.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box29715_2_gram0)
    box29715_2_start_eq box29715_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
