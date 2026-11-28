module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27136_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27136_3_start : Option (Grid 12) := box27136_3_startRows.map Grid.ofRows
private theorem box27136_3_start_eq : (some (angleStart row27136Pattern row27136Cuts (204896190859312, 205265626766245))) = box27136_3_start := by decide +kernel

private def box27136_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_start.bind (run row27136Orientation.signs 10 0x2130321092767692213032109276ba53a0439041))).map Grid.toRows)
private def box27136_3_gram0_run0 : Option (Grid 12) := box27136_3_gram0_run0Rows.map Grid.ofRows
private theorem box27136_3_gram0_run0_eq : (box27136_3_start.bind (run row27136Orientation.signs 10 0x2130321092767692213032109276ba53a0439041)) = box27136_3_gram0_run0 := by decide +kernel

private theorem box27136_3_gram0_run : box27136_3_start.bind (run row27136Orientation.signs 10 0x2130321092767692213032109276ba53a0439041) = box27136_3_gram0_run0 :=
  box27136_3_gram0_run0_eq

private def box27136_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram0_run0 0 0 4 7 (-111039001635210) false).map Grid.toRows)
private def box27136_3_gram0_left : Option (Grid 12) := box27136_3_gram0_leftRows.map Grid.ofRows
private theorem box27136_3_gram0_left_eq : splitChild? row27136Orientation.signs box27136_3_gram0_run0 0 0 4 7 (-111039001635210) false = box27136_3_gram0_left := by decide +kernel

private def box27136_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram0_run0 0 0 4 7 (-111039001635210) true).map Grid.toRows)
private def box27136_3_gram0_right : Option (Grid 12) := box27136_3_gram0_rightRows.map Grid.ofRows
private theorem box27136_3_gram0_right_eq : splitChild? row27136Orientation.signs box27136_3_gram0_run0 0 0 4 7 (-111039001635210) true = box27136_3_gram0_right := by decide +kernel

private def box27136_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram0_left.bind (run row27136Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box27136_3_gram1_run0 : Option (Grid 12) := box27136_3_gram1_run0Rows.map Grid.ofRows
private theorem box27136_3_gram1_run0_eq : (box27136_3_gram0_left.bind (run row27136Orientation.signs 1 0x97a4)) = box27136_3_gram1_run0 := by decide +kernel

private theorem box27136_3_gram1_run : box27136_3_gram0_left.bind (run row27136Orientation.signs 1 0x97a4) = box27136_3_gram1_run0 :=
  box27136_3_gram1_run0_eq

def box27136_3_gram1 : Tree 12 := .close 1 0x97a4
private theorem box27136_3_gram1_checked : box27136_3_gram1.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box27136_3_gram1_run (by decide +kernel)

private def box27136_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram0_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974))).map Grid.toRows)
private def box27136_3_gram2_run0 : Option (Grid 12) := box27136_3_gram2_run0Rows.map Grid.ofRows
private theorem box27136_3_gram2_run0_eq : (box27136_3_gram0_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974)) = box27136_3_gram2_run0 := by decide +kernel

private theorem box27136_3_gram2_run : box27136_3_gram0_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974) = box27136_3_gram2_run0 :=
  box27136_3_gram2_run0_eq

private def box27136_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram2_run0 0 0 3 7 (113378073571005) false).map Grid.toRows)
private def box27136_3_gram2_left : Option (Grid 12) := box27136_3_gram2_leftRows.map Grid.ofRows
private theorem box27136_3_gram2_left_eq : splitChild? row27136Orientation.signs box27136_3_gram2_run0 0 0 3 7 (113378073571005) false = box27136_3_gram2_left := by decide +kernel

private def box27136_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram2_run0 0 0 3 7 (113378073571005) true).map Grid.toRows)
private def box27136_3_gram2_right : Option (Grid 12) := box27136_3_gram2_rightRows.map Grid.ofRows
private theorem box27136_3_gram2_right_eq : splitChild? row27136Orientation.signs box27136_3_gram2_run0 0 0 3 7 (113378073571005) true = box27136_3_gram2_right := by decide +kernel

private def box27136_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram2_left.bind (run row27136Orientation.signs 13 0xa5735341543173a575a354a354a753a773a575a375b375bab7a3))).map Grid.toRows)
private def box27136_3_gram3_run0 : Option (Grid 12) := box27136_3_gram3_run0Rows.map Grid.ofRows
private theorem box27136_3_gram3_run0_eq : (box27136_3_gram2_left.bind (run row27136Orientation.signs 13 0xa5735341543173a575a354a354a753a773a575a375b375bab7a3)) = box27136_3_gram3_run0 := by decide +kernel

private theorem box27136_3_gram3_run : box27136_3_gram2_left.bind (run row27136Orientation.signs 13 0xa5735341543173a575a354a354a753a773a575a375b375bab7a3) = box27136_3_gram3_run0 :=
  box27136_3_gram3_run0_eq

def box27136_3_gram3 : Tree 12 := .close 13 0xa5735341543173a575a354a354a753a773a575a375b375bab7a3
private theorem box27136_3_gram3_checked : box27136_3_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27136_3_gram3_run (by decide +kernel)

private theorem box27136_3_gram4_run : box27136_3_gram2_right.bind (run row27136Orientation.signs 0 0x0) = box27136_3_gram2_right :=
  run_from_zero row27136Orientation.signs 0 box27136_3_gram2_right

private def box27136_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram2_right 0 0 4 7 (-63933633395926) false).map Grid.toRows)
private def box27136_3_gram4_left : Option (Grid 12) := box27136_3_gram4_leftRows.map Grid.ofRows
private theorem box27136_3_gram4_left_eq : splitChild? row27136Orientation.signs box27136_3_gram2_right 0 0 4 7 (-63933633395926) false = box27136_3_gram4_left := by decide +kernel

private def box27136_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram2_right 0 0 4 7 (-63933633395926) true).map Grid.toRows)
private def box27136_3_gram4_right : Option (Grid 12) := box27136_3_gram4_rightRows.map Grid.ofRows
private theorem box27136_3_gram4_right_eq : splitChild? row27136Orientation.signs box27136_3_gram2_right 0 0 4 7 (-63933633395926) true = box27136_3_gram4_right := by decide +kernel

private def box27136_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram4_left.bind (run row27136Orientation.signs 2 0xb0a37194))).map Grid.toRows)
private def box27136_3_gram5_run0 : Option (Grid 12) := box27136_3_gram5_run0Rows.map Grid.ofRows
private theorem box27136_3_gram5_run0_eq : (box27136_3_gram4_left.bind (run row27136Orientation.signs 2 0xb0a37194)) = box27136_3_gram5_run0 := by decide +kernel

private theorem box27136_3_gram5_run : box27136_3_gram4_left.bind (run row27136Orientation.signs 2 0xb0a37194) = box27136_3_gram5_run0 :=
  box27136_3_gram5_run0_eq

private def box27136_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram5_run0 0 0 3 7 (152254916424052) false).map Grid.toRows)
private def box27136_3_gram5_left : Option (Grid 12) := box27136_3_gram5_leftRows.map Grid.ofRows
private theorem box27136_3_gram5_left_eq : splitChild? row27136Orientation.signs box27136_3_gram5_run0 0 0 3 7 (152254916424052) false = box27136_3_gram5_left := by decide +kernel

private def box27136_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram5_run0 0 0 3 7 (152254916424052) true).map Grid.toRows)
private def box27136_3_gram5_right : Option (Grid 12) := box27136_3_gram5_rightRows.map Grid.ofRows
private theorem box27136_3_gram5_right_eq : splitChild? row27136Orientation.signs box27136_3_gram5_run0 0 0 3 7 (152254916424052) true = box27136_3_gram5_right := by decide +kernel

private theorem box27136_3_gram6_run : box27136_3_gram5_left.bind (run row27136Orientation.signs 0 0x0) = box27136_3_gram5_left :=
  run_from_zero row27136Orientation.signs 0 box27136_3_gram5_left

private def box27136_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram5_left 0 0 4 7 (-87486317515568) false).map Grid.toRows)
private def box27136_3_gram6_left : Option (Grid 12) := box27136_3_gram6_leftRows.map Grid.ofRows
private theorem box27136_3_gram6_left_eq : splitChild? row27136Orientation.signs box27136_3_gram5_left 0 0 4 7 (-87486317515568) false = box27136_3_gram6_left := by decide +kernel

private def box27136_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram5_left 0 0 4 7 (-87486317515568) true).map Grid.toRows)
private def box27136_3_gram6_right : Option (Grid 12) := box27136_3_gram6_rightRows.map Grid.ofRows
private theorem box27136_3_gram6_right_eq : splitChild? row27136Orientation.signs box27136_3_gram5_left 0 0 4 7 (-87486317515568) true = box27136_3_gram6_right := by decide +kernel

private def box27136_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram6_left.bind (run row27136Orientation.signs 13 0xb296b9a3b2a3927121903270a29797a471a4a194a97490747043))).map Grid.toRows)
private def box27136_3_gram7_run0 : Option (Grid 12) := box27136_3_gram7_run0Rows.map Grid.ofRows
private theorem box27136_3_gram7_run0_eq : (box27136_3_gram6_left.bind (run row27136Orientation.signs 13 0xb296b9a3b2a3927121903270a29797a471a4a194a97490747043)) = box27136_3_gram7_run0 := by decide +kernel

private theorem box27136_3_gram7_run : box27136_3_gram6_left.bind (run row27136Orientation.signs 13 0xb296b9a3b2a3927121903270a29797a471a4a194a97490747043) = box27136_3_gram7_run0 :=
  box27136_3_gram7_run0_eq

def box27136_3_gram7 : Tree 12 := .close 13 0xb296b9a3b2a3927121903270a29797a471a4a194a97490747043
private theorem box27136_3_gram7_checked : box27136_3_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27136_3_gram7_run (by decide +kernel)

private def box27136_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram6_right.bind (run row27136Orientation.signs 15 0xb9a3904393baa974b9a384919781a041a1749174704193ba71a4a194a974))).map Grid.toRows)
private def box27136_3_gram8_run0 : Option (Grid 12) := box27136_3_gram8_run0Rows.map Grid.ofRows
private theorem box27136_3_gram8_run0_eq : (box27136_3_gram6_right.bind (run row27136Orientation.signs 15 0xb9a3904393baa974b9a384919781a041a1749174704193ba71a4a194a974)) = box27136_3_gram8_run0 := by decide +kernel

private theorem box27136_3_gram8_run : box27136_3_gram6_right.bind (run row27136Orientation.signs 15 0xb9a3904393baa974b9a384919781a041a1749174704193ba71a4a194a974) = box27136_3_gram8_run0 :=
  box27136_3_gram8_run0_eq

private def box27136_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram8_run0 0 0 3 7 (132816494997528) false).map Grid.toRows)
private def box27136_3_gram8_left : Option (Grid 12) := box27136_3_gram8_leftRows.map Grid.ofRows
private theorem box27136_3_gram8_left_eq : splitChild? row27136Orientation.signs box27136_3_gram8_run0 0 0 3 7 (132816494997528) false = box27136_3_gram8_left := by decide +kernel

private def box27136_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram8_run0 0 0 3 7 (132816494997528) true).map Grid.toRows)
private def box27136_3_gram8_right : Option (Grid 12) := box27136_3_gram8_rightRows.map Grid.ofRows
private theorem box27136_3_gram8_right_eq : splitChild? row27136Orientation.signs box27136_3_gram8_run0 0 0 3 7 (132816494997528) true = box27136_3_gram8_right := by decide +kernel

private def box27136_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram8_left.bind (run row27136Orientation.signs 21 0x32a7a274a2b3423132402130321032ba42a7b296a2b392712130321032bab29692712190218082738073))).map Grid.toRows)
private def box27136_3_gram9_run0 : Option (Grid 12) := box27136_3_gram9_run0Rows.map Grid.ofRows
private theorem box27136_3_gram9_run0_eq : (box27136_3_gram8_left.bind (run row27136Orientation.signs 21 0x32a7a274a2b3423132402130321032ba42a7b296a2b392712130321032bab29692712190218082738073)) = box27136_3_gram9_run0 := by decide +kernel

private theorem box27136_3_gram9_run : box27136_3_gram8_left.bind (run row27136Orientation.signs 21 0x32a7a274a2b3423132402130321032ba42a7b296a2b392712130321032bab29692712190218082738073) = box27136_3_gram9_run0 :=
  box27136_3_gram9_run0_eq

def box27136_3_gram9 : Tree 12 := .close 21 0x32a7a274a2b3423132402130321032ba42a7b296a2b392712130321032bab29692712190218082738073
private theorem box27136_3_gram9_checked : box27136_3_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box27136_3_gram9_run (by decide +kernel)

private def box27136_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram8_right.bind (run row27136Orientation.signs 32 0xb2a8ba98a8b7a2b7b296b7a4a274b473b732829192814281827142714231b4a0a840b740213032baa297b2969276a974b9a3b0438043769297819271b4a0a2902190218032707140b0a9b49893749174a074907484738273807371437043))).map Grid.toRows)
private def box27136_3_gram10_run0 : Option (Grid 12) := box27136_3_gram10_run0Rows.map Grid.ofRows
private theorem box27136_3_gram10_run0_eq : (box27136_3_gram8_right.bind (run row27136Orientation.signs 32 0xb2a8ba98a8b7a2b7b296b7a4a274b473b732829192814281827142714231b4a0a840b740213032baa297b2969276a974b9a3b0438043769297819271b4a0a2902190218032707140b0a9b49893749174a074907484738273807371437043)) = box27136_3_gram10_run0 := by decide +kernel

private def box27136_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram10_run0.bind (run row27136Orientation.signs 15 0xb2a8ba98a8b7a2b7b296b7a4a274b473b732829192814281827142714231))).map Grid.toRows)
private def box27136_3_gram10_run32 : Option (Grid 12) := box27136_3_gram10_run32Rows.map Grid.ofRows
private theorem box27136_3_gram10_run32_eq : (box27136_3_gram10_run0.bind (run row27136Orientation.signs 15 0xb2a8ba98a8b7a2b7b296b7a4a274b473b732829192814281827142714231)) = box27136_3_gram10_run32 := by decide +kernel

private theorem box27136_3_gram10_run : box27136_3_gram8_right.bind (run row27136Orientation.signs 47 0xb2a8ba98a8b7a2b7b296b7a4a274b473b732829192814281827142714231b4a0a840b740213032baa297b2969276a974b9a3b0438043769297819271b4a0a2902190218032707140b0a9b49893749174a074907484738273807371437043) = box27136_3_gram10_run32 :=
  run_from_eq row27136Orientation.signs 32 15 0xb2a8ba98a8b7a2b7b296b7a4a274b473b732829192814281827142714231b4a0a840b740213032baa297b2969276a974b9a3b0438043769297819271b4a0a2902190218032707140b0a9b49893749174a074907484738273807371437043 box27136_3_gram10_run0_eq (box27136_3_gram10_run32_eq)

def box27136_3_gram10 : Tree 12 := .close 47 0xb2a8ba98a8b7a2b7b296b7a4a274b473b732829192814281827142714231b4a0a840b740213032baa297b2969276a974b9a3b0438043769297819271b4a0a2902190218032707140b0a9b49893749174a074907484738273807371437043
private theorem box27136_3_gram10_checked : box27136_3_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box27136_3_gram10_run (by decide +kernel)

def box27136_3_gram8 : Tree 12 := .split 15 0xb9a3904393baa974b9a384919781a041a1749174704193ba71a4a194a974 3 7 (132816494997528) box27136_3_gram9 box27136_3_gram10
private theorem box27136_3_gram8_checked : box27136_3_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27136_3_gram8_run box27136_3_gram8_left_eq box27136_3_gram8_right_eq box27136_3_gram9_checked box27136_3_gram10_checked

def box27136_3_gram6 : Tree 12 := .split 0 0x0 4 7 (-87486317515568) box27136_3_gram7 box27136_3_gram8
private theorem box27136_3_gram6_checked : box27136_3_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box27136_3_gram6_run box27136_3_gram6_left_eq box27136_3_gram6_right_eq box27136_3_gram7_checked box27136_3_gram8_checked

private def box27136_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram5_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_3_gram11_run0 : Option (Grid 12) := box27136_3_gram11_run0Rows.map Grid.ofRows
private theorem box27136_3_gram11_run0_eq : (box27136_3_gram5_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_3_gram11_run0 := by decide +kernel

private theorem box27136_3_gram11_run : box27136_3_gram5_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_3_gram11_run0 :=
  box27136_3_gram11_run0_eq

def box27136_3_gram11 : Tree 12 := .close 1 0x7043
private theorem box27136_3_gram11_checked : box27136_3_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box27136_3_gram11_run (by decide +kernel)

def box27136_3_gram5 : Tree 12 := .split 2 0xb0a37194 3 7 (152254916424052) box27136_3_gram6 box27136_3_gram11
private theorem box27136_3_gram5_checked : box27136_3_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27136_3_gram5_run box27136_3_gram5_left_eq box27136_3_gram5_right_eq box27136_3_gram6_checked box27136_3_gram11_checked

private theorem box27136_3_gram12_run : box27136_3_gram4_right.bind (run row27136Orientation.signs 0 0x0) = box27136_3_gram4_right :=
  run_from_zero row27136Orientation.signs 0 box27136_3_gram4_right

private def box27136_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram4_right 0 0 3 7 (159321850168625) false).map Grid.toRows)
private def box27136_3_gram12_left : Option (Grid 12) := box27136_3_gram12_leftRows.map Grid.ofRows
private theorem box27136_3_gram12_left_eq : splitChild? row27136Orientation.signs box27136_3_gram4_right 0 0 3 7 (159321850168625) false = box27136_3_gram12_left := by decide +kernel

private def box27136_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram4_right 0 0 3 7 (159321850168625) true).map Grid.toRows)
private def box27136_3_gram12_right : Option (Grid 12) := box27136_3_gram12_rightRows.map Grid.ofRows
private theorem box27136_3_gram12_right_eq : splitChild? row27136Orientation.signs box27136_3_gram4_right 0 0 3 7 (159321850168625) true = box27136_3_gram12_right := by decide +kernel

private theorem box27136_3_gram13_run : box27136_3_gram12_left.bind (run row27136Orientation.signs 0 0x0) = box27136_3_gram12_left :=
  run_from_zero row27136Orientation.signs 0 box27136_3_gram12_left

private def box27136_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram12_left 0 0 4 7 (-40380949276284) false).map Grid.toRows)
private def box27136_3_gram13_left : Option (Grid 12) := box27136_3_gram13_leftRows.map Grid.ofRows
private theorem box27136_3_gram13_left_eq : splitChild? row27136Orientation.signs box27136_3_gram12_left 0 0 4 7 (-40380949276284) false = box27136_3_gram13_left := by decide +kernel

private def box27136_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram12_left 0 0 4 7 (-40380949276284) true).map Grid.toRows)
private def box27136_3_gram13_right : Option (Grid 12) := box27136_3_gram13_rightRows.map Grid.ofRows
private theorem box27136_3_gram13_right_eq : splitChild? row27136Orientation.signs box27136_3_gram12_left 0 0 4 7 (-40380949276284) true = box27136_3_gram13_right := by decide +kernel

private def box27136_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram13_left.bind (run row27136Orientation.signs 7 0xb9a3904393ba71a4a194a9747043))).map Grid.toRows)
private def box27136_3_gram14_run0 : Option (Grid 12) := box27136_3_gram14_run0Rows.map Grid.ofRows
private theorem box27136_3_gram14_run0_eq : (box27136_3_gram13_left.bind (run row27136Orientation.signs 7 0xb9a3904393ba71a4a194a9747043)) = box27136_3_gram14_run0 := by decide +kernel

private theorem box27136_3_gram14_run : box27136_3_gram13_left.bind (run row27136Orientation.signs 7 0xb9a3904393ba71a4a194a9747043) = box27136_3_gram14_run0 :=
  box27136_3_gram14_run0_eq

private def box27136_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram14_run0 0 0 3 7 (136349961869815) false).map Grid.toRows)
private def box27136_3_gram14_left : Option (Grid 12) := box27136_3_gram14_leftRows.map Grid.ofRows
private theorem box27136_3_gram14_left_eq : splitChild? row27136Orientation.signs box27136_3_gram14_run0 0 0 3 7 (136349961869815) false = box27136_3_gram14_left := by decide +kernel

private def box27136_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram14_run0 0 0 3 7 (136349961869815) true).map Grid.toRows)
private def box27136_3_gram14_right : Option (Grid 12) := box27136_3_gram14_rightRows.map Grid.ofRows
private theorem box27136_3_gram14_right_eq : splitChild? row27136Orientation.signs box27136_3_gram14_run0 0 0 3 7 (136349961869815) true = box27136_3_gram14_right := by decide +kernel

private def box27136_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram14_left.bind (run row27136Orientation.signs 2 0x80737130))).map Grid.toRows)
private def box27136_3_gram15_run0 : Option (Grid 12) := box27136_3_gram15_run0Rows.map Grid.ofRows
private theorem box27136_3_gram15_run0_eq : (box27136_3_gram14_left.bind (run row27136Orientation.signs 2 0x80737130)) = box27136_3_gram15_run0 := by decide +kernel

private theorem box27136_3_gram15_run : box27136_3_gram14_left.bind (run row27136Orientation.signs 2 0x80737130) = box27136_3_gram15_run0 :=
  box27136_3_gram15_run0_eq

private def box27136_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram15_run0 0 0 4 7 (-52157291336105) false).map Grid.toRows)
private def box27136_3_gram15_left : Option (Grid 12) := box27136_3_gram15_leftRows.map Grid.ofRows
private theorem box27136_3_gram15_left_eq : splitChild? row27136Orientation.signs box27136_3_gram15_run0 0 0 4 7 (-52157291336105) false = box27136_3_gram15_left := by decide +kernel

private def box27136_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram15_run0 0 0 4 7 (-52157291336105) true).map Grid.toRows)
private def box27136_3_gram15_right : Option (Grid 12) := box27136_3_gram15_rightRows.map Grid.ofRows
private theorem box27136_3_gram15_right_eq : splitChild? row27136Orientation.signs box27136_3_gram15_run0 0 0 4 7 (-52157291336105) true = box27136_3_gram15_right := by decide +kernel

private def box27136_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram15_left.bind (run row27136Orientation.signs 32 0xb96292bab2a992a7b2969276a274a2b3423132402130321032ba92a742a7b296a2b37692927121903210b2969276b9a3769292712190218082739043804393ba71a47194a9748473))).map Grid.toRows)
private def box27136_3_gram16_run0 : Option (Grid 12) := box27136_3_gram16_run0Rows.map Grid.ofRows
private theorem box27136_3_gram16_run0_eq : (box27136_3_gram15_left.bind (run row27136Orientation.signs 32 0xb96292bab2a992a7b2969276a274a2b3423132402130321032ba92a742a7b296a2b37692927121903210b2969276b9a3769292712190218082739043804393ba71a47194a9748473)) = box27136_3_gram16_run0 := by decide +kernel

private def box27136_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram16_run0.bind (run row27136Orientation.signs 4 0xb96292bab2a992a7))).map Grid.toRows)
private def box27136_3_gram16_run32 : Option (Grid 12) := box27136_3_gram16_run32Rows.map Grid.ofRows
private theorem box27136_3_gram16_run32_eq : (box27136_3_gram16_run0.bind (run row27136Orientation.signs 4 0xb96292bab2a992a7)) = box27136_3_gram16_run32 := by decide +kernel

private theorem box27136_3_gram16_run : box27136_3_gram15_left.bind (run row27136Orientation.signs 36 0xb96292bab2a992a7b2969276a274a2b3423132402130321032ba92a742a7b296a2b37692927121903210b2969276b9a3769292712190218082739043804393ba71a47194a9748473) = box27136_3_gram16_run32 :=
  run_from_eq row27136Orientation.signs 32 4 0xb96292bab2a992a7b2969276a274a2b3423132402130321032ba92a742a7b296a2b37692927121903210b2969276b9a3769292712190218082739043804393ba71a47194a9748473 box27136_3_gram16_run0_eq (box27136_3_gram16_run32_eq)

def box27136_3_gram16 : Tree 12 := .close 36 0xb96292bab2a992a7b2969276a274a2b3423132402130321032ba92a742a7b296a2b37692927121903210b2969276b9a3769292712190218082739043804393ba71a47194a9748473
private theorem box27136_3_gram16_checked : box27136_3_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box27136_3_gram16_run (by decide +kernel)

private def box27136_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram15_right.bind (run row27136Orientation.signs 17 0xa073a043a07273417041a2909270a3b971a470a4a094a97493749074714370437041))).map Grid.toRows)
private def box27136_3_gram17_run0 : Option (Grid 12) := box27136_3_gram17_run0Rows.map Grid.ofRows
private theorem box27136_3_gram17_run0_eq : (box27136_3_gram15_right.bind (run row27136Orientation.signs 17 0xa073a043a07273417041a2909270a3b971a470a4a094a97493749074714370437041)) = box27136_3_gram17_run0 := by decide +kernel

private theorem box27136_3_gram17_run : box27136_3_gram15_right.bind (run row27136Orientation.signs 17 0xa073a043a07273417041a2909270a3b971a470a4a094a97493749074714370437041) = box27136_3_gram17_run0 :=
  box27136_3_gram17_run0_eq

def box27136_3_gram17 : Tree 12 := .close 17 0xa073a043a07273417041a2909270a3b971a470a4a094a97493749074714370437041
private theorem box27136_3_gram17_checked : box27136_3_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box27136_3_gram17_run (by decide +kernel)

def box27136_3_gram15 : Tree 12 := .split 2 0x80737130 4 7 (-52157291336105) box27136_3_gram16 box27136_3_gram17
private theorem box27136_3_gram15_checked : box27136_3_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box27136_3_gram15_run box27136_3_gram15_left_eq box27136_3_gram15_right_eq box27136_3_gram16_checked box27136_3_gram17_checked

private def box27136_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram14_right.bind (run row27136Orientation.signs 11 0x21808273321080436072218071308473827380737043))).map Grid.toRows)
private def box27136_3_gram18_run0 : Option (Grid 12) := box27136_3_gram18_run0Rows.map Grid.ofRows
private theorem box27136_3_gram18_run0_eq : (box27136_3_gram14_right.bind (run row27136Orientation.signs 11 0x21808273321080436072218071308473827380737043)) = box27136_3_gram18_run0 := by decide +kernel

private theorem box27136_3_gram18_run : box27136_3_gram14_right.bind (run row27136Orientation.signs 11 0x21808273321080436072218071308473827380737043) = box27136_3_gram18_run0 :=
  box27136_3_gram18_run0_eq

private def box27136_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram18_run0 0 0 4 7 (-52157291336105) false).map Grid.toRows)
private def box27136_3_gram18_left : Option (Grid 12) := box27136_3_gram18_leftRows.map Grid.ofRows
private theorem box27136_3_gram18_left_eq : splitChild? row27136Orientation.signs box27136_3_gram18_run0 0 0 4 7 (-52157291336105) false = box27136_3_gram18_left := by decide +kernel

private def box27136_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram18_run0 0 0 4 7 (-52157291336105) true).map Grid.toRows)
private def box27136_3_gram18_right : Option (Grid 12) := box27136_3_gram18_rightRows.map Grid.ofRows
private theorem box27136_3_gram18_right_eq : splitChild? row27136Orientation.signs box27136_3_gram18_run0 0 0 4 7 (-52157291336105) true = box27136_3_gram18_right := by decide +kernel

private def box27136_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram18_left.bind (run row27136Orientation.signs 27 0xb2a9b2969276a974a274a2b37692978192818271427142312130321032ba42a7b296b9a392712180714071a4a9749374827370433210))).map Grid.toRows)
private def box27136_3_gram19_run0 : Option (Grid 12) := box27136_3_gram19_run0Rows.map Grid.ofRows
private theorem box27136_3_gram19_run0_eq : (box27136_3_gram18_left.bind (run row27136Orientation.signs 27 0xb2a9b2969276a974a274a2b37692978192818271427142312130321032ba42a7b296b9a392712180714071a4a9749374827370433210)) = box27136_3_gram19_run0 := by decide +kernel

private theorem box27136_3_gram19_run : box27136_3_gram18_left.bind (run row27136Orientation.signs 27 0xb2a9b2969276a974a274a2b37692978192818271427142312130321032ba42a7b296b9a392712180714071a4a9749374827370433210) = box27136_3_gram19_run0 :=
  box27136_3_gram19_run0_eq

def box27136_3_gram19 : Tree 12 := .close 27 0xb2a9b2969276a974a274a2b37692978192818271427142312130321032ba42a7b296b9a392712180714071a4a9749374827370433210
private theorem box27136_3_gram19_checked : box27136_3_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box27136_3_gram19_run (by decide +kernel)

private def box27136_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram18_right.bind (run row27136Orientation.signs 32 0xa094a074a983a8b2ba92a872a072906270328291928182712130321032ba60a9a697b2969276a6b3a2b376929281827121306320321032bab296927663946074a0722130321032ba92a76497b296a2b37692a672927121803210b296a2b3b9a392718271218093bab29671a4a9748273927171403210))).map Grid.toRows)
private def box27136_3_gram20_run0 : Option (Grid 12) := box27136_3_gram20_run0Rows.map Grid.ofRows
private theorem box27136_3_gram20_run0_eq : (box27136_3_gram18_right.bind (run row27136Orientation.signs 32 0xa094a074a983a8b2ba92a872a072906270328291928182712130321032ba60a9a697b2969276a6b3a2b376929281827121306320321032bab296927663946074a0722130321032ba92a76497b296a2b37692a672927121803210b296a2b3b9a392718271218093bab29671a4a9748273927171403210)) = box27136_3_gram20_run0 := by decide +kernel

private def box27136_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram20_run0.bind (run row27136Orientation.signs 27 0xa094a074a983a8b2ba92a872a072906270328291928182712130321032ba60a9a697b2969276a6b3a2b3769292818271213063203210))).map Grid.toRows)
private def box27136_3_gram20_run32 : Option (Grid 12) := box27136_3_gram20_run32Rows.map Grid.ofRows
private theorem box27136_3_gram20_run32_eq : (box27136_3_gram20_run0.bind (run row27136Orientation.signs 27 0xa094a074a983a8b2ba92a872a072906270328291928182712130321032ba60a9a697b2969276a6b3a2b3769292818271213063203210)) = box27136_3_gram20_run32 := by decide +kernel

private theorem box27136_3_gram20_run : box27136_3_gram18_right.bind (run row27136Orientation.signs 59 0xa094a074a983a8b2ba92a872a072906270328291928182712130321032ba60a9a697b2969276a6b3a2b376929281827121306320321032bab296927663946074a0722130321032ba92a76497b296a2b37692a672927121803210b296a2b3b9a392718271218093bab29671a4a9748273927171403210) = box27136_3_gram20_run32 :=
  run_from_eq row27136Orientation.signs 32 27 0xa094a074a983a8b2ba92a872a072906270328291928182712130321032ba60a9a697b2969276a6b3a2b376929281827121306320321032bab296927663946074a0722130321032ba92a76497b296a2b37692a672927121803210b296a2b3b9a392718271218093bab29671a4a9748273927171403210 box27136_3_gram20_run0_eq (box27136_3_gram20_run32_eq)

def box27136_3_gram20 : Tree 12 := .close 59 0xa094a074a983a8b2ba92a872a072906270328291928182712130321032ba60a9a697b2969276a6b3a2b376929281827121306320321032bab296927663946074a0722130321032ba92a76497b296a2b37692a672927121803210b296a2b3b9a392718271218093bab29671a4a9748273927171403210
private theorem box27136_3_gram20_checked : box27136_3_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box27136_3_gram20_run (by decide +kernel)

def box27136_3_gram18 : Tree 12 := .split 11 0x21808273321080436072218071308473827380737043 4 7 (-52157291336105) box27136_3_gram19 box27136_3_gram20
private theorem box27136_3_gram18_checked : box27136_3_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box27136_3_gram18_run box27136_3_gram18_left_eq box27136_3_gram18_right_eq box27136_3_gram19_checked box27136_3_gram20_checked

def box27136_3_gram14 : Tree 12 := .split 7 0xb9a3904393ba71a4a194a9747043 3 7 (136349961869815) box27136_3_gram15 box27136_3_gram18
private theorem box27136_3_gram14_checked : box27136_3_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box27136_3_gram14_run box27136_3_gram14_left_eq box27136_3_gram14_right_eq box27136_3_gram15_checked box27136_3_gram18_checked

private def box27136_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram13_right.bind (run row27136Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27136_3_gram21_run0 : Option (Grid 12) := box27136_3_gram21_run0Rows.map Grid.ofRows
private theorem box27136_3_gram21_run0_eq : (box27136_3_gram13_right.bind (run row27136Orientation.signs 1 0xa974)) = box27136_3_gram21_run0 := by decide +kernel

private theorem box27136_3_gram21_run : box27136_3_gram13_right.bind (run row27136Orientation.signs 1 0xa974) = box27136_3_gram21_run0 :=
  box27136_3_gram21_run0_eq

private def box27136_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram21_run0 0 0 3 7 (136349961869815) false).map Grid.toRows)
private def box27136_3_gram21_left : Option (Grid 12) := box27136_3_gram21_leftRows.map Grid.ofRows
private theorem box27136_3_gram21_left_eq : splitChild? row27136Orientation.signs box27136_3_gram21_run0 0 0 3 7 (136349961869815) false = box27136_3_gram21_left := by decide +kernel

private def box27136_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram21_run0 0 0 3 7 (136349961869815) true).map Grid.toRows)
private def box27136_3_gram21_right : Option (Grid 12) := box27136_3_gram21_rightRows.map Grid.ofRows
private theorem box27136_3_gram21_right_eq : splitChild? row27136Orientation.signs box27136_3_gram21_run0 0 0 3 7 (136349961869815) true = box27136_3_gram21_right := by decide +kernel

private def box27136_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram21_left.bind (run row27136Orientation.signs 32 0x8094804390629281849091402130321032bab398b29692766074b9a3827376929062829132919281932121803210649792766074827381438043769292816470213032106497847382737692218032708430937491749074607482738073714370437130))).map Grid.toRows)
private def box27136_3_gram22_run0 : Option (Grid 12) := box27136_3_gram22_run0Rows.map Grid.ofRows
private theorem box27136_3_gram22_run0_eq : (box27136_3_gram21_left.bind (run row27136Orientation.signs 32 0x8094804390629281849091402130321032bab398b29692766074b9a3827376929062829132919281932121803210649792766074827381438043769292816470213032106497847382737692218032708430937491749074607482738073714370437130)) = box27136_3_gram22_run0 := by decide +kernel

private def box27136_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram22_run0.bind (run row27136Orientation.signs 18 0x8094804390629281849091402130321032bab398b29692766074b9a38273769290628291))).map Grid.toRows)
private def box27136_3_gram22_run32 : Option (Grid 12) := box27136_3_gram22_run32Rows.map Grid.ofRows
private theorem box27136_3_gram22_run32_eq : (box27136_3_gram22_run0.bind (run row27136Orientation.signs 18 0x8094804390629281849091402130321032bab398b29692766074b9a38273769290628291)) = box27136_3_gram22_run32 := by decide +kernel

private theorem box27136_3_gram22_run : box27136_3_gram21_left.bind (run row27136Orientation.signs 50 0x8094804390629281849091402130321032bab398b29692766074b9a3827376929062829132919281932121803210649792766074827381438043769292816470213032106497847382737692218032708430937491749074607482738073714370437130) = box27136_3_gram22_run32 :=
  run_from_eq row27136Orientation.signs 32 18 0x8094804390629281849091402130321032bab398b29692766074b9a3827376929062829132919281932121803210649792766074827381438043769292816470213032106497847382737692218032708430937491749074607482738073714370437130 box27136_3_gram22_run0_eq (box27136_3_gram22_run32_eq)

def box27136_3_gram22 : Tree 12 := .close 50 0x8094804390629281849091402130321032bab398b29692766074b9a3827376929062829132919281932121803210649792766074827381438043769292816470213032106497847382737692218032708430937491749074607482738073714370437130
private theorem box27136_3_gram22_checked : box27136_3_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box27136_3_gram22_run (by decide +kernel)

private def box27136_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram21_right.bind (run row27136Orientation.signs 16 0x9276769292812180827332102180827332108043218071308473827380737043))).map Grid.toRows)
private def box27136_3_gram23_run0 : Option (Grid 12) := box27136_3_gram23_run0Rows.map Grid.ofRows
private theorem box27136_3_gram23_run0_eq : (box27136_3_gram21_right.bind (run row27136Orientation.signs 16 0x9276769292812180827332102180827332108043218071308473827380737043)) = box27136_3_gram23_run0 := by decide +kernel

private theorem box27136_3_gram23_run : box27136_3_gram21_right.bind (run row27136Orientation.signs 16 0x9276769292812180827332102180827332108043218071308473827380737043) = box27136_3_gram23_run0 :=
  box27136_3_gram23_run0_eq

private def box27136_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram23_run0 0 0 4 7 (-28604607216463) false).map Grid.toRows)
private def box27136_3_gram23_left : Option (Grid 12) := box27136_3_gram23_leftRows.map Grid.ofRows
private theorem box27136_3_gram23_left_eq : splitChild? row27136Orientation.signs box27136_3_gram23_run0 0 0 4 7 (-28604607216463) false = box27136_3_gram23_left := by decide +kernel

private def box27136_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram23_run0 0 0 4 7 (-28604607216463) true).map Grid.toRows)
private def box27136_3_gram23_right : Option (Grid 12) := box27136_3_gram23_rightRows.map Grid.ofRows
private theorem box27136_3_gram23_right_eq : splitChild? row27136Orientation.signs box27136_3_gram23_run0 0 0 4 7 (-28604607216463) true = box27136_3_gram23_right := by decide +kernel

private def box27136_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram23_left.bind (run row27136Orientation.signs 7 0x93bab9a38043a974937484737043))).map Grid.toRows)
private def box27136_3_gram24_run0 : Option (Grid 12) := box27136_3_gram24_run0Rows.map Grid.ofRows
private theorem box27136_3_gram24_run0_eq : (box27136_3_gram23_left.bind (run row27136Orientation.signs 7 0x93bab9a38043a974937484737043)) = box27136_3_gram24_run0 := by decide +kernel

private theorem box27136_3_gram24_run : box27136_3_gram23_left.bind (run row27136Orientation.signs 7 0x93bab9a38043a974937484737043) = box27136_3_gram24_run0 :=
  box27136_3_gram24_run0_eq

private def box27136_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram24_run0 0 0 3 7 (147835906019220) false).map Grid.toRows)
private def box27136_3_gram24_left : Option (Grid 12) := box27136_3_gram24_leftRows.map Grid.ofRows
private theorem box27136_3_gram24_left_eq : splitChild? row27136Orientation.signs box27136_3_gram24_run0 0 0 3 7 (147835906019220) false = box27136_3_gram24_left := by decide +kernel

private def box27136_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram24_run0 0 0 3 7 (147835906019220) true).map Grid.toRows)
private def box27136_3_gram24_right : Option (Grid 12) := box27136_3_gram24_rightRows.map Grid.ofRows
private theorem box27136_3_gram24_right_eq : splitChild? row27136Orientation.signs box27136_3_gram24_run0 0 0 3 7 (147835906019220) true = box27136_3_gram24_right := by decide +kernel

private def box27136_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram24_left.bind (run row27136Orientation.signs 29 0x32baa3b9b3a9a29792b6b2969276a394a9749374a9b3b9a39783ba53769292712180321093bab39871a4a1949374917482738073714370432180))).map Grid.toRows)
private def box27136_3_gram25_run0 : Option (Grid 12) := box27136_3_gram25_run0Rows.map Grid.ofRows
private theorem box27136_3_gram25_run0_eq : (box27136_3_gram24_left.bind (run row27136Orientation.signs 29 0x32baa3b9b3a9a29792b6b2969276a394a9749374a9b3b9a39783ba53769292712180321093bab39871a4a1949374917482738073714370432180)) = box27136_3_gram25_run0 := by decide +kernel

private theorem box27136_3_gram25_run : box27136_3_gram24_left.bind (run row27136Orientation.signs 29 0x32baa3b9b3a9a29792b6b2969276a394a9749374a9b3b9a39783ba53769292712180321093bab39871a4a1949374917482738073714370432180) = box27136_3_gram25_run0 :=
  box27136_3_gram25_run0_eq

def box27136_3_gram25 : Tree 12 := .close 29 0x32baa3b9b3a9a29792b6b2969276a394a9749374a9b3b9a39783ba53769292712180321093bab39871a4a1949374917482738073714370432180
private theorem box27136_3_gram25_checked : box27136_3_gram25.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box27136_3_gram25_run (by decide +kernel)

private def box27136_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram24_right.bind (run row27136Orientation.signs 32 0x6320321063ba63a9a69732876074a6b376928291978192818271634021306320321032ba6497b2969276a974a674917460748143769260729781928184718271218064978473827380737143704376929281218071407130))).map Grid.toRows)
private def box27136_3_gram26_run0 : Option (Grid 12) := box27136_3_gram26_run0Rows.map Grid.ofRows
private theorem box27136_3_gram26_run0_eq : (box27136_3_gram24_right.bind (run row27136Orientation.signs 32 0x6320321063ba63a9a69732876074a6b376928291978192818271634021306320321032ba6497b2969276a974a674917460748143769260729781928184718271218064978473827380737143704376929281218071407130)) = box27136_3_gram26_run0 := by decide +kernel

private def box27136_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram26_run0.bind (run row27136Orientation.signs 12 0x6320321063ba63a9a69732876074a6b37692829197819281))).map Grid.toRows)
private def box27136_3_gram26_run32 : Option (Grid 12) := box27136_3_gram26_run32Rows.map Grid.ofRows
private theorem box27136_3_gram26_run32_eq : (box27136_3_gram26_run0.bind (run row27136Orientation.signs 12 0x6320321063ba63a9a69732876074a6b37692829197819281)) = box27136_3_gram26_run32 := by decide +kernel

private theorem box27136_3_gram26_run : box27136_3_gram24_right.bind (run row27136Orientation.signs 44 0x6320321063ba63a9a69732876074a6b376928291978192818271634021306320321032ba6497b2969276a974a674917460748143769260729781928184718271218064978473827380737143704376929281218071407130) = box27136_3_gram26_run32 :=
  run_from_eq row27136Orientation.signs 32 12 0x6320321063ba63a9a69732876074a6b376928291978192818271634021306320321032ba6497b2969276a974a674917460748143769260729781928184718271218064978473827380737143704376929281218071407130 box27136_3_gram26_run0_eq (box27136_3_gram26_run32_eq)

def box27136_3_gram26 : Tree 12 := .close 44 0x6320321063ba63a9a69732876074a6b376928291978192818271634021306320321032ba6497b2969276a974a674917460748143769260729781928184718271218064978473827380737143704376929281218071407130
private theorem box27136_3_gram26_checked : box27136_3_gram26.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box27136_3_gram26_run (by decide +kernel)

def box27136_3_gram24 : Tree 12 := .split 7 0x93bab9a38043a974937484737043 3 7 (147835906019220) box27136_3_gram25 box27136_3_gram26
private theorem box27136_3_gram24_checked : box27136_3_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box27136_3_gram24_run box27136_3_gram24_left_eq box27136_3_gram24_right_eq box27136_3_gram25_checked box27136_3_gram26_checked

private def box27136_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram23_right.bind (run row27136Orientation.signs 32 0xa064a6b3ba53a692649260926472a072a6427642703292818271a2414231a940a14071404230213063203210b398649732879276a1b5639470946074b9a3ba53814376926472a172a072906282919271423021303210b398b1986497328792769374a2746074b9a38473769282919281847142312180934064974297a97493749174907482738073714370433210))).map Grid.toRows)
private def box27136_3_gram27_run0 : Option (Grid 12) := box27136_3_gram27_run0Rows.map Grid.ofRows
private theorem box27136_3_gram27_run0_eq : (box27136_3_gram23_right.bind (run row27136Orientation.signs 32 0xa064a6b3ba53a692649260926472a072a6427642703292818271a2414231a940a14071404230213063203210b398649732879276a1b5639470946074b9a3ba53814376926472a172a072906282919271423021303210b398b1986497328792769374a2746074b9a38473769282919281847142312180934064974297a97493749174907482738073714370433210)) = box27136_3_gram27_run0 := by decide +kernel

private def box27136_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram27_run0.bind (run row27136Orientation.signs 32 0xa064a6b3ba53a692649260926472a072a6427642703292818271a2414231a940a14071404230213063203210b398649732879276a1b5639470946074b9a3ba53814376926472a172a07290628291))).map Grid.toRows)
private def box27136_3_gram27_run32 : Option (Grid 12) := box27136_3_gram27_run32Rows.map Grid.ofRows
private theorem box27136_3_gram27_run32_eq : (box27136_3_gram27_run0.bind (run row27136Orientation.signs 32 0xa064a6b3ba53a692649260926472a072a6427642703292818271a2414231a940a14071404230213063203210b398649732879276a1b5639470946074b9a3ba53814376926472a172a07290628291)) = box27136_3_gram27_run32 := by decide +kernel

private def box27136_3_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram27_run32.bind (run row27136Orientation.signs 7 0xa064a6b3ba53a692649260926472))).map Grid.toRows)
private def box27136_3_gram27_run64 : Option (Grid 12) := box27136_3_gram27_run64Rows.map Grid.ofRows
private theorem box27136_3_gram27_run64_eq : (box27136_3_gram27_run32.bind (run row27136Orientation.signs 7 0xa064a6b3ba53a692649260926472)) = box27136_3_gram27_run64 := by decide +kernel

private theorem box27136_3_gram27_run : box27136_3_gram23_right.bind (run row27136Orientation.signs 71 0xa064a6b3ba53a692649260926472a072a6427642703292818271a2414231a940a14071404230213063203210b398649732879276a1b5639470946074b9a3ba53814376926472a172a072906282919271423021303210b398b1986497328792769374a2746074b9a38473769282919281847142312180934064974297a97493749174907482738073714370433210) = box27136_3_gram27_run64 :=
  run_from_eq row27136Orientation.signs 32 39 0xa064a6b3ba53a692649260926472a072a6427642703292818271a2414231a940a14071404230213063203210b398649732879276a1b5639470946074b9a3ba53814376926472a172a072906282919271423021303210b398b1986497328792769374a2746074b9a38473769282919281847142312180934064974297a97493749174907482738073714370433210 box27136_3_gram27_run0_eq (run_from_eq row27136Orientation.signs 32 7 0xa064a6b3ba53a692649260926472a072a6427642703292818271a2414231a940a14071404230213063203210b398649732879276a1b5639470946074b9a3ba53814376926472a172a07290628291 box27136_3_gram27_run32_eq (box27136_3_gram27_run64_eq))

def box27136_3_gram27 : Tree 12 := .close 71 0xa064a6b3ba53a692649260926472a072a6427642703292818271a2414231a940a14071404230213063203210b398649732879276a1b5639470946074b9a3ba53814376926472a172a072906282919271423021303210b398b1986497328792769374a2746074b9a38473769282919281847142312180934064974297a97493749174907482738073714370433210
private theorem box27136_3_gram27_checked : box27136_3_gram27.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box27136_3_gram27_run (by decide +kernel)

def box27136_3_gram23 : Tree 12 := .split 16 0x9276769292812180827332102180827332108043218071308473827380737043 4 7 (-28604607216463) box27136_3_gram24 box27136_3_gram27
private theorem box27136_3_gram23_checked : box27136_3_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box27136_3_gram23_run box27136_3_gram23_left_eq box27136_3_gram23_right_eq box27136_3_gram24_checked box27136_3_gram27_checked

def box27136_3_gram21 : Tree 12 := .split 1 0xa974 3 7 (136349961869815) box27136_3_gram22 box27136_3_gram23
private theorem box27136_3_gram21_checked : box27136_3_gram21.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box27136_3_gram21_run box27136_3_gram21_left_eq box27136_3_gram21_right_eq box27136_3_gram22_checked box27136_3_gram23_checked

def box27136_3_gram13 : Tree 12 := .split 0 0x0 4 7 (-40380949276284) box27136_3_gram14 box27136_3_gram21
private theorem box27136_3_gram13_checked : box27136_3_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box27136_3_gram13_run box27136_3_gram13_left_eq box27136_3_gram13_right_eq box27136_3_gram14_checked box27136_3_gram21_checked

private def box27136_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram12_right.bind (run row27136Orientation.signs 7 0x8273213032106072213032877043))).map Grid.toRows)
private def box27136_3_gram28_run0 : Option (Grid 12) := box27136_3_gram28_run0Rows.map Grid.ofRows
private theorem box27136_3_gram28_run0_eq : (box27136_3_gram12_right.bind (run row27136Orientation.signs 7 0x8273213032106072213032877043)) = box27136_3_gram28_run0 := by decide +kernel

private theorem box27136_3_gram28_run : box27136_3_gram12_right.bind (run row27136Orientation.signs 7 0x8273213032106072213032877043) = box27136_3_gram28_run0 :=
  box27136_3_gram28_run0_eq

private def box27136_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram28_run0 0 0 4 7 (-40380949276284) false).map Grid.toRows)
private def box27136_3_gram28_left : Option (Grid 12) := box27136_3_gram28_leftRows.map Grid.ofRows
private theorem box27136_3_gram28_left_eq : splitChild? row27136Orientation.signs box27136_3_gram28_run0 0 0 4 7 (-40380949276284) false = box27136_3_gram28_left := by decide +kernel

private def box27136_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram28_run0 0 0 4 7 (-40380949276284) true).map Grid.toRows)
private def box27136_3_gram28_right : Option (Grid 12) := box27136_3_gram28_rightRows.map Grid.ofRows
private theorem box27136_3_gram28_right_eq : splitChild? row27136Orientation.signs box27136_3_gram28_run0 0 0 4 7 (-40380949276284) true = box27136_3_gram28_right := by decide +kernel

private def box27136_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram28_left.bind (run row27136Orientation.signs 7 0x7092907297819271714071307043))).map Grid.toRows)
private def box27136_3_gram29_run0 : Option (Grid 12) := box27136_3_gram29_run0Rows.map Grid.ofRows
private theorem box27136_3_gram29_run0_eq : (box27136_3_gram28_left.bind (run row27136Orientation.signs 7 0x7092907297819271714071307043)) = box27136_3_gram29_run0 := by decide +kernel

private theorem box27136_3_gram29_run : box27136_3_gram28_left.bind (run row27136Orientation.signs 7 0x7092907297819271714071307043) = box27136_3_gram29_run0 :=
  box27136_3_gram29_run0_eq

def box27136_3_gram29 : Tree 12 := .close 7 0x7092907297819271714071307043
private theorem box27136_3_gram29_checked : box27136_3_gram29.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box27136_3_gram29_run (by decide +kernel)

private theorem box27136_3_gram30_run : box27136_3_gram28_right.bind (run row27136Orientation.signs 0 0x0) = box27136_3_gram28_right :=
  run_from_zero row27136Orientation.signs 0 box27136_3_gram28_right

private def box27136_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram28_right 0 0 3 7 (182293738467435) false).map Grid.toRows)
private def box27136_3_gram30_left : Option (Grid 12) := box27136_3_gram30_leftRows.map Grid.ofRows
private theorem box27136_3_gram30_left_eq : splitChild? row27136Orientation.signs box27136_3_gram28_right 0 0 3 7 (182293738467435) false = box27136_3_gram30_left := by decide +kernel

private def box27136_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_3_gram28_right 0 0 3 7 (182293738467435) true).map Grid.toRows)
private def box27136_3_gram30_right : Option (Grid 12) := box27136_3_gram30_rightRows.map Grid.ofRows
private theorem box27136_3_gram30_right_eq : splitChild? row27136Orientation.signs box27136_3_gram28_right 0 0 3 7 (182293738467435) true = box27136_3_gram30_right := by decide +kernel

private def box27136_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram30_left.bind (run row27136Orientation.signs 29 0x90747082976290628291928182712130321032879276607476928291927121806497927680437692927182712180847380737143827171407130))).map Grid.toRows)
private def box27136_3_gram31_run0 : Option (Grid 12) := box27136_3_gram31_run0Rows.map Grid.ofRows
private theorem box27136_3_gram31_run0_eq : (box27136_3_gram30_left.bind (run row27136Orientation.signs 29 0x90747082976290628291928182712130321032879276607476928291927121806497927680437692927182712180847380737143827171407130)) = box27136_3_gram31_run0 := by decide +kernel

private theorem box27136_3_gram31_run : box27136_3_gram30_left.bind (run row27136Orientation.signs 29 0x90747082976290628291928182712130321032879276607476928291927121806497927680437692927182712180847380737143827171407130) = box27136_3_gram31_run0 :=
  box27136_3_gram31_run0_eq

def box27136_3_gram31 : Tree 12 := .close 29 0x90747082976290628291928182712130321032879276607476928291927121806497927680437692927182712180847380737143827171407130
private theorem box27136_3_gram31_checked : box27136_3_gram31.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box27136_3_gram31_run (by decide +kernel)

private def box27136_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_3_gram30_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_3_gram32_run0 : Option (Grid 12) := box27136_3_gram32_run0Rows.map Grid.ofRows
private theorem box27136_3_gram32_run0_eq : (box27136_3_gram30_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_3_gram32_run0 := by decide +kernel

private theorem box27136_3_gram32_run : box27136_3_gram30_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_3_gram32_run0 :=
  box27136_3_gram32_run0_eq

def box27136_3_gram32 : Tree 12 := .close 1 0x7043
private theorem box27136_3_gram32_checked : box27136_3_gram32.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box27136_3_gram32_run (by decide +kernel)

def box27136_3_gram30 : Tree 12 := .split 0 0x0 3 7 (182293738467435) box27136_3_gram31 box27136_3_gram32
private theorem box27136_3_gram30_checked : box27136_3_gram30.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box27136_3_gram30_run box27136_3_gram30_left_eq box27136_3_gram30_right_eq box27136_3_gram31_checked box27136_3_gram32_checked

def box27136_3_gram28 : Tree 12 := .split 7 0x8273213032106072213032877043 4 7 (-40380949276284) box27136_3_gram29 box27136_3_gram30
private theorem box27136_3_gram28_checked : box27136_3_gram28.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box27136_3_gram28_run box27136_3_gram28_left_eq box27136_3_gram28_right_eq box27136_3_gram29_checked box27136_3_gram30_checked

def box27136_3_gram12 : Tree 12 := .split 0 0x0 3 7 (159321850168625) box27136_3_gram13 box27136_3_gram28
private theorem box27136_3_gram12_checked : box27136_3_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27136_3_gram12_run box27136_3_gram12_left_eq box27136_3_gram12_right_eq box27136_3_gram13_checked box27136_3_gram28_checked

def box27136_3_gram4 : Tree 12 := .split 0 0x0 4 7 (-63933633395926) box27136_3_gram5 box27136_3_gram12
private theorem box27136_3_gram4_checked : box27136_3_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27136_3_gram4_run box27136_3_gram4_left_eq box27136_3_gram4_right_eq box27136_3_gram5_checked box27136_3_gram12_checked

def box27136_3_gram2 : Tree 12 := .split 4 0xb051b198b9a3a974 3 7 (113378073571005) box27136_3_gram3 box27136_3_gram4
private theorem box27136_3_gram2_checked : box27136_3_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_3_gram2_run box27136_3_gram2_left_eq box27136_3_gram2_right_eq box27136_3_gram3_checked box27136_3_gram4_checked

def box27136_3_gram0 : Tree 12 := .split 10 0x2130321092767692213032109276ba53a0439041 4 7 (-111039001635210) box27136_3_gram1 box27136_3_gram2
private theorem box27136_3_gram0_checked : box27136_3_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_3_start = true :=
  Tree.checkToFrom_split_eq box27136_3_gram0_run box27136_3_gram0_left_eq box27136_3_gram0_right_eq box27136_3_gram1_checked box27136_3_gram2_checked

def box27136_3 : CoherenceTree 12 := .box box27136_3_gram0

theorem box27136_3_checked : box27136_3.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27136_3_gram0)
    box27136_3_start_eq box27136_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
