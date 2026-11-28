module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27136_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27136_2_start : Option (Grid 12) := box27136_2_startRows.map Grid.ofRows
private theorem box27136_2_start_eq : (some (angleStart row27136Pattern row27136Cuts (204526754952379, 204896190859312))) = box27136_2_start := by decide +kernel

private def box27136_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_start.bind (run row27136Orientation.signs 13 0x32109276769221303210927621303210ba53a043904121303210))).map Grid.toRows)
private def box27136_2_gram0_run0 : Option (Grid 12) := box27136_2_gram0_run0Rows.map Grid.ofRows
private theorem box27136_2_gram0_run0_eq : (box27136_2_start.bind (run row27136Orientation.signs 13 0x32109276769221303210927621303210ba53a043904121303210)) = box27136_2_gram0_run0 := by decide +kernel

private theorem box27136_2_gram0_run : box27136_2_start.bind (run row27136Orientation.signs 13 0x32109276769221303210927621303210ba53a043904121303210) = box27136_2_gram0_run0 :=
  box27136_2_gram0_run0_eq

private def box27136_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram0_run0 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box27136_2_gram0_left : Option (Grid 12) := box27136_2_gram0_leftRows.map Grid.ofRows
private theorem box27136_2_gram0_left_eq : splitChild? row27136Orientation.signs box27136_2_gram0_run0 0 0 4 7 (-110324860391599) false = box27136_2_gram0_left := by decide +kernel

private def box27136_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram0_run0 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box27136_2_gram0_right : Option (Grid 12) := box27136_2_gram0_rightRows.map Grid.ofRows
private theorem box27136_2_gram0_right_eq : splitChild? row27136Orientation.signs box27136_2_gram0_run0 0 0 4 7 (-110324860391599) true = box27136_2_gram0_right := by decide +kernel

private def box27136_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram0_left.bind (run row27136Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box27136_2_gram1_run0 : Option (Grid 12) := box27136_2_gram1_run0Rows.map Grid.ofRows
private theorem box27136_2_gram1_run0_eq : (box27136_2_gram0_left.bind (run row27136Orientation.signs 1 0x97a4)) = box27136_2_gram1_run0 := by decide +kernel

private theorem box27136_2_gram1_run : box27136_2_gram0_left.bind (run row27136Orientation.signs 1 0x97a4) = box27136_2_gram1_run0 :=
  box27136_2_gram1_run0_eq

def box27136_2_gram1 : Tree 12 := .close 1 0x97a4
private theorem box27136_2_gram1_checked : box27136_2_gram1.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box27136_2_gram1_run (by decide +kernel)

private def box27136_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram0_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974))).map Grid.toRows)
private def box27136_2_gram2_run0 : Option (Grid 12) := box27136_2_gram2_run0Rows.map Grid.ofRows
private theorem box27136_2_gram2_run0_eq : (box27136_2_gram0_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974)) = box27136_2_gram2_run0 := by decide +kernel

private theorem box27136_2_gram2_run : box27136_2_gram0_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974) = box27136_2_gram2_run0 :=
  box27136_2_gram2_run0_eq

private def box27136_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram2_run0 0 0 3 7 (112690954108126) false).map Grid.toRows)
private def box27136_2_gram2_left : Option (Grid 12) := box27136_2_gram2_leftRows.map Grid.ofRows
private theorem box27136_2_gram2_left_eq : splitChild? row27136Orientation.signs box27136_2_gram2_run0 0 0 3 7 (112690954108126) false = box27136_2_gram2_left := by decide +kernel

private def box27136_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram2_run0 0 0 3 7 (112690954108126) true).map Grid.toRows)
private def box27136_2_gram2_right : Option (Grid 12) := box27136_2_gram2_rightRows.map Grid.ofRows
private theorem box27136_2_gram2_right_eq : splitChild? row27136Orientation.signs box27136_2_gram2_run0 0 0 3 7 (112690954108126) true = box27136_2_gram2_right := by decide +kernel

private def box27136_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram2_left.bind (run row27136Orientation.signs 8 0xa57373a575a353a773a575b375bab7a3))).map Grid.toRows)
private def box27136_2_gram3_run0 : Option (Grid 12) := box27136_2_gram3_run0Rows.map Grid.ofRows
private theorem box27136_2_gram3_run0_eq : (box27136_2_gram2_left.bind (run row27136Orientation.signs 8 0xa57373a575a353a773a575b375bab7a3)) = box27136_2_gram3_run0 := by decide +kernel

private theorem box27136_2_gram3_run : box27136_2_gram2_left.bind (run row27136Orientation.signs 8 0xa57373a575a353a773a575b375bab7a3) = box27136_2_gram3_run0 :=
  box27136_2_gram3_run0_eq

def box27136_2_gram3 : Tree 12 := .close 8 0xa57373a575a353a773a575b375bab7a3
private theorem box27136_2_gram3_checked : box27136_2_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27136_2_gram3_run (by decide +kernel)

private theorem box27136_2_gram4_run : box27136_2_gram2_right.bind (run row27136Orientation.signs 0 0x0) = box27136_2_gram2_right :=
  run_from_zero row27136Orientation.signs 0 box27136_2_gram2_right

private def box27136_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram2_right 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27136_2_gram4_left : Option (Grid 12) := box27136_2_gram4_leftRows.map Grid.ofRows
private theorem box27136_2_gram4_left_eq : splitChild? row27136Orientation.signs box27136_2_gram2_right 0 0 4 7 (-63039195157743) false = box27136_2_gram4_left := by decide +kernel

private def box27136_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram2_right 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27136_2_gram4_right : Option (Grid 12) := box27136_2_gram4_rightRows.map Grid.ofRows
private theorem box27136_2_gram4_right_eq : splitChild? row27136Orientation.signs box27136_2_gram2_right 0 0 4 7 (-63039195157743) true = box27136_2_gram4_right := by decide +kernel

private def box27136_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram4_left.bind (run row27136Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27136_2_gram5_run0 : Option (Grid 12) := box27136_2_gram5_run0Rows.map Grid.ofRows
private theorem box27136_2_gram5_run0_eq : (box27136_2_gram4_left.bind (run row27136Orientation.signs 1 0x7194)) = box27136_2_gram5_run0 := by decide +kernel

private theorem box27136_2_gram5_run : box27136_2_gram4_left.bind (run row27136Orientation.signs 1 0x7194) = box27136_2_gram5_run0 :=
  box27136_2_gram5_run0_eq

private def box27136_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram5_run0 0 0 3 7 (152789600564488) false).map Grid.toRows)
private def box27136_2_gram5_left : Option (Grid 12) := box27136_2_gram5_leftRows.map Grid.ofRows
private theorem box27136_2_gram5_left_eq : splitChild? row27136Orientation.signs box27136_2_gram5_run0 0 0 3 7 (152789600564488) false = box27136_2_gram5_left := by decide +kernel

private def box27136_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram5_run0 0 0 3 7 (152789600564488) true).map Grid.toRows)
private def box27136_2_gram5_right : Option (Grid 12) := box27136_2_gram5_rightRows.map Grid.ofRows
private theorem box27136_2_gram5_right_eq : splitChild? row27136Orientation.signs box27136_2_gram5_run0 0 0 3 7 (152789600564488) true = box27136_2_gram5_right := by decide +kernel

private theorem box27136_2_gram6_run : box27136_2_gram5_left.bind (run row27136Orientation.signs 0 0x0) = box27136_2_gram5_left :=
  run_from_zero row27136Orientation.signs 0 box27136_2_gram5_left

private def box27136_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram5_left 0 0 4 7 (-86682027774671) false).map Grid.toRows)
private def box27136_2_gram6_left : Option (Grid 12) := box27136_2_gram6_leftRows.map Grid.ofRows
private theorem box27136_2_gram6_left_eq : splitChild? row27136Orientation.signs box27136_2_gram5_left 0 0 4 7 (-86682027774671) false = box27136_2_gram6_left := by decide +kernel

private def box27136_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram5_left 0 0 4 7 (-86682027774671) true).map Grid.toRows)
private def box27136_2_gram6_right : Option (Grid 12) := box27136_2_gram6_rightRows.map Grid.ofRows
private theorem box27136_2_gram6_right_eq : splitChild? row27136Orientation.signs box27136_2_gram5_left 0 0 4 7 (-86682027774671) true = box27136_2_gram6_right := by decide +kernel

private def box27136_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram6_left.bind (run row27136Orientation.signs 13 0xb296b9a3b2a3927121903270a29797a471a4a194a97490747043))).map Grid.toRows)
private def box27136_2_gram7_run0 : Option (Grid 12) := box27136_2_gram7_run0Rows.map Grid.ofRows
private theorem box27136_2_gram7_run0_eq : (box27136_2_gram6_left.bind (run row27136Orientation.signs 13 0xb296b9a3b2a3927121903270a29797a471a4a194a97490747043)) = box27136_2_gram7_run0 := by decide +kernel

private theorem box27136_2_gram7_run : box27136_2_gram6_left.bind (run row27136Orientation.signs 13 0xb296b9a3b2a3927121903270a29797a471a4a194a97490747043) = box27136_2_gram7_run0 :=
  box27136_2_gram7_run0_eq

def box27136_2_gram7 : Tree 12 := .close 13 0xb296b9a3b2a3927121903270a29797a471a4a194a97490747043
private theorem box27136_2_gram7_checked : box27136_2_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27136_2_gram7_run (by decide +kernel)

private def box27136_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram6_right.bind (run row27136Orientation.signs 11 0x93baa1b561b58491b198a1749174b9a371a4a194a974))).map Grid.toRows)
private def box27136_2_gram8_run0 : Option (Grid 12) := box27136_2_gram8_run0Rows.map Grid.ofRows
private theorem box27136_2_gram8_run0_eq : (box27136_2_gram6_right.bind (run row27136Orientation.signs 11 0x93baa1b561b58491b198a1749174b9a371a4a194a974)) = box27136_2_gram8_run0 := by decide +kernel

private theorem box27136_2_gram8_run : box27136_2_gram6_right.bind (run row27136Orientation.signs 11 0x93baa1b561b58491b198a1749174b9a371a4a194a974) = box27136_2_gram8_run0 :=
  box27136_2_gram8_run0_eq

private def box27136_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram8_run0 0 0 3 7 (132740277336307) false).map Grid.toRows)
private def box27136_2_gram8_left : Option (Grid 12) := box27136_2_gram8_leftRows.map Grid.ofRows
private theorem box27136_2_gram8_left_eq : splitChild? row27136Orientation.signs box27136_2_gram8_run0 0 0 3 7 (132740277336307) false = box27136_2_gram8_left := by decide +kernel

private def box27136_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram8_run0 0 0 3 7 (132740277336307) true).map Grid.toRows)
private def box27136_2_gram8_right : Option (Grid 12) := box27136_2_gram8_rightRows.map Grid.ofRows
private theorem box27136_2_gram8_right_eq : splitChild? row27136Orientation.signs box27136_2_gram8_run0 0 0 3 7 (132740277336307) true = box27136_2_gram8_right := by decide +kernel

private def box27136_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram8_left.bind (run row27136Orientation.signs 18 0xb2a9b296a274a2b39271423142302130321032bab296927121902180b9a3827380739043))).map Grid.toRows)
private def box27136_2_gram9_run0 : Option (Grid 12) := box27136_2_gram9_run0Rows.map Grid.ofRows
private theorem box27136_2_gram9_run0_eq : (box27136_2_gram8_left.bind (run row27136Orientation.signs 18 0xb2a9b296a274a2b39271423142302130321032bab296927121902180b9a3827380739043)) = box27136_2_gram9_run0 := by decide +kernel

private theorem box27136_2_gram9_run : box27136_2_gram8_left.bind (run row27136Orientation.signs 18 0xb2a9b296a274a2b39271423142302130321032bab296927121902180b9a3827380739043) = box27136_2_gram9_run0 :=
  box27136_2_gram9_run0_eq

def box27136_2_gram9 : Tree 12 := .close 18 0xb2a9b296a274a2b39271423142302130321032bab296927121902180b9a3827380739043
private theorem box27136_2_gram9_checked : box27136_2_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27136_2_gram9_run (by decide +kernel)

private def box27136_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram8_right.bind (run row27136Orientation.signs 32 0x9762769192818271972161b0213032bab0a960a9a697a297b2969276b1a5a974b9a3b0437692907260729781927121803270a1407140b49871a4a07484738273807390437043a041))).map Grid.toRows)
private def box27136_2_gram10_run0 : Option (Grid 12) := box27136_2_gram10_run0Rows.map Grid.ofRows
private theorem box27136_2_gram10_run0_eq : (box27136_2_gram8_right.bind (run row27136Orientation.signs 32 0x9762769192818271972161b0213032bab0a960a9a697a297b2969276b1a5a974b9a3b0437692907260729781927121803270a1407140b49871a4a07484738273807390437043a041)) = box27136_2_gram10_run0 := by decide +kernel

private def box27136_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram10_run0.bind (run row27136Orientation.signs 4 0x9762769192818271))).map Grid.toRows)
private def box27136_2_gram10_run32 : Option (Grid 12) := box27136_2_gram10_run32Rows.map Grid.ofRows
private theorem box27136_2_gram10_run32_eq : (box27136_2_gram10_run0.bind (run row27136Orientation.signs 4 0x9762769192818271)) = box27136_2_gram10_run32 := by decide +kernel

private theorem box27136_2_gram10_run : box27136_2_gram8_right.bind (run row27136Orientation.signs 36 0x9762769192818271972161b0213032bab0a960a9a697a297b2969276b1a5a974b9a3b0437692907260729781927121803270a1407140b49871a4a07484738273807390437043a041) = box27136_2_gram10_run32 :=
  run_from_eq row27136Orientation.signs 32 4 0x9762769192818271972161b0213032bab0a960a9a697a297b2969276b1a5a974b9a3b0437692907260729781927121803270a1407140b49871a4a07484738273807390437043a041 box27136_2_gram10_run0_eq (box27136_2_gram10_run32_eq)

def box27136_2_gram10 : Tree 12 := .close 36 0x9762769192818271972161b0213032bab0a960a9a697a297b2969276b1a5a974b9a3b0437692907260729781927121803270a1407140b49871a4a07484738273807390437043a041
private theorem box27136_2_gram10_checked : box27136_2_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box27136_2_gram10_run (by decide +kernel)

def box27136_2_gram8 : Tree 12 := .split 11 0x93baa1b561b58491b198a1749174b9a371a4a194a974 3 7 (132740277336307) box27136_2_gram9 box27136_2_gram10
private theorem box27136_2_gram8_checked : box27136_2_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27136_2_gram8_run box27136_2_gram8_left_eq box27136_2_gram8_right_eq box27136_2_gram9_checked box27136_2_gram10_checked

def box27136_2_gram6 : Tree 12 := .split 0 0x0 4 7 (-86682027774671) box27136_2_gram7 box27136_2_gram8
private theorem box27136_2_gram6_checked : box27136_2_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box27136_2_gram6_run box27136_2_gram6_left_eq box27136_2_gram6_right_eq box27136_2_gram7_checked box27136_2_gram8_checked

private def box27136_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram5_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_2_gram11_run0 : Option (Grid 12) := box27136_2_gram11_run0Rows.map Grid.ofRows
private theorem box27136_2_gram11_run0_eq : (box27136_2_gram5_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_2_gram11_run0 := by decide +kernel

private theorem box27136_2_gram11_run : box27136_2_gram5_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_2_gram11_run0 :=
  box27136_2_gram11_run0_eq

def box27136_2_gram11 : Tree 12 := .close 1 0x7043
private theorem box27136_2_gram11_checked : box27136_2_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box27136_2_gram11_run (by decide +kernel)

def box27136_2_gram5 : Tree 12 := .split 1 0x7194 3 7 (152789600564488) box27136_2_gram6 box27136_2_gram11
private theorem box27136_2_gram5_checked : box27136_2_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27136_2_gram5_run box27136_2_gram5_left_eq box27136_2_gram5_right_eq box27136_2_gram6_checked box27136_2_gram11_checked

private theorem box27136_2_gram12_run : box27136_2_gram4_right.bind (run row27136Orientation.signs 0 0x0) = box27136_2_gram4_right :=
  run_from_zero row27136Orientation.signs 0 box27136_2_gram4_right

private def box27136_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram4_right 0 0 3 7 (158793572483719) false).map Grid.toRows)
private def box27136_2_gram12_left : Option (Grid 12) := box27136_2_gram12_leftRows.map Grid.ofRows
private theorem box27136_2_gram12_left_eq : splitChild? row27136Orientation.signs box27136_2_gram4_right 0 0 3 7 (158793572483719) false = box27136_2_gram12_left := by decide +kernel

private def box27136_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram4_right 0 0 3 7 (158793572483719) true).map Grid.toRows)
private def box27136_2_gram12_right : Option (Grid 12) := box27136_2_gram12_rightRows.map Grid.ofRows
private theorem box27136_2_gram12_right_eq : splitChild? row27136Orientation.signs box27136_2_gram4_right 0 0 3 7 (158793572483719) true = box27136_2_gram12_right := by decide +kernel

private theorem box27136_2_gram13_run : box27136_2_gram12_left.bind (run row27136Orientation.signs 0 0x0) = box27136_2_gram12_left :=
  run_from_zero row27136Orientation.signs 0 box27136_2_gram12_left

private def box27136_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram12_left 0 0 4 7 (-39396362540815) false).map Grid.toRows)
private def box27136_2_gram13_left : Option (Grid 12) := box27136_2_gram13_leftRows.map Grid.ofRows
private theorem box27136_2_gram13_left_eq : splitChild? row27136Orientation.signs box27136_2_gram12_left 0 0 4 7 (-39396362540815) false = box27136_2_gram13_left := by decide +kernel

private def box27136_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram12_left 0 0 4 7 (-39396362540815) true).map Grid.toRows)
private def box27136_2_gram13_right : Option (Grid 12) := box27136_2_gram13_rightRows.map Grid.ofRows
private theorem box27136_2_gram13_right_eq : splitChild? row27136Orientation.signs box27136_2_gram12_left 0 0 4 7 (-39396362540815) true = box27136_2_gram13_right := by decide +kernel

private def box27136_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram13_left.bind (run row27136Orientation.signs 13 0x71a4b9a3904393baa1b561b5b9a393bab198b9a3a1947194a974))).map Grid.toRows)
private def box27136_2_gram14_run0 : Option (Grid 12) := box27136_2_gram14_run0Rows.map Grid.ofRows
private theorem box27136_2_gram14_run0_eq : (box27136_2_gram13_left.bind (run row27136Orientation.signs 13 0x71a4b9a3904393baa1b561b5b9a393bab198b9a3a1947194a974)) = box27136_2_gram14_run0 := by decide +kernel

private theorem box27136_2_gram14_run : box27136_2_gram13_left.bind (run row27136Orientation.signs 13 0x71a4b9a3904393baa1b561b5b9a393bab198b9a3a1947194a974) = box27136_2_gram14_run0 :=
  box27136_2_gram14_run0_eq

private def box27136_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram14_run0 0 0 3 7 (135742263295922) false).map Grid.toRows)
private def box27136_2_gram14_left : Option (Grid 12) := box27136_2_gram14_leftRows.map Grid.ofRows
private theorem box27136_2_gram14_left_eq : splitChild? row27136Orientation.signs box27136_2_gram14_run0 0 0 3 7 (135742263295922) false = box27136_2_gram14_left := by decide +kernel

private def box27136_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram14_run0 0 0 3 7 (135742263295922) true).map Grid.toRows)
private def box27136_2_gram14_right : Option (Grid 12) := box27136_2_gram14_rightRows.map Grid.ofRows
private theorem box27136_2_gram14_right_eq : splitChild? row27136Orientation.signs box27136_2_gram14_run0 0 0 3 7 (135742263295922) true = box27136_2_gram14_right := by decide +kernel

private theorem box27136_2_gram15_run : box27136_2_gram14_left.bind (run row27136Orientation.signs 0 0x0) = box27136_2_gram14_left :=
  run_from_zero row27136Orientation.signs 0 box27136_2_gram14_left

private def box27136_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram14_left 0 0 4 7 (-51217778849279) false).map Grid.toRows)
private def box27136_2_gram15_left : Option (Grid 12) := box27136_2_gram15_leftRows.map Grid.ofRows
private theorem box27136_2_gram15_left_eq : splitChild? row27136Orientation.signs box27136_2_gram14_left 0 0 4 7 (-51217778849279) false = box27136_2_gram15_left := by decide +kernel

private def box27136_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram14_left 0 0 4 7 (-51217778849279) true).map Grid.toRows)
private def box27136_2_gram15_right : Option (Grid 12) := box27136_2_gram15_rightRows.map Grid.ofRows
private theorem box27136_2_gram15_right_eq : splitChild? row27136Orientation.signs box27136_2_gram14_left 0 0 4 7 (-51217778849279) true = box27136_2_gram15_right := by decide +kernel

private def box27136_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram15_left.bind (run row27136Orientation.signs 30 0xa274a2b332714231714042302130321032ba71bab7a9b296a174b9a3b7a3b783ba5392712190b3a9ba539043704193bab3a971a4a1947194a9749374))).map Grid.toRows)
private def box27136_2_gram16_run0 : Option (Grid 12) := box27136_2_gram16_run0Rows.map Grid.ofRows
private theorem box27136_2_gram16_run0_eq : (box27136_2_gram15_left.bind (run row27136Orientation.signs 30 0xa274a2b332714231714042302130321032ba71bab7a9b296a174b9a3b7a3b783ba5392712190b3a9ba539043704193bab3a971a4a1947194a9749374)) = box27136_2_gram16_run0 := by decide +kernel

private theorem box27136_2_gram16_run : box27136_2_gram15_left.bind (run row27136Orientation.signs 30 0xa274a2b332714231714042302130321032ba71bab7a9b296a174b9a3b7a3b783ba5392712190b3a9ba539043704193bab3a971a4a1947194a9749374) = box27136_2_gram16_run0 :=
  box27136_2_gram16_run0_eq

def box27136_2_gram16 : Tree 12 := .close 30 0xa274a2b332714231714042302130321032ba71bab7a9b296a174b9a3b7a3b783ba5392712190b3a9ba539043704193bab3a971a4a1947194a9749374
private theorem box27136_2_gram16_checked : box27136_2_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box27136_2_gram16_run (by decide +kernel)

private def box27136_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram15_right.bind (run row27136Orientation.signs 12 0xa043a0727041a290a3b971a4a094a9749374907471437043))).map Grid.toRows)
private def box27136_2_gram17_run0 : Option (Grid 12) := box27136_2_gram17_run0Rows.map Grid.ofRows
private theorem box27136_2_gram17_run0_eq : (box27136_2_gram15_right.bind (run row27136Orientation.signs 12 0xa043a0727041a290a3b971a4a094a9749374907471437043)) = box27136_2_gram17_run0 := by decide +kernel

private theorem box27136_2_gram17_run : box27136_2_gram15_right.bind (run row27136Orientation.signs 12 0xa043a0727041a290a3b971a4a094a9749374907471437043) = box27136_2_gram17_run0 :=
  box27136_2_gram17_run0_eq

def box27136_2_gram17 : Tree 12 := .close 12 0xa043a0727041a290a3b971a4a094a9749374907471437043
private theorem box27136_2_gram17_checked : box27136_2_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box27136_2_gram17_run (by decide +kernel)

def box27136_2_gram15 : Tree 12 := .split 0 0x0 4 7 (-51217778849279) box27136_2_gram16 box27136_2_gram17
private theorem box27136_2_gram15_checked : box27136_2_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box27136_2_gram15_run box27136_2_gram15_left_eq box27136_2_gram15_right_eq box27136_2_gram16_checked box27136_2_gram17_checked

private def box27136_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram14_right.bind (run row27136Orientation.signs 32 0xa297a296927697a476a4a6b3a9b26492647276429281827142316321213063206120321032ba60a942a7a69764976197b29692766174a6b3a2b3769264726372a0728291928182712130321032ba42a76497b29692766394a2b376928291213032ba92a76497b296a2b3321092a7b296a2b3a6722180321092a7b296a2b38273928121803210b2968273769292812180321082732180321082732180321080436072218071308473827380737043))).map Grid.toRows)
private def box27136_2_gram18_run0 : Option (Grid 12) := box27136_2_gram18_run0Rows.map Grid.ofRows
private theorem box27136_2_gram18_run0_eq : (box27136_2_gram14_right.bind (run row27136Orientation.signs 32 0xa297a296927697a476a4a6b3a9b26492647276429281827142316321213063206120321032ba60a942a7a69764976197b29692766174a6b3a2b3769264726372a0728291928182712130321032ba42a76497b29692766394a2b376928291213032ba92a76497b296a2b3321092a7b296a2b3a6722180321092a7b296a2b38273928121803210b2968273769292812180321082732180321082732180321080436072218071308473827380737043)) = box27136_2_gram18_run0 := by decide +kernel

private def box27136_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram18_run0.bind (run row27136Orientation.signs 32 0xa297a296927697a476a4a6b3a9b26492647276429281827142316321213063206120321032ba60a942a7a69764976197b29692766174a6b3a2b3769264726372a0728291928182712130321032ba42a76497b29692766394a2b376928291213032ba92a76497b296a2b3321092a7))).map Grid.toRows)
private def box27136_2_gram18_run32 : Option (Grid 12) := box27136_2_gram18_run32Rows.map Grid.ofRows
private theorem box27136_2_gram18_run32_eq : (box27136_2_gram18_run0.bind (run row27136Orientation.signs 32 0xa297a296927697a476a4a6b3a9b26492647276429281827142316321213063206120321032ba60a942a7a69764976197b29692766174a6b3a2b3769264726372a0728291928182712130321032ba42a76497b29692766394a2b376928291213032ba92a76497b296a2b3321092a7)) = box27136_2_gram18_run32 := by decide +kernel

private def box27136_2_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram18_run32.bind (run row27136Orientation.signs 23 0xa297a296927697a476a4a6b3a9b26492647276429281827142316321213063206120321032ba60a942a7a6976497))).map Grid.toRows)
private def box27136_2_gram18_run64 : Option (Grid 12) := box27136_2_gram18_run64Rows.map Grid.ofRows
private theorem box27136_2_gram18_run64_eq : (box27136_2_gram18_run32.bind (run row27136Orientation.signs 23 0xa297a296927697a476a4a6b3a9b26492647276429281827142316321213063206120321032ba60a942a7a6976497)) = box27136_2_gram18_run64 := by decide +kernel

private theorem box27136_2_gram18_run : box27136_2_gram14_right.bind (run row27136Orientation.signs 87 0xa297a296927697a476a4a6b3a9b26492647276429281827142316321213063206120321032ba60a942a7a69764976197b29692766174a6b3a2b3769264726372a0728291928182712130321032ba42a76497b29692766394a2b376928291213032ba92a76497b296a2b3321092a7b296a2b3a6722180321092a7b296a2b38273928121803210b2968273769292812180321082732180321082732180321080436072218071308473827380737043) = box27136_2_gram18_run64 :=
  run_from_eq row27136Orientation.signs 32 55 0xa297a296927697a476a4a6b3a9b26492647276429281827142316321213063206120321032ba60a942a7a69764976197b29692766174a6b3a2b3769264726372a0728291928182712130321032ba42a76497b29692766394a2b376928291213032ba92a76497b296a2b3321092a7b296a2b3a6722180321092a7b296a2b38273928121803210b2968273769292812180321082732180321082732180321080436072218071308473827380737043 box27136_2_gram18_run0_eq (run_from_eq row27136Orientation.signs 32 23 0xa297a296927697a476a4a6b3a9b26492647276429281827142316321213063206120321032ba60a942a7a69764976197b29692766174a6b3a2b3769264726372a0728291928182712130321032ba42a76497b29692766394a2b376928291213032ba92a76497b296a2b3321092a7 box27136_2_gram18_run32_eq (box27136_2_gram18_run64_eq))

def box27136_2_gram18 : Tree 12 := .close 87 0xa297a296927697a476a4a6b3a9b26492647276429281827142316321213063206120321032ba60a942a7a69764976197b29692766174a6b3a2b3769264726372a0728291928182712130321032ba42a76497b29692766394a2b376928291213032ba92a76497b296a2b3321092a7b296a2b3a6722180321092a7b296a2b38273928121803210b2968273769292812180321082732180321082732180321080436072218071308473827380737043
private theorem box27136_2_gram18_checked : box27136_2_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box27136_2_gram18_run (by decide +kernel)

def box27136_2_gram14 : Tree 12 := .split 13 0x71a4b9a3904393baa1b561b5b9a393bab198b9a3a1947194a974 3 7 (135742263295922) box27136_2_gram15 box27136_2_gram18
private theorem box27136_2_gram14_checked : box27136_2_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box27136_2_gram14_run box27136_2_gram14_left_eq box27136_2_gram14_right_eq box27136_2_gram15_checked box27136_2_gram18_checked

private def box27136_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram13_right.bind (run row27136Orientation.signs 2 0x6497a974))).map Grid.toRows)
private def box27136_2_gram19_run0 : Option (Grid 12) := box27136_2_gram19_run0Rows.map Grid.ofRows
private theorem box27136_2_gram19_run0_eq : (box27136_2_gram13_right.bind (run row27136Orientation.signs 2 0x6497a974)) = box27136_2_gram19_run0 := by decide +kernel

private theorem box27136_2_gram19_run : box27136_2_gram13_right.bind (run row27136Orientation.signs 2 0x6497a974) = box27136_2_gram19_run0 :=
  box27136_2_gram19_run0_eq

private def box27136_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram19_run0 0 0 3 7 (135742263295922) false).map Grid.toRows)
private def box27136_2_gram19_left : Option (Grid 12) := box27136_2_gram19_leftRows.map Grid.ofRows
private theorem box27136_2_gram19_left_eq : splitChild? row27136Orientation.signs box27136_2_gram19_run0 0 0 3 7 (135742263295922) false = box27136_2_gram19_left := by decide +kernel

private def box27136_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram19_run0 0 0 3 7 (135742263295922) true).map Grid.toRows)
private def box27136_2_gram19_right : Option (Grid 12) := box27136_2_gram19_rightRows.map Grid.ofRows
private theorem box27136_2_gram19_right_eq : splitChild? row27136Orientation.signs box27136_2_gram19_run0 0 0 3 7 (135742263295922) true = box27136_2_gram19_right := by decide +kernel

private def box27136_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram19_left.bind (run row27136Orientation.signs 32 0x10b8b09680946074b0929062763292818490647021306320321032bab3986497b296927663946074b9a392738273ba538143b043804376929062329192819321647021303210b498b398649792766074b9a384738273ba538143769292818271218084706470327093baa3949374917490746074847382738073714370437130))).map Grid.toRows)
private def box27136_2_gram20_run0 : Option (Grid 12) := box27136_2_gram20_run0Rows.map Grid.ofRows
private theorem box27136_2_gram20_run0_eq : (box27136_2_gram19_left.bind (run row27136Orientation.signs 32 0x10b8b09680946074b0929062763292818490647021306320321032bab3986497b296927663946074b9a392738273ba538143b043804376929062329192819321647021303210b498b398649792766074b9a384738273ba538143769292818271218084706470327093baa3949374917490746074847382738073714370437130)) = box27136_2_gram20_run0 := by decide +kernel

private def box27136_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram20_run0.bind (run row27136Orientation.signs 32 0x10b8b09680946074b0929062763292818490647021306320321032bab3986497b296927663946074b9a392738273ba538143b043804376929062329192819321))).map Grid.toRows)
private def box27136_2_gram20_run32 : Option (Grid 12) := box27136_2_gram20_run32Rows.map Grid.ofRows
private theorem box27136_2_gram20_run32_eq : (box27136_2_gram20_run0.bind (run row27136Orientation.signs 32 0x10b8b09680946074b0929062763292818490647021306320321032bab3986497b296927663946074b9a392738273ba538143b043804376929062329192819321)) = box27136_2_gram20_run32 := by decide +kernel

private theorem box27136_2_gram20_run : box27136_2_gram19_left.bind (run row27136Orientation.signs 64 0x10b8b09680946074b0929062763292818490647021306320321032bab3986497b296927663946074b9a392738273ba538143b043804376929062329192819321647021303210b498b398649792766074b9a384738273ba538143769292818271218084706470327093baa3949374917490746074847382738073714370437130) = box27136_2_gram20_run32 :=
  run_from_eq row27136Orientation.signs 32 32 0x10b8b09680946074b0929062763292818490647021306320321032bab3986497b296927663946074b9a392738273ba538143b043804376929062329192819321647021303210b498b398649792766074b9a384738273ba538143769292818271218084706470327093baa3949374917490746074847382738073714370437130 box27136_2_gram20_run0_eq (box27136_2_gram20_run32_eq)

def box27136_2_gram20 : Tree 12 := .close 64 0x10b8b09680946074b0929062763292818490647021306320321032bab3986497b296927663946074b9a392738273ba538143b043804376929062329192819321647021303210b498b398649792766074b9a384738273ba538143769292818271218084706470327093baa3949374917490746074847382738073714370437130
private theorem box27136_2_gram20_checked : box27136_2_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box27136_2_gram20_run (by decide +kernel)

private def box27136_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram19_right.bind (run row27136Orientation.signs 12 0x2180a1b582733210b198b9a3218071309374827380737043))).map Grid.toRows)
private def box27136_2_gram21_run0 : Option (Grid 12) := box27136_2_gram21_run0Rows.map Grid.ofRows
private theorem box27136_2_gram21_run0_eq : (box27136_2_gram19_right.bind (run row27136Orientation.signs 12 0x2180a1b582733210b198b9a3218071309374827380737043)) = box27136_2_gram21_run0 := by decide +kernel

private theorem box27136_2_gram21_run : box27136_2_gram19_right.bind (run row27136Orientation.signs 12 0x2180a1b582733210b198b9a3218071309374827380737043) = box27136_2_gram21_run0 :=
  box27136_2_gram21_run0_eq

private def box27136_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram21_run0 0 0 4 7 (-27574946232351) false).map Grid.toRows)
private def box27136_2_gram21_left : Option (Grid 12) := box27136_2_gram21_leftRows.map Grid.ofRows
private theorem box27136_2_gram21_left_eq : splitChild? row27136Orientation.signs box27136_2_gram21_run0 0 0 4 7 (-27574946232351) false = box27136_2_gram21_left := by decide +kernel

private def box27136_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram21_run0 0 0 4 7 (-27574946232351) true).map Grid.toRows)
private def box27136_2_gram21_right : Option (Grid 12) := box27136_2_gram21_rightRows.map Grid.ofRows
private theorem box27136_2_gram21_right_eq : splitChild? row27136Orientation.signs box27136_2_gram21_run0 0 0 4 7 (-27574946232351) true = box27136_2_gram21_right := by decide +kernel

private def box27136_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram21_left.bind (run row27136Orientation.signs 32 0x907470829762906280328291928182712130321032879276607476928291928182712130321032ba6497b2969276769292712130321032bab29671a492712180a1b5b9a3827382912180321093bab19871a4a1949174b9a37143804321807140a97484738273807370433210))).map Grid.toRows)
private def box27136_2_gram22_run0 : Option (Grid 12) := box27136_2_gram22_run0Rows.map Grid.ofRows
private theorem box27136_2_gram22_run0_eq : (box27136_2_gram21_left.bind (run row27136Orientation.signs 32 0x907470829762906280328291928182712130321032879276607476928291928182712130321032ba6497b2969276769292712130321032bab29671a492712180a1b5b9a3827382912180321093bab19871a4a1949174b9a37143804321807140a97484738273807370433210)) = box27136_2_gram22_run0 := by decide +kernel

private def box27136_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram22_run0.bind (run row27136Orientation.signs 22 0x907470829762906280328291928182712130321032879276607476928291928182712130321032ba6497b296))).map Grid.toRows)
private def box27136_2_gram22_run32 : Option (Grid 12) := box27136_2_gram22_run32Rows.map Grid.ofRows
private theorem box27136_2_gram22_run32_eq : (box27136_2_gram22_run0.bind (run row27136Orientation.signs 22 0x907470829762906280328291928182712130321032879276607476928291928182712130321032ba6497b296)) = box27136_2_gram22_run32 := by decide +kernel

private theorem box27136_2_gram22_run : box27136_2_gram21_left.bind (run row27136Orientation.signs 54 0x907470829762906280328291928182712130321032879276607476928291928182712130321032ba6497b2969276769292712130321032bab29671a492712180a1b5b9a3827382912180321093bab19871a4a1949174b9a37143804321807140a97484738273807370433210) = box27136_2_gram22_run32 :=
  run_from_eq row27136Orientation.signs 32 22 0x907470829762906280328291928182712130321032879276607476928291928182712130321032ba6497b2969276769292712130321032bab29671a492712180a1b5b9a3827382912180321093bab19871a4a1949174b9a37143804321807140a97484738273807370433210 box27136_2_gram22_run0_eq (box27136_2_gram22_run32_eq)

def box27136_2_gram22 : Tree 12 := .close 54 0x907470829762906280328291928182712130321032879276607476928291928182712130321032ba6497b2969276769292712130321032bab29671a492712180a1b5b9a3827382912180321093bab19871a4a1949174b9a37143804321807140a97484738273807370433210
private theorem box27136_2_gram22_checked : box27136_2_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box27136_2_gram22_run (by decide +kernel)

private def box27136_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram21_right.bind (run row27136Orientation.signs 12 0x312032878291213032103287829121809174807371437043))).map Grid.toRows)
private def box27136_2_gram23_run0 : Option (Grid 12) := box27136_2_gram23_run0Rows.map Grid.ofRows
private theorem box27136_2_gram23_run0_eq : (box27136_2_gram21_right.bind (run row27136Orientation.signs 12 0x312032878291213032103287829121809174807371437043)) = box27136_2_gram23_run0 := by decide +kernel

private theorem box27136_2_gram23_run : box27136_2_gram21_right.bind (run row27136Orientation.signs 12 0x312032878291213032103287829121809174807371437043) = box27136_2_gram23_run0 :=
  box27136_2_gram23_run0_eq

def box27136_2_gram23 : Tree 12 := .close 12 0x312032878291213032103287829121809174807371437043
private theorem box27136_2_gram23_checked : box27136_2_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box27136_2_gram23_run (by decide +kernel)

def box27136_2_gram21 : Tree 12 := .split 12 0x2180a1b582733210b198b9a3218071309374827380737043 4 7 (-27574946232351) box27136_2_gram22 box27136_2_gram23
private theorem box27136_2_gram21_checked : box27136_2_gram21.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box27136_2_gram21_run box27136_2_gram21_left_eq box27136_2_gram21_right_eq box27136_2_gram22_checked box27136_2_gram23_checked

def box27136_2_gram19 : Tree 12 := .split 2 0x6497a974 3 7 (135742263295922) box27136_2_gram20 box27136_2_gram21
private theorem box27136_2_gram19_checked : box27136_2_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box27136_2_gram19_run box27136_2_gram19_left_eq box27136_2_gram19_right_eq box27136_2_gram20_checked box27136_2_gram21_checked

def box27136_2_gram13 : Tree 12 := .split 0 0x0 4 7 (-39396362540815) box27136_2_gram14 box27136_2_gram19
private theorem box27136_2_gram13_checked : box27136_2_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box27136_2_gram13_run box27136_2_gram13_left_eq box27136_2_gram13_right_eq box27136_2_gram14_checked box27136_2_gram19_checked

private def box27136_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram12_right.bind (run row27136Orientation.signs 15 0x213032104297213032102130321061b58273213032106072213032877043))).map Grid.toRows)
private def box27136_2_gram24_run0 : Option (Grid 12) := box27136_2_gram24_run0Rows.map Grid.ofRows
private theorem box27136_2_gram24_run0_eq : (box27136_2_gram12_right.bind (run row27136Orientation.signs 15 0x213032104297213032102130321061b58273213032106072213032877043)) = box27136_2_gram24_run0 := by decide +kernel

private theorem box27136_2_gram24_run : box27136_2_gram12_right.bind (run row27136Orientation.signs 15 0x213032104297213032102130321061b58273213032106072213032877043) = box27136_2_gram24_run0 :=
  box27136_2_gram24_run0_eq

private def box27136_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram24_run0 0 0 4 7 (-39396362540815) false).map Grid.toRows)
private def box27136_2_gram24_left : Option (Grid 12) := box27136_2_gram24_leftRows.map Grid.ofRows
private theorem box27136_2_gram24_left_eq : splitChild? row27136Orientation.signs box27136_2_gram24_run0 0 0 4 7 (-39396362540815) false = box27136_2_gram24_left := by decide +kernel

private def box27136_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram24_run0 0 0 4 7 (-39396362540815) true).map Grid.toRows)
private def box27136_2_gram24_right : Option (Grid 12) := box27136_2_gram24_rightRows.map Grid.ofRows
private theorem box27136_2_gram24_right_eq : splitChild? row27136Orientation.signs box27136_2_gram24_run0 0 0 4 7 (-39396362540815) true = box27136_2_gram24_right := by decide +kernel

private def box27136_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram24_left.bind (run row27136Orientation.signs 19 0x9076769490747692709264729072607297819281827121909270427071407430713090747043))).map Grid.toRows)
private def box27136_2_gram25_run0 : Option (Grid 12) := box27136_2_gram25_run0Rows.map Grid.ofRows
private theorem box27136_2_gram25_run0_eq : (box27136_2_gram24_left.bind (run row27136Orientation.signs 19 0x9076769490747692709264729072607297819281827121909270427071407430713090747043)) = box27136_2_gram25_run0 := by decide +kernel

private theorem box27136_2_gram25_run : box27136_2_gram24_left.bind (run row27136Orientation.signs 19 0x9076769490747692709264729072607297819281827121909270427071407430713090747043) = box27136_2_gram25_run0 :=
  box27136_2_gram25_run0_eq

def box27136_2_gram25 : Tree 12 := .close 19 0x9076769490747692709264729072607297819281827121909270427071407430713090747043
private theorem box27136_2_gram25_checked : box27136_2_gram25.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box27136_2_gram25_run (by decide +kernel)

private theorem box27136_2_gram26_run : box27136_2_gram24_right.bind (run row27136Orientation.signs 0 0x0) = box27136_2_gram24_right :=
  run_from_zero row27136Orientation.signs 0 box27136_2_gram24_right

private def box27136_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram24_right 0 0 3 7 (181844881671515) false).map Grid.toRows)
private def box27136_2_gram26_left : Option (Grid 12) := box27136_2_gram26_leftRows.map Grid.ofRows
private theorem box27136_2_gram26_left_eq : splitChild? row27136Orientation.signs box27136_2_gram24_right 0 0 3 7 (181844881671515) false = box27136_2_gram26_left := by decide +kernel

private def box27136_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_2_gram24_right 0 0 3 7 (181844881671515) true).map Grid.toRows)
private def box27136_2_gram26_right : Option (Grid 12) := box27136_2_gram26_rightRows.map Grid.ofRows
private theorem box27136_2_gram26_right_eq : splitChild? row27136Orientation.signs box27136_2_gram24_right 0 0 3 7 (181844881671515) true = box27136_2_gram26_right := by decide +kernel

private def box27136_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram26_left.bind (run row27136Orientation.signs 32 0x6042643242818271423160218490714071302130732063203210649732877094607476926192906282919281827121303210328792766174607476928291928182712180649792768073714376929271827171407130))).map Grid.toRows)
private def box27136_2_gram27_run0 : Option (Grid 12) := box27136_2_gram27_run0Rows.map Grid.ofRows
private theorem box27136_2_gram27_run0_eq : (box27136_2_gram26_left.bind (run row27136Orientation.signs 32 0x6042643242818271423160218490714071302130732063203210649732877094607476926192906282919281827121303210328792766174607476928291928182712180649792768073714376929271827171407130)) = box27136_2_gram27_run0 := by decide +kernel

private def box27136_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram27_run0.bind (run row27136Orientation.signs 11 0x60426432428182714231602184907140713021307320))).map Grid.toRows)
private def box27136_2_gram27_run32 : Option (Grid 12) := box27136_2_gram27_run32Rows.map Grid.ofRows
private theorem box27136_2_gram27_run32_eq : (box27136_2_gram27_run0.bind (run row27136Orientation.signs 11 0x60426432428182714231602184907140713021307320)) = box27136_2_gram27_run32 := by decide +kernel

private theorem box27136_2_gram27_run : box27136_2_gram26_left.bind (run row27136Orientation.signs 43 0x6042643242818271423160218490714071302130732063203210649732877094607476926192906282919281827121303210328792766174607476928291928182712180649792768073714376929271827171407130) = box27136_2_gram27_run32 :=
  run_from_eq row27136Orientation.signs 32 11 0x6042643242818271423160218490714071302130732063203210649732877094607476926192906282919281827121303210328792766174607476928291928182712180649792768073714376929271827171407130 box27136_2_gram27_run0_eq (box27136_2_gram27_run32_eq)

def box27136_2_gram27 : Tree 12 := .close 43 0x6042643242818271423160218490714071302130732063203210649732877094607476926192906282919281827121303210328792766174607476928291928182712180649792768073714376929271827171407130
private theorem box27136_2_gram27_checked : box27136_2_gram27.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box27136_2_gram27_run (by decide +kernel)

private def box27136_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_2_gram26_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_2_gram28_run0 : Option (Grid 12) := box27136_2_gram28_run0Rows.map Grid.ofRows
private theorem box27136_2_gram28_run0_eq : (box27136_2_gram26_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_2_gram28_run0 := by decide +kernel

private theorem box27136_2_gram28_run : box27136_2_gram26_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_2_gram28_run0 :=
  box27136_2_gram28_run0_eq

def box27136_2_gram28 : Tree 12 := .close 1 0x7043
private theorem box27136_2_gram28_checked : box27136_2_gram28.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box27136_2_gram28_run (by decide +kernel)

def box27136_2_gram26 : Tree 12 := .split 0 0x0 3 7 (181844881671515) box27136_2_gram27 box27136_2_gram28
private theorem box27136_2_gram26_checked : box27136_2_gram26.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box27136_2_gram26_run box27136_2_gram26_left_eq box27136_2_gram26_right_eq box27136_2_gram27_checked box27136_2_gram28_checked

def box27136_2_gram24 : Tree 12 := .split 15 0x213032104297213032102130321061b58273213032106072213032877043 4 7 (-39396362540815) box27136_2_gram25 box27136_2_gram26
private theorem box27136_2_gram24_checked : box27136_2_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box27136_2_gram24_run box27136_2_gram24_left_eq box27136_2_gram24_right_eq box27136_2_gram25_checked box27136_2_gram26_checked

def box27136_2_gram12 : Tree 12 := .split 0 0x0 3 7 (158793572483719) box27136_2_gram13 box27136_2_gram24
private theorem box27136_2_gram12_checked : box27136_2_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27136_2_gram12_run box27136_2_gram12_left_eq box27136_2_gram12_right_eq box27136_2_gram13_checked box27136_2_gram24_checked

def box27136_2_gram4 : Tree 12 := .split 0 0x0 4 7 (-63039195157743) box27136_2_gram5 box27136_2_gram12
private theorem box27136_2_gram4_checked : box27136_2_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27136_2_gram4_run box27136_2_gram4_left_eq box27136_2_gram4_right_eq box27136_2_gram5_checked box27136_2_gram12_checked

def box27136_2_gram2 : Tree 12 := .split 4 0xb051b198b9a3a974 3 7 (112690954108126) box27136_2_gram3 box27136_2_gram4
private theorem box27136_2_gram2_checked : box27136_2_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_2_gram2_run box27136_2_gram2_left_eq box27136_2_gram2_right_eq box27136_2_gram3_checked box27136_2_gram4_checked

def box27136_2_gram0 : Tree 12 := .split 13 0x32109276769221303210927621303210ba53a043904121303210 4 7 (-110324860391599) box27136_2_gram1 box27136_2_gram2
private theorem box27136_2_gram0_checked : box27136_2_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_2_start = true :=
  Tree.checkToFrom_split_eq box27136_2_gram0_run box27136_2_gram0_left_eq box27136_2_gram0_right_eq box27136_2_gram1_checked box27136_2_gram2_checked

def box27136_2 : CoherenceTree 12 := .box box27136_2_gram0

theorem box27136_2_checked : box27136_2.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27136_2_gram0)
    box27136_2_start_eq box27136_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
