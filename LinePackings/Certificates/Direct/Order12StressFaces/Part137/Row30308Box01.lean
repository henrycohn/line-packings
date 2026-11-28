module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30308_1_start : Option (Grid 12) := box30308_1_startRows.map Grid.ofRows
private theorem box30308_1_start_eq : (some (angleStart row30308Pattern row30308Cuts (204157319045446, 204526754952379))) = box30308_1_start := by decide +kernel

private def box30308_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_start.bind (run row30308Orientation.signs 4 0xb19491a487536572))).map Grid.toRows)
private def box30308_1_gram0_run0 : Option (Grid 12) := box30308_1_gram0_run0Rows.map Grid.ofRows
private theorem box30308_1_gram0_run0_eq : (box30308_1_start.bind (run row30308Orientation.signs 4 0xb19491a487536572)) = box30308_1_gram0_run0 := by decide +kernel

private theorem box30308_1_gram0_run : box30308_1_start.bind (run row30308Orientation.signs 4 0xb19491a487536572) = box30308_1_gram0_run0 :=
  box30308_1_gram0_run0_eq

private def box30308_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_1_gram0_run0 0 0 7 11 (109603744591009) false).map Grid.toRows)
private def box30308_1_gram0_left : Option (Grid 12) := box30308_1_gram0_leftRows.map Grid.ofRows
private theorem box30308_1_gram0_left_eq : splitChild? row30308Orientation.signs box30308_1_gram0_run0 0 0 7 11 (109603744591009) false = box30308_1_gram0_left := by decide +kernel

private def box30308_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_1_gram0_run0 0 0 7 11 (109603744591009) true).map Grid.toRows)
private def box30308_1_gram0_right : Option (Grid 12) := box30308_1_gram0_rightRows.map Grid.ofRows
private theorem box30308_1_gram0_right_eq : splitChild? row30308Orientation.signs box30308_1_gram0_run0 0 0 7 11 (109603744591009) true = box30308_1_gram0_right := by decide +kernel

private def box30308_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_gram0_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_1_gram1_run0 : Option (Grid 12) := box30308_1_gram1_run0Rows.map Grid.ofRows
private theorem box30308_1_gram1_run0_eq : (box30308_1_gram0_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_1_gram1_run0 := by decide +kernel

private theorem box30308_1_gram1_run : box30308_1_gram0_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_1_gram1_run0 :=
  box30308_1_gram1_run0_eq

private def box30308_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_1_gram1_run0 0 0 10 11 (112005162850217) false).map Grid.toRows)
private def box30308_1_gram1_left : Option (Grid 12) := box30308_1_gram1_leftRows.map Grid.ofRows
private theorem box30308_1_gram1_left_eq : splitChild? row30308Orientation.signs box30308_1_gram1_run0 0 0 10 11 (112005162850217) false = box30308_1_gram1_left := by decide +kernel

private def box30308_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_1_gram1_run0 0 0 10 11 (112005162850217) true).map Grid.toRows)
private def box30308_1_gram1_right : Option (Grid 12) := box30308_1_gram1_rightRows.map Grid.ofRows
private theorem box30308_1_gram1_right_eq : splitChild? row30308Orientation.signs box30308_1_gram1_run0 0 0 10 11 (112005162850217) true = box30308_1_gram1_right := by decide +kernel

private def box30308_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_gram1_left.bind (run row30308Orientation.signs 25 0x21baa3b4a2b44253425121baa2b471b354834253425143ba31ba21bab1a974b8a3b4b1a4b194548343ba43b9b4a9b4a8b1a8))).map Grid.toRows)
private def box30308_1_gram2_run0 : Option (Grid 12) := box30308_1_gram2_run0Rows.map Grid.ofRows
private theorem box30308_1_gram2_run0_eq : (box30308_1_gram1_left.bind (run row30308Orientation.signs 25 0x21baa3b4a2b44253425121baa2b471b354834253425143ba31ba21bab1a974b8a3b4b1a4b194548343ba43b9b4a9b4a8b1a8)) = box30308_1_gram2_run0 := by decide +kernel

private theorem box30308_1_gram2_run : box30308_1_gram1_left.bind (run row30308Orientation.signs 25 0x21baa3b4a2b44253425121baa2b471b354834253425143ba31ba21bab1a974b8a3b4b1a4b194548343ba43b9b4a9b4a8b1a8) = box30308_1_gram2_run0 :=
  box30308_1_gram2_run0_eq

private def box30308_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_1_gram2_run0 0 0 7 11 (62142239410324) false).map Grid.toRows)
private def box30308_1_gram2_left : Option (Grid 12) := box30308_1_gram2_leftRows.map Grid.ofRows
private theorem box30308_1_gram2_left_eq : splitChild? row30308Orientation.signs box30308_1_gram2_run0 0 0 7 11 (62142239410324) false = box30308_1_gram2_left := by decide +kernel

private def box30308_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_1_gram2_run0 0 0 7 11 (62142239410324) true).map Grid.toRows)
private def box30308_1_gram2_right : Option (Grid 12) := box30308_1_gram2_rightRows.map Grid.ofRows
private theorem box30308_1_gram2_right_eq : splitChild? row30308Orientation.signs box30308_1_gram2_run0 0 0 7 11 (62142239410324) true = box30308_1_gram2_right := by decide +kernel

private def box30308_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_gram2_left.bind (run row30308Orientation.signs 15 0x321031ba21baa3b7a2b732b7b276a374b274ba73427374b2b472b1724251))).map Grid.toRows)
private def box30308_1_gram3_run0 : Option (Grid 12) := box30308_1_gram3_run0Rows.map Grid.ofRows
private theorem box30308_1_gram3_run0_eq : (box30308_1_gram2_left.bind (run row30308Orientation.signs 15 0x321031ba21baa3b7a2b732b7b276a374b274ba73427374b2b472b1724251)) = box30308_1_gram3_run0 := by decide +kernel

private theorem box30308_1_gram3_run : box30308_1_gram2_left.bind (run row30308Orientation.signs 15 0x321031ba21baa3b7a2b732b7b276a374b274ba73427374b2b472b1724251) = box30308_1_gram3_run0 :=
  box30308_1_gram3_run0_eq

def box30308_1_gram3 : Tree 12 := .close 15 0x321031ba21baa3b7a2b732b7b276a374b274ba73427374b2b472b1724251
private theorem box30308_1_gram3_checked : box30308_1_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box30308_1_gram3_run (by decide +kernel)

private def box30308_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_gram2_right.bind (run row30308Orientation.signs 8 0x724174b942b771b3b47274b931a993b7))).map Grid.toRows)
private def box30308_1_gram4_run0 : Option (Grid 12) := box30308_1_gram4_run0Rows.map Grid.ofRows
private theorem box30308_1_gram4_run0_eq : (box30308_1_gram2_right.bind (run row30308Orientation.signs 8 0x724174b942b771b3b47274b931a993b7)) = box30308_1_gram4_run0 := by decide +kernel

private theorem box30308_1_gram4_run : box30308_1_gram2_right.bind (run row30308Orientation.signs 8 0x724174b942b771b3b47274b931a993b7) = box30308_1_gram4_run0 :=
  box30308_1_gram4_run0_eq

def box30308_1_gram4 : Tree 12 := .close 8 0x724174b942b771b3b47274b931a993b7
private theorem box30308_1_gram4_checked : box30308_1_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box30308_1_gram4_run (by decide +kernel)

def box30308_1_gram2 : Tree 12 := .split 25 0x21baa3b4a2b44253425121baa2b471b354834253425143ba31ba21bab1a974b8a3b4b1a4b194548343ba43b9b4a9b4a8b1a8 7 11 (62142239410324) box30308_1_gram3 box30308_1_gram4
private theorem box30308_1_gram2_checked : box30308_1_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_1_gram2_run box30308_1_gram2_left_eq box30308_1_gram2_right_eq box30308_1_gram3_checked box30308_1_gram4_checked

private def box30308_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6))).map Grid.toRows)
private def box30308_1_gram5_run0 : Option (Grid 12) := box30308_1_gram5_run0Rows.map Grid.ofRows
private theorem box30308_1_gram5_run0_eq : (box30308_1_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6)) = box30308_1_gram5_run0 := by decide +kernel

private theorem box30308_1_gram5_run : box30308_1_gram1_right.bind (run row30308Orientation.signs 1 0xa2b6) = box30308_1_gram5_run0 :=
  box30308_1_gram5_run0_eq

private def box30308_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_1_gram5_run0 0 0 7 11 (62142239410324) false).map Grid.toRows)
private def box30308_1_gram5_left : Option (Grid 12) := box30308_1_gram5_leftRows.map Grid.ofRows
private theorem box30308_1_gram5_left_eq : splitChild? row30308Orientation.signs box30308_1_gram5_run0 0 0 7 11 (62142239410324) false = box30308_1_gram5_left := by decide +kernel

private def box30308_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_1_gram5_run0 0 0 7 11 (62142239410324) true).map Grid.toRows)
private def box30308_1_gram5_right : Option (Grid 12) := box30308_1_gram5_rightRows.map Grid.ofRows
private theorem box30308_1_gram5_right_eq : splitChild? row30308Orientation.signs box30308_1_gram5_run0 0 0 7 11 (62142239410324) true = box30308_1_gram5_right := by decide +kernel

private def box30308_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_gram5_left.bind (run row30308Orientation.signs 16 0xb062603232707032327070323270213031a9a397927696b793b763b732b7b276))).map Grid.toRows)
private def box30308_1_gram6_run0 : Option (Grid 12) := box30308_1_gram6_run0Rows.map Grid.ofRows
private theorem box30308_1_gram6_run0_eq : (box30308_1_gram5_left.bind (run row30308Orientation.signs 16 0xb062603232707032327070323270213031a9a397927696b793b763b732b7b276)) = box30308_1_gram6_run0 := by decide +kernel

private theorem box30308_1_gram6_run : box30308_1_gram5_left.bind (run row30308Orientation.signs 16 0xb062603232707032327070323270213031a9a397927696b793b763b732b7b276) = box30308_1_gram6_run0 :=
  box30308_1_gram6_run0_eq

private def box30308_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_1_gram6_run0 0 0 10 11 (158265958901298) false).map Grid.toRows)
private def box30308_1_gram6_left : Option (Grid 12) := box30308_1_gram6_leftRows.map Grid.ofRows
private theorem box30308_1_gram6_left_eq : splitChild? row30308Orientation.signs box30308_1_gram6_run0 0 0 10 11 (158265958901298) false = box30308_1_gram6_left := by decide +kernel

private def box30308_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_1_gram6_run0 0 0 10 11 (158265958901298) true).map Grid.toRows)
private def box30308_1_gram6_right : Option (Grid 12) := box30308_1_gram6_rightRows.map Grid.ofRows
private theorem box30308_1_gram6_right_eq : splitChild? row30308Orientation.signs box30308_1_gram6_run0 0 0 10 11 (158265958901298) true = box30308_1_gram6_right := by decide +kernel

private def box30308_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_gram6_left.bind (run row30308Orientation.signs 3 0x21bab1a5b5a6))).map Grid.toRows)
private def box30308_1_gram7_run0 : Option (Grid 12) := box30308_1_gram7_run0Rows.map Grid.ofRows
private theorem box30308_1_gram7_run0_eq : (box30308_1_gram6_left.bind (run row30308Orientation.signs 3 0x21bab1a5b5a6)) = box30308_1_gram7_run0 := by decide +kernel

private theorem box30308_1_gram7_run : box30308_1_gram6_left.bind (run row30308Orientation.signs 3 0x21bab1a5b5a6) = box30308_1_gram7_run0 :=
  box30308_1_gram7_run0_eq

private def box30308_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_1_gram7_run0 0 0 7 11 (38411486819982) false).map Grid.toRows)
private def box30308_1_gram7_left : Option (Grid 12) := box30308_1_gram7_leftRows.map Grid.ofRows
private theorem box30308_1_gram7_left_eq : splitChild? row30308Orientation.signs box30308_1_gram7_run0 0 0 7 11 (38411486819982) false = box30308_1_gram7_left := by decide +kernel

private def box30308_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_1_gram7_run0 0 0 7 11 (38411486819982) true).map Grid.toRows)
private def box30308_1_gram7_right : Option (Grid 12) := box30308_1_gram7_rightRows.map Grid.ofRows
private theorem box30308_1_gram7_right_eq : splitChild? row30308Orientation.signs box30308_1_gram7_run0 0 0 7 11 (38411486819982) true = box30308_1_gram7_right := by decide +kernel

private def box30308_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_gram7_left.bind (run row30308Orientation.signs 14 0xb2312130b120312031a921a9a3b793b792b732b7b197b276b07371b2))).map Grid.toRows)
private def box30308_1_gram8_run0 : Option (Grid 12) := box30308_1_gram8_run0Rows.map Grid.ofRows
private theorem box30308_1_gram8_run0_eq : (box30308_1_gram7_left.bind (run row30308Orientation.signs 14 0xb2312130b120312031a921a9a3b793b792b732b7b197b276b07371b2)) = box30308_1_gram8_run0 := by decide +kernel

private theorem box30308_1_gram8_run : box30308_1_gram7_left.bind (run row30308Orientation.signs 14 0xb2312130b120312031a921a9a3b793b792b732b7b197b276b07371b2) = box30308_1_gram8_run0 :=
  box30308_1_gram8_run0_eq

def box30308_1_gram8 : Tree 12 := .close 14 0xb2312130b120312031a921a9a3b793b792b732b7b197b276b07371b2
private theorem box30308_1_gram8_checked : box30308_1_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box30308_1_gram8_run (by decide +kernel)

private def box30308_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_gram7_right.bind (run row30308Orientation.signs 13 0x716371b231b263929362615292a12130312031a996b793b792b7))).map Grid.toRows)
private def box30308_1_gram9_run0 : Option (Grid 12) := box30308_1_gram9_run0Rows.map Grid.ofRows
private theorem box30308_1_gram9_run0_eq : (box30308_1_gram7_right.bind (run row30308Orientation.signs 13 0x716371b231b263929362615292a12130312031a996b793b792b7)) = box30308_1_gram9_run0 := by decide +kernel

private theorem box30308_1_gram9_run : box30308_1_gram7_right.bind (run row30308Orientation.signs 13 0x716371b231b263929362615292a12130312031a996b793b792b7) = box30308_1_gram9_run0 :=
  box30308_1_gram9_run0_eq

def box30308_1_gram9 : Tree 12 := .close 13 0x716371b231b263929362615292a12130312031a996b793b792b7
private theorem box30308_1_gram9_checked : box30308_1_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box30308_1_gram9_run (by decide +kernel)

def box30308_1_gram7 : Tree 12 := .split 3 0x21bab1a5b5a6 7 11 (38411486819982) box30308_1_gram8 box30308_1_gram9
private theorem box30308_1_gram7_checked : box30308_1_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box30308_1_gram7_run box30308_1_gram7_left_eq box30308_1_gram7_right_eq box30308_1_gram8_checked box30308_1_gram9_checked

private def box30308_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_gram6_right.bind (run row30308Orientation.signs 17 0x31b23120321031a9b18421b3815393a1a39121303120b4a9b1a931a921a9a3b7a2b6))).map Grid.toRows)
private def box30308_1_gram10_run0 : Option (Grid 12) := box30308_1_gram10_run0Rows.map Grid.ofRows
private theorem box30308_1_gram10_run0_eq : (box30308_1_gram6_right.bind (run row30308Orientation.signs 17 0x31b23120321031a9b18421b3815393a1a39121303120b4a9b1a931a921a9a3b7a2b6)) = box30308_1_gram10_run0 := by decide +kernel

private theorem box30308_1_gram10_run : box30308_1_gram6_right.bind (run row30308Orientation.signs 17 0x31b23120321031a9b18421b3815393a1a39121303120b4a9b1a931a921a9a3b7a2b6) = box30308_1_gram10_run0 :=
  box30308_1_gram10_run0_eq

def box30308_1_gram10 : Tree 12 := .close 17 0x31b23120321031a9b18421b3815393a1a39121303120b4a9b1a931a921a9a3b7a2b6
private theorem box30308_1_gram10_checked : box30308_1_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box30308_1_gram10_run (by decide +kernel)

def box30308_1_gram6 : Tree 12 := .split 16 0xb062603232707032327070323270213031a9a397927696b793b763b732b7b276 10 11 (158265958901298) box30308_1_gram7 box30308_1_gram10
private theorem box30308_1_gram6_checked : box30308_1_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box30308_1_gram6_run box30308_1_gram6_left_eq box30308_1_gram6_right_eq box30308_1_gram7_checked box30308_1_gram10_checked

private def box30308_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_gram5_right.bind (run row30308Orientation.signs 32 0xb197b1a671969176b1a57195917596b395b363726152b532321031a921a993b763b7b5976197927665b371b3b593b573957331a9b3a896b7a3b793b763b7b5a7ba76))).map Grid.toRows)
private def box30308_1_gram11_run0 : Option (Grid 12) := box30308_1_gram11_run0Rows.map Grid.ofRows
private theorem box30308_1_gram11_run0_eq : (box30308_1_gram5_right.bind (run row30308Orientation.signs 32 0xb197b1a671969176b1a57195917596b395b363726152b532321031a921a993b763b7b5976197927665b371b3b593b573957331a9b3a896b7a3b793b763b7b5a7ba76)) = box30308_1_gram11_run0 := by decide +kernel

private def box30308_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_gram11_run0.bind (run row30308Orientation.signs 1 0xb197))).map Grid.toRows)
private def box30308_1_gram11_run32 : Option (Grid 12) := box30308_1_gram11_run32Rows.map Grid.ofRows
private theorem box30308_1_gram11_run32_eq : (box30308_1_gram11_run0.bind (run row30308Orientation.signs 1 0xb197)) = box30308_1_gram11_run32 := by decide +kernel

private theorem box30308_1_gram11_run : box30308_1_gram5_right.bind (run row30308Orientation.signs 33 0xb197b1a671969176b1a57195917596b395b363726152b532321031a921a993b763b7b5976197927665b371b3b593b573957331a9b3a896b7a3b793b763b7b5a7ba76) = box30308_1_gram11_run32 :=
  run_from_eq row30308Orientation.signs 32 1 0xb197b1a671969176b1a57195917596b395b363726152b532321031a921a993b763b7b5976197927665b371b3b593b573957331a9b3a896b7a3b793b763b7b5a7ba76 box30308_1_gram11_run0_eq (box30308_1_gram11_run32_eq)

def box30308_1_gram11 : Tree 12 := .close 33 0xb197b1a671969176b1a57195917596b395b363726152b532321031a921a993b763b7b5976197927665b371b3b593b573957331a9b3a896b7a3b793b763b7b5a7ba76
private theorem box30308_1_gram11_checked : box30308_1_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box30308_1_gram11_run (by decide +kernel)

def box30308_1_gram5 : Tree 12 := .split 1 0xa2b6 7 11 (62142239410324) box30308_1_gram6 box30308_1_gram11
private theorem box30308_1_gram5_checked : box30308_1_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_1_gram5_run box30308_1_gram5_left_eq box30308_1_gram5_right_eq box30308_1_gram6_checked box30308_1_gram11_checked

def box30308_1_gram1 : Tree 12 := .split 1 0xb276 10 11 (112005162850217) box30308_1_gram2 box30308_1_gram5
private theorem box30308_1_gram1_checked : box30308_1_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_1_gram1_run box30308_1_gram1_left_eq box30308_1_gram1_right_eq box30308_1_gram2_checked box30308_1_gram5_checked

private def box30308_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_1_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_1_gram12_run0 : Option (Grid 12) := box30308_1_gram12_run0Rows.map Grid.ofRows
private theorem box30308_1_gram12_run0_eq : (box30308_1_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_1_gram12_run0 := by decide +kernel

private theorem box30308_1_gram12_run : box30308_1_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_1_gram12_run0 :=
  box30308_1_gram12_run0_eq

def box30308_1_gram12 : Tree 12 := .close 1 0xb397
private theorem box30308_1_gram12_checked : box30308_1_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_1_gram12_run (by decide +kernel)

def box30308_1_gram0 : Tree 12 := .split 4 0xb19491a487536572 7 11 (109603744591009) box30308_1_gram1 box30308_1_gram12
private theorem box30308_1_gram0_checked : box30308_1_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_1_start = true :=
  Tree.checkToFrom_split_eq box30308_1_gram0_run box30308_1_gram0_left_eq box30308_1_gram0_right_eq box30308_1_gram1_checked box30308_1_gram12_checked

def box30308_1 : CoherenceTree 12 := .box box30308_1_gram0

theorem box30308_1_checked : box30308_1.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30308_1_gram0)
    box30308_1_start_eq box30308_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
