module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box06.Bounds

/-! # Gram checks for row 30251 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30251_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram0_left.bind (run row30251Orientation.signs 2 0x61532153))).map Grid.toRows)
private def box30251_6_gram1_run0 : Option (Grid 12) := box30251_6_gram1_run0Rows.map Grid.ofRows
private theorem box30251_6_gram1_run0_eq : (box30251_6_gram0_left.bind (run row30251Orientation.signs 2 0x61532153)) = box30251_6_gram1_run0 := by decide +kernel

private theorem box30251_6_gram1_run : box30251_6_gram0_left.bind (run row30251Orientation.signs 2 0x61532153) = box30251_6_gram1_run0 :=
  box30251_6_gram1_run0_eq

private def box30251_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram1_run0 0 0 3 10 (-113219021286511) false).map Grid.toRows)
private def box30251_6_gram1_left : Option (Grid 12) := box30251_6_gram1_leftRows.map Grid.ofRows
private theorem box30251_6_gram1_left_eq : splitChild? row30251Orientation.signs box30251_6_gram1_run0 0 0 3 10 (-113219021286511) false = box30251_6_gram1_left := by decide +kernel

private def box30251_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram1_run0 0 0 3 10 (-113219021286511) true).map Grid.toRows)
private def box30251_6_gram1_right : Option (Grid 12) := box30251_6_gram1_rightRows.map Grid.ofRows
private theorem box30251_6_gram1_right_eq : splitChild? row30251Orientation.signs box30251_6_gram1_run0 0 0 3 10 (-113219021286511) true = box30251_6_gram1_right := by decide +kernel

private def box30251_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram1_left.bind (run row30251Orientation.signs 7 0x6053536161206053536161206053))).map Grid.toRows)
private def box30251_6_gram2_run0 : Option (Grid 12) := box30251_6_gram2_run0Rows.map Grid.ofRows
private theorem box30251_6_gram2_run0_eq : (box30251_6_gram1_left.bind (run row30251Orientation.signs 7 0x6053536161206053536161206053)) = box30251_6_gram2_run0 := by decide +kernel

private theorem box30251_6_gram2_run : box30251_6_gram1_left.bind (run row30251Orientation.signs 7 0x6053536161206053536161206053) = box30251_6_gram2_run0 :=
  box30251_6_gram2_run0_eq

private def box30251_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram2_run0 0 0 0 5 (94380427858126) false).map Grid.toRows)
private def box30251_6_gram2_left : Option (Grid 12) := box30251_6_gram2_leftRows.map Grid.ofRows
private theorem box30251_6_gram2_left_eq : splitChild? row30251Orientation.signs box30251_6_gram2_run0 0 0 0 5 (94380427858126) false = box30251_6_gram2_left := by decide +kernel

private def box30251_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram2_run0 0 0 0 5 (94380427858126) true).map Grid.toRows)
private def box30251_6_gram2_right : Option (Grid 12) := box30251_6_gram2_rightRows.map Grid.ofRows
private theorem box30251_6_gram2_right_eq : splitChild? row30251Orientation.signs box30251_6_gram2_run0 0 0 0 5 (94380427858126) true = box30251_6_gram2_right := by decide +kernel

private def box30251_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram2_left.bind (run row30251Orientation.signs 19 0x6120605353616120605353616120605353616120605353616120605353616120605353616120))).map Grid.toRows)
private def box30251_6_gram3_run0 : Option (Grid 12) := box30251_6_gram3_run0Rows.map Grid.ofRows
private theorem box30251_6_gram3_run0_eq : (box30251_6_gram2_left.bind (run row30251Orientation.signs 19 0x6120605353616120605353616120605353616120605353616120605353616120605353616120)) = box30251_6_gram3_run0 := by decide +kernel

private theorem box30251_6_gram3_run : box30251_6_gram2_left.bind (run row30251Orientation.signs 19 0x6120605353616120605353616120605353616120605353616120605353616120605353616120) = box30251_6_gram3_run0 :=
  box30251_6_gram3_run0_eq

private def box30251_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram3_run0 0 0 3 10 (-159796477886777) false).map Grid.toRows)
private def box30251_6_gram3_left : Option (Grid 12) := box30251_6_gram3_leftRows.map Grid.ofRows
private theorem box30251_6_gram3_left_eq : splitChild? row30251Orientation.signs box30251_6_gram3_run0 0 0 3 10 (-159796477886777) false = box30251_6_gram3_left := by decide +kernel

private def box30251_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram3_run0 0 0 3 10 (-159796477886777) true).map Grid.toRows)
private def box30251_6_gram3_right : Option (Grid 12) := box30251_6_gram3_rightRows.map Grid.ofRows
private theorem box30251_6_gram3_right_eq : splitChild? row30251Orientation.signs box30251_6_gram3_run0 0 0 3 10 (-159796477886777) true = box30251_6_gram3_right := by decide +kernel

private def box30251_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram3_left.bind (run row30251Orientation.signs 12 0xa67376817130318080313180803131807183807387a3a873))).map Grid.toRows)
private def box30251_6_gram4_run0 : Option (Grid 12) := box30251_6_gram4_run0Rows.map Grid.ofRows
private theorem box30251_6_gram4_run0_eq : (box30251_6_gram3_left.bind (run row30251Orientation.signs 12 0xa67376817130318080313180803131807183807387a3a873)) = box30251_6_gram4_run0 := by decide +kernel

private theorem box30251_6_gram4_run : box30251_6_gram3_left.bind (run row30251Orientation.signs 12 0xa67376817130318080313180803131807183807387a3a873) = box30251_6_gram4_run0 :=
  box30251_6_gram4_run0_eq

private def box30251_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram4_run0 0 0 3 5 (-151560211398251) false).map Grid.toRows)
private def box30251_6_gram4_left : Option (Grid 12) := box30251_6_gram4_leftRows.map Grid.ofRows
private theorem box30251_6_gram4_left_eq : splitChild? row30251Orientation.signs box30251_6_gram4_run0 0 0 3 5 (-151560211398251) false = box30251_6_gram4_left := by decide +kernel

private def box30251_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram4_run0 0 0 3 5 (-151560211398251) true).map Grid.toRows)
private def box30251_6_gram4_right : Option (Grid 12) := box30251_6_gram4_rightRows.map Grid.ofRows
private theorem box30251_6_gram4_right_eq : splitChild? row30251Orientation.signs box30251_6_gram4_run0 0 0 3 5 (-151560211398251) true = box30251_6_gram4_right := by decide +kernel

private def box30251_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram4_left.bind (run row30251Orientation.signs 1 0x6153))).map Grid.toRows)
private def box30251_6_gram5_run0 : Option (Grid 12) := box30251_6_gram5_run0Rows.map Grid.ofRows
private theorem box30251_6_gram5_run0_eq : (box30251_6_gram4_left.bind (run row30251Orientation.signs 1 0x6153)) = box30251_6_gram5_run0 := by decide +kernel

private theorem box30251_6_gram5_run : box30251_6_gram4_left.bind (run row30251Orientation.signs 1 0x6153) = box30251_6_gram5_run0 :=
  box30251_6_gram5_run0_eq

def box30251_6_gram5 : Tree 12 := .close 1 0x6153
private theorem box30251_6_gram5_checked : box30251_6_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram5_run (by decide +kernel)

private def box30251_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram4_right.bind (run row30251Orientation.signs 32 0xa065a08380735073706360a27681a6516531803187a0a870618771a531a5a165a083a87380738753a0628731753165318031a186718631a5a6737163a05276817130a18631a57183a67387537681a65165316120a18675a3a683a8536053))).map Grid.toRows)
private def box30251_6_gram6_run0 : Option (Grid 12) := box30251_6_gram6_run0Rows.map Grid.ofRows
private theorem box30251_6_gram6_run0_eq : (box30251_6_gram4_right.bind (run row30251Orientation.signs 32 0xa065a08380735073706360a27681a6516531803187a0a870618771a531a5a165a083a87380738753a0628731753165318031a186718631a5a6737163a05276817130a18631a57183a67387537681a65165316120a18675a3a683a8536053)) = box30251_6_gram6_run0 := by decide +kernel

private def box30251_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram6_run0.bind (run row30251Orientation.signs 15 0xa065a08380735073706360a27681a6516531803187a0a870618771a531a5))).map Grid.toRows)
private def box30251_6_gram6_run32 : Option (Grid 12) := box30251_6_gram6_run32Rows.map Grid.ofRows
private theorem box30251_6_gram6_run32_eq : (box30251_6_gram6_run0.bind (run row30251Orientation.signs 15 0xa065a08380735073706360a27681a6516531803187a0a870618771a531a5)) = box30251_6_gram6_run32 := by decide +kernel

private theorem box30251_6_gram6_run : box30251_6_gram4_right.bind (run row30251Orientation.signs 47 0xa065a08380735073706360a27681a6516531803187a0a870618771a531a5a165a083a87380738753a0628731753165318031a186718631a5a6737163a05276817130a18631a57183a67387537681a65165316120a18675a3a683a8536053) = box30251_6_gram6_run32 :=
  run_from_eq row30251Orientation.signs 32 15 0xa065a08380735073706360a27681a6516531803187a0a870618771a531a5a165a083a87380738753a0628731753165318031a186718631a5a6737163a05276817130a18631a57183a67387537681a65165316120a18675a3a683a8536053 box30251_6_gram6_run0_eq (box30251_6_gram6_run32_eq)

def box30251_6_gram6 : Tree 12 := .close 47 0xa065a08380735073706360a27681a6516531803187a0a870618771a531a5a165a083a87380738753a0628731753165318031a186718631a5a6737163a05276817130a18631a57183a67387537681a65165316120a18675a3a683a8536053
private theorem box30251_6_gram6_checked : box30251_6_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram6_run (by decide +kernel)

def box30251_6_gram4 : Tree 12 := .split 12 0xa67376817130318080313180803131807183807387a3a873 3 5 (-151560211398251) box30251_6_gram5 box30251_6_gram6
private theorem box30251_6_gram4_checked : box30251_6_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram4_run box30251_6_gram4_left_eq box30251_6_gram4_right_eq box30251_6_gram5_checked box30251_6_gram6_checked

private def box30251_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram3_right.bind (run row30251Orientation.signs 32 0xa186a651a186a673a852a6527681653131a582657183a186a673a852a65276816531713031a582657183a186a673a852a652653182653165768387a3a853536165316120603232a5))).map Grid.toRows)
private def box30251_6_gram7_run0 : Option (Grid 12) := box30251_6_gram7_run0Rows.map Grid.ofRows
private theorem box30251_6_gram7_run0_eq : (box30251_6_gram3_right.bind (run row30251Orientation.signs 32 0xa186a651a186a673a852a6527681653131a582657183a186a673a852a65276816531713031a582657183a186a673a852a652653182653165768387a3a853536165316120603232a5)) = box30251_6_gram7_run0 := by decide +kernel

private def box30251_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram7_run0.bind (run row30251Orientation.signs 4 0xa186a651a186a673))).map Grid.toRows)
private def box30251_6_gram7_run32 : Option (Grid 12) := box30251_6_gram7_run32Rows.map Grid.ofRows
private theorem box30251_6_gram7_run32_eq : (box30251_6_gram7_run0.bind (run row30251Orientation.signs 4 0xa186a651a186a673)) = box30251_6_gram7_run32 := by decide +kernel

private theorem box30251_6_gram7_run : box30251_6_gram3_right.bind (run row30251Orientation.signs 36 0xa186a651a186a673a852a6527681653131a582657183a186a673a852a65276816531713031a582657183a186a673a852a652653182653165768387a3a853536165316120603232a5) = box30251_6_gram7_run32 :=
  run_from_eq row30251Orientation.signs 32 4 0xa186a651a186a673a852a6527681653131a582657183a186a673a852a65276816531713031a582657183a186a673a852a652653182653165768387a3a853536165316120603232a5 box30251_6_gram7_run0_eq (box30251_6_gram7_run32_eq)

private def box30251_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram7_run32 0 0 0 5 (57222267972052) false).map Grid.toRows)
private def box30251_6_gram7_left : Option (Grid 12) := box30251_6_gram7_leftRows.map Grid.ofRows
private theorem box30251_6_gram7_left_eq : splitChild? row30251Orientation.signs box30251_6_gram7_run32 0 0 0 5 (57222267972052) false = box30251_6_gram7_left := by decide +kernel

private def box30251_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_6_gram7_run32 0 0 0 5 (57222267972052) true).map Grid.toRows)
private def box30251_6_gram7_right : Option (Grid 12) := box30251_6_gram7_rightRows.map Grid.ofRows
private theorem box30251_6_gram7_right_eq : splitChild? row30251Orientation.signs box30251_6_gram7_run32 0 0 0 5 (57222267972052) true = box30251_6_gram7_right := by decide +kernel

private def box30251_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram7_left.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_6_gram8_run0 : Option (Grid 12) := box30251_6_gram8_run0Rows.map Grid.ofRows
private theorem box30251_6_gram8_run0_eq : (box30251_6_gram7_left.bind (run row30251Orientation.signs 1 0x2150)) = box30251_6_gram8_run0 := by decide +kernel

private theorem box30251_6_gram8_run : box30251_6_gram7_left.bind (run row30251Orientation.signs 1 0x2150) = box30251_6_gram8_run0 :=
  box30251_6_gram8_run0_eq

def box30251_6_gram8 : Tree 12 := .close 1 0x2150
private theorem box30251_6_gram8_checked : box30251_6_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box30251_6_gram8_run (by decide +kernel)

private def box30251_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram7_right.bind (run row30251Orientation.signs 7 0x70a5a0636053a062a651a0517530))).map Grid.toRows)
private def box30251_6_gram9_run0 : Option (Grid 12) := box30251_6_gram9_run0Rows.map Grid.ofRows
private theorem box30251_6_gram9_run0_eq : (box30251_6_gram7_right.bind (run row30251Orientation.signs 7 0x70a5a0636053a062a651a0517530)) = box30251_6_gram9_run0 := by decide +kernel

private theorem box30251_6_gram9_run : box30251_6_gram7_right.bind (run row30251Orientation.signs 7 0x70a5a0636053a062a651a0517530) = box30251_6_gram9_run0 :=
  box30251_6_gram9_run0_eq

def box30251_6_gram9 : Tree 12 := .close 7 0x70a5a0636053a062a651a0517530
private theorem box30251_6_gram9_checked : box30251_6_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram9_run (by decide +kernel)

def box30251_6_gram7 : Tree 12 := .split 36 0xa186a651a186a673a852a6527681653131a582657183a186a673a852a65276816531713031a582657183a186a673a852a652653182653165768387a3a853536165316120603232a5 0 5 (57222267972052) box30251_6_gram8 box30251_6_gram9
private theorem box30251_6_gram7_checked : box30251_6_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box30251_6_gram7_run box30251_6_gram7_left_eq box30251_6_gram7_right_eq box30251_6_gram8_checked box30251_6_gram9_checked

def box30251_6_gram3 : Tree 12 := .split 19 0x6120605353616120605353616120605353616120605353616120605353616120605353616120 3 10 (-159796477886777) box30251_6_gram4 box30251_6_gram7
private theorem box30251_6_gram3_checked : box30251_6_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram3_run box30251_6_gram3_left_eq box30251_6_gram3_right_eq box30251_6_gram4_checked box30251_6_gram7_checked

private def box30251_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram2_right.bind (run row30251Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30251_6_gram10_run0 : Option (Grid 12) := box30251_6_gram10_run0Rows.map Grid.ofRows
private theorem box30251_6_gram10_run0_eq : (box30251_6_gram2_right.bind (run row30251Orientation.signs 1 0x5130)) = box30251_6_gram10_run0 := by decide +kernel

private theorem box30251_6_gram10_run : box30251_6_gram2_right.bind (run row30251Orientation.signs 1 0x5130) = box30251_6_gram10_run0 :=
  box30251_6_gram10_run0_eq

def box30251_6_gram10 : Tree 12 := .close 1 0x5130
private theorem box30251_6_gram10_checked : box30251_6_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram10_run (by decide +kernel)

def box30251_6_gram2 : Tree 12 := .split 7 0x6053536161206053536161206053 0 5 (94380427858126) box30251_6_gram3 box30251_6_gram10
private theorem box30251_6_gram2_checked : box30251_6_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram2_run box30251_6_gram2_left_eq box30251_6_gram2_right_eq box30251_6_gram3_checked box30251_6_gram10_checked

private def box30251_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram1_right.bind (run row30251Orientation.signs 32 0xa385a861a673a8527681873182a571a5a285a36575a37163a8538753a68176815361653171306120a18671a5a3658265316575a3a853a852a3526032a6816531a18682a532a5a28582653165a8538753a653a652536165316120a352603232a5))).map Grid.toRows)
private def box30251_6_gram11_run0 : Option (Grid 12) := box30251_6_gram11_run0Rows.map Grid.ofRows
private theorem box30251_6_gram11_run0_eq : (box30251_6_gram1_right.bind (run row30251Orientation.signs 32 0xa385a861a673a8527681873182a571a5a285a36575a37163a8538753a68176815361653171306120a18671a5a3658265316575a3a853a852a3526032a6816531a18682a532a5a28582653165a8538753a653a652536165316120a352603232a5)) = box30251_6_gram11_run0 := by decide +kernel

private def box30251_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_6_gram11_run0.bind (run row30251Orientation.signs 16 0xa385a861a673a8527681873182a571a5a285a36575a37163a8538753a6817681))).map Grid.toRows)
private def box30251_6_gram11_run32 : Option (Grid 12) := box30251_6_gram11_run32Rows.map Grid.ofRows
private theorem box30251_6_gram11_run32_eq : (box30251_6_gram11_run0.bind (run row30251Orientation.signs 16 0xa385a861a673a8527681873182a571a5a285a36575a37163a8538753a6817681)) = box30251_6_gram11_run32 := by decide +kernel

private theorem box30251_6_gram11_run : box30251_6_gram1_right.bind (run row30251Orientation.signs 48 0xa385a861a673a8527681873182a571a5a285a36575a37163a8538753a68176815361653171306120a18671a5a3658265316575a3a853a852a3526032a6816531a18682a532a5a28582653165a8538753a653a652536165316120a352603232a5) = box30251_6_gram11_run32 :=
  run_from_eq row30251Orientation.signs 32 16 0xa385a861a673a8527681873182a571a5a285a36575a37163a8538753a68176815361653171306120a18671a5a3658265316575a3a853a852a3526032a6816531a18682a532a5a28582653165a8538753a653a652536165316120a352603232a5 box30251_6_gram11_run0_eq (box30251_6_gram11_run32_eq)

def box30251_6_gram11 : Tree 12 := .close 48 0xa385a861a673a8527681873182a571a5a285a36575a37163a8538753a68176815361653171306120a18671a5a3658265316575a3a853a852a3526032a6816531a18682a532a5a28582653165a8538753a653a652536165316120a352603232a5
private theorem box30251_6_gram11_checked : box30251_6_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box30251_6_gram11_run (by decide +kernel)

def box30251_6_gram1 : Tree 12 := .split 2 0x61532153 3 10 (-113219021286511) box30251_6_gram2 box30251_6_gram11
theorem box30251_6_gram1_checked : box30251_6_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_6_gram1_run box30251_6_gram1_left_eq box30251_6_gram1_right_eq box30251_6_gram2_checked box30251_6_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
