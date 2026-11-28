module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box10.Bounds

/-! # Gram checks for row 7225 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box7225_10_gram5_run : box7225_10_gram4_left.bind (run row7225Orientation.signs 0 0x0) = box7225_10_gram4_left :=
  run_from_zero row7225Orientation.signs 0 box7225_10_gram4_left

private def box7225_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram4_left 0 0 3 5 (-70267208676881) false).map Grid.toRows)
private def box7225_10_gram5_left : Option (Grid 12) := box7225_10_gram5_leftRows.map Grid.ofRows
private theorem box7225_10_gram5_left_eq : splitChild? row7225Orientation.signs box7225_10_gram4_left 0 0 3 5 (-70267208676881) false = box7225_10_gram5_left := by decide +kernel

private def box7225_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram4_left 0 0 3 5 (-70267208676881) true).map Grid.toRows)
private def box7225_10_gram5_right : Option (Grid 12) := box7225_10_gram5_rightRows.map Grid.ofRows
private theorem box7225_10_gram5_right_eq : splitChild? row7225Orientation.signs box7225_10_gram4_left 0 0 3 5 (-70267208676881) true = box7225_10_gram5_right := by decide +kernel

private def box7225_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram5_left.bind (run row7225Orientation.signs 5 0x50866521758351835163))).map Grid.toRows)
private def box7225_10_gram6_run0 : Option (Grid 12) := box7225_10_gram6_run0Rows.map Grid.ofRows
private theorem box7225_10_gram6_run0_eq : (box7225_10_gram5_left.bind (run row7225Orientation.signs 5 0x50866521758351835163)) = box7225_10_gram6_run0 := by decide +kernel

private theorem box7225_10_gram6_run : box7225_10_gram5_left.bind (run row7225Orientation.signs 5 0x50866521758351835163) = box7225_10_gram6_run0 :=
  box7225_10_gram6_run0_eq

private def box7225_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram6_run0 0 0 3 10 (-67254754449149) false).map Grid.toRows)
private def box7225_10_gram6_left : Option (Grid 12) := box7225_10_gram6_leftRows.map Grid.ofRows
private theorem box7225_10_gram6_left_eq : splitChild? row7225Orientation.signs box7225_10_gram6_run0 0 0 3 10 (-67254754449149) false = box7225_10_gram6_left := by decide +kernel

private def box7225_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram6_run0 0 0 3 10 (-67254754449149) true).map Grid.toRows)
private def box7225_10_gram6_right : Option (Grid 12) := box7225_10_gram6_rightRows.map Grid.ofRows
private theorem box7225_10_gram6_right_eq : splitChild? row7225Orientation.signs box7225_10_gram6_run0 0 0 3 10 (-67254754449149) true = box7225_10_gram6_right := by decide +kernel

private def box7225_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram6_left.bind (run row7225Orientation.signs 5 0x875353a7a38575a3a873))).map Grid.toRows)
private def box7225_10_gram7_run0 : Option (Grid 12) := box7225_10_gram7_run0Rows.map Grid.ofRows
private theorem box7225_10_gram7_run0_eq : (box7225_10_gram6_left.bind (run row7225Orientation.signs 5 0x875353a7a38575a3a873)) = box7225_10_gram7_run0 := by decide +kernel

private theorem box7225_10_gram7_run : box7225_10_gram6_left.bind (run row7225Orientation.signs 5 0x875353a7a38575a3a873) = box7225_10_gram7_run0 :=
  box7225_10_gram7_run0_eq

def box7225_10_gram7 : Tree 12 := .close 5 0x875353a7a38575a3a873
private theorem box7225_10_gram7_checked : box7225_10_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram7_run (by decide +kernel)

private theorem box7225_10_gram8_run : box7225_10_gram6_right.bind (run row7225Orientation.signs 0 0x0) = box7225_10_gram6_right :=
  run_from_zero row7225Orientation.signs 0 box7225_10_gram6_right

private def box7225_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram6_right 0 0 0 5 (67283617249181) false).map Grid.toRows)
private def box7225_10_gram8_left : Option (Grid 12) := box7225_10_gram8_leftRows.map Grid.ofRows
private theorem box7225_10_gram8_left_eq : splitChild? row7225Orientation.signs box7225_10_gram6_right 0 0 0 5 (67283617249181) false = box7225_10_gram8_left := by decide +kernel

private def box7225_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram6_right 0 0 0 5 (67283617249181) true).map Grid.toRows)
private def box7225_10_gram8_right : Option (Grid 12) := box7225_10_gram8_rightRows.map Grid.ofRows
private theorem box7225_10_gram8_right_eq : splitChild? row7225Orientation.signs box7225_10_gram6_right 0 0 0 5 (67283617249181) true = box7225_10_gram8_right := by decide +kernel

private def box7225_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram8_left.bind (run row7225Orientation.signs 3 0x715051305310))).map Grid.toRows)
private def box7225_10_gram9_run0 : Option (Grid 12) := box7225_10_gram9_run0Rows.map Grid.ofRows
private theorem box7225_10_gram9_run0_eq : (box7225_10_gram8_left.bind (run row7225Orientation.signs 3 0x715051305310)) = box7225_10_gram9_run0 := by decide +kernel

private theorem box7225_10_gram9_run : box7225_10_gram8_left.bind (run row7225Orientation.signs 3 0x715051305310) = box7225_10_gram9_run0 :=
  box7225_10_gram9_run0_eq

def box7225_10_gram9 : Tree 12 := .close 3 0x715051305310
private theorem box7225_10_gram9_checked : box7225_10_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram9_run (by decide +kernel)

private theorem box7225_10_gram10_run : box7225_10_gram8_right.bind (run row7225Orientation.signs 0 0x0) = box7225_10_gram8_right :=
  run_from_zero row7225Orientation.signs 0 box7225_10_gram8_right

private def box7225_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram8_right 0 0 3 5 (-93197953583197) false).map Grid.toRows)
private def box7225_10_gram10_left : Option (Grid 12) := box7225_10_gram10_leftRows.map Grid.ofRows
private theorem box7225_10_gram10_left_eq : splitChild? row7225Orientation.signs box7225_10_gram8_right 0 0 3 5 (-93197953583197) false = box7225_10_gram10_left := by decide +kernel

private def box7225_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram8_right 0 0 3 5 (-93197953583197) true).map Grid.toRows)
private def box7225_10_gram10_right : Option (Grid 12) := box7225_10_gram10_rightRows.map Grid.ofRows
private theorem box7225_10_gram10_right_eq : splitChild? row7225Orientation.signs box7225_10_gram8_right 0 0 3 5 (-93197953583197) true = box7225_10_gram10_right := by decide +kernel

private def box7225_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram10_left.bind (run row7225Orientation.signs 32 0x54b654a6b58664b5b46554a3a653645354a1648143818451843164316580b8708130b58653865186b0868065a1546083658086504310806560514051a6316531b8a7a183518386735163a85387536153))).map Grid.toRows)
private def box7225_10_gram11_run0 : Option (Grid 12) := box7225_10_gram11_run0Rows.map Grid.ofRows
private theorem box7225_10_gram11_run0_eq : (box7225_10_gram10_left.bind (run row7225Orientation.signs 32 0x54b654a6b58664b5b46554a3a653645354a1648143818451843164316580b8708130b58653865186b0868065a1546083658086504310806560514051a6316531b8a7a183518386735163a85387536153)) = box7225_10_gram11_run0 := by decide +kernel

private def box7225_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram11_run0.bind (run row7225Orientation.signs 8 0x54b654a6b58664b5b46554a3a6536453))).map Grid.toRows)
private def box7225_10_gram11_run32 : Option (Grid 12) := box7225_10_gram11_run32Rows.map Grid.ofRows
private theorem box7225_10_gram11_run32_eq : (box7225_10_gram11_run0.bind (run row7225Orientation.signs 8 0x54b654a6b58664b5b46554a3a6536453)) = box7225_10_gram11_run32 := by decide +kernel

private theorem box7225_10_gram11_run : box7225_10_gram10_left.bind (run row7225Orientation.signs 40 0x54b654a6b58664b5b46554a3a653645354a1648143818451843164316580b8708130b58653865186b0868065a1546083658086504310806560514051a6316531b8a7a183518386735163a85387536153) = box7225_10_gram11_run32 :=
  run_from_eq row7225Orientation.signs 32 8 0x54b654a6b58664b5b46554a3a653645354a1648143818451843164316580b8708130b58653865186b0868065a1546083658086504310806560514051a6316531b8a7a183518386735163a85387536153 box7225_10_gram11_run0_eq (box7225_10_gram11_run32_eq)

def box7225_10_gram11 : Tree 12 := .close 40 0x54b654a6b58664b5b46554a3a653645354a1648143818451843164316580b8708130b58653865186b0868065a1546083658086504310806560514051a6316531b8a7a183518386735163a85387536153
private theorem box7225_10_gram11_checked : box7225_10_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram11_run (by decide +kernel)

private def box7225_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram10_right.bind (run row7225Orientation.signs 1 0x5183))).map Grid.toRows)
private def box7225_10_gram12_run0 : Option (Grid 12) := box7225_10_gram12_run0Rows.map Grid.ofRows
private theorem box7225_10_gram12_run0_eq : (box7225_10_gram10_right.bind (run row7225Orientation.signs 1 0x5183)) = box7225_10_gram12_run0 := by decide +kernel

private theorem box7225_10_gram12_run : box7225_10_gram10_right.bind (run row7225Orientation.signs 1 0x5183) = box7225_10_gram12_run0 :=
  box7225_10_gram12_run0_eq

private def box7225_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram12_run0 0 0 3 10 (-45830236656700) false).map Grid.toRows)
private def box7225_10_gram12_left : Option (Grid 12) := box7225_10_gram12_leftRows.map Grid.ofRows
private theorem box7225_10_gram12_left_eq : splitChild? row7225Orientation.signs box7225_10_gram12_run0 0 0 3 10 (-45830236656700) false = box7225_10_gram12_left := by decide +kernel

private def box7225_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram12_run0 0 0 3 10 (-45830236656700) true).map Grid.toRows)
private def box7225_10_gram12_right : Option (Grid 12) := box7225_10_gram12_rightRows.map Grid.ofRows
private theorem box7225_10_gram12_right_eq : splitChild? row7225Orientation.signs box7225_10_gram12_run0 0 0 3 10 (-45830236656700) true = box7225_10_gram12_right := by decide +kernel

private def box7225_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram12_left.bind (run row7225Orientation.signs 5 0x8750751087a375a3a853))).map Grid.toRows)
private def box7225_10_gram13_run0 : Option (Grid 12) := box7225_10_gram13_run0Rows.map Grid.ofRows
private theorem box7225_10_gram13_run0_eq : (box7225_10_gram12_left.bind (run row7225Orientation.signs 5 0x8750751087a375a3a853)) = box7225_10_gram13_run0 := by decide +kernel

private theorem box7225_10_gram13_run : box7225_10_gram12_left.bind (run row7225Orientation.signs 5 0x8750751087a375a3a853) = box7225_10_gram13_run0 :=
  box7225_10_gram13_run0_eq

def box7225_10_gram13 : Tree 12 := .close 5 0x8750751087a375a3a853
private theorem box7225_10_gram13_checked : box7225_10_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram13_run (by decide +kernel)

private theorem box7225_10_gram14_run : box7225_10_gram12_right.bind (run row7225Orientation.signs 0 0x0) = box7225_10_gram12_right :=
  run_from_zero row7225Orientation.signs 0 box7225_10_gram12_right

private def box7225_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram12_right 0 0 0 5 (84121457256764) false).map Grid.toRows)
private def box7225_10_gram14_left : Option (Grid 12) := box7225_10_gram14_leftRows.map Grid.ofRows
private theorem box7225_10_gram14_left_eq : splitChild? row7225Orientation.signs box7225_10_gram12_right 0 0 0 5 (84121457256764) false = box7225_10_gram14_left := by decide +kernel

private def box7225_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram12_right 0 0 0 5 (84121457256764) true).map Grid.toRows)
private def box7225_10_gram14_right : Option (Grid 12) := box7225_10_gram14_rightRows.map Grid.ofRows
private theorem box7225_10_gram14_right_eq : splitChild? row7225Orientation.signs box7225_10_gram12_right 0 0 0 5 (84121457256764) true = box7225_10_gram14_right := by decide +kernel

private def box7225_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram14_left.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_10_gram15_run0 : Option (Grid 12) := box7225_10_gram15_run0Rows.map Grid.ofRows
private theorem box7225_10_gram15_run0_eq : (box7225_10_gram14_left.bind (run row7225Orientation.signs 1 0x5130)) = box7225_10_gram15_run0 := by decide +kernel

private theorem box7225_10_gram15_run : box7225_10_gram14_left.bind (run row7225Orientation.signs 1 0x5130) = box7225_10_gram15_run0 :=
  box7225_10_gram15_run0_eq

def box7225_10_gram15 : Tree 12 := .close 1 0x5130
private theorem box7225_10_gram15_checked : box7225_10_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram15_run (by decide +kernel)

private def box7225_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram14_right.bind (run row7225Orientation.signs 4 0x3150518331505130))).map Grid.toRows)
private def box7225_10_gram16_run0 : Option (Grid 12) := box7225_10_gram16_run0Rows.map Grid.ofRows
private theorem box7225_10_gram16_run0_eq : (box7225_10_gram14_right.bind (run row7225Orientation.signs 4 0x3150518331505130)) = box7225_10_gram16_run0 := by decide +kernel

private theorem box7225_10_gram16_run : box7225_10_gram14_right.bind (run row7225Orientation.signs 4 0x3150518331505130) = box7225_10_gram16_run0 :=
  box7225_10_gram16_run0_eq

def box7225_10_gram16 : Tree 12 := .close 4 0x3150518331505130
private theorem box7225_10_gram16_checked : box7225_10_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box7225_10_gram16_run (by decide +kernel)

def box7225_10_gram14 : Tree 12 := .split 0 0x0 0 5 (84121457256764) box7225_10_gram15 box7225_10_gram16
private theorem box7225_10_gram14_checked : box7225_10_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram14_run box7225_10_gram14_left_eq box7225_10_gram14_right_eq box7225_10_gram15_checked box7225_10_gram16_checked

def box7225_10_gram12 : Tree 12 := .split 1 0x5183 3 10 (-45830236656700) box7225_10_gram13 box7225_10_gram14
private theorem box7225_10_gram12_checked : box7225_10_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram12_run box7225_10_gram12_left_eq box7225_10_gram12_right_eq box7225_10_gram13_checked box7225_10_gram14_checked

def box7225_10_gram10 : Tree 12 := .split 0 0x0 3 5 (-93197953583197) box7225_10_gram11 box7225_10_gram12
private theorem box7225_10_gram10_checked : box7225_10_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram10_run box7225_10_gram10_left_eq box7225_10_gram10_right_eq box7225_10_gram11_checked box7225_10_gram12_checked

def box7225_10_gram8 : Tree 12 := .split 0 0x0 0 5 (67283617249181) box7225_10_gram9 box7225_10_gram10
private theorem box7225_10_gram8_checked : box7225_10_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram8_run box7225_10_gram8_left_eq box7225_10_gram8_right_eq box7225_10_gram9_checked box7225_10_gram10_checked

def box7225_10_gram6 : Tree 12 := .split 5 0x50866521758351835163 3 10 (-67254754449149) box7225_10_gram7 box7225_10_gram8
private theorem box7225_10_gram6_checked : box7225_10_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box7225_10_gram6_run box7225_10_gram6_left_eq box7225_10_gram6_right_eq box7225_10_gram7_checked box7225_10_gram8_checked

private def box7225_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram5_right.bind (run row7225Orientation.signs 1 0x5183))).map Grid.toRows)
private def box7225_10_gram17_run0 : Option (Grid 12) := box7225_10_gram17_run0Rows.map Grid.ofRows
private theorem box7225_10_gram17_run0_eq : (box7225_10_gram5_right.bind (run row7225Orientation.signs 1 0x5183)) = box7225_10_gram17_run0 := by decide +kernel

private theorem box7225_10_gram17_run : box7225_10_gram5_right.bind (run row7225Orientation.signs 1 0x5183) = box7225_10_gram17_run0 :=
  box7225_10_gram17_run0_eq

private def box7225_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram17_run0 0 0 3 10 (-67254754449149) false).map Grid.toRows)
private def box7225_10_gram17_left : Option (Grid 12) := box7225_10_gram17_leftRows.map Grid.ofRows
private theorem box7225_10_gram17_left_eq : splitChild? row7225Orientation.signs box7225_10_gram17_run0 0 0 3 10 (-67254754449149) false = box7225_10_gram17_left := by decide +kernel

private def box7225_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram17_run0 0 0 3 10 (-67254754449149) true).map Grid.toRows)
private def box7225_10_gram17_right : Option (Grid 12) := box7225_10_gram17_rightRows.map Grid.ofRows
private theorem box7225_10_gram17_right_eq : splitChild? row7225Orientation.signs box7225_10_gram17_run0 0 0 3 10 (-67254754449149) true = box7225_10_gram17_right := by decide +kernel

private def box7225_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram17_left.bind (run row7225Orientation.signs 32 0x8153517275a17261534143217580728051702170726081306130761042103210806370636082213082a542a532a5a261a6314031a153517043a5a28575a351a3a873a673))).map Grid.toRows)
private def box7225_10_gram18_run0 : Option (Grid 12) := box7225_10_gram18_run0Rows.map Grid.ofRows
private theorem box7225_10_gram18_run0_eq : (box7225_10_gram17_left.bind (run row7225Orientation.signs 32 0x8153517275a17261534143217580728051702170726081306130761042103210806370636082213082a542a532a5a261a6314031a153517043a5a28575a351a3a873a673)) = box7225_10_gram18_run0 := by decide +kernel

private def box7225_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram18_run0.bind (run row7225Orientation.signs 2 0x81535172))).map Grid.toRows)
private def box7225_10_gram18_run32 : Option (Grid 12) := box7225_10_gram18_run32Rows.map Grid.ofRows
private theorem box7225_10_gram18_run32_eq : (box7225_10_gram18_run0.bind (run row7225Orientation.signs 2 0x81535172)) = box7225_10_gram18_run32 := by decide +kernel

private theorem box7225_10_gram18_run : box7225_10_gram17_left.bind (run row7225Orientation.signs 34 0x8153517275a17261534143217580728051702170726081306130761042103210806370636082213082a542a532a5a261a6314031a153517043a5a28575a351a3a873a673) = box7225_10_gram18_run32 :=
  run_from_eq row7225Orientation.signs 32 2 0x8153517275a17261534143217580728051702170726081306130761042103210806370636082213082a542a532a5a261a6314031a153517043a5a28575a351a3a873a673 box7225_10_gram18_run0_eq (box7225_10_gram18_run32_eq)

def box7225_10_gram18 : Tree 12 := .close 34 0x8153517275a17261534143217580728051702170726081306130761042103210806370636082213082a542a532a5a261a6314031a153517043a5a28575a351a3a873a673
private theorem box7225_10_gram18_checked : box7225_10_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram18_run (by decide +kernel)

private theorem box7225_10_gram19_run : box7225_10_gram17_right.bind (run row7225Orientation.signs 0 0x0) = box7225_10_gram17_right :=
  run_from_zero row7225Orientation.signs 0 box7225_10_gram17_right

private def box7225_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram17_right 0 0 0 5 (62682508064299) false).map Grid.toRows)
private def box7225_10_gram19_left : Option (Grid 12) := box7225_10_gram19_leftRows.map Grid.ofRows
private theorem box7225_10_gram19_left_eq : splitChild? row7225Orientation.signs box7225_10_gram17_right 0 0 0 5 (62682508064299) false = box7225_10_gram19_left := by decide +kernel

private def box7225_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram17_right 0 0 0 5 (62682508064299) true).map Grid.toRows)
private def box7225_10_gram19_right : Option (Grid 12) := box7225_10_gram19_rightRows.map Grid.ofRows
private theorem box7225_10_gram19_right_eq : splitChild? row7225Orientation.signs box7225_10_gram17_right 0 0 0 5 (62682508064299) true = box7225_10_gram19_right := by decide +kernel

private def box7225_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram19_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120))).map Grid.toRows)
private def box7225_10_gram20_run0 : Option (Grid 12) := box7225_10_gram20_run0Rows.map Grid.ofRows
private theorem box7225_10_gram20_run0_eq : (box7225_10_gram19_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120)) = box7225_10_gram20_run0 := by decide +kernel

private theorem box7225_10_gram20_run : box7225_10_gram19_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120) = box7225_10_gram20_run0 :=
  box7225_10_gram20_run0_eq

def box7225_10_gram20 : Tree 12 := .close 5 0x708575a1753151305120
private theorem box7225_10_gram20_checked : box7225_10_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram20_run (by decide +kernel)

private theorem box7225_10_gram21_run : box7225_10_gram19_right.bind (run row7225Orientation.signs 0 0x0) = box7225_10_gram19_right :=
  run_from_zero row7225Orientation.signs 0 box7225_10_gram19_right

private def box7225_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram19_right 0 0 3 5 (-47336463770566) false).map Grid.toRows)
private def box7225_10_gram21_left : Option (Grid 12) := box7225_10_gram21_leftRows.map Grid.ofRows
private theorem box7225_10_gram21_left_eq : splitChild? row7225Orientation.signs box7225_10_gram19_right 0 0 3 5 (-47336463770566) false = box7225_10_gram21_left := by decide +kernel

private def box7225_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram19_right 0 0 3 5 (-47336463770566) true).map Grid.toRows)
private def box7225_10_gram21_right : Option (Grid 12) := box7225_10_gram21_rightRows.map Grid.ofRows
private theorem box7225_10_gram21_right_eq : splitChild? row7225Orientation.signs box7225_10_gram19_right 0 0 3 5 (-47336463770566) true = box7225_10_gram21_right := by decide +kernel

private def box7225_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram21_left.bind (run row7225Orientation.signs 4 0x3150513051835163))).map Grid.toRows)
private def box7225_10_gram22_run0 : Option (Grid 12) := box7225_10_gram22_run0Rows.map Grid.ofRows
private theorem box7225_10_gram22_run0_eq : (box7225_10_gram21_left.bind (run row7225Orientation.signs 4 0x3150513051835163)) = box7225_10_gram22_run0 := by decide +kernel

private theorem box7225_10_gram22_run : box7225_10_gram21_left.bind (run row7225Orientation.signs 4 0x3150513051835163) = box7225_10_gram22_run0 :=
  box7225_10_gram22_run0_eq

def box7225_10_gram22 : Tree 12 := .close 4 0x3150513051835163
private theorem box7225_10_gram22_checked : box7225_10_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram22_run (by decide +kernel)

private def box7225_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram21_right.bind (run row7225Orientation.signs 10 0x3241325021305320431032a5a251425140515130))).map Grid.toRows)
private def box7225_10_gram23_run0 : Option (Grid 12) := box7225_10_gram23_run0Rows.map Grid.ofRows
private theorem box7225_10_gram23_run0_eq : (box7225_10_gram21_right.bind (run row7225Orientation.signs 10 0x3241325021305320431032a5a251425140515130)) = box7225_10_gram23_run0 := by decide +kernel

private theorem box7225_10_gram23_run : box7225_10_gram21_right.bind (run row7225Orientation.signs 10 0x3241325021305320431032a5a251425140515130) = box7225_10_gram23_run0 :=
  box7225_10_gram23_run0_eq

def box7225_10_gram23 : Tree 12 := .close 10 0x3241325021305320431032a5a251425140515130
private theorem box7225_10_gram23_checked : box7225_10_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box7225_10_gram23_run (by decide +kernel)

def box7225_10_gram21 : Tree 12 := .split 0 0x0 3 5 (-47336463770566) box7225_10_gram22 box7225_10_gram23
private theorem box7225_10_gram21_checked : box7225_10_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram21_run box7225_10_gram21_left_eq box7225_10_gram21_right_eq box7225_10_gram22_checked box7225_10_gram23_checked

def box7225_10_gram19 : Tree 12 := .split 0 0x0 0 5 (62682508064299) box7225_10_gram20 box7225_10_gram21
private theorem box7225_10_gram19_checked : box7225_10_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram19_run box7225_10_gram19_left_eq box7225_10_gram19_right_eq box7225_10_gram20_checked box7225_10_gram21_checked

def box7225_10_gram17 : Tree 12 := .split 1 0x5183 3 10 (-67254754449149) box7225_10_gram18 box7225_10_gram19
private theorem box7225_10_gram17_checked : box7225_10_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram17_run box7225_10_gram17_left_eq box7225_10_gram17_right_eq box7225_10_gram18_checked box7225_10_gram19_checked

def box7225_10_gram5 : Tree 12 := .split 0 0x0 3 5 (-70267208676881) box7225_10_gram6 box7225_10_gram17
theorem box7225_10_gram5_checked : box7225_10_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_10_gram5_run box7225_10_gram5_left_eq box7225_10_gram5_right_eq box7225_10_gram6_checked box7225_10_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
