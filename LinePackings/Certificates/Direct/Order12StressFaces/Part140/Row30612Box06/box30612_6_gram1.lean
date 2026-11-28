module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box06.Bounds

/-! # Gram checks for row 30612 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30612_6_gram1_run : box30612_6_gram0_left.bind (run row30612Orientation.signs 0 0x0) = box30612_6_gram0_left :=
  run_from_zero row30612Orientation.signs 0 box30612_6_gram0_left

private def box30612_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram0_left 0 0 8 9 (82845871328642) false).map Grid.toRows)
private def box30612_6_gram1_left : Option (Grid 12) := box30612_6_gram1_leftRows.map Grid.ofRows
private theorem box30612_6_gram1_left_eq : splitChild? row30612Orientation.signs box30612_6_gram0_left 0 0 8 9 (82845871328642) false = box30612_6_gram1_left := by decide +kernel

private def box30612_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram0_left 0 0 8 9 (82845871328642) true).map Grid.toRows)
private def box30612_6_gram1_right : Option (Grid 12) := box30612_6_gram1_rightRows.map Grid.ofRows
private theorem box30612_6_gram1_right_eq : splitChild? row30612Orientation.signs box30612_6_gram0_left 0 0 8 9 (82845871328642) true = box30612_6_gram1_right := by decide +kernel

private def box30612_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram1_left.bind (run row30612Orientation.signs 1 0x8693))).map Grid.toRows)
private def box30612_6_gram2_run0 : Option (Grid 12) := box30612_6_gram2_run0Rows.map Grid.ofRows
private theorem box30612_6_gram2_run0_eq : (box30612_6_gram1_left.bind (run row30612Orientation.signs 1 0x8693)) = box30612_6_gram2_run0 := by decide +kernel

private theorem box30612_6_gram2_run : box30612_6_gram1_left.bind (run row30612Orientation.signs 1 0x8693) = box30612_6_gram2_run0 :=
  box30612_6_gram2_run0_eq

private def box30612_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram2_run0 0 0 8 10 (-155193547711596) false).map Grid.toRows)
private def box30612_6_gram2_left : Option (Grid 12) := box30612_6_gram2_leftRows.map Grid.ofRows
private theorem box30612_6_gram2_left_eq : splitChild? row30612Orientation.signs box30612_6_gram2_run0 0 0 8 10 (-155193547711596) false = box30612_6_gram2_left := by decide +kernel

private def box30612_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram2_run0 0 0 8 10 (-155193547711596) true).map Grid.toRows)
private def box30612_6_gram2_right : Option (Grid 12) := box30612_6_gram2_rightRows.map Grid.ofRows
private theorem box30612_6_gram2_right_eq : splitChild? row30612Orientation.signs box30612_6_gram2_run0 0 0 8 10 (-155193547711596) true = box30612_6_gram2_right := by decide +kernel

private def box30612_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram2_left.bind (run row30612Orientation.signs 1 0xb3a8))).map Grid.toRows)
private def box30612_6_gram3_run0 : Option (Grid 12) := box30612_6_gram3_run0Rows.map Grid.ofRows
private theorem box30612_6_gram3_run0_eq : (box30612_6_gram2_left.bind (run row30612Orientation.signs 1 0xb3a8)) = box30612_6_gram3_run0 := by decide +kernel

private theorem box30612_6_gram3_run : box30612_6_gram2_left.bind (run row30612Orientation.signs 1 0xb3a8) = box30612_6_gram3_run0 :=
  box30612_6_gram3_run0_eq

def box30612_6_gram3 : Tree 12 := .close 1 0xb3a8
private theorem box30612_6_gram3_checked : box30612_6_gram3.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram3_run (by decide +kernel)

private def box30612_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram2_right.bind (run row30612Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box30612_6_gram4_run0 : Option (Grid 12) := box30612_6_gram4_run0Rows.map Grid.ofRows
private theorem box30612_6_gram4_run0_eq : (box30612_6_gram2_right.bind (run row30612Orientation.signs 1 0x42a7)) = box30612_6_gram4_run0 := by decide +kernel

private theorem box30612_6_gram4_run : box30612_6_gram2_right.bind (run row30612Orientation.signs 1 0x42a7) = box30612_6_gram4_run0 :=
  box30612_6_gram4_run0_eq

private def box30612_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram4_run0 0 0 8 9 (60594650941457) false).map Grid.toRows)
private def box30612_6_gram4_left : Option (Grid 12) := box30612_6_gram4_leftRows.map Grid.ofRows
private theorem box30612_6_gram4_left_eq : splitChild? row30612Orientation.signs box30612_6_gram4_run0 0 0 8 9 (60594650941457) false = box30612_6_gram4_left := by decide +kernel

private def box30612_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram4_run0 0 0 8 9 (60594650941457) true).map Grid.toRows)
private def box30612_6_gram4_right : Option (Grid 12) := box30612_6_gram4_rightRows.map Grid.ofRows
private theorem box30612_6_gram4_right_eq : splitChild? row30612Orientation.signs box30612_6_gram4_run0 0 0 8 9 (60594650941457) true = box30612_6_gram4_right := by decide +kernel

private def box30612_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram4_left.bind (run row30612Orientation.signs 1 0xb983))).map Grid.toRows)
private def box30612_6_gram5_run0 : Option (Grid 12) := box30612_6_gram5_run0Rows.map Grid.ofRows
private theorem box30612_6_gram5_run0_eq : (box30612_6_gram4_left.bind (run row30612Orientation.signs 1 0xb983)) = box30612_6_gram5_run0 := by decide +kernel

private theorem box30612_6_gram5_run : box30612_6_gram4_left.bind (run row30612Orientation.signs 1 0xb983) = box30612_6_gram5_run0 :=
  box30612_6_gram5_run0_eq

def box30612_6_gram5 : Tree 12 := .close 1 0xb983
private theorem box30612_6_gram5_checked : box30612_6_gram5.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram5_run (by decide +kernel)

private def box30612_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram4_right.bind (run row30612Orientation.signs 2 0x73b9b398))).map Grid.toRows)
private def box30612_6_gram6_run0 : Option (Grid 12) := box30612_6_gram6_run0Rows.map Grid.ofRows
private theorem box30612_6_gram6_run0_eq : (box30612_6_gram4_right.bind (run row30612Orientation.signs 2 0x73b9b398)) = box30612_6_gram6_run0 := by decide +kernel

private theorem box30612_6_gram6_run : box30612_6_gram4_right.bind (run row30612Orientation.signs 2 0x73b9b398) = box30612_6_gram6_run0 :=
  box30612_6_gram6_run0_eq

private def box30612_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram6_run0 0 0 8 10 (-135201865684473) false).map Grid.toRows)
private def box30612_6_gram6_left : Option (Grid 12) := box30612_6_gram6_leftRows.map Grid.ofRows
private theorem box30612_6_gram6_left_eq : splitChild? row30612Orientation.signs box30612_6_gram6_run0 0 0 8 10 (-135201865684473) false = box30612_6_gram6_left := by decide +kernel

private def box30612_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram6_run0 0 0 8 10 (-135201865684473) true).map Grid.toRows)
private def box30612_6_gram6_right : Option (Grid 12) := box30612_6_gram6_rightRows.map Grid.ofRows
private theorem box30612_6_gram6_right_eq : splitChild? row30612Orientation.signs box30612_6_gram6_run0 0 0 8 10 (-135201865684473) true = box30612_6_gram6_right := by decide +kernel

private def box30612_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram6_left.bind (run row30612Orientation.signs 22 0x4321423021303120321031b842972186b185326581a486a385a3a163865353ba94a874a853a8a39885a782a7))).map Grid.toRows)
private def box30612_6_gram7_run0 : Option (Grid 12) := box30612_6_gram7_run0Rows.map Grid.ofRows
private theorem box30612_6_gram7_run0_eq : (box30612_6_gram6_left.bind (run row30612Orientation.signs 22 0x4321423021303120321031b842972186b185326581a486a385a3a163865353ba94a874a853a8a39885a782a7)) = box30612_6_gram7_run0 := by decide +kernel

private theorem box30612_6_gram7_run : box30612_6_gram6_left.bind (run row30612Orientation.signs 22 0x4321423021303120321031b842972186b185326581a486a385a3a163865353ba94a874a853a8a39885a782a7) = box30612_6_gram7_run0 :=
  box30612_6_gram7_run0_eq

def box30612_6_gram7 : Tree 12 := .close 22 0x4321423021303120321031b842972186b185326581a486a385a3a163865353ba94a874a853a8a39885a782a7
private theorem box30612_6_gram7_checked : box30612_6_gram7.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram7_run (by decide +kernel)

private def box30612_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram6_right.bind (run row30612Orientation.signs 8 0x806386a781a4a163764374a873a8a398))).map Grid.toRows)
private def box30612_6_gram8_run0 : Option (Grid 12) := box30612_6_gram8_run0Rows.map Grid.ofRows
private theorem box30612_6_gram8_run0_eq : (box30612_6_gram6_right.bind (run row30612Orientation.signs 8 0x806386a781a4a163764374a873a8a398)) = box30612_6_gram8_run0 := by decide +kernel

private theorem box30612_6_gram8_run : box30612_6_gram6_right.bind (run row30612Orientation.signs 8 0x806386a781a4a163764374a873a8a398) = box30612_6_gram8_run0 :=
  box30612_6_gram8_run0_eq

private def box30612_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram8_run0 0 0 8 9 (71720261135049) false).map Grid.toRows)
private def box30612_6_gram8_left : Option (Grid 12) := box30612_6_gram8_leftRows.map Grid.ofRows
private theorem box30612_6_gram8_left_eq : splitChild? row30612Orientation.signs box30612_6_gram8_run0 0 0 8 9 (71720261135049) false = box30612_6_gram8_left := by decide +kernel

private def box30612_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram8_run0 0 0 8 9 (71720261135049) true).map Grid.toRows)
private def box30612_6_gram8_right : Option (Grid 12) := box30612_6_gram8_rightRows.map Grid.ofRows
private theorem box30612_6_gram8_right_eq : splitChild? row30612Orientation.signs box30612_6_gram8_run0 0 0 8 9 (71720261135049) true = box30612_6_gram8_right := by decide +kernel

private def box30612_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram8_left.bind (run row30612Orientation.signs 2 0xb983b398))).map Grid.toRows)
private def box30612_6_gram9_run0 : Option (Grid 12) := box30612_6_gram9_run0Rows.map Grid.ofRows
private theorem box30612_6_gram9_run0_eq : (box30612_6_gram8_left.bind (run row30612Orientation.signs 2 0xb983b398)) = box30612_6_gram9_run0 := by decide +kernel

private theorem box30612_6_gram9_run : box30612_6_gram8_left.bind (run row30612Orientation.signs 2 0xb983b398) = box30612_6_gram9_run0 :=
  box30612_6_gram9_run0_eq

def box30612_6_gram9 : Tree 12 := .close 2 0xb983b398
private theorem box30612_6_gram9_checked : box30612_6_gram9.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram9_run (by decide +kernel)

private def box30612_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram8_right.bind (run row30612Orientation.signs 32 0x731031b8b17571a4a184b1837083a16370b280618160713086a78097318681a4b08390837083a16370b276a280618631a387a28781a4b083a163806182b9b798a3987398))).map Grid.toRows)
private def box30612_6_gram10_run0 : Option (Grid 12) := box30612_6_gram10_run0Rows.map Grid.ofRows
private theorem box30612_6_gram10_run0_eq : (box30612_6_gram8_right.bind (run row30612Orientation.signs 32 0x731031b8b17571a4a184b1837083a16370b280618160713086a78097318681a4b08390837083a16370b276a280618631a387a28781a4b083a163806182b9b798a3987398)) = box30612_6_gram10_run0 := by decide +kernel

private def box30612_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram10_run0.bind (run row30612Orientation.signs 2 0x731031b8))).map Grid.toRows)
private def box30612_6_gram10_run32 : Option (Grid 12) := box30612_6_gram10_run32Rows.map Grid.ofRows
private theorem box30612_6_gram10_run32_eq : (box30612_6_gram10_run0.bind (run row30612Orientation.signs 2 0x731031b8)) = box30612_6_gram10_run32 := by decide +kernel

private theorem box30612_6_gram10_run : box30612_6_gram8_right.bind (run row30612Orientation.signs 34 0x731031b8b17571a4a184b1837083a16370b280618160713086a78097318681a4b08390837083a16370b276a280618631a387a28781a4b083a163806182b9b798a3987398) = box30612_6_gram10_run32 :=
  run_from_eq row30612Orientation.signs 32 2 0x731031b8b17571a4a184b1837083a16370b280618160713086a78097318681a4b08390837083a16370b276a280618631a387a28781a4b083a163806182b9b798a3987398 box30612_6_gram10_run0_eq (box30612_6_gram10_run32_eq)

def box30612_6_gram10 : Tree 12 := .close 34 0x731031b8b17571a4a184b1837083a16370b280618160713086a78097318681a4b08390837083a16370b276a280618631a387a28781a4b083a163806182b9b798a3987398
private theorem box30612_6_gram10_checked : box30612_6_gram10.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box30612_6_gram10_run (by decide +kernel)

def box30612_6_gram8 : Tree 12 := .split 8 0x806386a781a4a163764374a873a8a398 8 9 (71720261135049) box30612_6_gram9 box30612_6_gram10
private theorem box30612_6_gram8_checked : box30612_6_gram8.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram8_run box30612_6_gram8_left_eq box30612_6_gram8_right_eq box30612_6_gram9_checked box30612_6_gram10_checked

def box30612_6_gram6 : Tree 12 := .split 2 0x73b9b398 8 10 (-135201865684473) box30612_6_gram7 box30612_6_gram8
private theorem box30612_6_gram6_checked : box30612_6_gram6.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram6_run box30612_6_gram6_left_eq box30612_6_gram6_right_eq box30612_6_gram7_checked box30612_6_gram8_checked

def box30612_6_gram4 : Tree 12 := .split 1 0x42a7 8 9 (60594650941457) box30612_6_gram5 box30612_6_gram6
private theorem box30612_6_gram4_checked : box30612_6_gram4.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram4_run box30612_6_gram4_left_eq box30612_6_gram4_right_eq box30612_6_gram5_checked box30612_6_gram6_checked

def box30612_6_gram2 : Tree 12 := .split 1 0x8693 8 10 (-155193547711596) box30612_6_gram3 box30612_6_gram4
private theorem box30612_6_gram2_checked : box30612_6_gram2.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30612_6_gram2_run box30612_6_gram2_left_eq box30612_6_gram2_right_eq box30612_6_gram3_checked box30612_6_gram4_checked

private def box30612_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram1_right.bind (run row30612Orientation.signs 3 0x95a885a7a897))).map Grid.toRows)
private def box30612_6_gram11_run0 : Option (Grid 12) := box30612_6_gram11_run0Rows.map Grid.ofRows
private theorem box30612_6_gram11_run0_eq : (box30612_6_gram1_right.bind (run row30612Orientation.signs 3 0x95a885a7a897)) = box30612_6_gram11_run0 := by decide +kernel

private theorem box30612_6_gram11_run : box30612_6_gram1_right.bind (run row30612Orientation.signs 3 0x95a885a7a897) = box30612_6_gram11_run0 :=
  box30612_6_gram11_run0_eq

private def box30612_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram11_run0 0 0 8 9 (109902692580699) false).map Grid.toRows)
private def box30612_6_gram11_left : Option (Grid 12) := box30612_6_gram11_leftRows.map Grid.ofRows
private theorem box30612_6_gram11_left_eq : splitChild? row30612Orientation.signs box30612_6_gram11_run0 0 0 8 9 (109902692580699) false = box30612_6_gram11_left := by decide +kernel

private def box30612_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram11_run0 0 0 8 9 (109902692580699) true).map Grid.toRows)
private def box30612_6_gram11_right : Option (Grid 12) := box30612_6_gram11_rightRows.map Grid.ofRows
private theorem box30612_6_gram11_right_eq : splitChild? row30612Orientation.signs box30612_6_gram11_run0 0 0 8 9 (109902692580699) true = box30612_6_gram11_right := by decide +kernel

private def box30612_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram11_left.bind (run row30612Orientation.signs 32 0xa08580a4a08480925092a8424051423085b932b950a995b885a782a7a287a08792a6a596b2a5a295809395a2709290827562548185b982b995b842a885a782a742a7a28792a6a596a295546370b276a295a27082b06185b982b995b853b895a8a09885a782a7a28792a6a596a295b185b08390838063806185b982b995b895a886a785a792a6a59676a295a285b995b895a885a7a287a59681a4a16385b982b986a995b8b398a398))).map Grid.toRows)
private def box30612_6_gram12_run0 : Option (Grid 12) := box30612_6_gram12_run0Rows.map Grid.ofRows
private theorem box30612_6_gram12_run0_eq : (box30612_6_gram11_left.bind (run row30612Orientation.signs 32 0xa08580a4a08480925092a8424051423085b932b950a995b885a782a7a287a08792a6a596b2a5a295809395a2709290827562548185b982b995b842a885a782a742a7a28792a6a596a295546370b276a295a27082b06185b982b995b853b895a8a09885a782a7a28792a6a596a295b185b08390838063806185b982b995b895a886a785a792a6a59676a295a285b995b895a885a7a287a59681a4a16385b982b986a995b8b398a398)) = box30612_6_gram12_run0 := by decide +kernel

private def box30612_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram12_run0.bind (run row30612Orientation.signs 32 0xa08580a4a08480925092a8424051423085b932b950a995b885a782a7a287a08792a6a596b2a5a295809395a2709290827562548185b982b995b842a885a782a742a7a28792a6a596a295546370b276a295a27082b06185b982b995b853b895a8a09885a782a7a287))).map Grid.toRows)
private def box30612_6_gram12_run32 : Option (Grid 12) := box30612_6_gram12_run32Rows.map Grid.ofRows
private theorem box30612_6_gram12_run32_eq : (box30612_6_gram12_run0.bind (run row30612Orientation.signs 32 0xa08580a4a08480925092a8424051423085b932b950a995b885a782a7a287a08792a6a596b2a5a295809395a2709290827562548185b982b995b842a885a782a742a7a28792a6a596a295546370b276a295a27082b06185b982b995b853b895a8a09885a782a7a287)) = box30612_6_gram12_run32 := by decide +kernel

private def box30612_6_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram12_run32.bind (run row30612Orientation.signs 20 0xa08580a4a08480925092a8424051423085b932b950a995b885a782a7a287a08792a6a596b2a5a295))).map Grid.toRows)
private def box30612_6_gram12_run64 : Option (Grid 12) := box30612_6_gram12_run64Rows.map Grid.ofRows
private theorem box30612_6_gram12_run64_eq : (box30612_6_gram12_run32.bind (run row30612Orientation.signs 20 0xa08580a4a08480925092a8424051423085b932b950a995b885a782a7a287a08792a6a596b2a5a295)) = box30612_6_gram12_run64 := by decide +kernel

private theorem box30612_6_gram12_run : box30612_6_gram11_left.bind (run row30612Orientation.signs 84 0xa08580a4a08480925092a8424051423085b932b950a995b885a782a7a287a08792a6a596b2a5a295809395a2709290827562548185b982b995b842a885a782a742a7a28792a6a596a295546370b276a295a27082b06185b982b995b853b895a8a09885a782a7a28792a6a596a295b185b08390838063806185b982b995b895a886a785a792a6a59676a295a285b995b895a885a7a287a59681a4a16385b982b986a995b8b398a398) = box30612_6_gram12_run64 :=
  run_from_eq row30612Orientation.signs 32 52 0xa08580a4a08480925092a8424051423085b932b950a995b885a782a7a287a08792a6a596b2a5a295809395a2709290827562548185b982b995b842a885a782a742a7a28792a6a596a295546370b276a295a27082b06185b982b995b853b895a8a09885a782a7a28792a6a596a295b185b08390838063806185b982b995b895a886a785a792a6a59676a295a285b995b895a885a7a287a59681a4a16385b982b986a995b8b398a398 box30612_6_gram12_run0_eq (run_from_eq row30612Orientation.signs 32 20 0xa08580a4a08480925092a8424051423085b932b950a995b885a782a7a287a08792a6a596b2a5a295809395a2709290827562548185b982b995b842a885a782a742a7a28792a6a596a295546370b276a295a27082b06185b982b995b853b895a8a09885a782a7a287 box30612_6_gram12_run32_eq (box30612_6_gram12_run64_eq))

def box30612_6_gram12 : Tree 12 := .close 84 0xa08580a4a08480925092a8424051423085b932b950a995b885a782a7a287a08792a6a596b2a5a295809395a2709290827562548185b982b995b842a885a782a742a7a28792a6a596a295546370b276a295a27082b06185b982b995b853b895a8a09885a782a7a28792a6a596a295b185b08390838063806185b982b995b895a886a785a792a6a59676a295a285b995b895a885a7a287a59681a4a16385b982b986a995b8b398a398
private theorem box30612_6_gram12_checked : box30612_6_gram12.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box30612_6_gram12_run (by decide +kernel)

private def box30612_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_gram11_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_6_gram13_run0 : Option (Grid 12) := box30612_6_gram13_run0Rows.map Grid.ofRows
private theorem box30612_6_gram13_run0_eq : (box30612_6_gram11_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_6_gram13_run0 := by decide +kernel

private theorem box30612_6_gram13_run : box30612_6_gram11_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_6_gram13_run0 :=
  box30612_6_gram13_run0_eq

def box30612_6_gram13 : Tree 12 := .close 1 0xa098
private theorem box30612_6_gram13_checked : box30612_6_gram13.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box30612_6_gram13_run (by decide +kernel)

def box30612_6_gram11 : Tree 12 := .split 3 0x95a885a7a897 8 9 (109902692580699) box30612_6_gram12 box30612_6_gram13
private theorem box30612_6_gram11_checked : box30612_6_gram11.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30612_6_gram11_run box30612_6_gram11_left_eq box30612_6_gram11_right_eq box30612_6_gram12_checked box30612_6_gram13_checked

def box30612_6_gram1 : Tree 12 := .split 0 0x0 8 9 (82845871328642) box30612_6_gram2 box30612_6_gram11
theorem box30612_6_gram1_checked : box30612_6_gram1.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30612_6_gram1_run box30612_6_gram1_left_eq box30612_6_gram1_right_eq box30612_6_gram2_checked box30612_6_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
