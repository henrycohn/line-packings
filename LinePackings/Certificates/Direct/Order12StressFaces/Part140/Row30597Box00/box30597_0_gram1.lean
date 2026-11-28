module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box00.Bounds

/-! # Gram checks for row 30597 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram0_left.bind (run row30597Orientation.signs 3 0xb1a521a5a051))).map Grid.toRows)
private def box30597_0_gram1_run0 : Option (Grid 12) := box30597_0_gram1_run0Rows.map Grid.ofRows
private theorem box30597_0_gram1_run0_eq : (box30597_0_gram0_left.bind (run row30597Orientation.signs 3 0xb1a521a5a051)) = box30597_0_gram1_run0 := by decide +kernel

private theorem box30597_0_gram1_run : box30597_0_gram0_left.bind (run row30597Orientation.signs 3 0xb1a521a5a051) = box30597_0_gram1_run0 :=
  box30597_0_gram1_run0_eq

private def box30597_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram1_run0 0 0 1 2 (123338749781429) false).map Grid.toRows)
private def box30597_0_gram1_left : Option (Grid 12) := box30597_0_gram1_leftRows.map Grid.ofRows
private theorem box30597_0_gram1_left_eq : splitChild? row30597Orientation.signs box30597_0_gram1_run0 0 0 1 2 (123338749781429) false = box30597_0_gram1_left := by decide +kernel

private def box30597_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram1_run0 0 0 1 2 (123338749781429) true).map Grid.toRows)
private def box30597_0_gram1_right : Option (Grid 12) := box30597_0_gram1_rightRows.map Grid.ofRows
private theorem box30597_0_gram1_right_eq : splitChild? row30597Orientation.signs box30597_0_gram1_run0 0 0 1 2 (123338749781429) true = box30597_0_gram1_right := by decide +kernel

private def box30597_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram1_left.bind (run row30597Orientation.signs 32 0x10b6b194b094b0619041914040b991b7b076907697b496b4b0949174b4a2b1a270526052b142b7614051a421502140216475427561752175b76597b4b1747154a4b2b5a2b4a271525471b761a421b5764275a1752175a2657154a4b2b1a271525471b761b561a621a475617521754075a765a2657154b1a2b0626452715270525471a6215021a1752175a2657152a621))).map Grid.toRows)
private def box30597_0_gram2_run0 : Option (Grid 12) := box30597_0_gram2_run0Rows.map Grid.ofRows
private theorem box30597_0_gram2_run0_eq : (box30597_0_gram1_left.bind (run row30597Orientation.signs 32 0x10b6b194b094b0619041914040b991b7b076907697b496b4b0949174b4a2b1a270526052b142b7614051a421502140216475427561752175b76597b4b1747154a4b2b5a2b4a271525471b761a421b5764275a1752175a2657154a4b2b1a271525471b761b561a621a475617521754075a765a2657154b1a2b0626452715270525471a6215021a1752175a2657152a621)) = box30597_0_gram2_run0 := by decide +kernel

private def box30597_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram2_run0.bind (run row30597Orientation.signs 32 0x10b6b194b094b0619041914040b991b7b076907697b496b4b0949174b4a2b1a270526052b142b7614051a421502140216475427561752175b76597b4b1747154a4b2b5a2b4a271525471b761a421b576))).map Grid.toRows)
private def box30597_0_gram2_run32 : Option (Grid 12) := box30597_0_gram2_run32Rows.map Grid.ofRows
private theorem box30597_0_gram2_run32_eq : (box30597_0_gram2_run0.bind (run row30597Orientation.signs 32 0x10b6b194b094b0619041914040b991b7b076907697b496b4b0949174b4a2b1a270526052b142b7614051a421502140216475427561752175b76597b4b1747154a4b2b5a2b4a271525471b761a421b576)) = box30597_0_gram2_run32 := by decide +kernel

private def box30597_0_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram2_run32.bind (run row30597Orientation.signs 8 0x10b6b194b094b0619041914040b991b7))).map Grid.toRows)
private def box30597_0_gram2_run64 : Option (Grid 12) := box30597_0_gram2_run64Rows.map Grid.ofRows
private theorem box30597_0_gram2_run64_eq : (box30597_0_gram2_run32.bind (run row30597Orientation.signs 8 0x10b6b194b094b0619041914040b991b7)) = box30597_0_gram2_run64 := by decide +kernel

private theorem box30597_0_gram2_run : box30597_0_gram1_left.bind (run row30597Orientation.signs 72 0x10b6b194b094b0619041914040b991b7b076907697b496b4b0949174b4a2b1a270526052b142b7614051a421502140216475427561752175b76597b4b1747154a4b2b5a2b4a271525471b761a421b5764275a1752175a2657154a4b2b1a271525471b761b561a621a475617521754075a765a2657154b1a2b0626452715270525471a6215021a1752175a2657152a621) = box30597_0_gram2_run64 :=
  run_from_eq row30597Orientation.signs 32 40 0x10b6b194b094b0619041914040b991b7b076907697b496b4b0949174b4a2b1a270526052b142b7614051a421502140216475427561752175b76597b4b1747154a4b2b5a2b4a271525471b761a421b5764275a1752175a2657154a4b2b1a271525471b761b561a621a475617521754075a765a2657154b1a2b0626452715270525471a6215021a1752175a2657152a621 box30597_0_gram2_run0_eq (run_from_eq row30597Orientation.signs 32 8 0x10b6b194b094b0619041914040b991b7b076907697b496b4b0949174b4a2b1a270526052b142b7614051a421502140216475427561752175b76597b4b1747154a4b2b5a2b4a271525471b761a421b576 box30597_0_gram2_run32_eq (box30597_0_gram2_run64_eq))

def box30597_0_gram2 : Tree 12 := .close 72 0x10b6b194b094b0619041914040b991b7b076907697b496b4b0949174b4a2b1a270526052b142b7614051a421502140216475427561752175b76597b4b1747154a4b2b5a2b4a271525471b761a421b5764275a1752175a2657154a4b2b1a271525471b761b561a621a475617521754075a765a2657154b1a2b0626452715270525471a6215021a1752175a2657152a621
private theorem box30597_0_gram2_checked : box30597_0_gram2.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram2_run (by decide +kernel)

private def box30597_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_0_gram3_run0 : Option (Grid 12) := box30597_0_gram3_run0Rows.map Grid.ofRows
private theorem box30597_0_gram3_run0_eq : (box30597_0_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_0_gram3_run0 := by decide +kernel

private theorem box30597_0_gram3_run : box30597_0_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_0_gram3_run0 :=
  box30597_0_gram3_run0_eq

private def box30597_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram3_run0 0 0 1 10 (79705963062775) false).map Grid.toRows)
private def box30597_0_gram3_left : Option (Grid 12) := box30597_0_gram3_leftRows.map Grid.ofRows
private theorem box30597_0_gram3_left_eq : splitChild? row30597Orientation.signs box30597_0_gram3_run0 0 0 1 10 (79705963062775) false = box30597_0_gram3_left := by decide +kernel

private def box30597_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram3_run0 0 0 1 10 (79705963062775) true).map Grid.toRows)
private def box30597_0_gram3_right : Option (Grid 12) := box30597_0_gram3_rightRows.map Grid.ofRows
private theorem box30597_0_gram3_right_eq : splitChild? row30597Orientation.signs box30597_0_gram3_run0 0 0 1 10 (79705963062775) true = box30597_0_gram3_right := by decide +kernel

private def box30597_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram3_left.bind (run row30597Orientation.signs 7 0xa4b2b5a2a265a675a75171a5a651))).map Grid.toRows)
private def box30597_0_gram4_run0 : Option (Grid 12) := box30597_0_gram4_run0Rows.map Grid.ofRows
private theorem box30597_0_gram4_run0_eq : (box30597_0_gram3_left.bind (run row30597Orientation.signs 7 0xa4b2b5a2a265a675a75171a5a651)) = box30597_0_gram4_run0 := by decide +kernel

private theorem box30597_0_gram4_run : box30597_0_gram3_left.bind (run row30597Orientation.signs 7 0xa4b2b5a2a265a675a75171a5a651) = box30597_0_gram4_run0 :=
  box30597_0_gram4_run0_eq

private def box30597_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram4_run0 0 0 1 2 (153470804734146) false).map Grid.toRows)
private def box30597_0_gram4_left : Option (Grid 12) := box30597_0_gram4_leftRows.map Grid.ofRows
private theorem box30597_0_gram4_left_eq : splitChild? row30597Orientation.signs box30597_0_gram4_run0 0 0 1 2 (153470804734146) false = box30597_0_gram4_left := by decide +kernel

private def box30597_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram4_run0 0 0 1 2 (153470804734146) true).map Grid.toRows)
private def box30597_0_gram4_right : Option (Grid 12) := box30597_0_gram4_rightRows.map Grid.ofRows
private theorem box30597_0_gram4_right_eq : splitChild? row30597Orientation.signs box30597_0_gram4_run0 0 0 1 2 (153470804734146) true = box30597_0_gram4_right := by decide +kernel

private def box30597_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram4_left.bind (run row30597Orientation.signs 32 0xa9b2a941921091b79075b76597b492b4b1949174b5a2b4a2b1a295b69276b765a26597b496b4b7a2b5a2b4a2a4719541b5a6a675a4756475b765a26564525471b561a751a651a175b1a27152615270525021))).map Grid.toRows)
private def box30597_0_gram5_run0 : Option (Grid 12) := box30597_0_gram5_run0Rows.map Grid.ofRows
private theorem box30597_0_gram5_run0_eq : (box30597_0_gram4_left.bind (run row30597Orientation.signs 32 0xa9b2a941921091b79075b76597b492b4b1949174b5a2b4a2b1a295b69276b765a26597b496b4b7a2b5a2b4a2a4719541b5a6a675a4756475b765a26564525471b561a751a651a175b1a27152615270525021)) = box30597_0_gram5_run0 := by decide +kernel

private def box30597_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram5_run0.bind (run row30597Orientation.signs 9 0xa9b2a941921091b79075b76597b492b4b194))).map Grid.toRows)
private def box30597_0_gram5_run32 : Option (Grid 12) := box30597_0_gram5_run32Rows.map Grid.ofRows
private theorem box30597_0_gram5_run32_eq : (box30597_0_gram5_run0.bind (run row30597Orientation.signs 9 0xa9b2a941921091b79075b76597b492b4b194)) = box30597_0_gram5_run32 := by decide +kernel

private theorem box30597_0_gram5_run : box30597_0_gram4_left.bind (run row30597Orientation.signs 41 0xa9b2a941921091b79075b76597b492b4b1949174b5a2b4a2b1a295b69276b765a26597b496b4b7a2b5a2b4a2a4719541b5a6a675a4756475b765a26564525471b561a751a651a175b1a27152615270525021) = box30597_0_gram5_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0xa9b2a941921091b79075b76597b492b4b1949174b5a2b4a2b1a295b69276b765a26597b496b4b7a2b5a2b4a2a4719541b5a6a675a4756475b765a26564525471b561a751a651a175b1a27152615270525021 box30597_0_gram5_run0_eq (box30597_0_gram5_run32_eq)

def box30597_0_gram5 : Tree 12 := .close 41 0xa9b2a941921091b79075b76597b492b4b1949174b5a2b4a2b1a295b69276b765a26597b496b4b7a2b5a2b4a2a4719541b5a6a675a4756475b765a26564525471b561a751a651a175b1a27152615270525021
private theorem box30597_0_gram5_checked : box30597_0_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram5_run (by decide +kernel)

private def box30597_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram4_right.bind (run row30597Orientation.signs 17 0x8160312032108175a2653120321085a7a675a06560525061a7517152615250213120))).map Grid.toRows)
private def box30597_0_gram6_run0 : Option (Grid 12) := box30597_0_gram6_run0Rows.map Grid.ofRows
private theorem box30597_0_gram6_run0_eq : (box30597_0_gram4_right.bind (run row30597Orientation.signs 17 0x8160312032108175a2653120321085a7a675a06560525061a7517152615250213120)) = box30597_0_gram6_run0 := by decide +kernel

private theorem box30597_0_gram6_run : box30597_0_gram4_right.bind (run row30597Orientation.signs 17 0x8160312032108175a2653120321085a7a675a06560525061a7517152615250213120) = box30597_0_gram6_run0 :=
  box30597_0_gram6_run0_eq

private def box30597_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram6_run0 0 0 1 10 (58964070398997) false).map Grid.toRows)
private def box30597_0_gram6_left : Option (Grid 12) := box30597_0_gram6_leftRows.map Grid.ofRows
private theorem box30597_0_gram6_left_eq : splitChild? row30597Orientation.signs box30597_0_gram6_run0 0 0 1 10 (58964070398997) false = box30597_0_gram6_left := by decide +kernel

private def box30597_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram6_run0 0 0 1 10 (58964070398997) true).map Grid.toRows)
private def box30597_0_gram6_right : Option (Grid 12) := box30597_0_gram6_rightRows.map Grid.ofRows
private theorem box30597_0_gram6_right_eq : splitChild? row30597Orientation.signs box30597_0_gram6_run0 0 0 1 10 (58964070398997) true = box30597_0_gram6_right := by decide +kernel

private def box30597_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram6_left.bind (run row30597Orientation.signs 11 0xa210a0838061a321321031a881a5a06185a7a751a321))).map Grid.toRows)
private def box30597_0_gram7_run0 : Option (Grid 12) := box30597_0_gram7_run0Rows.map Grid.ofRows
private theorem box30597_0_gram7_run0_eq : (box30597_0_gram6_left.bind (run row30597Orientation.signs 11 0xa210a0838061a321321031a881a5a06185a7a751a321)) = box30597_0_gram7_run0 := by decide +kernel

private theorem box30597_0_gram7_run : box30597_0_gram6_left.bind (run row30597Orientation.signs 11 0xa210a0838061a321321031a881a5a06185a7a751a321) = box30597_0_gram7_run0 :=
  box30597_0_gram7_run0_eq

def box30597_0_gram7 : Tree 12 := .close 11 0xa210a0838061a321321031a881a5a06185a7a751a321
private theorem box30597_0_gram7_checked : box30597_0_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram7_run (by decide +kernel)

private theorem box30597_0_gram8_run : box30597_0_gram6_right.bind (run row30597Orientation.signs 0 0x0) = box30597_0_gram6_right :=
  run_from_zero row30597Orientation.signs 0 box30597_0_gram6_right

private def box30597_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram6_right 0 0 1 2 (168491201469579) false).map Grid.toRows)
private def box30597_0_gram8_left : Option (Grid 12) := box30597_0_gram8_leftRows.map Grid.ofRows
private theorem box30597_0_gram8_left_eq : splitChild? row30597Orientation.signs box30597_0_gram6_right 0 0 1 2 (168491201469579) false = box30597_0_gram8_left := by decide +kernel

private def box30597_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram6_right 0 0 1 2 (168491201469579) true).map Grid.toRows)
private def box30597_0_gram8_right : Option (Grid 12) := box30597_0_gram8_rightRows.map Grid.ofRows
private theorem box30597_0_gram8_right_eq : splitChild? row30597Orientation.signs box30597_0_gram6_right 0 0 1 2 (168491201469579) true = box30597_0_gram8_right := by decide +kernel

private def box30597_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram8_left.bind (run row30597Orientation.signs 23 0xa210a0838061a37073a88175a083a37085a77354a08354718061a75153707152615270526052a321a02150215320))).map Grid.toRows)
private def box30597_0_gram9_run0 : Option (Grid 12) := box30597_0_gram9_run0Rows.map Grid.ofRows
private theorem box30597_0_gram9_run0_eq : (box30597_0_gram8_left.bind (run row30597Orientation.signs 23 0xa210a0838061a37073a88175a083a37085a77354a08354718061a75153707152615270526052a321a02150215320)) = box30597_0_gram9_run0 := by decide +kernel

private theorem box30597_0_gram9_run : box30597_0_gram8_left.bind (run row30597Orientation.signs 23 0xa210a0838061a37073a88175a083a37085a77354a08354718061a75153707152615270526052a321a02150215320) = box30597_0_gram9_run0 :=
  box30597_0_gram9_run0_eq

def box30597_0_gram9 : Tree 12 := .close 23 0xa210a0838061a37073a88175a083a37085a77354a08354718061a75153707152615270526052a321a02150215320
private theorem box30597_0_gram9_checked : box30597_0_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram9_run (by decide +kernel)

private def box30597_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram8_right.bind (run row30597Orientation.signs 16 0xa210a265a083a37073a8a675a08370528061a751817561757152a321a0215021))).map Grid.toRows)
private def box30597_0_gram10_run0 : Option (Grid 12) := box30597_0_gram10_run0Rows.map Grid.ofRows
private theorem box30597_0_gram10_run0_eq : (box30597_0_gram8_right.bind (run row30597Orientation.signs 16 0xa210a265a083a37073a8a675a08370528061a751817561757152a321a0215021)) = box30597_0_gram10_run0 := by decide +kernel

private theorem box30597_0_gram10_run : box30597_0_gram8_right.bind (run row30597Orientation.signs 16 0xa210a265a083a37073a8a675a08370528061a751817561757152a321a0215021) = box30597_0_gram10_run0 :=
  box30597_0_gram10_run0_eq

def box30597_0_gram10 : Tree 12 := .close 16 0xa210a265a083a37073a8a675a08370528061a751817561757152a321a0215021
private theorem box30597_0_gram10_checked : box30597_0_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box30597_0_gram10_run (by decide +kernel)

def box30597_0_gram8 : Tree 12 := .split 0 0x0 1 2 (168491201469579) box30597_0_gram9 box30597_0_gram10
private theorem box30597_0_gram8_checked : box30597_0_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram8_run box30597_0_gram8_left_eq box30597_0_gram8_right_eq box30597_0_gram9_checked box30597_0_gram10_checked

def box30597_0_gram6 : Tree 12 := .split 17 0x8160312032108175a2653120321085a7a675a06560525061a7517152615250213120 1 10 (58964070398997) box30597_0_gram7 box30597_0_gram8
private theorem box30597_0_gram6_checked : box30597_0_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram6_run box30597_0_gram6_left_eq box30597_0_gram6_right_eq box30597_0_gram7_checked box30597_0_gram8_checked

def box30597_0_gram4 : Tree 12 := .split 7 0xa4b2b5a2a265a675a75171a5a651 1 2 (153470804734146) box30597_0_gram5 box30597_0_gram6
private theorem box30597_0_gram4_checked : box30597_0_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_0_gram4_run box30597_0_gram4_left_eq box30597_0_gram4_right_eq box30597_0_gram5_checked box30597_0_gram6_checked

private theorem box30597_0_gram11_run : box30597_0_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_0_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_0_gram3_right

private def box30597_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram3_right 0 0 1 2 (153425173993220) false).map Grid.toRows)
private def box30597_0_gram11_left : Option (Grid 12) := box30597_0_gram11_leftRows.map Grid.ofRows
private theorem box30597_0_gram11_left_eq : splitChild? row30597Orientation.signs box30597_0_gram3_right 0 0 1 2 (153425173993220) false = box30597_0_gram11_left := by decide +kernel

private def box30597_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram3_right 0 0 1 2 (153425173993220) true).map Grid.toRows)
private def box30597_0_gram11_right : Option (Grid 12) := box30597_0_gram11_rightRows.map Grid.ofRows
private theorem box30597_0_gram11_right_eq : splitChild? row30597Orientation.signs box30597_0_gram3_right 0 0 1 2 (153425173993220) true = box30597_0_gram11_right := by decide +kernel

private def box30597_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram11_left.bind (run row30597Orientation.signs 8 0xa451647564525471b062715260525021))).map Grid.toRows)
private def box30597_0_gram12_run0 : Option (Grid 12) := box30597_0_gram12_run0Rows.map Grid.ofRows
private theorem box30597_0_gram12_run0_eq : (box30597_0_gram11_left.bind (run row30597Orientation.signs 8 0xa451647564525471b062715260525021)) = box30597_0_gram12_run0 := by decide +kernel

private theorem box30597_0_gram12_run : box30597_0_gram11_left.bind (run row30597Orientation.signs 8 0xa451647564525471b062715260525021) = box30597_0_gram12_run0 :=
  box30597_0_gram12_run0_eq

private def box30597_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram12_run0 0 0 1 10 (100447855726553) false).map Grid.toRows)
private def box30597_0_gram12_left : Option (Grid 12) := box30597_0_gram12_leftRows.map Grid.ofRows
private theorem box30597_0_gram12_left_eq : splitChild? row30597Orientation.signs box30597_0_gram12_run0 0 0 1 10 (100447855726553) false = box30597_0_gram12_left := by decide +kernel

private def box30597_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram12_run0 0 0 1 10 (100447855726553) true).map Grid.toRows)
private def box30597_0_gram12_right : Option (Grid 12) := box30597_0_gram12_rightRows.map Grid.ofRows
private theorem box30597_0_gram12_right_eq : splitChild? row30597Orientation.signs box30597_0_gram12_run0 0 0 1 10 (100447855726553) true = box30597_0_gram12_right := by decide +kernel

private def box30597_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram12_left.bind (run row30597Orientation.signs 4 0xb021b1a2a265a621))).map Grid.toRows)
private def box30597_0_gram13_run0 : Option (Grid 12) := box30597_0_gram13_run0Rows.map Grid.ofRows
private theorem box30597_0_gram13_run0_eq : (box30597_0_gram12_left.bind (run row30597Orientation.signs 4 0xb021b1a2a265a621)) = box30597_0_gram13_run0 := by decide +kernel

private theorem box30597_0_gram13_run : box30597_0_gram12_left.bind (run row30597Orientation.signs 4 0xb021b1a2a265a621) = box30597_0_gram13_run0 :=
  box30597_0_gram13_run0_eq

private def box30597_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram13_run0 0 0 1 2 (138381961887324) false).map Grid.toRows)
private def box30597_0_gram13_left : Option (Grid 12) := box30597_0_gram13_leftRows.map Grid.ofRows
private theorem box30597_0_gram13_left_eq : splitChild? row30597Orientation.signs box30597_0_gram13_run0 0 0 1 2 (138381961887324) false = box30597_0_gram13_left := by decide +kernel

private def box30597_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram13_run0 0 0 1 2 (138381961887324) true).map Grid.toRows)
private def box30597_0_gram13_right : Option (Grid 12) := box30597_0_gram13_rightRows.map Grid.ofRows
private theorem box30597_0_gram13_right_eq : splitChild? row30597Orientation.signs box30597_0_gram13_run0 0 0 1 2 (138381961887324) true = box30597_0_gram13_right := by decide +kernel

private def box30597_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram13_left.bind (run row30597Orientation.signs 16 0xa0b6a675b094b4a2a4714071b061a7514076a4b27152615270526052a0515021))).map Grid.toRows)
private def box30597_0_gram14_run0 : Option (Grid 12) := box30597_0_gram14_run0Rows.map Grid.ofRows
private theorem box30597_0_gram14_run0_eq : (box30597_0_gram13_left.bind (run row30597Orientation.signs 16 0xa0b6a675b094b4a2a4714071b061a7514076a4b27152615270526052a0515021)) = box30597_0_gram14_run0 := by decide +kernel

private theorem box30597_0_gram14_run : box30597_0_gram13_left.bind (run row30597Orientation.signs 16 0xa0b6a675b094b4a2a4714071b061a7514076a4b27152615270526052a0515021) = box30597_0_gram14_run0 :=
  box30597_0_gram14_run0_eq

def box30597_0_gram14 : Tree 12 := .close 16 0xa0b6a675b094b4a2a4714071b061a7514076a4b27152615270526052a0515021
private theorem box30597_0_gram14_checked : box30597_0_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram14_run (by decide +kernel)

private def box30597_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram13_right.bind (run row30597Orientation.signs 23 0xa0b6b094b4a2b061904191b79174a4b2a67597b4b4a2a4714071b761a061a7514075b1a271526152705260525021))).map Grid.toRows)
private def box30597_0_gram15_run0 : Option (Grid 12) := box30597_0_gram15_run0Rows.map Grid.ofRows
private theorem box30597_0_gram15_run0_eq : (box30597_0_gram13_right.bind (run row30597Orientation.signs 23 0xa0b6b094b4a2b061904191b79174a4b2a67597b4b4a2a4714071b761a061a7514075b1a271526152705260525021)) = box30597_0_gram15_run0 := by decide +kernel

private theorem box30597_0_gram15_run : box30597_0_gram13_right.bind (run row30597Orientation.signs 23 0xa0b6b094b4a2b061904191b79174a4b2a67597b4b4a2a4714071b761a061a7514075b1a271526152705260525021) = box30597_0_gram15_run0 :=
  box30597_0_gram15_run0_eq

def box30597_0_gram15 : Tree 12 := .close 23 0xa0b6b094b4a2b061904191b79174a4b2a67597b4b4a2a4714071b761a061a7514075b1a271526152705260525021
private theorem box30597_0_gram15_checked : box30597_0_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box30597_0_gram15_run (by decide +kernel)

def box30597_0_gram13 : Tree 12 := .split 4 0xb021b1a2a265a621 1 2 (138381961887324) box30597_0_gram14 box30597_0_gram15
private theorem box30597_0_gram13_checked : box30597_0_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box30597_0_gram13_run box30597_0_gram13_left_eq box30597_0_gram13_right_eq box30597_0_gram14_checked box30597_0_gram15_checked

private theorem box30597_0_gram16_run : box30597_0_gram12_right.bind (run row30597Orientation.signs 0 0x0) = box30597_0_gram12_right :=
  run_from_zero row30597Orientation.signs 0 box30597_0_gram12_right

private def box30597_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram12_right 0 0 1 2 (138381961887324) false).map Grid.toRows)
private def box30597_0_gram16_left : Option (Grid 12) := box30597_0_gram16_leftRows.map Grid.ofRows
private theorem box30597_0_gram16_left_eq : splitChild? row30597Orientation.signs box30597_0_gram12_right 0 0 1 2 (138381961887324) false = box30597_0_gram16_left := by decide +kernel

private def box30597_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram12_right 0 0 1 2 (138381961887324) true).map Grid.toRows)
private def box30597_0_gram16_right : Option (Grid 12) := box30597_0_gram16_rightRows.map Grid.ofRows
private theorem box30597_0_gram16_right_eq : splitChild? row30597Orientation.signs box30597_0_gram12_right 0 0 1 2 (138381961887324) true = box30597_0_gram16_right := by decide +kernel

private def box30597_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram16_left.bind (run row30597Orientation.signs 29 0xb0939041b370b76073a891b7b0949174b061b321a321312040766475407597b4b4a2a4715471b761a7513270b1a27152615270526052a2515021))).map Grid.toRows)
private def box30597_0_gram17_run0 : Option (Grid 12) := box30597_0_gram17_run0Rows.map Grid.ofRows
private theorem box30597_0_gram17_run0_eq : (box30597_0_gram16_left.bind (run row30597Orientation.signs 29 0xb0939041b370b76073a891b7b0949174b061b321a321312040766475407597b4b4a2a4715471b761a7513270b1a27152615270526052a2515021)) = box30597_0_gram17_run0 := by decide +kernel

private theorem box30597_0_gram17_run : box30597_0_gram16_left.bind (run row30597Orientation.signs 29 0xb0939041b370b76073a891b7b0949174b061b321a321312040766475407597b4b4a2a4715471b761a7513270b1a27152615270526052a2515021) = box30597_0_gram17_run0 :=
  box30597_0_gram17_run0_eq

def box30597_0_gram17 : Tree 12 := .close 29 0xb0939041b370b76073a891b7b0949174b061b321a321312040766475407597b4b4a2a4715471b761a7513270b1a27152615270526052a2515021
private theorem box30597_0_gram17_checked : box30597_0_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram17_run (by decide +kernel)

private def box30597_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram16_right.bind (run row30597Orientation.signs 26 0x40b9b0949083b4a28061904191b781a781759174976485a76475a47154714071b761b061a7514076b1a2715261527052a2515021))).map Grid.toRows)
private def box30597_0_gram18_run0 : Option (Grid 12) := box30597_0_gram18_run0Rows.map Grid.ofRows
private theorem box30597_0_gram18_run0_eq : (box30597_0_gram16_right.bind (run row30597Orientation.signs 26 0x40b9b0949083b4a28061904191b781a781759174976485a76475a47154714071b761b061a7514076b1a2715261527052a2515021)) = box30597_0_gram18_run0 := by decide +kernel

private theorem box30597_0_gram18_run : box30597_0_gram16_right.bind (run row30597Orientation.signs 26 0x40b9b0949083b4a28061904191b781a781759174976485a76475a47154714071b761b061a7514076b1a2715261527052a2515021) = box30597_0_gram18_run0 :=
  box30597_0_gram18_run0_eq

def box30597_0_gram18 : Tree 12 := .close 26 0x40b9b0949083b4a28061904191b781a781759174976485a76475a47154714071b761b061a7514076b1a2715261527052a2515021
private theorem box30597_0_gram18_checked : box30597_0_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box30597_0_gram18_run (by decide +kernel)

def box30597_0_gram16 : Tree 12 := .split 0 0x0 1 2 (138381961887324) box30597_0_gram17 box30597_0_gram18
private theorem box30597_0_gram16_checked : box30597_0_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram16_run box30597_0_gram16_left_eq box30597_0_gram16_right_eq box30597_0_gram17_checked box30597_0_gram18_checked

def box30597_0_gram12 : Tree 12 := .split 8 0xa451647564525471b062715260525021 1 10 (100447855726553) box30597_0_gram13 box30597_0_gram16
private theorem box30597_0_gram12_checked : box30597_0_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box30597_0_gram12_run box30597_0_gram12_left_eq box30597_0_gram12_right_eq box30597_0_gram13_checked box30597_0_gram16_checked

private def box30597_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram11_right.bind (run row30597Orientation.signs 6 0x321031203210312032107152))).map Grid.toRows)
private def box30597_0_gram19_run0 : Option (Grid 12) := box30597_0_gram19_run0Rows.map Grid.ofRows
private theorem box30597_0_gram19_run0_eq : (box30597_0_gram11_right.bind (run row30597Orientation.signs 6 0x321031203210312032107152)) = box30597_0_gram19_run0 := by decide +kernel

private theorem box30597_0_gram19_run : box30597_0_gram11_right.bind (run row30597Orientation.signs 6 0x321031203210312032107152) = box30597_0_gram19_run0 :=
  box30597_0_gram19_run0_eq

private def box30597_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram19_run0 0 0 1 10 (100447855726553) false).map Grid.toRows)
private def box30597_0_gram19_left : Option (Grid 12) := box30597_0_gram19_leftRows.map Grid.ofRows
private theorem box30597_0_gram19_left_eq : splitChild? row30597Orientation.signs box30597_0_gram19_run0 0 0 1 10 (100447855726553) false = box30597_0_gram19_left := by decide +kernel

private def box30597_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram19_run0 0 0 1 10 (100447855726553) true).map Grid.toRows)
private def box30597_0_gram19_right : Option (Grid 12) := box30597_0_gram19_rightRows.map Grid.ofRows
private theorem box30597_0_gram19_right_eq : splitChild? row30597Orientation.signs box30597_0_gram19_run0 0 0 1 10 (100447855726553) true = box30597_0_gram19_right := by decide +kernel

private def box30597_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram19_left.bind (run row30597Orientation.signs 1 0xa751))).map Grid.toRows)
private def box30597_0_gram20_run0 : Option (Grid 12) := box30597_0_gram20_run0Rows.map Grid.ofRows
private theorem box30597_0_gram20_run0_eq : (box30597_0_gram19_left.bind (run row30597Orientation.signs 1 0xa751)) = box30597_0_gram20_run0 := by decide +kernel

private theorem box30597_0_gram20_run : box30597_0_gram19_left.bind (run row30597Orientation.signs 1 0xa751) = box30597_0_gram20_run0 :=
  box30597_0_gram20_run0_eq

private def box30597_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram20_run0 0 0 1 2 (168468386099116) false).map Grid.toRows)
private def box30597_0_gram20_left : Option (Grid 12) := box30597_0_gram20_leftRows.map Grid.ofRows
private theorem box30597_0_gram20_left_eq : splitChild? row30597Orientation.signs box30597_0_gram20_run0 0 0 1 2 (168468386099116) false = box30597_0_gram20_left := by decide +kernel

private def box30597_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram20_run0 0 0 1 2 (168468386099116) true).map Grid.toRows)
private def box30597_0_gram20_right : Option (Grid 12) := box30597_0_gram20_rightRows.map Grid.ofRows
private theorem box30597_0_gram20_right_eq : splitChild? row30597Orientation.signs box30597_0_gram20_run0 0 0 1 2 (168468386099116) true = box30597_0_gram20_right := by decide +kernel

private def box30597_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram20_left.bind (run row30597Orientation.signs 20 0x321032ba31a7a265b371a3713170a73073a8a675a751a651a37073a8b1a271527052a051a3215021))).map Grid.toRows)
private def box30597_0_gram21_run0 : Option (Grid 12) := box30597_0_gram21_run0Rows.map Grid.ofRows
private theorem box30597_0_gram21_run0_eq : (box30597_0_gram20_left.bind (run row30597Orientation.signs 20 0x321032ba31a7a265b371a3713170a73073a8a675a751a651a37073a8b1a271527052a051a3215021)) = box30597_0_gram21_run0 := by decide +kernel

private theorem box30597_0_gram21_run : box30597_0_gram20_left.bind (run row30597Orientation.signs 20 0x321032ba31a7a265b371a3713170a73073a8a675a751a651a37073a8b1a271527052a051a3215021) = box30597_0_gram21_run0 :=
  box30597_0_gram21_run0_eq

def box30597_0_gram21 : Tree 12 := .close 20 0x321032ba31a7a265b371a3713170a73073a8a675a751a651a37073a8b1a271527052a051a3215021
private theorem box30597_0_gram21_checked : box30597_0_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram21_run (by decide +kernel)

private def box30597_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram20_right.bind (run row30597Orientation.signs 32 0xa731a32131207310321032ba31a881a78175a26573b1b371a3703170816073a885a7a6757052b761a06170615061a751a65181756175b1a2607271527052a251a3215021))).map Grid.toRows)
private def box30597_0_gram22_run0 : Option (Grid 12) := box30597_0_gram22_run0Rows.map Grid.ofRows
private theorem box30597_0_gram22_run0_eq : (box30597_0_gram20_right.bind (run row30597Orientation.signs 32 0xa731a32131207310321032ba31a881a78175a26573b1b371a3703170816073a885a7a6757052b761a06170615061a751a65181756175b1a2607271527052a251a3215021)) = box30597_0_gram22_run0 := by decide +kernel

private def box30597_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram22_run0.bind (run row30597Orientation.signs 2 0xa731a321))).map Grid.toRows)
private def box30597_0_gram22_run32 : Option (Grid 12) := box30597_0_gram22_run32Rows.map Grid.ofRows
private theorem box30597_0_gram22_run32_eq : (box30597_0_gram22_run0.bind (run row30597Orientation.signs 2 0xa731a321)) = box30597_0_gram22_run32 := by decide +kernel

private theorem box30597_0_gram22_run : box30597_0_gram20_right.bind (run row30597Orientation.signs 34 0xa731a32131207310321032ba31a881a78175a26573b1b371a3703170816073a885a7a6757052b761a06170615061a751a65181756175b1a2607271527052a251a3215021) = box30597_0_gram22_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0xa731a32131207310321032ba31a881a78175a26573b1b371a3703170816073a885a7a6757052b761a06170615061a751a65181756175b1a2607271527052a251a3215021 box30597_0_gram22_run0_eq (box30597_0_gram22_run32_eq)

def box30597_0_gram22 : Tree 12 := .close 34 0xa731a32131207310321032ba31a881a78175a26573b1b371a3703170816073a885a7a6757052b761a06170615061a751a65181756175b1a2607271527052a251a3215021
private theorem box30597_0_gram22_checked : box30597_0_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box30597_0_gram22_run (by decide +kernel)

def box30597_0_gram20 : Tree 12 := .split 1 0xa751 1 2 (168468386099116) box30597_0_gram21 box30597_0_gram22
private theorem box30597_0_gram20_checked : box30597_0_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box30597_0_gram20_run box30597_0_gram20_left_eq box30597_0_gram20_right_eq box30597_0_gram21_checked box30597_0_gram22_checked

private def box30597_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram19_right.bind (run row30597Orientation.signs 2 0x85a7a751))).map Grid.toRows)
private def box30597_0_gram23_run0 : Option (Grid 12) := box30597_0_gram23_run0Rows.map Grid.ofRows
private theorem box30597_0_gram23_run0_eq : (box30597_0_gram19_right.bind (run row30597Orientation.signs 2 0x85a7a751)) = box30597_0_gram23_run0 := by decide +kernel

private theorem box30597_0_gram23_run : box30597_0_gram19_right.bind (run row30597Orientation.signs 2 0x85a7a751) = box30597_0_gram23_run0 :=
  box30597_0_gram23_run0_eq

private def box30597_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram23_run0 0 0 1 2 (168468386099116) false).map Grid.toRows)
private def box30597_0_gram23_left : Option (Grid 12) := box30597_0_gram23_leftRows.map Grid.ofRows
private theorem box30597_0_gram23_left_eq : splitChild? row30597Orientation.signs box30597_0_gram23_run0 0 0 1 2 (168468386099116) false = box30597_0_gram23_left := by decide +kernel

private def box30597_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_0_gram23_run0 0 0 1 2 (168468386099116) true).map Grid.toRows)
private def box30597_0_gram23_right : Option (Grid 12) := box30597_0_gram23_rightRows.map Grid.ofRows
private theorem box30597_0_gram23_right_eq : splitChild? row30597Orientation.signs box30597_0_gram23_run0 0 0 1 2 (168468386099116) true = box30597_0_gram23_right := by decide +kernel

private def box30597_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram23_left.bind (run row30597Orientation.signs 28 0x70a88075807373b1b371a061b731317073a885a7a67573b1b371a371b761a751317073a8b1a27152615270526052a251a321502131203210))).map Grid.toRows)
private def box30597_0_gram24_run0 : Option (Grid 12) := box30597_0_gram24_run0Rows.map Grid.ofRows
private theorem box30597_0_gram24_run0_eq : (box30597_0_gram23_left.bind (run row30597Orientation.signs 28 0x70a88075807373b1b371a061b731317073a885a7a67573b1b371a371b761a751317073a8b1a27152615270526052a251a321502131203210)) = box30597_0_gram24_run0 := by decide +kernel

private theorem box30597_0_gram24_run : box30597_0_gram23_left.bind (run row30597Orientation.signs 28 0x70a88075807373b1b371a061b731317073a885a7a67573b1b371a371b761a751317073a8b1a27152615270526052a251a321502131203210) = box30597_0_gram24_run0 :=
  box30597_0_gram24_run0_eq

def box30597_0_gram24 : Tree 12 := .close 28 0x70a88075807373b1b371a061b731317073a885a7a67573b1b371a371b761a751317073a8b1a27152615270526052a251a321502131203210
private theorem box30597_0_gram24_checked : box30597_0_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box30597_0_gram24_run (by decide +kernel)

private def box30597_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_0_gram23_right.bind (run row30597Orientation.signs 26 0x807373b1738180613170816073a870a881a780a77052b761a06180615061a751a65181756175b1a2607271527052a251a3215021))).map Grid.toRows)
private def box30597_0_gram25_run0 : Option (Grid 12) := box30597_0_gram25_run0Rows.map Grid.ofRows
private theorem box30597_0_gram25_run0_eq : (box30597_0_gram23_right.bind (run row30597Orientation.signs 26 0x807373b1738180613170816073a870a881a780a77052b761a06180615061a751a65181756175b1a2607271527052a251a3215021)) = box30597_0_gram25_run0 := by decide +kernel

private theorem box30597_0_gram25_run : box30597_0_gram23_right.bind (run row30597Orientation.signs 26 0x807373b1738180613170816073a870a881a780a77052b761a06180615061a751a65181756175b1a2607271527052a251a3215021) = box30597_0_gram25_run0 :=
  box30597_0_gram25_run0_eq

def box30597_0_gram25 : Tree 12 := .close 26 0x807373b1738180613170816073a870a881a780a77052b761a06180615061a751a65181756175b1a2607271527052a251a3215021
private theorem box30597_0_gram25_checked : box30597_0_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box30597_0_gram25_run (by decide +kernel)

def box30597_0_gram23 : Tree 12 := .split 2 0x85a7a751 1 2 (168468386099116) box30597_0_gram24 box30597_0_gram25
private theorem box30597_0_gram23_checked : box30597_0_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram23_run box30597_0_gram23_left_eq box30597_0_gram23_right_eq box30597_0_gram24_checked box30597_0_gram25_checked

def box30597_0_gram19 : Tree 12 := .split 6 0x321031203210312032107152 1 10 (100447855726553) box30597_0_gram20 box30597_0_gram23
private theorem box30597_0_gram19_checked : box30597_0_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram19_run box30597_0_gram19_left_eq box30597_0_gram19_right_eq box30597_0_gram20_checked box30597_0_gram23_checked

def box30597_0_gram11 : Tree 12 := .split 0 0x0 1 2 (153425173993220) box30597_0_gram12 box30597_0_gram19
private theorem box30597_0_gram11_checked : box30597_0_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram11_run box30597_0_gram11_left_eq box30597_0_gram11_right_eq box30597_0_gram12_checked box30597_0_gram19_checked

def box30597_0_gram3 : Tree 12 := .split 1 0x3210 1 10 (79705963062775) box30597_0_gram4 box30597_0_gram11
private theorem box30597_0_gram3_checked : box30597_0_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_0_gram3_run box30597_0_gram3_left_eq box30597_0_gram3_right_eq box30597_0_gram4_checked box30597_0_gram11_checked

def box30597_0_gram1 : Tree 12 := .split 3 0xb1a521a5a051 1 2 (123338749781429) box30597_0_gram2 box30597_0_gram3
theorem box30597_0_gram1_checked : box30597_0_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_0_gram1_run box30597_0_gram1_left_eq box30597_0_gram1_right_eq box30597_0_gram2_checked box30597_0_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
