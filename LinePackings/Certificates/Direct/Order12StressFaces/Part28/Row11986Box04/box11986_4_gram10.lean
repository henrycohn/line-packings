module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box04.Bounds

/-! # Gram checks for row 11986 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11986_4_gram10_run : box11986_4_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_4_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_4_gram0_right

private def box11986_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram0_right 0 0 0 5 (104509857287144) false).map Grid.toRows)
private def box11986_4_gram10_left : Option (Grid 12) := box11986_4_gram10_leftRows.map Grid.ofRows
private theorem box11986_4_gram10_left_eq : splitChild? row11986Orientation.signs box11986_4_gram0_right 0 0 0 5 (104509857287144) false = box11986_4_gram10_left := by decide +kernel

private def box11986_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram0_right 0 0 0 5 (104509857287144) true).map Grid.toRows)
private def box11986_4_gram10_right : Option (Grid 12) := box11986_4_gram10_rightRows.map Grid.ofRows
private theorem box11986_4_gram10_right_eq : splitChild? row11986Orientation.signs box11986_4_gram0_right 0 0 0 5 (104509857287144) true = box11986_4_gram10_right := by decide +kernel

private theorem box11986_4_gram11_run : box11986_4_gram10_left.bind (run row11986Orientation.signs 0 0x0) = box11986_4_gram10_left :=
  run_from_zero row11986Orientation.signs 0 box11986_4_gram10_left

private def box11986_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram10_left 0 0 0 10 (130867770392445) false).map Grid.toRows)
private def box11986_4_gram11_left : Option (Grid 12) := box11986_4_gram11_leftRows.map Grid.ofRows
private theorem box11986_4_gram11_left_eq : splitChild? row11986Orientation.signs box11986_4_gram10_left 0 0 0 10 (130867770392445) false = box11986_4_gram11_left := by decide +kernel

private def box11986_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram10_left 0 0 0 10 (130867770392445) true).map Grid.toRows)
private def box11986_4_gram11_right : Option (Grid 12) := box11986_4_gram11_rightRows.map Grid.ofRows
private theorem box11986_4_gram11_right_eq : splitChild? row11986Orientation.signs box11986_4_gram10_left 0 0 0 10 (130867770392445) true = box11986_4_gram11_right := by decide +kernel

private theorem box11986_4_gram12_run : box11986_4_gram11_left.bind (run row11986Orientation.signs 0 0x0) = box11986_4_gram11_left :=
  run_from_zero row11986Orientation.signs 0 box11986_4_gram11_left

private def box11986_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram11_left 0 0 0 5 (61207398607527) false).map Grid.toRows)
private def box11986_4_gram12_left : Option (Grid 12) := box11986_4_gram12_leftRows.map Grid.ofRows
private theorem box11986_4_gram12_left_eq : splitChild? row11986Orientation.signs box11986_4_gram11_left 0 0 0 5 (61207398607527) false = box11986_4_gram12_left := by decide +kernel

private def box11986_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram11_left 0 0 0 5 (61207398607527) true).map Grid.toRows)
private def box11986_4_gram12_right : Option (Grid 12) := box11986_4_gram12_rightRows.map Grid.ofRows
private theorem box11986_4_gram12_right_eq : splitChild? row11986Orientation.signs box11986_4_gram11_left 0 0 0 5 (61207398607527) true = box11986_4_gram12_right := by decide +kernel

private def box11986_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram12_left.bind (run row11986Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11986_4_gram13_run0 : Option (Grid 12) := box11986_4_gram13_run0Rows.map Grid.ofRows
private theorem box11986_4_gram13_run0_eq : (box11986_4_gram12_left.bind (run row11986Orientation.signs 3 0x312021505130)) = box11986_4_gram13_run0 := by decide +kernel

private theorem box11986_4_gram13_run : box11986_4_gram12_left.bind (run row11986Orientation.signs 3 0x312021505130) = box11986_4_gram13_run0 :=
  box11986_4_gram13_run0_eq

def box11986_4_gram13 : Tree 12 := .close 3 0x312021505130
private theorem box11986_4_gram13_checked : box11986_4_gram13.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box11986_4_gram13_run (by decide +kernel)

private def box11986_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram12_right.bind (run row11986Orientation.signs 32 0xa983a853a94393429381a34142a032a0a3504350a240a14054304310429781949184927454a342a350a384537453a2534253a05391729271a341403184a054a042a032a0a35043507430713021304310321074baa87591a4819454a38073a753a253a053917270329271a941a341403184a0b480a3504350a130713021304310b0a87285a87591a454a38073a75384538253a0539172a732a3414031435043103210a253a341403184a054a0a180435021304310321040314350431070538271405154a021303210708581538053405154a0a35021505130))).map Grid.toRows)
private def box11986_4_gram14_run0 : Option (Grid 12) := box11986_4_gram14_run0Rows.map Grid.ofRows
private theorem box11986_4_gram14_run0_eq : (box11986_4_gram12_right.bind (run row11986Orientation.signs 32 0xa983a853a94393429381a34142a032a0a3504350a240a14054304310429781949184927454a342a350a384537453a2534253a05391729271a341403184a054a042a032a0a35043507430713021304310321074baa87591a4819454a38073a753a253a053917270329271a941a341403184a0b480a3504350a130713021304310b0a87285a87591a454a38073a75384538253a0539172a732a3414031435043103210a253a341403184a054a0a180435021304310321040314350431070538271405154a021303210708581538053405154a0a35021505130)) = box11986_4_gram14_run0 := by decide +kernel

private def box11986_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram14_run0.bind (run row11986Orientation.signs 32 0xa983a853a94393429381a34142a032a0a3504350a240a14054304310429781949184927454a342a350a384537453a2534253a05391729271a341403184a054a042a032a0a35043507430713021304310321074baa87591a4819454a38073a753a253a053917270329271a941a341403184a0b480a3504350a130713021304310b0a87285a87591a454a38073a75384538253a0539172a732))).map Grid.toRows)
private def box11986_4_gram14_run32 : Option (Grid 12) := box11986_4_gram14_run32Rows.map Grid.ofRows
private theorem box11986_4_gram14_run32_eq : (box11986_4_gram14_run0.bind (run row11986Orientation.signs 32 0xa983a853a94393429381a34142a032a0a3504350a240a14054304310429781949184927454a342a350a384537453a2534253a05391729271a341403184a054a042a032a0a35043507430713021304310321074baa87591a4819454a38073a753a253a053917270329271a941a341403184a0b480a3504350a130713021304310b0a87285a87591a454a38073a75384538253a0539172a732)) = box11986_4_gram14_run32 := by decide +kernel

private def box11986_4_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram14_run32.bind (run row11986Orientation.signs 32 0xa983a853a94393429381a34142a032a0a3504350a240a14054304310429781949184927454a342a350a384537453a2534253a05391729271a341403184a054a042a032a0a35043507430713021304310321074baa87591a4))).map Grid.toRows)
private def box11986_4_gram14_run64 : Option (Grid 12) := box11986_4_gram14_run64Rows.map Grid.ofRows
private theorem box11986_4_gram14_run64_eq : (box11986_4_gram14_run32.bind (run row11986Orientation.signs 32 0xa983a853a94393429381a34142a032a0a3504350a240a14054304310429781949184927454a342a350a384537453a2534253a05391729271a341403184a054a042a032a0a35043507430713021304310321074baa87591a4)) = box11986_4_gram14_run64 := by decide +kernel

private def box11986_4_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram14_run64.bind (run row11986Orientation.signs 12 0xa983a853a94393429381a34142a032a0a3504350a240a140))).map Grid.toRows)
private def box11986_4_gram14_run96 : Option (Grid 12) := box11986_4_gram14_run96Rows.map Grid.ofRows
private theorem box11986_4_gram14_run96_eq : (box11986_4_gram14_run64.bind (run row11986Orientation.signs 12 0xa983a853a94393429381a34142a032a0a3504350a240a140)) = box11986_4_gram14_run96 := by decide +kernel

private theorem box11986_4_gram14_run : box11986_4_gram12_right.bind (run row11986Orientation.signs 108 0xa983a853a94393429381a34142a032a0a3504350a240a14054304310429781949184927454a342a350a384537453a2534253a05391729271a341403184a054a042a032a0a35043507430713021304310321074baa87591a4819454a38073a753a253a053917270329271a941a341403184a0b480a3504350a130713021304310b0a87285a87591a454a38073a75384538253a0539172a732a3414031435043103210a253a341403184a054a0a180435021304310321040314350431070538271405154a021303210708581538053405154a0a35021505130) = box11986_4_gram14_run96 :=
  run_from_eq row11986Orientation.signs 32 76 0xa983a853a94393429381a34142a032a0a3504350a240a14054304310429781949184927454a342a350a384537453a2534253a05391729271a341403184a054a042a032a0a35043507430713021304310321074baa87591a4819454a38073a753a253a053917270329271a941a341403184a0b480a3504350a130713021304310b0a87285a87591a454a38073a75384538253a0539172a732a3414031435043103210a253a341403184a054a0a180435021304310321040314350431070538271405154a021303210708581538053405154a0a35021505130 box11986_4_gram14_run0_eq (run_from_eq row11986Orientation.signs 32 44 0xa983a853a94393429381a34142a032a0a3504350a240a14054304310429781949184927454a342a350a384537453a2534253a05391729271a341403184a054a042a032a0a35043507430713021304310321074baa87591a4819454a38073a753a253a053917270329271a941a341403184a0b480a3504350a130713021304310b0a87285a87591a454a38073a75384538253a0539172a732 box11986_4_gram14_run32_eq (run_from_eq row11986Orientation.signs 32 12 0xa983a853a94393429381a34142a032a0a3504350a240a14054304310429781949184927454a342a350a384537453a2534253a05391729271a341403184a054a042a032a0a35043507430713021304310321074baa87591a4 box11986_4_gram14_run64_eq (box11986_4_gram14_run96_eq)))

def box11986_4_gram14 : Tree 12 := .close 108 0xa983a853a94393429381a34142a032a0a3504350a240a14054304310429781949184927454a342a350a384537453a2534253a05391729271a341403184a054a042a032a0a35043507430713021304310321074baa87591a4819454a38073a753a253a053917270329271a941a341403184a0b480a3504350a130713021304310b0a87285a87591a454a38073a75384538253a0539172a732a3414031435043103210a253a341403184a054a0a180435021304310321040314350431070538271405154a021303210708581538053405154a0a35021505130
private theorem box11986_4_gram14_checked : box11986_4_gram14.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box11986_4_gram14_run (by decide +kernel)

def box11986_4_gram12 : Tree 12 := .split 0 0x0 0 5 (61207398607527) box11986_4_gram13 box11986_4_gram14
private theorem box11986_4_gram12_checked : box11986_4_gram12.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box11986_4_gram12_run box11986_4_gram12_left_eq box11986_4_gram12_right_eq box11986_4_gram13_checked box11986_4_gram14_checked

private theorem box11986_4_gram15_run : box11986_4_gram11_right.bind (run row11986Orientation.signs 0 0x0) = box11986_4_gram11_right :=
  run_from_zero row11986Orientation.signs 0 box11986_4_gram11_right

private def box11986_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram11_right 0 0 0 5 (61207398607527) false).map Grid.toRows)
private def box11986_4_gram15_left : Option (Grid 12) := box11986_4_gram15_leftRows.map Grid.ofRows
private theorem box11986_4_gram15_left_eq : splitChild? row11986Orientation.signs box11986_4_gram11_right 0 0 0 5 (61207398607527) false = box11986_4_gram15_left := by decide +kernel

private def box11986_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram11_right 0 0 0 5 (61207398607527) true).map Grid.toRows)
private def box11986_4_gram15_right : Option (Grid 12) := box11986_4_gram15_rightRows.map Grid.ofRows
private theorem box11986_4_gram15_right_eq : splitChild? row11986Orientation.signs box11986_4_gram11_right 0 0 0 5 (61207398607527) true = box11986_4_gram15_right := by decide +kernel

private def box11986_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130))).map Grid.toRows)
private def box11986_4_gram16_run0 : Option (Grid 12) := box11986_4_gram16_run0Rows.map Grid.ofRows
private theorem box11986_4_gram16_run0_eq : (box11986_4_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130)) = box11986_4_gram16_run0 := by decide +kernel

private theorem box11986_4_gram16_run : box11986_4_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130) = box11986_4_gram16_run0 :=
  box11986_4_gram16_run0_eq

def box11986_4_gram16 : Tree 12 := .close 2 0xa0515130
private theorem box11986_4_gram16_checked : box11986_4_gram16.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box11986_4_gram16_run (by decide +kernel)

private def box11986_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram15_right.bind (run row11986Orientation.signs 6 0xa150513050a1a051a1505130))).map Grid.toRows)
private def box11986_4_gram17_run0 : Option (Grid 12) := box11986_4_gram17_run0Rows.map Grid.ofRows
private theorem box11986_4_gram17_run0_eq : (box11986_4_gram15_right.bind (run row11986Orientation.signs 6 0xa150513050a1a051a1505130)) = box11986_4_gram17_run0 := by decide +kernel

private theorem box11986_4_gram17_run : box11986_4_gram15_right.bind (run row11986Orientation.signs 6 0xa150513050a1a051a1505130) = box11986_4_gram17_run0 :=
  box11986_4_gram17_run0_eq

def box11986_4_gram17 : Tree 12 := .close 6 0xa150513050a1a051a1505130
private theorem box11986_4_gram17_checked : box11986_4_gram17.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box11986_4_gram17_run (by decide +kernel)

def box11986_4_gram15 : Tree 12 := .split 0 0x0 0 5 (61207398607527) box11986_4_gram16 box11986_4_gram17
private theorem box11986_4_gram15_checked : box11986_4_gram15.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box11986_4_gram15_run box11986_4_gram15_left_eq box11986_4_gram15_right_eq box11986_4_gram16_checked box11986_4_gram17_checked

def box11986_4_gram11 : Tree 12 := .split 0 0x0 0 10 (130867770392445) box11986_4_gram12 box11986_4_gram15
private theorem box11986_4_gram11_checked : box11986_4_gram11.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box11986_4_gram11_run box11986_4_gram11_left_eq box11986_4_gram11_right_eq box11986_4_gram12_checked box11986_4_gram15_checked

private def box11986_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram10_right.bind (run row11986Orientation.signs 2 0x21707053))).map Grid.toRows)
private def box11986_4_gram18_run0 : Option (Grid 12) := box11986_4_gram18_run0Rows.map Grid.ofRows
private theorem box11986_4_gram18_run0_eq : (box11986_4_gram10_right.bind (run row11986Orientation.signs 2 0x21707053)) = box11986_4_gram18_run0 := by decide +kernel

private theorem box11986_4_gram18_run : box11986_4_gram10_right.bind (run row11986Orientation.signs 2 0x21707053) = box11986_4_gram18_run0 :=
  box11986_4_gram18_run0_eq

private def box11986_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram18_run0 0 0 0 10 (130867770392445) false).map Grid.toRows)
private def box11986_4_gram18_left : Option (Grid 12) := box11986_4_gram18_leftRows.map Grid.ofRows
private theorem box11986_4_gram18_left_eq : splitChild? row11986Orientation.signs box11986_4_gram18_run0 0 0 0 10 (130867770392445) false = box11986_4_gram18_left := by decide +kernel

private def box11986_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram18_run0 0 0 0 10 (130867770392445) true).map Grid.toRows)
private def box11986_4_gram18_right : Option (Grid 12) := box11986_4_gram18_rightRows.map Grid.ofRows
private theorem box11986_4_gram18_right_eq : splitChild? row11986Orientation.signs box11986_4_gram18_run0 0 0 0 10 (130867770392445) true = box11986_4_gram18_right := by decide +kernel

private def box11986_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram18_left.bind (run row11986Orientation.signs 2 0xa375a780))).map Grid.toRows)
private def box11986_4_gram19_run0 : Option (Grid 12) := box11986_4_gram19_run0Rows.map Grid.ofRows
private theorem box11986_4_gram19_run0_eq : (box11986_4_gram18_left.bind (run row11986Orientation.signs 2 0xa375a780)) = box11986_4_gram19_run0 := by decide +kernel

private theorem box11986_4_gram19_run : box11986_4_gram18_left.bind (run row11986Orientation.signs 2 0xa375a780) = box11986_4_gram19_run0 :=
  box11986_4_gram19_run0_eq

private def box11986_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram19_run0 0 0 0 5 (143825263011929) false).map Grid.toRows)
private def box11986_4_gram19_left : Option (Grid 12) := box11986_4_gram19_leftRows.map Grid.ofRows
private theorem box11986_4_gram19_left_eq : splitChild? row11986Orientation.signs box11986_4_gram19_run0 0 0 0 5 (143825263011929) false = box11986_4_gram19_left := by decide +kernel

private def box11986_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram19_run0 0 0 0 5 (143825263011929) true).map Grid.toRows)
private def box11986_4_gram19_right : Option (Grid 12) := box11986_4_gram19_rightRows.map Grid.ofRows
private theorem box11986_4_gram19_right_eq : splitChild? row11986Orientation.signs box11986_4_gram19_run0 0 0 0 5 (143825263011929) true = box11986_4_gram19_right := by decide +kernel

private def box11986_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram19_left.bind (run row11986Orientation.signs 2 0x91729271))).map Grid.toRows)
private def box11986_4_gram20_run0 : Option (Grid 12) := box11986_4_gram20_run0Rows.map Grid.ofRows
private theorem box11986_4_gram20_run0_eq : (box11986_4_gram19_left.bind (run row11986Orientation.signs 2 0x91729271)) = box11986_4_gram20_run0 := by decide +kernel

private theorem box11986_4_gram20_run : box11986_4_gram19_left.bind (run row11986Orientation.signs 2 0x91729271) = box11986_4_gram20_run0 :=
  box11986_4_gram20_run0_eq

private def box11986_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram20_run0 0 0 0 10 (93484124252079) false).map Grid.toRows)
private def box11986_4_gram20_left : Option (Grid 12) := box11986_4_gram20_leftRows.map Grid.ofRows
private theorem box11986_4_gram20_left_eq : splitChild? row11986Orientation.signs box11986_4_gram20_run0 0 0 0 10 (93484124252079) false = box11986_4_gram20_left := by decide +kernel

private def box11986_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram20_run0 0 0 0 10 (93484124252079) true).map Grid.toRows)
private def box11986_4_gram20_right : Option (Grid 12) := box11986_4_gram20_rightRows.map Grid.ofRows
private theorem box11986_4_gram20_right_eq : splitChild? row11986Orientation.signs box11986_4_gram20_run0 0 0 0 10 (93484124252079) true = box11986_4_gram20_right := by decide +kernel

private def box11986_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram20_left.bind (run row11986Orientation.signs 32 0xb2a3b293a253b372b9629271a3213210b3a893a8a2b7219792b6b296b2857285a87591a4a194b5a37183b573a753a25382538153b972b37291729271a9405120a31032102197b29691a4a194819471839172907292719071403143a0b980a9802170431091a4819471839172907292719071a9419031403184a043a0728591a4819482538153917251329271a941403184a043a032a021704310b3a8b0a870a57285a87591a4a753a253825340a1a94182a032a0a250a130a310))).map Grid.toRows)
private def box11986_4_gram21_run0 : Option (Grid 12) := box11986_4_gram21_run0Rows.map Grid.ofRows
private theorem box11986_4_gram21_run0_eq : (box11986_4_gram20_left.bind (run row11986Orientation.signs 32 0xb2a3b293a253b372b9629271a3213210b3a893a8a2b7219792b6b296b2857285a87591a4a194b5a37183b573a753a25382538153b972b37291729271a9405120a31032102197b29691a4a194819471839172907292719071403143a0b980a9802170431091a4819471839172907292719071a9419031403184a043a0728591a4819482538153917251329271a941403184a043a032a021704310b3a8b0a870a57285a87591a4a753a253825340a1a94182a032a0a250a130a310)) = box11986_4_gram21_run0 := by decide +kernel

private def box11986_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram21_run0.bind (run row11986Orientation.signs 32 0xb2a3b293a253b372b9629271a3213210b3a893a8a2b7219792b6b296b2857285a87591a4a194b5a37183b573a753a25382538153b972b37291729271a9405120a31032102197b29691a4a194819471839172907292719071403143a0b980a9802170431091a4819471839172907292719071a9419031403184a0))).map Grid.toRows)
private def box11986_4_gram21_run32 : Option (Grid 12) := box11986_4_gram21_run32Rows.map Grid.ofRows
private theorem box11986_4_gram21_run32_eq : (box11986_4_gram21_run0.bind (run row11986Orientation.signs 32 0xb2a3b293a253b372b9629271a3213210b3a893a8a2b7219792b6b296b2857285a87591a4a194b5a37183b573a753a25382538153b972b37291729271a9405120a31032102197b29691a4a194819471839172907292719071403143a0b980a9802170431091a4819471839172907292719071a9419031403184a0)) = box11986_4_gram21_run32 := by decide +kernel

private def box11986_4_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram21_run32.bind (run row11986Orientation.signs 29 0xb2a3b293a253b372b9629271a3213210b3a893a8a2b7219792b6b296b2857285a87591a4a194b5a37183b573a753a25382538153b972b3729172))).map Grid.toRows)
private def box11986_4_gram21_run64 : Option (Grid 12) := box11986_4_gram21_run64Rows.map Grid.ofRows
private theorem box11986_4_gram21_run64_eq : (box11986_4_gram21_run32.bind (run row11986Orientation.signs 29 0xb2a3b293a253b372b9629271a3213210b3a893a8a2b7219792b6b296b2857285a87591a4a194b5a37183b573a753a25382538153b972b3729172)) = box11986_4_gram21_run64 := by decide +kernel

private theorem box11986_4_gram21_run : box11986_4_gram20_left.bind (run row11986Orientation.signs 93 0xb2a3b293a253b372b9629271a3213210b3a893a8a2b7219792b6b296b2857285a87591a4a194b5a37183b573a753a25382538153b972b37291729271a9405120a31032102197b29691a4a194819471839172907292719071403143a0b980a9802170431091a4819471839172907292719071a9419031403184a043a0728591a4819482538153917251329271a941403184a043a032a021704310b3a8b0a870a57285a87591a4a753a253825340a1a94182a032a0a250a130a310) = box11986_4_gram21_run64 :=
  run_from_eq row11986Orientation.signs 32 61 0xb2a3b293a253b372b9629271a3213210b3a893a8a2b7219792b6b296b2857285a87591a4a194b5a37183b573a753a25382538153b972b37291729271a9405120a31032102197b29691a4a194819471839172907292719071403143a0b980a9802170431091a4819471839172907292719071a9419031403184a043a0728591a4819482538153917251329271a941403184a043a032a021704310b3a8b0a870a57285a87591a4a753a253825340a1a94182a032a0a250a130a310 box11986_4_gram21_run0_eq (run_from_eq row11986Orientation.signs 32 29 0xb2a3b293a253b372b9629271a3213210b3a893a8a2b7219792b6b296b2857285a87591a4a194b5a37183b573a753a25382538153b972b37291729271a9405120a31032102197b29691a4a194819471839172907292719071403143a0b980a9802170431091a4819471839172907292719071a9419031403184a0 box11986_4_gram21_run32_eq (box11986_4_gram21_run64_eq))

def box11986_4_gram21 : Tree 12 := .close 93 0xb2a3b293a253b372b9629271a3213210b3a893a8a2b7219792b6b296b2857285a87591a4a194b5a37183b573a753a25382538153b972b37291729271a9405120a31032102197b29691a4a194819471839172907292719071403143a0b980a9802170431091a4819471839172907292719071a9419031403184a043a0728591a4819482538153917251329271a941403184a043a032a021704310b3a8b0a870a57285a87591a4a753a253825340a1a94182a032a0a250a130a310
private theorem box11986_4_gram21_checked : box11986_4_gram21.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box11986_4_gram21_run (by decide +kernel)

private def box11986_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram20_right.bind (run row11986Orientation.signs 12 0xb0a8a875a75382539071904132a0a31091a440a1a250a130))).map Grid.toRows)
private def box11986_4_gram22_run0 : Option (Grid 12) := box11986_4_gram22_run0Rows.map Grid.ofRows
private theorem box11986_4_gram22_run0_eq : (box11986_4_gram20_right.bind (run row11986Orientation.signs 12 0xb0a8a875a75382539071904132a0a31091a440a1a250a130)) = box11986_4_gram22_run0 := by decide +kernel

private theorem box11986_4_gram22_run : box11986_4_gram20_right.bind (run row11986Orientation.signs 12 0xb0a8a875a75382539071904132a0a31091a440a1a250a130) = box11986_4_gram22_run0 :=
  box11986_4_gram22_run0_eq

private def box11986_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram22_run0 0 0 0 5 (124167560149536) false).map Grid.toRows)
private def box11986_4_gram22_left : Option (Grid 12) := box11986_4_gram22_leftRows.map Grid.ofRows
private theorem box11986_4_gram22_left_eq : splitChild? row11986Orientation.signs box11986_4_gram22_run0 0 0 0 5 (124167560149536) false = box11986_4_gram22_left := by decide +kernel

private def box11986_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram22_run0 0 0 0 5 (124167560149536) true).map Grid.toRows)
private def box11986_4_gram22_right : Option (Grid 12) := box11986_4_gram22_rightRows.map Grid.ofRows
private theorem box11986_4_gram22_right_eq : splitChild? row11986Orientation.signs box11986_4_gram22_run0 0 0 0 5 (124167560149536) true = box11986_4_gram22_right := by decide +kernel

private def box11986_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram22_left.bind (run row11986Orientation.signs 32 0x219792b69174b271b980b8702170713074ba7285b1a48253705390729052927190719580b48084503250b0a882a5708591a480534051a94154a032a051a0a350a15021505130))).map Grid.toRows)
private def box11986_4_gram23_run0 : Option (Grid 12) := box11986_4_gram23_run0Rows.map Grid.ofRows
private theorem box11986_4_gram23_run0_eq : (box11986_4_gram22_left.bind (run row11986Orientation.signs 32 0x219792b69174b271b980b8702170713074ba7285b1a48253705390729052927190719580b48084503250b0a882a5708591a480534051a94154a032a051a0a350a15021505130)) = box11986_4_gram23_run0 := by decide +kernel

private def box11986_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram23_run0.bind (run row11986Orientation.signs 3 0x219792b69174))).map Grid.toRows)
private def box11986_4_gram23_run32 : Option (Grid 12) := box11986_4_gram23_run32Rows.map Grid.ofRows
private theorem box11986_4_gram23_run32_eq : (box11986_4_gram23_run0.bind (run row11986Orientation.signs 3 0x219792b69174)) = box11986_4_gram23_run32 := by decide +kernel

private theorem box11986_4_gram23_run : box11986_4_gram22_left.bind (run row11986Orientation.signs 35 0x219792b69174b271b980b8702170713074ba7285b1a48253705390729052927190719580b48084503250b0a882a5708591a480534051a94154a032a051a0a350a15021505130) = box11986_4_gram23_run32 :=
  run_from_eq row11986Orientation.signs 32 3 0x219792b69174b271b980b8702170713074ba7285b1a48253705390729052927190719580b48084503250b0a882a5708591a480534051a94154a032a051a0a350a15021505130 box11986_4_gram23_run0_eq (box11986_4_gram23_run32_eq)

def box11986_4_gram23 : Tree 12 := .close 35 0x219792b69174b271b980b8702170713074ba7285b1a48253705390729052927190719580b48084503250b0a882a5708591a480534051a94154a032a051a0a350a15021505130
private theorem box11986_4_gram23_checked : box11986_4_gram23.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box11986_4_gram23_run (by decide +kernel)

private def box11986_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram22_right.bind (run row11986Orientation.signs 32 0x72baa2b7b29672a572858253a7b2b96232a082baa2b792b6b296b970b270b0729072b29692719071b980728591729072905292719071217082a570539172a25021505130))).map Grid.toRows)
private def box11986_4_gram24_run0 : Option (Grid 12) := box11986_4_gram24_run0Rows.map Grid.ofRows
private theorem box11986_4_gram24_run0_eq : (box11986_4_gram22_right.bind (run row11986Orientation.signs 32 0x72baa2b7b29672a572858253a7b2b96232a082baa2b792b6b296b970b270b0729072b29692719071b980728591729072905292719071217082a570539172a25021505130)) = box11986_4_gram24_run0 := by decide +kernel

private def box11986_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram24_run0.bind (run row11986Orientation.signs 2 0x72baa2b7))).map Grid.toRows)
private def box11986_4_gram24_run32 : Option (Grid 12) := box11986_4_gram24_run32Rows.map Grid.ofRows
private theorem box11986_4_gram24_run32_eq : (box11986_4_gram24_run0.bind (run row11986Orientation.signs 2 0x72baa2b7)) = box11986_4_gram24_run32 := by decide +kernel

private theorem box11986_4_gram24_run : box11986_4_gram22_right.bind (run row11986Orientation.signs 34 0x72baa2b7b29672a572858253a7b2b96232a082baa2b792b6b296b970b270b0729072b29692719071b980728591729072905292719071217082a570539172a25021505130) = box11986_4_gram24_run32 :=
  run_from_eq row11986Orientation.signs 32 2 0x72baa2b7b29672a572858253a7b2b96232a082baa2b792b6b296b970b270b0729072b29692719071b980728591729072905292719071217082a570539172a25021505130 box11986_4_gram24_run0_eq (box11986_4_gram24_run32_eq)

def box11986_4_gram24 : Tree 12 := .close 34 0x72baa2b7b29672a572858253a7b2b96232a082baa2b792b6b296b970b270b0729072b29692719071b980728591729072905292719071217082a570539172a25021505130
private theorem box11986_4_gram24_checked : box11986_4_gram24.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box11986_4_gram24_run (by decide +kernel)

def box11986_4_gram22 : Tree 12 := .split 12 0xb0a8a875a75382539071904132a0a31091a440a1a250a130 0 5 (124167560149536) box11986_4_gram23 box11986_4_gram24
private theorem box11986_4_gram22_checked : box11986_4_gram22.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box11986_4_gram22_run box11986_4_gram22_left_eq box11986_4_gram22_right_eq box11986_4_gram23_checked box11986_4_gram24_checked

def box11986_4_gram20 : Tree 12 := .split 2 0x91729271 0 10 (93484124252079) box11986_4_gram21 box11986_4_gram22
private theorem box11986_4_gram20_checked : box11986_4_gram20.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box11986_4_gram20_run box11986_4_gram20_left_eq box11986_4_gram20_right_eq box11986_4_gram21_checked box11986_4_gram22_checked

private def box11986_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram19_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_4_gram25_run0 : Option (Grid 12) := box11986_4_gram25_run0Rows.map Grid.ofRows
private theorem box11986_4_gram25_run0_eq : (box11986_4_gram19_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_4_gram25_run0 := by decide +kernel

private theorem box11986_4_gram25_run : box11986_4_gram19_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_4_gram25_run0 :=
  box11986_4_gram25_run0_eq

def box11986_4_gram25 : Tree 12 := .close 1 0x5130
private theorem box11986_4_gram25_checked : box11986_4_gram25.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box11986_4_gram25_run (by decide +kernel)

def box11986_4_gram19 : Tree 12 := .split 2 0xa375a780 0 5 (143825263011929) box11986_4_gram20 box11986_4_gram25
private theorem box11986_4_gram19_checked : box11986_4_gram19.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box11986_4_gram19_run box11986_4_gram19_left_eq box11986_4_gram19_right_eq box11986_4_gram20_checked box11986_4_gram25_checked

private theorem box11986_4_gram26_run : box11986_4_gram18_right.bind (run row11986Orientation.signs 0 0x0) = box11986_4_gram18_right :=
  run_from_zero row11986Orientation.signs 0 box11986_4_gram18_right

private def box11986_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram18_right 0 0 0 5 (143825263011929) false).map Grid.toRows)
private def box11986_4_gram26_left : Option (Grid 12) := box11986_4_gram26_leftRows.map Grid.ofRows
private theorem box11986_4_gram26_left_eq : splitChild? row11986Orientation.signs box11986_4_gram18_right 0 0 0 5 (143825263011929) false = box11986_4_gram26_left := by decide +kernel

private def box11986_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram18_right 0 0 0 5 (143825263011929) true).map Grid.toRows)
private def box11986_4_gram26_right : Option (Grid 12) := box11986_4_gram26_rightRows.map Grid.ofRows
private theorem box11986_4_gram26_right_eq : splitChild? row11986Orientation.signs box11986_4_gram18_right 0 0 0 5 (143825263011929) true = box11986_4_gram26_right := by decide +kernel

private theorem box11986_4_gram27_run : box11986_4_gram26_left.bind (run row11986Orientation.signs 0 0x0) = box11986_4_gram26_left :=
  run_from_zero row11986Orientation.signs 0 box11986_4_gram26_left

private def box11986_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram26_left 0 0 0 10 (168251416532811) false).map Grid.toRows)
private def box11986_4_gram27_left : Option (Grid 12) := box11986_4_gram27_leftRows.map Grid.ofRows
private theorem box11986_4_gram27_left_eq : splitChild? row11986Orientation.signs box11986_4_gram26_left 0 0 0 10 (168251416532811) false = box11986_4_gram27_left := by decide +kernel

private def box11986_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram26_left 0 0 0 10 (168251416532811) true).map Grid.toRows)
private def box11986_4_gram27_right : Option (Grid 12) := box11986_4_gram27_rightRows.map Grid.ofRows
private theorem box11986_4_gram27_right_eq : splitChild? row11986Orientation.signs box11986_4_gram26_left 0 0 0 10 (168251416532811) true = box11986_4_gram27_right := by decide +kernel

private def box11986_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram27_left.bind (run row11986Orientation.signs 6 0x90414031431040a554a0a310))).map Grid.toRows)
private def box11986_4_gram28_run0 : Option (Grid 12) := box11986_4_gram28_run0Rows.map Grid.ofRows
private theorem box11986_4_gram28_run0_eq : (box11986_4_gram27_left.bind (run row11986Orientation.signs 6 0x90414031431040a554a0a310)) = box11986_4_gram28_run0 := by decide +kernel

private theorem box11986_4_gram28_run : box11986_4_gram27_left.bind (run row11986Orientation.signs 6 0x90414031431040a554a0a310) = box11986_4_gram28_run0 :=
  box11986_4_gram28_run0_eq

private def box11986_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram28_run0 0 0 0 5 (124167560149536) false).map Grid.toRows)
private def box11986_4_gram28_left : Option (Grid 12) := box11986_4_gram28_leftRows.map Grid.ofRows
private theorem box11986_4_gram28_left_eq : splitChild? row11986Orientation.signs box11986_4_gram28_run0 0 0 0 5 (124167560149536) false = box11986_4_gram28_left := by decide +kernel

private def box11986_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram28_run0 0 0 0 5 (124167560149536) true).map Grid.toRows)
private def box11986_4_gram28_right : Option (Grid 12) := box11986_4_gram28_rightRows.map Grid.ofRows
private theorem box11986_4_gram28_right_eq : splitChild? row11986Orientation.signs box11986_4_gram28_run0 0 0 0 5 (124167560149536) true = box11986_4_gram28_right := by decide +kernel

private def box11986_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram28_left.bind (run row11986Orientation.signs 4 0xa05151a0a1505130))).map Grid.toRows)
private def box11986_4_gram29_run0 : Option (Grid 12) := box11986_4_gram29_run0Rows.map Grid.ofRows
private theorem box11986_4_gram29_run0_eq : (box11986_4_gram28_left.bind (run row11986Orientation.signs 4 0xa05151a0a1505130)) = box11986_4_gram29_run0 := by decide +kernel

private theorem box11986_4_gram29_run : box11986_4_gram28_left.bind (run row11986Orientation.signs 4 0xa05151a0a1505130) = box11986_4_gram29_run0 :=
  box11986_4_gram29_run0_eq

def box11986_4_gram29 : Tree 12 := .close 4 0xa05151a0a1505130
private theorem box11986_4_gram29_checked : box11986_4_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box11986_4_gram29_run (by decide +kernel)

private def box11986_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram28_right.bind (run row11986Orientation.signs 32 0x40a554a34031431040a554a34031431040a554a34031431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a57053403154a0a250a15051204310))).map Grid.toRows)
private def box11986_4_gram30_run0 : Option (Grid 12) := box11986_4_gram30_run0Rows.map Grid.ofRows
private theorem box11986_4_gram30_run0_eq : (box11986_4_gram28_right.bind (run row11986Orientation.signs 32 0x40a554a34031431040a554a34031431040a554a34031431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a57053403154a0a250a15051204310)) = box11986_4_gram30_run0 := by decide +kernel

private def box11986_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram30_run0.bind (run row11986Orientation.signs 4 0x40a554a340314310))).map Grid.toRows)
private def box11986_4_gram30_run32 : Option (Grid 12) := box11986_4_gram30_run32Rows.map Grid.ofRows
private theorem box11986_4_gram30_run32_eq : (box11986_4_gram30_run0.bind (run row11986Orientation.signs 4 0x40a554a340314310)) = box11986_4_gram30_run32 := by decide +kernel

private theorem box11986_4_gram30_run : box11986_4_gram28_right.bind (run row11986Orientation.signs 36 0x40a554a34031431040a554a34031431040a554a34031431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a57053403154a0a250a15051204310) = box11986_4_gram30_run32 :=
  run_from_eq row11986Orientation.signs 32 4 0x40a554a34031431040a554a34031431040a554a34031431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a57053403154a0a250a15051204310 box11986_4_gram30_run0_eq (box11986_4_gram30_run32_eq)

private def box11986_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram30_run32 0 0 0 10 (149559593462628) false).map Grid.toRows)
private def box11986_4_gram30_left : Option (Grid 12) := box11986_4_gram30_leftRows.map Grid.ofRows
private theorem box11986_4_gram30_left_eq : splitChild? row11986Orientation.signs box11986_4_gram30_run32 0 0 0 10 (149559593462628) false = box11986_4_gram30_left := by decide +kernel

private def box11986_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_4_gram30_run32 0 0 0 10 (149559593462628) true).map Grid.toRows)
private def box11986_4_gram30_right : Option (Grid 12) := box11986_4_gram30_rightRows.map Grid.ofRows
private theorem box11986_4_gram30_right_eq : splitChild? row11986Orientation.signs box11986_4_gram30_run32 0 0 0 10 (149559593462628) true = box11986_4_gram30_right := by decide +kernel

private def box11986_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram30_left.bind (run row11986Orientation.signs 32 0x21b7b2967285b1947183825381539172b962b271927182b021a0b970b4703210b0a8a2b7b2967285a875b1a4a194819491745174907454a3a7537453917290729271407182b054a021a0b970b470a310431084ba74bab0a840a5a875a19454a3a753745382539172b0729072749192719071407154a021a07490b480a3104310321084ba74bab29640a5a19454a384534071435151a021a0b480b97074baa7538453917290729271907143514031b480b0a840a5a875a37591a4a19454a37483a7538453917292714351403184a054a051a021a0a780a250a130a3104310))).map Grid.toRows)
private def box11986_4_gram31_run0 : Option (Grid 12) := box11986_4_gram31_run0Rows.map Grid.ofRows
private theorem box11986_4_gram31_run0_eq : (box11986_4_gram30_left.bind (run row11986Orientation.signs 32 0x21b7b2967285b1947183825381539172b962b271927182b021a0b970b4703210b0a8a2b7b2967285a875b1a4a194819491745174907454a3a7537453917290729271407182b054a021a0b970b470a310431084ba74bab0a840a5a875a19454a3a753745382539172b0729072749192719071407154a021a07490b480a3104310321084ba74bab29640a5a19454a384534071435151a021a0b480b97074baa7538453917290729271907143514031b480b0a840a5a875a37591a4a19454a37483a7538453917292714351403184a054a051a021a0a780a250a130a3104310)) = box11986_4_gram31_run0 := by decide +kernel

private def box11986_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram31_run0.bind (run row11986Orientation.signs 32 0x21b7b2967285b1947183825381539172b962b271927182b021a0b970b4703210b0a8a2b7b2967285a875b1a4a194819491745174907454a3a7537453917290729271407182b054a021a0b970b470a310431084ba74bab0a840a5a875a19454a3a753745382539172b0729072749192719071407154a021a07490b480a3104310321084ba74bab29640a5a19454a384534071435151a021a0b480b97074ba))).map Grid.toRows)
private def box11986_4_gram31_run32 : Option (Grid 12) := box11986_4_gram31_run32Rows.map Grid.ofRows
private theorem box11986_4_gram31_run32_eq : (box11986_4_gram31_run0.bind (run row11986Orientation.signs 32 0x21b7b2967285b1947183825381539172b962b271927182b021a0b970b4703210b0a8a2b7b2967285a875b1a4a194819491745174907454a3a7537453917290729271407182b054a021a0b970b470a310431084ba74bab0a840a5a875a19454a3a753745382539172b0729072749192719071407154a021a07490b480a3104310321084ba74bab29640a5a19454a384534071435151a021a0b480b97074ba)) = box11986_4_gram31_run32 := by decide +kernel

private def box11986_4_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram31_run32.bind (run row11986Orientation.signs 32 0x21b7b2967285b1947183825381539172b962b271927182b021a0b970b4703210b0a8a2b7b2967285a875b1a4a194819491745174907454a3a7537453917290729271407182b054a021a0b970b470a310431084ba74bab0a840a5a875a194))).map Grid.toRows)
private def box11986_4_gram31_run64 : Option (Grid 12) := box11986_4_gram31_run64Rows.map Grid.ofRows
private theorem box11986_4_gram31_run64_eq : (box11986_4_gram31_run32.bind (run row11986Orientation.signs 32 0x21b7b2967285b1947183825381539172b962b271927182b021a0b970b4703210b0a8a2b7b2967285a875b1a4a194819491745174907454a3a7537453917290729271407182b054a021a0b970b470a310431084ba74bab0a840a5a875a194)) = box11986_4_gram31_run64 := by decide +kernel

private def box11986_4_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram31_run64.bind (run row11986Orientation.signs 15 0x21b7b2967285b1947183825381539172b962b271927182b021a0b970b470))).map Grid.toRows)
private def box11986_4_gram31_run96 : Option (Grid 12) := box11986_4_gram31_run96Rows.map Grid.ofRows
private theorem box11986_4_gram31_run96_eq : (box11986_4_gram31_run64.bind (run row11986Orientation.signs 15 0x21b7b2967285b1947183825381539172b962b271927182b021a0b970b470)) = box11986_4_gram31_run96 := by decide +kernel

private theorem box11986_4_gram31_run : box11986_4_gram30_left.bind (run row11986Orientation.signs 111 0x21b7b2967285b1947183825381539172b962b271927182b021a0b970b4703210b0a8a2b7b2967285a875b1a4a194819491745174907454a3a7537453917290729271407182b054a021a0b970b470a310431084ba74bab0a840a5a875a19454a3a753745382539172b0729072749192719071407154a021a07490b480a3104310321084ba74bab29640a5a19454a384534071435151a021a0b480b97074baa7538453917290729271907143514031b480b0a840a5a875a37591a4a19454a37483a7538453917292714351403184a054a051a021a0a780a250a130a3104310) = box11986_4_gram31_run96 :=
  run_from_eq row11986Orientation.signs 32 79 0x21b7b2967285b1947183825381539172b962b271927182b021a0b970b4703210b0a8a2b7b2967285a875b1a4a194819491745174907454a3a7537453917290729271407182b054a021a0b970b470a310431084ba74bab0a840a5a875a19454a3a753745382539172b0729072749192719071407154a021a07490b480a3104310321084ba74bab29640a5a19454a384534071435151a021a0b480b97074baa7538453917290729271907143514031b480b0a840a5a875a37591a4a19454a37483a7538453917292714351403184a054a051a021a0a780a250a130a3104310 box11986_4_gram31_run0_eq (run_from_eq row11986Orientation.signs 32 47 0x21b7b2967285b1947183825381539172b962b271927182b021a0b970b4703210b0a8a2b7b2967285a875b1a4a194819491745174907454a3a7537453917290729271407182b054a021a0b970b470a310431084ba74bab0a840a5a875a19454a3a753745382539172b0729072749192719071407154a021a07490b480a3104310321084ba74bab29640a5a19454a384534071435151a021a0b480b97074ba box11986_4_gram31_run32_eq (run_from_eq row11986Orientation.signs 32 15 0x21b7b2967285b1947183825381539172b962b271927182b021a0b970b4703210b0a8a2b7b2967285a875b1a4a194819491745174907454a3a7537453917290729271407182b054a021a0b970b470a310431084ba74bab0a840a5a875a194 box11986_4_gram31_run64_eq (box11986_4_gram31_run96_eq)))

def box11986_4_gram31 : Tree 12 := .close 111 0x21b7b2967285b1947183825381539172b962b271927182b021a0b970b4703210b0a8a2b7b2967285a875b1a4a194819491745174907454a3a7537453917290729271407182b054a021a0b970b470a310431084ba74bab0a840a5a875a19454a3a753745382539172b0729072749192719071407154a021a07490b480a3104310321084ba74bab29640a5a19454a384534071435151a021a0b480b97074baa7538453917290729271907143514031b480b0a840a5a875a37591a4a19454a37483a7538453917292714351403184a054a051a021a0a780a250a130a3104310
private theorem box11986_4_gram31_checked : box11986_4_gram31.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box11986_4_gram31_run (by decide +kernel)

private def box11986_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram30_right.bind (run row11986Orientation.signs 32 0x42b74297b2967453b962b2719271427154a021a0b970a1404310421074bab0a8b29640a5a875b1a491749074a15454a3a75374539172907292714071704151a021a0b970b470a310431074bab0a840a5a87591a4a15454a3a75374539071403151a0b480b870a1207410a3104310b0a840a5a875a375a15454a37483a7538453917292714351403154a051a021a0a780a250a120a3104310))).map Grid.toRows)
private def box11986_4_gram32_run0 : Option (Grid 12) := box11986_4_gram32_run0Rows.map Grid.ofRows
private theorem box11986_4_gram32_run0_eq : (box11986_4_gram30_right.bind (run row11986Orientation.signs 32 0x42b74297b2967453b962b2719271427154a021a0b970a1404310421074bab0a8b29640a5a875b1a491749074a15454a3a75374539172907292714071704151a021a0b970b470a310431074bab0a840a5a87591a4a15454a3a75374539071403151a0b480b870a1207410a3104310b0a840a5a875a375a15454a37483a7538453917292714351403154a051a021a0a780a250a120a3104310)) = box11986_4_gram32_run0 := by decide +kernel

private def box11986_4_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram32_run0.bind (run row11986Orientation.signs 32 0x42b74297b2967453b962b2719271427154a021a0b970a1404310421074bab0a8b29640a5a875b1a491749074a15454a3a75374539172907292714071704151a021a0b970b470a310431074bab0a840a5a87591a4a15454a3))).map Grid.toRows)
private def box11986_4_gram32_run32 : Option (Grid 12) := box11986_4_gram32_run32Rows.map Grid.ofRows
private theorem box11986_4_gram32_run32_eq : (box11986_4_gram32_run0.bind (run row11986Orientation.signs 32 0x42b74297b2967453b962b2719271427154a021a0b970a1404310421074bab0a8b29640a5a875b1a491749074a15454a3a75374539172907292714071704151a021a0b970b470a310431074bab0a840a5a87591a4a15454a3)) = box11986_4_gram32_run32 := by decide +kernel

private def box11986_4_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram32_run32.bind (run row11986Orientation.signs 12 0x42b74297b2967453b962b2719271427154a021a0b970a140))).map Grid.toRows)
private def box11986_4_gram32_run64 : Option (Grid 12) := box11986_4_gram32_run64Rows.map Grid.ofRows
private theorem box11986_4_gram32_run64_eq : (box11986_4_gram32_run32.bind (run row11986Orientation.signs 12 0x42b74297b2967453b962b2719271427154a021a0b970a140)) = box11986_4_gram32_run64 := by decide +kernel

private theorem box11986_4_gram32_run : box11986_4_gram30_right.bind (run row11986Orientation.signs 76 0x42b74297b2967453b962b2719271427154a021a0b970a1404310421074bab0a8b29640a5a875b1a491749074a15454a3a75374539172907292714071704151a021a0b970b470a310431074bab0a840a5a87591a4a15454a3a75374539071403151a0b480b870a1207410a3104310b0a840a5a875a375a15454a37483a7538453917292714351403154a051a021a0a780a250a120a3104310) = box11986_4_gram32_run64 :=
  run_from_eq row11986Orientation.signs 32 44 0x42b74297b2967453b962b2719271427154a021a0b970a1404310421074bab0a8b29640a5a875b1a491749074a15454a3a75374539172907292714071704151a021a0b970b470a310431074bab0a840a5a87591a4a15454a3a75374539071403151a0b480b870a1207410a3104310b0a840a5a875a375a15454a37483a7538453917292714351403154a051a021a0a780a250a120a3104310 box11986_4_gram32_run0_eq (run_from_eq row11986Orientation.signs 32 12 0x42b74297b2967453b962b2719271427154a021a0b970a1404310421074bab0a8b29640a5a875b1a491749074a15454a3a75374539172907292714071704151a021a0b970b470a310431074bab0a840a5a87591a4a15454a3 box11986_4_gram32_run32_eq (box11986_4_gram32_run64_eq))

def box11986_4_gram32 : Tree 12 := .close 76 0x42b74297b2967453b962b2719271427154a021a0b970a1404310421074bab0a8b29640a5a875b1a491749074a15454a3a75374539172907292714071704151a021a0b970b470a310431074bab0a840a5a87591a4a15454a3a75374539071403151a0b480b870a1207410a3104310b0a840a5a875a375a15454a37483a7538453917292714351403154a051a021a0a780a250a120a3104310
private theorem box11986_4_gram32_checked : box11986_4_gram32.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box11986_4_gram32_run (by decide +kernel)

def box11986_4_gram30 : Tree 12 := .split 36 0x40a554a34031431040a554a34031431040a554a34031431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a57053403154a0a250a15051204310 0 10 (149559593462628) box11986_4_gram31 box11986_4_gram32
private theorem box11986_4_gram30_checked : box11986_4_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box11986_4_gram30_run box11986_4_gram30_left_eq box11986_4_gram30_right_eq box11986_4_gram31_checked box11986_4_gram32_checked

def box11986_4_gram28 : Tree 12 := .split 6 0x90414031431040a554a0a310 0 5 (124167560149536) box11986_4_gram29 box11986_4_gram30
private theorem box11986_4_gram28_checked : box11986_4_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box11986_4_gram28_run box11986_4_gram28_left_eq box11986_4_gram28_right_eq box11986_4_gram29_checked box11986_4_gram30_checked

private def box11986_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram27_right.bind (run row11986Orientation.signs 32 0x704174b0b0a840a5b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba40a554a3548384534031b480431084ba40a5548384534031b480431084ba40a54031b480431054ba40a584534031b480431084ba54ba84534031b48043108453403143104031a3104310b0a840a5a150))).map Grid.toRows)
private def box11986_4_gram33_run0 : Option (Grid 12) := box11986_4_gram33_run0Rows.map Grid.ofRows
private theorem box11986_4_gram33_run0_eq : (box11986_4_gram27_right.bind (run row11986Orientation.signs 32 0x704174b0b0a840a5b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba40a554a3548384534031b480431084ba40a5548384534031b480431084ba40a54031b480431054ba40a584534031b480431084ba54ba84534031b48043108453403143104031a3104310b0a840a5a150)) = box11986_4_gram33_run0 := by decide +kernel

private def box11986_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram33_run0.bind (run row11986Orientation.signs 32 0x704174b0b0a840a5b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba40a554a3548384534031b480431084ba))).map Grid.toRows)
private def box11986_4_gram33_run32 : Option (Grid 12) := box11986_4_gram33_run32Rows.map Grid.ofRows
private theorem box11986_4_gram33_run32_eq : (box11986_4_gram33_run0.bind (run row11986Orientation.signs 32 0x704174b0b0a840a5b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba40a554a3548384534031b480431084ba)) = box11986_4_gram33_run32 := by decide +kernel

private def box11986_4_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram33_run32.bind (run row11986Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11986_4_gram33_run64 : Option (Grid 12) := box11986_4_gram33_run64Rows.map Grid.ofRows
private theorem box11986_4_gram33_run64_eq : (box11986_4_gram33_run32.bind (run row11986Orientation.signs 1 0x7041)) = box11986_4_gram33_run64 := by decide +kernel

private theorem box11986_4_gram33_run : box11986_4_gram27_right.bind (run row11986Orientation.signs 65 0x704174b0b0a840a5b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba40a554a3548384534031b480431084ba40a5548384534031b480431084ba40a54031b480431054ba40a584534031b480431084ba54ba84534031b48043108453403143104031a3104310b0a840a5a150) = box11986_4_gram33_run64 :=
  run_from_eq row11986Orientation.signs 32 33 0x704174b0b0a840a5b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba40a554a3548384534031b480431084ba40a5548384534031b480431084ba40a54031b480431054ba40a584534031b480431084ba54ba84534031b48043108453403143104031a3104310b0a840a5a150 box11986_4_gram33_run0_eq (run_from_eq row11986Orientation.signs 32 1 0x704174b0b0a840a5b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba40a554a3548384534031b480431084ba box11986_4_gram33_run32_eq (box11986_4_gram33_run64_eq))

def box11986_4_gram33 : Tree 12 := .close 65 0x704174b0b0a840a5b084748354837083845380434031b480431040a554834031431084ba40a5548384534031b480431084ba40a554a3548384534031b480431084ba40a5548384534031b480431084ba40a54031b480431054ba40a584534031b480431084ba54ba84534031b48043108453403143104031a3104310b0a840a5a150
private theorem box11986_4_gram33_checked : box11986_4_gram33.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box11986_4_gram33_run (by decide +kernel)

def box11986_4_gram27 : Tree 12 := .split 0 0x0 0 10 (168251416532811) box11986_4_gram28 box11986_4_gram33
private theorem box11986_4_gram27_checked : box11986_4_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box11986_4_gram27_run box11986_4_gram27_left_eq box11986_4_gram27_right_eq box11986_4_gram28_checked box11986_4_gram33_checked

private def box11986_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_4_gram26_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_4_gram34_run0 : Option (Grid 12) := box11986_4_gram34_run0Rows.map Grid.ofRows
private theorem box11986_4_gram34_run0_eq : (box11986_4_gram26_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_4_gram34_run0 := by decide +kernel

private theorem box11986_4_gram34_run : box11986_4_gram26_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_4_gram34_run0 :=
  box11986_4_gram34_run0_eq

def box11986_4_gram34 : Tree 12 := .close 1 0x5130
private theorem box11986_4_gram34_checked : box11986_4_gram34.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box11986_4_gram34_run (by decide +kernel)

def box11986_4_gram26 : Tree 12 := .split 0 0x0 0 5 (143825263011929) box11986_4_gram27 box11986_4_gram34
private theorem box11986_4_gram26_checked : box11986_4_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box11986_4_gram26_run box11986_4_gram26_left_eq box11986_4_gram26_right_eq box11986_4_gram27_checked box11986_4_gram34_checked

def box11986_4_gram18 : Tree 12 := .split 2 0x21707053 0 10 (130867770392445) box11986_4_gram19 box11986_4_gram26
private theorem box11986_4_gram18_checked : box11986_4_gram18.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box11986_4_gram18_run box11986_4_gram18_left_eq box11986_4_gram18_right_eq box11986_4_gram19_checked box11986_4_gram26_checked

def box11986_4_gram10 : Tree 12 := .split 0 0x0 0 5 (104509857287144) box11986_4_gram11 box11986_4_gram18
theorem box11986_4_gram10_checked : box11986_4_gram10.checkToFrom row11986Orientation.signs (fun _ => false) box11986_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_4_gram10_run box11986_4_gram10_left_eq box11986_4_gram10_right_eq box11986_4_gram11_checked box11986_4_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
