module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box13218_1_start : Option (Grid 12) := box13218_1_startRows.map Grid.ofRows
private theorem box13218_1_start_eq : (some (angleStart row13218Pattern row13218Cuts (204157319045446, 204526754952379))) = box13218_1_start := by decide +kernel

private def box13218_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_start.bind (run row13218Orientation.signs 5 0xb652213064a8b2956592))).map Grid.toRows)
private def box13218_1_gram0_run0 : Option (Grid 12) := box13218_1_gram0_run0Rows.map Grid.ofRows
private theorem box13218_1_gram0_run0_eq : (box13218_1_start.bind (run row13218Orientation.signs 5 0xb652213064a8b2956592)) = box13218_1_gram0_run0 := by decide +kernel

private theorem box13218_1_gram0_run : box13218_1_start.bind (run row13218Orientation.signs 5 0xb652213064a8b2956592) = box13218_1_gram0_run0 :=
  box13218_1_gram0_run0_eq

private def box13218_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram0_run0 0 0 1 8 (112005162850217) false).map Grid.toRows)
private def box13218_1_gram0_left : Option (Grid 12) := box13218_1_gram0_leftRows.map Grid.ofRows
private theorem box13218_1_gram0_left_eq : splitChild? row13218Orientation.signs box13218_1_gram0_run0 0 0 1 8 (112005162850217) false = box13218_1_gram0_left := by decide +kernel

private def box13218_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram0_run0 0 0 1 8 (112005162850217) true).map Grid.toRows)
private def box13218_1_gram0_right : Option (Grid 12) := box13218_1_gram0_rightRows.map Grid.ofRows
private theorem box13218_1_gram0_right_eq : splitChild? row13218Orientation.signs box13218_1_gram0_run0 0 0 1 8 (112005162850217) true = box13218_1_gram0_right := by decide +kernel

private def box13218_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram0_left.bind (run row13218Orientation.signs 4 0x32607683618387a1))).map Grid.toRows)
private def box13218_1_gram1_run0 : Option (Grid 12) := box13218_1_gram1_run0Rows.map Grid.ofRows
private theorem box13218_1_gram1_run0_eq : (box13218_1_gram0_left.bind (run row13218Orientation.signs 4 0x32607683618387a1)) = box13218_1_gram1_run0 := by decide +kernel

private theorem box13218_1_gram1_run : box13218_1_gram0_left.bind (run row13218Orientation.signs 4 0x32607683618387a1) = box13218_1_gram1_run0 :=
  box13218_1_gram1_run0_eq

private def box13218_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram1_run0 0 0 1 9 (141354599073165) false).map Grid.toRows)
private def box13218_1_gram1_left : Option (Grid 12) := box13218_1_gram1_leftRows.map Grid.ofRows
private theorem box13218_1_gram1_left_eq : splitChild? row13218Orientation.signs box13218_1_gram1_run0 0 0 1 9 (141354599073165) false = box13218_1_gram1_left := by decide +kernel

private def box13218_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram1_run0 0 0 1 9 (141354599073165) true).map Grid.toRows)
private def box13218_1_gram1_right : Option (Grid 12) := box13218_1_gram1_rightRows.map Grid.ofRows
private theorem box13218_1_gram1_right_eq : splitChild? row13218Orientation.signs box13218_1_gram1_run0 0 0 1 9 (141354599073165) true = box13218_1_gram1_right := by decide +kernel

private def box13218_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram1_left.bind (run row13218Orientation.signs 4 0x312021b9b1922130))).map Grid.toRows)
private def box13218_1_gram2_run0 : Option (Grid 12) := box13218_1_gram2_run0Rows.map Grid.ofRows
private theorem box13218_1_gram2_run0_eq : (box13218_1_gram1_left.bind (run row13218Orientation.signs 4 0x312021b9b1922130)) = box13218_1_gram2_run0 := by decide +kernel

private theorem box13218_1_gram2_run : box13218_1_gram1_left.bind (run row13218Orientation.signs 4 0x312021b9b1922130) = box13218_1_gram2_run0 :=
  box13218_1_gram2_run0_eq

def box13218_1_gram2 : Tree 12 := .close 4 0x312021b9b1922130
private theorem box13218_1_gram2_checked : box13218_1_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_1_gram2_run (by decide +kernel)

private def box13218_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram1_right.bind (run row13218Orientation.signs 13 0x213032607263603276a160313260613090316031613060329381))).map Grid.toRows)
private def box13218_1_gram3_run0 : Option (Grid 12) := box13218_1_gram3_run0Rows.map Grid.ofRows
private theorem box13218_1_gram3_run0_eq : (box13218_1_gram1_right.bind (run row13218Orientation.signs 13 0x213032607263603276a160313260613090316031613060329381)) = box13218_1_gram3_run0 := by decide +kernel

private theorem box13218_1_gram3_run : box13218_1_gram1_right.bind (run row13218Orientation.signs 13 0x213032607263603276a160313260613090316031613060329381) = box13218_1_gram3_run0 :=
  box13218_1_gram3_run0_eq

private def box13218_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram3_run0 0 0 1 8 (65744366799136) false).map Grid.toRows)
private def box13218_1_gram3_left : Option (Grid 12) := box13218_1_gram3_leftRows.map Grid.ofRows
private theorem box13218_1_gram3_left_eq : splitChild? row13218Orientation.signs box13218_1_gram3_run0 0 0 1 8 (65744366799136) false = box13218_1_gram3_left := by decide +kernel

private def box13218_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram3_run0 0 0 1 8 (65744366799136) true).map Grid.toRows)
private def box13218_1_gram3_right : Option (Grid 12) := box13218_1_gram3_rightRows.map Grid.ofRows
private theorem box13218_1_gram3_right_eq : splitChild? row13218Orientation.signs box13218_1_gram3_run0 0 0 1 8 (65744366799136) true = box13218_1_gram3_right := by decide +kernel

private def box13218_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram3_left.bind (run row13218Orientation.signs 19 0x632121306120321021a6a276603276a1726160313260613072b9609897836183938190818731))).map Grid.toRows)
private def box13218_1_gram4_run0 : Option (Grid 12) := box13218_1_gram4_run0Rows.map Grid.ofRows
private theorem box13218_1_gram4_run0_eq : (box13218_1_gram3_left.bind (run row13218Orientation.signs 19 0x632121306120321021a6a276603276a1726160313260613072b9609897836183938190818731)) = box13218_1_gram4_run0 := by decide +kernel

private theorem box13218_1_gram4_run : box13218_1_gram3_left.bind (run row13218Orientation.signs 19 0x632121306120321021a6a276603276a1726160313260613072b9609897836183938190818731) = box13218_1_gram4_run0 :=
  box13218_1_gram4_run0_eq

def box13218_1_gram4 : Tree 12 := .close 19 0x632121306120321021a6a276603276a1726160313260613072b9609897836183938190818731
private theorem box13218_1_gram4_checked : box13218_1_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box13218_1_gram4_run (by decide +kernel)

private def box13218_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram3_right.bind (run row13218Orientation.signs 27 0x6031326061306032603132606130603260313260613060316130b0526032326050925062603260316130619860989381908170818031))).map Grid.toRows)
private def box13218_1_gram5_run0 : Option (Grid 12) := box13218_1_gram5_run0Rows.map Grid.ofRows
private theorem box13218_1_gram5_run0_eq : (box13218_1_gram3_right.bind (run row13218Orientation.signs 27 0x6031326061306032603132606130603260313260613060316130b0526032326050925062603260316130619860989381908170818031)) = box13218_1_gram5_run0 := by decide +kernel

private theorem box13218_1_gram5_run : box13218_1_gram3_right.bind (run row13218Orientation.signs 27 0x6031326061306032603132606130603260313260613060316130b0526032326050925062603260316130619860989381908170818031) = box13218_1_gram5_run0 :=
  box13218_1_gram5_run0_eq

private def box13218_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram5_run0 0 0 1 9 (172940677012772) false).map Grid.toRows)
private def box13218_1_gram5_left : Option (Grid 12) := box13218_1_gram5_leftRows.map Grid.ofRows
private theorem box13218_1_gram5_left_eq : splitChild? row13218Orientation.signs box13218_1_gram5_run0 0 0 1 9 (172940677012772) false = box13218_1_gram5_left := by decide +kernel

private def box13218_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram5_run0 0 0 1 9 (172940677012772) true).map Grid.toRows)
private def box13218_1_gram5_right : Option (Grid 12) := box13218_1_gram5_rightRows.map Grid.ofRows
private theorem box13218_1_gram5_right_eq : splitChild? row13218Orientation.signs box13218_1_gram5_run0 0 0 1 9 (172940677012772) true = box13218_1_gram5_right := by decide +kernel

private def box13218_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram5_left.bind (run row13218Orientation.signs 5 0xb210b192b09290812130))).map Grid.toRows)
private def box13218_1_gram6_run0 : Option (Grid 12) := box13218_1_gram6_run0Rows.map Grid.ofRows
private theorem box13218_1_gram6_run0_eq : (box13218_1_gram5_left.bind (run row13218Orientation.signs 5 0xb210b192b09290812130)) = box13218_1_gram6_run0 := by decide +kernel

private theorem box13218_1_gram6_run : box13218_1_gram5_left.bind (run row13218Orientation.signs 5 0xb210b192b09290812130) = box13218_1_gram6_run0 :=
  box13218_1_gram6_run0_eq

def box13218_1_gram6 : Tree 12 := .close 5 0xb210b192b09290812130
private theorem box13218_1_gram6_checked : box13218_1_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box13218_1_gram6_run (by decide +kernel)

private def box13218_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram5_right.bind (run row13218Orientation.signs 31 0xb162b6326132b2913261b921b1402130b3206120321021b9b673b073b092408170619031603161302130b320b120b092603276a184919381903132602130))).map Grid.toRows)
private def box13218_1_gram7_run0 : Option (Grid 12) := box13218_1_gram7_run0Rows.map Grid.ofRows
private theorem box13218_1_gram7_run0_eq : (box13218_1_gram5_right.bind (run row13218Orientation.signs 31 0xb162b6326132b2913261b921b1402130b3206120321021b9b673b073b092408170619031603161302130b320b120b092603276a184919381903132602130)) = box13218_1_gram7_run0 := by decide +kernel

private theorem box13218_1_gram7_run : box13218_1_gram5_right.bind (run row13218Orientation.signs 31 0xb162b6326132b2913261b921b1402130b3206120321021b9b673b073b092408170619031603161302130b320b120b092603276a184919381903132602130) = box13218_1_gram7_run0 :=
  box13218_1_gram7_run0_eq

def box13218_1_gram7 : Tree 12 := .close 31 0xb162b6326132b2913261b921b1402130b3206120321021b9b673b073b092408170619031603161302130b320b120b092603276a184919381903132602130
private theorem box13218_1_gram7_checked : box13218_1_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box13218_1_gram7_run (by decide +kernel)

def box13218_1_gram5 : Tree 12 := .split 27 0x6031326061306032603132606130603260313260613060316130b0526032326050925062603260316130619860989381908170818031 1 9 (172940677012772) box13218_1_gram6 box13218_1_gram7
private theorem box13218_1_gram5_checked : box13218_1_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_1_gram5_run box13218_1_gram5_left_eq box13218_1_gram5_right_eq box13218_1_gram6_checked box13218_1_gram7_checked

def box13218_1_gram3 : Tree 12 := .split 13 0x213032607263603276a160313260613090316031613060329381 1 8 (65744366799136) box13218_1_gram4 box13218_1_gram5
private theorem box13218_1_gram3_checked : box13218_1_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_1_gram3_run box13218_1_gram3_left_eq box13218_1_gram3_right_eq box13218_1_gram4_checked box13218_1_gram5_checked

def box13218_1_gram1 : Tree 12 := .split 4 0x32607683618387a1 1 9 (141354599073165) box13218_1_gram2 box13218_1_gram3
private theorem box13218_1_gram1_checked : box13218_1_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_1_gram1_run box13218_1_gram1_left_eq box13218_1_gram1_right_eq box13218_1_gram2_checked box13218_1_gram3_checked

private def box13218_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram0_right.bind (run row13218Orientation.signs 3 0x849664a88496))).map Grid.toRows)
private def box13218_1_gram8_run0 : Option (Grid 12) := box13218_1_gram8_run0Rows.map Grid.ofRows
private theorem box13218_1_gram8_run0_eq : (box13218_1_gram0_right.bind (run row13218Orientation.signs 3 0x849664a88496)) = box13218_1_gram8_run0 := by decide +kernel

private theorem box13218_1_gram8_run : box13218_1_gram0_right.bind (run row13218Orientation.signs 3 0x849664a88496) = box13218_1_gram8_run0 :=
  box13218_1_gram8_run0_eq

private def box13218_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram8_run0 0 0 1 9 (140293382876895) false).map Grid.toRows)
private def box13218_1_gram8_left : Option (Grid 12) := box13218_1_gram8_leftRows.map Grid.ofRows
private theorem box13218_1_gram8_left_eq : splitChild? row13218Orientation.signs box13218_1_gram8_run0 0 0 1 9 (140293382876895) false = box13218_1_gram8_left := by decide +kernel

private def box13218_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram8_run0 0 0 1 9 (140293382876895) true).map Grid.toRows)
private def box13218_1_gram8_right : Option (Grid 12) := box13218_1_gram8_rightRows.map Grid.ofRows
private theorem box13218_1_gram8_right_eq : splitChild? row13218Orientation.signs box13218_1_gram8_run0 0 0 1 9 (140293382876895) true = box13218_1_gram8_right := by decide +kernel

private def box13218_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram8_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_1_gram9_run0 : Option (Grid 12) := box13218_1_gram9_run0Rows.map Grid.ofRows
private theorem box13218_1_gram9_run0_eq : (box13218_1_gram8_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_1_gram9_run0 := by decide +kernel

private theorem box13218_1_gram9_run : box13218_1_gram8_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_1_gram9_run0 :=
  box13218_1_gram9_run0_eq

def box13218_1_gram9 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_1_gram9_checked : box13218_1_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box13218_1_gram9_run (by decide +kernel)

private theorem box13218_1_gram10_run : box13218_1_gram8_right.bind (run row13218Orientation.signs 0 0x0) = box13218_1_gram8_right :=
  run_from_zero row13218Orientation.signs 0 box13218_1_gram8_right

private def box13218_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram8_right 0 0 1 8 (158265958901298) false).map Grid.toRows)
private def box13218_1_gram10_left : Option (Grid 12) := box13218_1_gram10_leftRows.map Grid.ofRows
private theorem box13218_1_gram10_left_eq : splitChild? row13218Orientation.signs box13218_1_gram8_right 0 0 1 8 (158265958901298) false = box13218_1_gram10_left := by decide +kernel

private def box13218_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram8_right 0 0 1 8 (158265958901298) true).map Grid.toRows)
private def box13218_1_gram10_right : Option (Grid 12) := box13218_1_gram10_rightRows.map Grid.ofRows
private theorem box13218_1_gram10_right_eq : splitChild? row13218Orientation.signs box13218_1_gram8_right 0 0 1 8 (158265958901298) true = box13218_1_gram10_right := by decide +kernel

private def box13218_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram10_left.bind (run row13218Orientation.signs 16 0x603161307183603287a132607183603287a13260603161a86198718387a18031))).map Grid.toRows)
private def box13218_1_gram11_run0 : Option (Grid 12) := box13218_1_gram11_run0Rows.map Grid.ofRows
private theorem box13218_1_gram11_run0_eq : (box13218_1_gram10_left.bind (run row13218Orientation.signs 16 0x603161307183603287a132607183603287a13260603161a86198718387a18031)) = box13218_1_gram11_run0 := by decide +kernel

private theorem box13218_1_gram11_run : box13218_1_gram10_left.bind (run row13218Orientation.signs 16 0x603161307183603287a132607183603287a13260603161a86198718387a18031) = box13218_1_gram11_run0 :=
  box13218_1_gram11_run0_eq

private def box13218_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram11_run0 0 0 1 9 (172410068914637) false).map Grid.toRows)
private def box13218_1_gram11_left : Option (Grid 12) := box13218_1_gram11_leftRows.map Grid.ofRows
private theorem box13218_1_gram11_left_eq : splitChild? row13218Orientation.signs box13218_1_gram11_run0 0 0 1 9 (172410068914637) false = box13218_1_gram11_left := by decide +kernel

private def box13218_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_1_gram11_run0 0 0 1 9 (172410068914637) true).map Grid.toRows)
private def box13218_1_gram11_right : Option (Grid 12) := box13218_1_gram11_rightRows.map Grid.ofRows
private theorem box13218_1_gram11_right_eq : splitChild? row13218Orientation.signs box13218_1_gram11_run0 0 0 1 9 (172410068914637) true = box13218_1_gram11_right := by decide +kernel

private def box13218_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram11_left.bind (run row13218Orientation.signs 5 0x10b3b392b19293812130))).map Grid.toRows)
private def box13218_1_gram12_run0 : Option (Grid 12) := box13218_1_gram12_run0Rows.map Grid.ofRows
private theorem box13218_1_gram12_run0_eq : (box13218_1_gram11_left.bind (run row13218Orientation.signs 5 0x10b3b392b19293812130)) = box13218_1_gram12_run0 := by decide +kernel

private theorem box13218_1_gram12_run : box13218_1_gram11_left.bind (run row13218Orientation.signs 5 0x10b3b392b19293812130) = box13218_1_gram12_run0 :=
  box13218_1_gram12_run0_eq

def box13218_1_gram12 : Tree 12 := .close 5 0x10b3b392b19293812130
private theorem box13218_1_gram12_checked : box13218_1_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box13218_1_gram12_run (by decide +kernel)

private def box13218_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram11_right.bind (run row13218Orientation.signs 32 0xb261b1802130b62032106098908621767183b873b07372637063b392b062b052603287a176a17061326072306130213060989086b673b3925092603276a1908170619031603132606130619871837063603287a176a193819341603132606130))).map Grid.toRows)
private def box13218_1_gram13_run0 : Option (Grid 12) := box13218_1_gram13_run0Rows.map Grid.ofRows
private theorem box13218_1_gram13_run0_eq : (box13218_1_gram11_right.bind (run row13218Orientation.signs 32 0xb261b1802130b62032106098908621767183b873b07372637063b392b062b052603287a176a17061326072306130213060989086b673b3925092603276a1908170619031603132606130619871837063603287a176a193819341603132606130)) = box13218_1_gram13_run0 := by decide +kernel

private def box13218_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram13_run0.bind (run row13218Orientation.signs 16 0xb261b1802130b62032106098908621767183b873b07372637063b392b062b052))).map Grid.toRows)
private def box13218_1_gram13_run32 : Option (Grid 12) := box13218_1_gram13_run32Rows.map Grid.ofRows
private theorem box13218_1_gram13_run32_eq : (box13218_1_gram13_run0.bind (run row13218Orientation.signs 16 0xb261b1802130b62032106098908621767183b873b07372637063b392b062b052)) = box13218_1_gram13_run32 := by decide +kernel

private theorem box13218_1_gram13_run : box13218_1_gram11_right.bind (run row13218Orientation.signs 48 0xb261b1802130b62032106098908621767183b873b07372637063b392b062b052603287a176a17061326072306130213060989086b673b3925092603276a1908170619031603132606130619871837063603287a176a193819341603132606130) = box13218_1_gram13_run32 :=
  run_from_eq row13218Orientation.signs 32 16 0xb261b1802130b62032106098908621767183b873b07372637063b392b062b052603287a176a17061326072306130213060989086b673b3925092603276a1908170619031603132606130619871837063603287a176a193819341603132606130 box13218_1_gram13_run0_eq (box13218_1_gram13_run32_eq)

def box13218_1_gram13 : Tree 12 := .close 48 0xb261b1802130b62032106098908621767183b873b07372637063b392b062b052603287a176a17061326072306130213060989086b673b3925092603276a1908170619031603132606130619871837063603287a176a193819341603132606130
private theorem box13218_1_gram13_checked : box13218_1_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box13218_1_gram13_run (by decide +kernel)

def box13218_1_gram11 : Tree 12 := .split 16 0x603161307183603287a132607183603287a13260603161a86198718387a18031 1 9 (172410068914637) box13218_1_gram12 box13218_1_gram13
private theorem box13218_1_gram11_checked : box13218_1_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box13218_1_gram11_run box13218_1_gram11_left_eq box13218_1_gram11_right_eq box13218_1_gram12_checked box13218_1_gram13_checked

private def box13218_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram10_right.bind (run row13218Orientation.signs 32 0x32103276217661946384726376a143613260213072b964a861a86498a896849697a46194a96474637263603276a143616031326064988496619464a86498849664a86498849664a861a864988431))).map Grid.toRows)
private def box13218_1_gram14_run0 : Option (Grid 12) := box13218_1_gram14_run0Rows.map Grid.ofRows
private theorem box13218_1_gram14_run0_eq : (box13218_1_gram10_right.bind (run row13218Orientation.signs 32 0x32103276217661946384726376a143613260213072b964a861a86498a896849697a46194a96474637263603276a143616031326064988496619464a86498849664a86498849664a861a864988431)) = box13218_1_gram14_run0 := by decide +kernel

private def box13218_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_1_gram14_run0.bind (run row13218Orientation.signs 7 0x32103276217661946384726376a1))).map Grid.toRows)
private def box13218_1_gram14_run32 : Option (Grid 12) := box13218_1_gram14_run32Rows.map Grid.ofRows
private theorem box13218_1_gram14_run32_eq : (box13218_1_gram14_run0.bind (run row13218Orientation.signs 7 0x32103276217661946384726376a1)) = box13218_1_gram14_run32 := by decide +kernel

private theorem box13218_1_gram14_run : box13218_1_gram10_right.bind (run row13218Orientation.signs 39 0x32103276217661946384726376a143613260213072b964a861a86498a896849697a46194a96474637263603276a143616031326064988496619464a86498849664a86498849664a861a864988431) = box13218_1_gram14_run32 :=
  run_from_eq row13218Orientation.signs 32 7 0x32103276217661946384726376a143613260213072b964a861a86498a896849697a46194a96474637263603276a143616031326064988496619464a86498849664a86498849664a861a864988431 box13218_1_gram14_run0_eq (box13218_1_gram14_run32_eq)

def box13218_1_gram14 : Tree 12 := .close 39 0x32103276217661946384726376a143613260213072b964a861a86498a896849697a46194a96474637263603276a143616031326064988496619464a86498849664a86498849664a861a864988431
private theorem box13218_1_gram14_checked : box13218_1_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box13218_1_gram14_run (by decide +kernel)

def box13218_1_gram10 : Tree 12 := .split 0 0x0 1 8 (158265958901298) box13218_1_gram11 box13218_1_gram14
private theorem box13218_1_gram10_checked : box13218_1_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box13218_1_gram10_run box13218_1_gram10_left_eq box13218_1_gram10_right_eq box13218_1_gram11_checked box13218_1_gram14_checked

def box13218_1_gram8 : Tree 12 := .split 3 0x849664a88496 1 9 (140293382876895) box13218_1_gram9 box13218_1_gram10
private theorem box13218_1_gram8_checked : box13218_1_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_1_gram8_run box13218_1_gram8_left_eq box13218_1_gram8_right_eq box13218_1_gram9_checked box13218_1_gram10_checked

def box13218_1_gram0 : Tree 12 := .split 5 0xb652213064a8b2956592 1 8 (112005162850217) box13218_1_gram1 box13218_1_gram8
private theorem box13218_1_gram0_checked : box13218_1_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_1_start = true :=
  Tree.checkToFrom_split_eq box13218_1_gram0_run box13218_1_gram0_left_eq box13218_1_gram0_right_eq box13218_1_gram1_checked box13218_1_gram8_checked

def box13218_1 : CoherenceTree 12 := .box box13218_1_gram0

theorem box13218_1_checked : box13218_1.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box13218_1_gram0)
    box13218_1_start_eq box13218_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
