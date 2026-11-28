module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box13218_3_start : Option (Grid 12) := box13218_3_startRows.map Grid.ofRows
private theorem box13218_3_start_eq : (some (angleStart row13218Pattern row13218Cuts (204896190859312, 205265626766245))) = box13218_3_start := by decide +kernel

private def box13218_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_start.bind (run row13218Orientation.signs 10 0x60323260213064a860323260b2957263a0636592))).map Grid.toRows)
private def box13218_3_gram0_run0 : Option (Grid 12) := box13218_3_gram0_run0Rows.map Grid.ofRows
private theorem box13218_3_gram0_run0_eq : (box13218_3_start.bind (run row13218Orientation.signs 10 0x60323260213064a860323260b2957263a0636592)) = box13218_3_gram0_run0 := by decide +kernel

private theorem box13218_3_gram0_run : box13218_3_start.bind (run row13218Orientation.signs 10 0x60323260213064a860323260b2957263a0636592) = box13218_3_gram0_run0 :=
  box13218_3_gram0_run0_eq

private def box13218_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram0_run0 0 0 1 8 (113378073571005) false).map Grid.toRows)
private def box13218_3_gram0_left : Option (Grid 12) := box13218_3_gram0_leftRows.map Grid.ofRows
private theorem box13218_3_gram0_left_eq : splitChild? row13218Orientation.signs box13218_3_gram0_run0 0 0 1 8 (113378073571005) false = box13218_3_gram0_left := by decide +kernel

private def box13218_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram0_run0 0 0 1 8 (113378073571005) true).map Grid.toRows)
private def box13218_3_gram0_right : Option (Grid 12) := box13218_3_gram0_rightRows.map Grid.ofRows
private theorem box13218_3_gram0_right_eq : splitChild? row13218Orientation.signs box13218_3_gram0_run0 0 0 1 8 (113378073571005) true = box13218_3_gram0_right := by decide +kernel

private theorem box13218_3_gram1_run : box13218_3_gram0_left.bind (run row13218Orientation.signs 0 0x0) = box13218_3_gram0_left :=
  run_from_zero row13218Orientation.signs 0 box13218_3_gram0_left

private def box13218_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram0_left 0 0 1 9 (138347234257990) false).map Grid.toRows)
private def box13218_3_gram1_left : Option (Grid 12) := box13218_3_gram1_leftRows.map Grid.ofRows
private theorem box13218_3_gram1_left_eq : splitChild? row13218Orientation.signs box13218_3_gram0_left 0 0 1 9 (138347234257990) false = box13218_3_gram1_left := by decide +kernel

private def box13218_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram0_left 0 0 1 9 (138347234257990) true).map Grid.toRows)
private def box13218_3_gram1_right : Option (Grid 12) := box13218_3_gram1_rightRows.map Grid.ofRows
private theorem box13218_3_gram1_right_eq : splitChild? row13218Orientation.signs box13218_3_gram0_left 0 0 1 9 (138347234257990) true = box13218_3_gram1_right := by decide +kernel

private def box13218_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_3_gram2_run0 : Option (Grid 12) := box13218_3_gram2_run0Rows.map Grid.ofRows
private theorem box13218_3_gram2_run0_eq : (box13218_3_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_3_gram2_run0 := by decide +kernel

private theorem box13218_3_gram2_run : box13218_3_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_3_gram2_run0 :=
  box13218_3_gram2_run0_eq

def box13218_3_gram2 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_3_gram2_checked : box13218_3_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_3_gram2_run (by decide +kernel)

private def box13218_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_gram1_right.bind (run row13218Orientation.signs 2 0x90319381))).map Grid.toRows)
private def box13218_3_gram3_run0 : Option (Grid 12) := box13218_3_gram3_run0Rows.map Grid.ofRows
private theorem box13218_3_gram3_run0_eq : (box13218_3_gram1_right.bind (run row13218Orientation.signs 2 0x90319381)) = box13218_3_gram3_run0 := by decide +kernel

private theorem box13218_3_gram3_run : box13218_3_gram1_right.bind (run row13218Orientation.signs 2 0x90319381) = box13218_3_gram3_run0 :=
  box13218_3_gram3_run0_eq

private def box13218_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram3_run0 0 0 1 8 (67434296973385) false).map Grid.toRows)
private def box13218_3_gram3_left : Option (Grid 12) := box13218_3_gram3_leftRows.map Grid.ofRows
private theorem box13218_3_gram3_left_eq : splitChild? row13218Orientation.signs box13218_3_gram3_run0 0 0 1 8 (67434296973385) false = box13218_3_gram3_left := by decide +kernel

private def box13218_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram3_run0 0 0 1 8 (67434296973385) true).map Grid.toRows)
private def box13218_3_gram3_right : Option (Grid 12) := box13218_3_gram3_rightRows.map Grid.ofRows
private theorem box13218_3_gram3_right_eq : splitChild? row13218Orientation.signs box13218_3_gram3_run0 0 0 1 8 (67434296973385) true = box13218_3_gram3_right := by decide +kernel

private def box13218_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_gram3_left.bind (run row13218Orientation.signs 30 0x7062763276a172613261603121306120321021a67263603276a1326061302130603260313260a230613072b9609897836183a3819381a08190818731))).map Grid.toRows)
private def box13218_3_gram4_run0 : Option (Grid 12) := box13218_3_gram4_run0Rows.map Grid.ofRows
private theorem box13218_3_gram4_run0_eq : (box13218_3_gram3_left.bind (run row13218Orientation.signs 30 0x7062763276a172613261603121306120321021a67263603276a1326061302130603260313260a230613072b9609897836183a3819381a08190818731)) = box13218_3_gram4_run0 := by decide +kernel

private theorem box13218_3_gram4_run : box13218_3_gram3_left.bind (run row13218Orientation.signs 30 0x7062763276a172613261603121306120321021a67263603276a1326061302130603260313260a230613072b9609897836183a3819381a08190818731) = box13218_3_gram4_run0 :=
  box13218_3_gram4_run0_eq

def box13218_3_gram4 : Tree 12 := .close 30 0x7062763276a172613261603121306120321021a67263603276a1326061302130603260313260a230613072b9609897836183a3819381a08190818731
private theorem box13218_3_gram4_checked : box13218_3_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box13218_3_gram4_run (by decide +kernel)

private def box13218_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_gram3_right.bind (run row13218Orientation.signs 18 0x3260b0526032603132606130509250626031613060326031326061306198609893818031))).map Grid.toRows)
private def box13218_3_gram5_run0 : Option (Grid 12) := box13218_3_gram5_run0Rows.map Grid.ofRows
private theorem box13218_3_gram5_run0_eq : (box13218_3_gram3_right.bind (run row13218Orientation.signs 18 0x3260b0526032603132606130509250626031613060326031326061306198609893818031)) = box13218_3_gram5_run0 := by decide +kernel

private theorem box13218_3_gram5_run : box13218_3_gram3_right.bind (run row13218Orientation.signs 18 0x3260b0526032603132606130509250626031613060326031326061306198609893818031) = box13218_3_gram5_run0 :=
  box13218_3_gram5_run0_eq

private def box13218_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram5_run0 0 0 1 9 (171806430512117) false).map Grid.toRows)
private def box13218_3_gram5_left : Option (Grid 12) := box13218_3_gram5_leftRows.map Grid.ofRows
private theorem box13218_3_gram5_left_eq : splitChild? row13218Orientation.signs box13218_3_gram5_run0 0 0 1 9 (171806430512117) false = box13218_3_gram5_left := by decide +kernel

private def box13218_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram5_run0 0 0 1 9 (171806430512117) true).map Grid.toRows)
private def box13218_3_gram5_right : Option (Grid 12) := box13218_3_gram5_rightRows.map Grid.ofRows
private theorem box13218_3_gram5_right_eq : splitChild? row13218Orientation.signs box13218_3_gram5_run0 0 0 1 9 (171806430512117) true = box13218_3_gram5_right := by decide +kernel

private def box13218_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_gram5_left.bind (run row13218Orientation.signs 5 0xb210b192b09290812130))).map Grid.toRows)
private def box13218_3_gram6_run0 : Option (Grid 12) := box13218_3_gram6_run0Rows.map Grid.ofRows
private theorem box13218_3_gram6_run0_eq : (box13218_3_gram5_left.bind (run row13218Orientation.signs 5 0xb210b192b09290812130)) = box13218_3_gram6_run0 := by decide +kernel

private theorem box13218_3_gram6_run : box13218_3_gram5_left.bind (run row13218Orientation.signs 5 0xb210b192b09290812130) = box13218_3_gram6_run0 :=
  box13218_3_gram6_run0_eq

def box13218_3_gram6 : Tree 12 := .close 5 0xb210b192b09290812130
private theorem box13218_3_gram6_checked : box13218_3_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box13218_3_gram6_run (by decide +kernel)

private def box13218_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_gram5_right.bind (run row13218Orientation.signs 27 0x21b44263b192425021304210321021b964a86498438184905490b14021309086b0925092603240819031326060988491938190819031))).map Grid.toRows)
private def box13218_3_gram7_run0 : Option (Grid 12) := box13218_3_gram7_run0Rows.map Grid.ofRows
private theorem box13218_3_gram7_run0_eq : (box13218_3_gram5_right.bind (run row13218Orientation.signs 27 0x21b44263b192425021304210321021b964a86498438184905490b14021309086b0925092603240819031326060988491938190819031)) = box13218_3_gram7_run0 := by decide +kernel

private theorem box13218_3_gram7_run : box13218_3_gram5_right.bind (run row13218Orientation.signs 27 0x21b44263b192425021304210321021b964a86498438184905490b14021309086b0925092603240819031326060988491938190819031) = box13218_3_gram7_run0 :=
  box13218_3_gram7_run0_eq

def box13218_3_gram7 : Tree 12 := .close 27 0x21b44263b192425021304210321021b964a86498438184905490b14021309086b0925092603240819031326060988491938190819031
private theorem box13218_3_gram7_checked : box13218_3_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box13218_3_gram7_run (by decide +kernel)

def box13218_3_gram5 : Tree 12 := .split 18 0x3260b0526032603132606130509250626031613060326031326061306198609893818031 1 9 (171806430512117) box13218_3_gram6 box13218_3_gram7
private theorem box13218_3_gram5_checked : box13218_3_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_3_gram5_run box13218_3_gram5_left_eq box13218_3_gram5_right_eq box13218_3_gram6_checked box13218_3_gram7_checked

def box13218_3_gram3 : Tree 12 := .split 2 0x90319381 1 8 (67434296973385) box13218_3_gram4 box13218_3_gram5
private theorem box13218_3_gram3_checked : box13218_3_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_3_gram3_run box13218_3_gram3_left_eq box13218_3_gram3_right_eq box13218_3_gram4_checked box13218_3_gram5_checked

def box13218_3_gram1 : Tree 12 := .split 0 0x0 1 9 (138347234257990) box13218_3_gram2 box13218_3_gram3
private theorem box13218_3_gram1_checked : box13218_3_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_3_gram1_run box13218_3_gram1_left_eq box13218_3_gram1_right_eq box13218_3_gram2_checked box13218_3_gram3_checked

private def box13218_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_gram0_right.bind (run row13218Orientation.signs 5 0x849664a8849664a88496))).map Grid.toRows)
private def box13218_3_gram8_run0 : Option (Grid 12) := box13218_3_gram8_run0Rows.map Grid.ofRows
private theorem box13218_3_gram8_run0_eq : (box13218_3_gram0_right.bind (run row13218Orientation.signs 5 0x849664a8849664a88496)) = box13218_3_gram8_run0 := by decide +kernel

private theorem box13218_3_gram8_run : box13218_3_gram0_right.bind (run row13218Orientation.signs 5 0x849664a8849664a88496) = box13218_3_gram8_run0 :=
  box13218_3_gram8_run0_eq

private def box13218_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram8_run0 0 0 1 9 (138347234257990) false).map Grid.toRows)
private def box13218_3_gram8_left : Option (Grid 12) := box13218_3_gram8_leftRows.map Grid.ofRows
private theorem box13218_3_gram8_left_eq : splitChild? row13218Orientation.signs box13218_3_gram8_run0 0 0 1 9 (138347234257990) false = box13218_3_gram8_left := by decide +kernel

private def box13218_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram8_run0 0 0 1 9 (138347234257990) true).map Grid.toRows)
private def box13218_3_gram8_right : Option (Grid 12) := box13218_3_gram8_rightRows.map Grid.ofRows
private theorem box13218_3_gram8_right_eq : splitChild? row13218Orientation.signs box13218_3_gram8_run0 0 0 1 9 (138347234257990) true = box13218_3_gram8_right := by decide +kernel

private def box13218_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_gram8_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_3_gram9_run0 : Option (Grid 12) := box13218_3_gram9_run0Rows.map Grid.ofRows
private theorem box13218_3_gram9_run0_eq : (box13218_3_gram8_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_3_gram9_run0 := by decide +kernel

private theorem box13218_3_gram9_run : box13218_3_gram8_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_3_gram9_run0 :=
  box13218_3_gram9_run0_eq

def box13218_3_gram9 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_3_gram9_checked : box13218_3_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box13218_3_gram9_run (by decide +kernel)

private theorem box13218_3_gram10_run : box13218_3_gram8_right.bind (run row13218Orientation.signs 0 0x0) = box13218_3_gram8_right :=
  run_from_zero row13218Orientation.signs 0 box13218_3_gram8_right

private def box13218_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram8_right 0 0 1 8 (159321850168625) false).map Grid.toRows)
private def box13218_3_gram10_left : Option (Grid 12) := box13218_3_gram10_leftRows.map Grid.ofRows
private theorem box13218_3_gram10_left_eq : splitChild? row13218Orientation.signs box13218_3_gram8_right 0 0 1 8 (159321850168625) false = box13218_3_gram10_left := by decide +kernel

private def box13218_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram8_right 0 0 1 8 (159321850168625) true).map Grid.toRows)
private def box13218_3_gram10_right : Option (Grid 12) := box13218_3_gram10_rightRows.map Grid.ofRows
private theorem box13218_3_gram10_right_eq : splitChild? row13218Orientation.signs box13218_3_gram8_right 0 0 1 8 (159321850168625) true = box13218_3_gram10_right := by decide +kernel

private def box13218_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_gram10_left.bind (run row13218Orientation.signs 7 0x3260213060323260603161a86198))).map Grid.toRows)
private def box13218_3_gram11_run0 : Option (Grid 12) := box13218_3_gram11_run0Rows.map Grid.ofRows
private theorem box13218_3_gram11_run0_eq : (box13218_3_gram10_left.bind (run row13218Orientation.signs 7 0x3260213060323260603161a86198)) = box13218_3_gram11_run0 := by decide +kernel

private theorem box13218_3_gram11_run : box13218_3_gram10_left.bind (run row13218Orientation.signs 7 0x3260213060323260603161a86198) = box13218_3_gram11_run0 :=
  box13218_3_gram11_run0_eq

private def box13218_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram11_run0 0 0 1 9 (171806430512117) false).map Grid.toRows)
private def box13218_3_gram11_left : Option (Grid 12) := box13218_3_gram11_leftRows.map Grid.ofRows
private theorem box13218_3_gram11_left_eq : splitChild? row13218Orientation.signs box13218_3_gram11_run0 0 0 1 9 (171806430512117) false = box13218_3_gram11_left := by decide +kernel

private def box13218_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_3_gram11_run0 0 0 1 9 (171806430512117) true).map Grid.toRows)
private def box13218_3_gram11_right : Option (Grid 12) := box13218_3_gram11_rightRows.map Grid.ofRows
private theorem box13218_3_gram11_right_eq : splitChild? row13218Orientation.signs box13218_3_gram11_run0 0 0 1 9 (171806430512117) true = box13218_3_gram11_right := by decide +kernel

private def box13218_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_gram11_left.bind (run row13218Orientation.signs 6 0x312021b9b183b392b1929381))).map Grid.toRows)
private def box13218_3_gram12_run0 : Option (Grid 12) := box13218_3_gram12_run0Rows.map Grid.ofRows
private theorem box13218_3_gram12_run0_eq : (box13218_3_gram11_left.bind (run row13218Orientation.signs 6 0x312021b9b183b392b1929381)) = box13218_3_gram12_run0 := by decide +kernel

private theorem box13218_3_gram12_run : box13218_3_gram11_left.bind (run row13218Orientation.signs 6 0x312021b9b183b392b1929381) = box13218_3_gram12_run0 :=
  box13218_3_gram12_run0_eq

def box13218_3_gram12 : Tree 12 := .close 6 0x312021b9b183b392b1929381
private theorem box13218_3_gram12_checked : box13218_3_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box13218_3_gram12_run (by decide +kernel)

private def box13218_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_gram11_right.bind (run row13218Orientation.signs 17 0x632121306120321021632130321021b9b120b092b052509250629081903161989341))).map Grid.toRows)
private def box13218_3_gram13_run0 : Option (Grid 12) := box13218_3_gram13_run0Rows.map Grid.ofRows
private theorem box13218_3_gram13_run0_eq : (box13218_3_gram11_right.bind (run row13218Orientation.signs 17 0x632121306120321021632130321021b9b120b092b052509250629081903161989341)) = box13218_3_gram13_run0 := by decide +kernel

private theorem box13218_3_gram13_run : box13218_3_gram11_right.bind (run row13218Orientation.signs 17 0x632121306120321021632130321021b9b120b092b052509250629081903161989341) = box13218_3_gram13_run0 :=
  box13218_3_gram13_run0_eq

def box13218_3_gram13 : Tree 12 := .close 17 0x632121306120321021632130321021b9b120b092b052509250629081903161989341
private theorem box13218_3_gram13_checked : box13218_3_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box13218_3_gram13_run (by decide +kernel)

def box13218_3_gram11 : Tree 12 := .split 7 0x3260213060323260603161a86198 1 9 (171806430512117) box13218_3_gram12 box13218_3_gram13
private theorem box13218_3_gram11_checked : box13218_3_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box13218_3_gram11_run box13218_3_gram11_left_eq box13218_3_gram11_right_eq box13218_3_gram12_checked box13218_3_gram13_checked

private def box13218_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_gram10_right.bind (run row13218Orientation.signs 32 0x32103276217661946384726376a143613260213072b964a861a86498a896849697a46194a9647463603276a143616031326064a861a86498a89684966194a964603164a864988496619464a86498849664a86498849664a861a864988431))).map Grid.toRows)
private def box13218_3_gram14_run0 : Option (Grid 12) := box13218_3_gram14_run0Rows.map Grid.ofRows
private theorem box13218_3_gram14_run0_eq : (box13218_3_gram10_right.bind (run row13218Orientation.signs 32 0x32103276217661946384726376a143613260213072b964a861a86498a896849697a46194a9647463603276a143616031326064a861a86498a89684966194a964603164a864988496619464a86498849664a86498849664a861a864988431)) = box13218_3_gram14_run0 := by decide +kernel

private def box13218_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_3_gram14_run0.bind (run row13218Orientation.signs 15 0x32103276217661946384726376a143613260213072b964a861a86498a896))).map Grid.toRows)
private def box13218_3_gram14_run32 : Option (Grid 12) := box13218_3_gram14_run32Rows.map Grid.ofRows
private theorem box13218_3_gram14_run32_eq : (box13218_3_gram14_run0.bind (run row13218Orientation.signs 15 0x32103276217661946384726376a143613260213072b964a861a86498a896)) = box13218_3_gram14_run32 := by decide +kernel

private theorem box13218_3_gram14_run : box13218_3_gram10_right.bind (run row13218Orientation.signs 47 0x32103276217661946384726376a143613260213072b964a861a86498a896849697a46194a9647463603276a143616031326064a861a86498a89684966194a964603164a864988496619464a86498849664a86498849664a861a864988431) = box13218_3_gram14_run32 :=
  run_from_eq row13218Orientation.signs 32 15 0x32103276217661946384726376a143613260213072b964a861a86498a896849697a46194a9647463603276a143616031326064a861a86498a89684966194a964603164a864988496619464a86498849664a86498849664a861a864988431 box13218_3_gram14_run0_eq (box13218_3_gram14_run32_eq)

def box13218_3_gram14 : Tree 12 := .close 47 0x32103276217661946384726376a143613260213072b964a861a86498a896849697a46194a9647463603276a143616031326064a861a86498a89684966194a964603164a864988496619464a86498849664a86498849664a861a864988431
private theorem box13218_3_gram14_checked : box13218_3_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box13218_3_gram14_run (by decide +kernel)

def box13218_3_gram10 : Tree 12 := .split 0 0x0 1 8 (159321850168625) box13218_3_gram11 box13218_3_gram14
private theorem box13218_3_gram10_checked : box13218_3_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box13218_3_gram10_run box13218_3_gram10_left_eq box13218_3_gram10_right_eq box13218_3_gram11_checked box13218_3_gram14_checked

def box13218_3_gram8 : Tree 12 := .split 5 0x849664a8849664a88496 1 9 (138347234257990) box13218_3_gram9 box13218_3_gram10
private theorem box13218_3_gram8_checked : box13218_3_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_3_gram8_run box13218_3_gram8_left_eq box13218_3_gram8_right_eq box13218_3_gram9_checked box13218_3_gram10_checked

def box13218_3_gram0 : Tree 12 := .split 10 0x60323260213064a860323260b2957263a0636592 1 8 (113378073571005) box13218_3_gram1 box13218_3_gram8
private theorem box13218_3_gram0_checked : box13218_3_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_3_start = true :=
  Tree.checkToFrom_split_eq box13218_3_gram0_run box13218_3_gram0_left_eq box13218_3_gram0_right_eq box13218_3_gram1_checked box13218_3_gram8_checked

def box13218_3 : CoherenceTree 12 := .box box13218_3_gram0

theorem box13218_3_checked : box13218_3.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box13218_3_gram0)
    box13218_3_start_eq box13218_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
