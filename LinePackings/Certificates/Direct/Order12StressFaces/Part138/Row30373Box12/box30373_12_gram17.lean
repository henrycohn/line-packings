module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.Bounds

/-! # Gram checks for row 30373 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30373_12_gram17_run : box30373_12_gram16_left.bind (run row30373Orientation.signs 0 0x0) = box30373_12_gram16_left :=
  run_from_zero row30373Orientation.signs 0 box30373_12_gram16_left

private def box30373_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram16_left 0 0 0 9 (167908117954456) false).map Grid.toRows)
private def box30373_12_gram17_left : Option (Grid 12) := box30373_12_gram17_leftRows.map Grid.ofRows
private theorem box30373_12_gram17_left_eq : splitChild? row30373Orientation.signs box30373_12_gram16_left 0 0 0 9 (167908117954456) false = box30373_12_gram17_left := by decide +kernel

private def box30373_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram16_left 0 0 0 9 (167908117954456) true).map Grid.toRows)
private def box30373_12_gram17_right : Option (Grid 12) := box30373_12_gram17_rightRows.map Grid.ofRows
private theorem box30373_12_gram17_right_eq : splitChild? row30373Orientation.signs box30373_12_gram16_left 0 0 0 9 (167908117954456) true = box30373_12_gram17_right := by decide +kernel

private theorem box30373_12_gram18_run : box30373_12_gram17_left.bind (run row30373Orientation.signs 0 0x0) = box30373_12_gram17_left :=
  run_from_zero row30373Orientation.signs 0 box30373_12_gram17_left

private def box30373_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram17_left 0 0 0 5 (64815669896464) false).map Grid.toRows)
private def box30373_12_gram18_left : Option (Grid 12) := box30373_12_gram18_leftRows.map Grid.ofRows
private theorem box30373_12_gram18_left_eq : splitChild? row30373Orientation.signs box30373_12_gram17_left 0 0 0 5 (64815669896464) false = box30373_12_gram18_left := by decide +kernel

private def box30373_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram17_left 0 0 0 5 (64815669896464) true).map Grid.toRows)
private def box30373_12_gram18_right : Option (Grid 12) := box30373_12_gram18_rightRows.map Grid.ofRows
private theorem box30373_12_gram18_right_eq : splitChild? row30373Orientation.signs box30373_12_gram17_left 0 0 0 5 (64815669896464) true = box30373_12_gram18_right := by decide +kernel

private def box30373_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram18_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_12_gram19_run0 : Option (Grid 12) := box30373_12_gram19_run0Rows.map Grid.ofRows
private theorem box30373_12_gram19_run0_eq : (box30373_12_gram18_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_12_gram19_run0 := by decide +kernel

private theorem box30373_12_gram19_run : box30373_12_gram18_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_12_gram19_run0 :=
  box30373_12_gram19_run0_eq

def box30373_12_gram19 : Tree 12 := .close 1 0x2150
private theorem box30373_12_gram19_checked : box30373_12_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram19_run (by decide +kernel)

private def box30373_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram18_right.bind (run row30373Orientation.signs 9 0x328571808250821080737053708580532150))).map Grid.toRows)
private def box30373_12_gram20_run0 : Option (Grid 12) := box30373_12_gram20_run0Rows.map Grid.ofRows
private theorem box30373_12_gram20_run0_eq : (box30373_12_gram18_right.bind (run row30373Orientation.signs 9 0x328571808250821080737053708580532150)) = box30373_12_gram20_run0 := by decide +kernel

private theorem box30373_12_gram20_run : box30373_12_gram18_right.bind (run row30373Orientation.signs 9 0x328571808250821080737053708580532150) = box30373_12_gram20_run0 :=
  box30373_12_gram20_run0_eq

private def box30373_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram20_run0 0 0 0 9 (147566901967364) false).map Grid.toRows)
private def box30373_12_gram20_left : Option (Grid 12) := box30373_12_gram20_leftRows.map Grid.ofRows
private theorem box30373_12_gram20_left_eq : splitChild? row30373Orientation.signs box30373_12_gram20_run0 0 0 0 9 (147566901967364) false = box30373_12_gram20_left := by decide +kernel

private def box30373_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram20_run0 0 0 0 9 (147566901967364) true).map Grid.toRows)
private def box30373_12_gram20_right : Option (Grid 12) := box30373_12_gram20_rightRows.map Grid.ofRows
private theorem box30373_12_gram20_right_eq : splitChild? row30373Orientation.signs box30373_12_gram20_run0 0 0 0 9 (147566901967364) true = box30373_12_gram20_right := by decide +kernel

private def box30373_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram20_left.bind (run row30373Orientation.signs 2 0x91809870))).map Grid.toRows)
private def box30373_12_gram21_run0 : Option (Grid 12) := box30373_12_gram21_run0Rows.map Grid.ofRows
private theorem box30373_12_gram21_run0_eq : (box30373_12_gram20_left.bind (run row30373Orientation.signs 2 0x91809870)) = box30373_12_gram21_run0 := by decide +kernel

private theorem box30373_12_gram21_run : box30373_12_gram20_left.bind (run row30373Orientation.signs 2 0x91809870) = box30373_12_gram21_run0 :=
  box30373_12_gram21_run0_eq

private def box30373_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram21_run0 0 0 0 5 (83929424102467) false).map Grid.toRows)
private def box30373_12_gram21_left : Option (Grid 12) := box30373_12_gram21_leftRows.map Grid.ofRows
private theorem box30373_12_gram21_left_eq : splitChild? row30373Orientation.signs box30373_12_gram21_run0 0 0 0 5 (83929424102467) false = box30373_12_gram21_left := by decide +kernel

private def box30373_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram21_run0 0 0 0 5 (83929424102467) true).map Grid.toRows)
private def box30373_12_gram21_right : Option (Grid 12) := box30373_12_gram21_rightRows.map Grid.ofRows
private theorem box30373_12_gram21_right_eq : splitChild? row30373Orientation.signs box30373_12_gram21_run0 0 0 0 5 (83929424102467) true = box30373_12_gram21_right := by decide +kernel

private def box30373_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram21_left.bind (run row30373Orientation.signs 9 0x321032753150723031207053315232502150))).map Grid.toRows)
private def box30373_12_gram22_run0 : Option (Grid 12) := box30373_12_gram22_run0Rows.map Grid.ofRows
private theorem box30373_12_gram22_run0_eq : (box30373_12_gram21_left.bind (run row30373Orientation.signs 9 0x321032753150723031207053315232502150)) = box30373_12_gram22_run0 := by decide +kernel

private theorem box30373_12_gram22_run : box30373_12_gram21_left.bind (run row30373Orientation.signs 9 0x321032753150723031207053315232502150) = box30373_12_gram22_run0 :=
  box30373_12_gram22_run0_eq

def box30373_12_gram22 : Tree 12 := .close 9 0x321032753150723031207053315232502150
private theorem box30373_12_gram22_checked : box30373_12_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram22_run (by decide +kernel)

private def box30373_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram21_right.bind (run row30373Orientation.signs 21 0x7285985382539532923091303210a0814051549081503150841080737053405154903190915021509530))).map Grid.toRows)
private def box30373_12_gram23_run0 : Option (Grid 12) := box30373_12_gram23_run0Rows.map Grid.ofRows
private theorem box30373_12_gram23_run0_eq : (box30373_12_gram21_right.bind (run row30373Orientation.signs 21 0x7285985382539532923091303210a0814051549081503150841080737053405154903190915021509530)) = box30373_12_gram23_run0 := by decide +kernel

private theorem box30373_12_gram23_run : box30373_12_gram21_right.bind (run row30373Orientation.signs 21 0x7285985382539532923091303210a0814051549081503150841080737053405154903190915021509530) = box30373_12_gram23_run0 :=
  box30373_12_gram23_run0_eq

private def box30373_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram23_run0 0 0 0 9 (137396293973818) false).map Grid.toRows)
private def box30373_12_gram23_left : Option (Grid 12) := box30373_12_gram23_leftRows.map Grid.ofRows
private theorem box30373_12_gram23_left_eq : splitChild? row30373Orientation.signs box30373_12_gram23_run0 0 0 0 9 (137396293973818) false = box30373_12_gram23_left := by decide +kernel

private def box30373_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram23_run0 0 0 0 9 (137396293973818) true).map Grid.toRows)
private def box30373_12_gram23_right : Option (Grid 12) := box30373_12_gram23_rightRows.map Grid.ofRows
private theorem box30373_12_gram23_right_eq : splitChild? row30373Orientation.signs box30373_12_gram23_run0 0 0 0 9 (137396293973818) true = box30373_12_gram23_right := by decide +kernel

private def box30373_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram23_left.bind (run row30373Orientation.signs 32 0xa2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970b097a2b6a194a972a072a081ba80a970a2b6a194a972a072a081ba80b780a97092b7a2b6a194a972a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80b097a2b6a194a983a972a372a072ba80b780a2b6a072ba80a2b6a072ba80b297b097a2b6a0848490ba80b78092b7b297b097a08497839853953240518490549043909230))).map Grid.toRows)
private def box30373_12_gram24_run0 : Option (Grid 12) := box30373_12_gram24_run0Rows.map Grid.ofRows
private theorem box30373_12_gram24_run0_eq : (box30373_12_gram23_left.bind (run row30373Orientation.signs 32 0xa2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970b097a2b6a194a972a072a081ba80a970a2b6a194a972a072a081ba80b780a97092b7a2b6a194a972a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80b097a2b6a194a983a972a372a072ba80b780a2b6a072ba80a2b6a072ba80b297b097a2b6a0848490ba80b78092b7b297b097a08497839853953240518490549043909230)) = box30373_12_gram24_run0 := by decide +kernel

private def box30373_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram24_run0.bind (run row30373Orientation.signs 32 0xa2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970b097a2b6a194a972a072a081ba80a970a2b6a194a972a072a081ba80b780a97092b7a2b6a194a972a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80b097a2b6))).map Grid.toRows)
private def box30373_12_gram24_run32 : Option (Grid 12) := box30373_12_gram24_run32Rows.map Grid.ofRows
private theorem box30373_12_gram24_run32_eq : (box30373_12_gram24_run0.bind (run row30373Orientation.signs 32 0xa2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970b097a2b6a194a972a072a081ba80a970a2b6a194a972a072a081ba80b780a97092b7a2b6a194a972a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80b097a2b6)) = box30373_12_gram24_run32 := by decide +kernel

private def box30373_12_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram24_run32.bind (run row30373Orientation.signs 23 0xa2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970b097a2b6a194a972a072a081ba80))).map Grid.toRows)
private def box30373_12_gram24_run64 : Option (Grid 12) := box30373_12_gram24_run64Rows.map Grid.ofRows
private theorem box30373_12_gram24_run64_eq : (box30373_12_gram24_run32.bind (run row30373Orientation.signs 23 0xa2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970b097a2b6a194a972a072a081ba80)) = box30373_12_gram24_run64 := by decide +kernel

private theorem box30373_12_gram24_run : box30373_12_gram23_left.bind (run row30373Orientation.signs 87 0xa2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970b097a2b6a194a972a072a081ba80a970a2b6a194a972a072a081ba80b780a97092b7a2b6a194a972a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80b097a2b6a194a983a972a372a072ba80b780a2b6a072ba80a2b6a072ba80b297b097a2b6a0848490ba80b78092b7b297b097a08497839853953240518490549043909230) = box30373_12_gram24_run64 :=
  run_from_eq row30373Orientation.signs 32 55 0xa2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970b097a2b6a194a972a072a081ba80a970a2b6a194a972a072a081ba80b780a97092b7a2b6a194a972a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80b097a2b6a194a983a972a372a072ba80b780a2b6a072ba80a2b6a072ba80b297b097a2b6a0848490ba80b78092b7b297b097a08497839853953240518490549043909230 box30373_12_gram24_run0_eq (run_from_eq row30373Orientation.signs 32 23 0xa2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970b097a2b6a194a972a072a081ba80a970a2b6a194a972a072a081ba80b780a97092b7a2b6a194a972a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80b097a2b6 box30373_12_gram24_run32_eq (box30373_12_gram24_run64_eq))

private def box30373_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram24_run64 0 0 0 5 (93486301205469) false).map Grid.toRows)
private def box30373_12_gram24_left : Option (Grid 12) := box30373_12_gram24_leftRows.map Grid.ofRows
private theorem box30373_12_gram24_left_eq : splitChild? row30373Orientation.signs box30373_12_gram24_run64 0 0 0 5 (93486301205469) false = box30373_12_gram24_left := by decide +kernel

private def box30373_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram24_run64 0 0 0 5 (93486301205469) true).map Grid.toRows)
private def box30373_12_gram24_right : Option (Grid 12) := box30373_12_gram24_rightRows.map Grid.ofRows
private theorem box30373_12_gram24_right_eq : splitChild? row30373Orientation.signs box30373_12_gram24_run64 0 0 0 5 (93486301205469) true = box30373_12_gram24_right := by decide +kernel

private def box30373_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram24_left.bind (run row30373Orientation.signs 28 0xa32121303120321021a7a2b6b2a67285a194a983985382537153a372ba62a942a2714231ba807180a8709250325091508150315021509530))).map Grid.toRows)
private def box30373_12_gram25_run0 : Option (Grid 12) := box30373_12_gram25_run0Rows.map Grid.ofRows
private theorem box30373_12_gram25_run0_eq : (box30373_12_gram24_left.bind (run row30373Orientation.signs 28 0xa32121303120321021a7a2b6b2a67285a194a983985382537153a372ba62a942a2714231ba807180a8709250325091508150315021509530)) = box30373_12_gram25_run0 := by decide +kernel

private theorem box30373_12_gram25_run : box30373_12_gram24_left.bind (run row30373Orientation.signs 28 0xa32121303120321021a7a2b6b2a67285a194a983985382537153a372ba62a942a2714231ba807180a8709250325091508150315021509530) = box30373_12_gram25_run0 :=
  box30373_12_gram25_run0_eq

def box30373_12_gram25 : Tree 12 := .close 28 0xa32121303120321021a7a2b6b2a67285a194a983985382537153a372ba62a942a2714231ba807180a8709250325091508150315021509530
private theorem box30373_12_gram25_checked : box30373_12_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram25_run (by decide +kernel)

private def box30373_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram24_right.bind (run row30373Orientation.signs 12 0x21a7a2b6b2a6a19471a2a972ba62a271ba80718081502150))).map Grid.toRows)
private def box30373_12_gram26_run0 : Option (Grid 12) := box30373_12_gram26_run0Rows.map Grid.ofRows
private theorem box30373_12_gram26_run0_eq : (box30373_12_gram24_right.bind (run row30373Orientation.signs 12 0x21a7a2b6b2a6a19471a2a972ba62a271ba80718081502150)) = box30373_12_gram26_run0 := by decide +kernel

private theorem box30373_12_gram26_run : box30373_12_gram24_right.bind (run row30373Orientation.signs 12 0x21a7a2b6b2a6a19471a2a972ba62a271ba80718081502150) = box30373_12_gram26_run0 :=
  box30373_12_gram26_run0_eq

def box30373_12_gram26 : Tree 12 := .close 12 0x21a7a2b6b2a6a19471a2a972ba62a271ba80718081502150
private theorem box30373_12_gram26_checked : box30373_12_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram26_run (by decide +kernel)

def box30373_12_gram24 : Tree 12 := .split 87 0xa2b6a194a972a072a081ba80a970a870b297a2b6a194a972a072a081ba80a970b097a2b6a194a972a072a081ba80a970a2b6a194a972a072a081ba80b780a97092b7a2b6a194a972a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80b097a2b6a194a983a972a372a072ba80b780a2b6a072ba80a2b6a072ba80b297b097a2b6a0848490ba80b78092b7b297b097a08497839853953240518490549043909230 0 5 (93486301205469) box30373_12_gram25 box30373_12_gram26
private theorem box30373_12_gram24_checked : box30373_12_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram24_run box30373_12_gram24_left_eq box30373_12_gram24_right_eq box30373_12_gram25_checked box30373_12_gram26_checked

private def box30373_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram23_right.bind (run row30373Orientation.signs 32 0xa37232a1a3203120321021a7a2b6b2a6a19471a2a972a372ba62a942a081a271ba80a180a870b297a2b6a194a972a072a942a081ba80a2b6a194a972a072a942a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b780b097a2b67285a0848253a0818490ba80b7807180815092303210b297b097a08480939783985392537153425140518490549031909530))).map Grid.toRows)
private def box30373_12_gram27_run0 : Option (Grid 12) := box30373_12_gram27_run0Rows.map Grid.ofRows
private theorem box30373_12_gram27_run0_eq : (box30373_12_gram23_right.bind (run row30373Orientation.signs 32 0xa37232a1a3203120321021a7a2b6b2a6a19471a2a972a372ba62a942a081a271ba80a180a870b297a2b6a194a972a072a942a081ba80a2b6a194a972a072a942a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b780b097a2b67285a0848253a0818490ba80b7807180815092303210b297b097a08480939783985392537153425140518490549031909530)) = box30373_12_gram27_run0 := by decide +kernel

private def box30373_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram27_run0.bind (run row30373Orientation.signs 32 0xa37232a1a3203120321021a7a2b6b2a6a19471a2a972a372ba62a942a081a271ba80a180a870b297a2b6a194a972a072a942a081ba80a2b6a194a972a072a942a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983))).map Grid.toRows)
private def box30373_12_gram27_run32 : Option (Grid 12) := box30373_12_gram27_run32Rows.map Grid.ofRows
private theorem box30373_12_gram27_run32_eq : (box30373_12_gram27_run0.bind (run row30373Orientation.signs 32 0xa37232a1a3203120321021a7a2b6b2a6a19471a2a972a372ba62a942a081a271ba80a180a870b297a2b6a194a972a072a942a081ba80a2b6a194a972a072a942a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983)) = box30373_12_gram27_run32 := by decide +kernel

private def box30373_12_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram27_run32.bind (run row30373Orientation.signs 16 0xa37232a1a3203120321021a7a2b6b2a6a19471a2a972a372ba62a942a081a271))).map Grid.toRows)
private def box30373_12_gram27_run64 : Option (Grid 12) := box30373_12_gram27_run64Rows.map Grid.ofRows
private theorem box30373_12_gram27_run64_eq : (box30373_12_gram27_run32.bind (run row30373Orientation.signs 16 0xa37232a1a3203120321021a7a2b6b2a6a19471a2a972a372ba62a942a081a271)) = box30373_12_gram27_run64 := by decide +kernel

private theorem box30373_12_gram27_run : box30373_12_gram23_right.bind (run row30373Orientation.signs 80 0xa37232a1a3203120321021a7a2b6b2a6a19471a2a972a372ba62a942a081a271ba80a180a870b297a2b6a194a972a072a942a081ba80a2b6a194a972a072a942a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b780b097a2b67285a0848253a0818490ba80b7807180815092303210b297b097a08480939783985392537153425140518490549031909530) = box30373_12_gram27_run64 :=
  run_from_eq row30373Orientation.signs 32 48 0xa37232a1a3203120321021a7a2b6b2a6a19471a2a972a372ba62a942a081a271ba80a180a870b297a2b6a194a972a072a942a081ba80a2b6a194a972a072a942a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b780b097a2b67285a0848253a0818490ba80b7807180815092303210b297b097a08480939783985392537153425140518490549031909530 box30373_12_gram27_run0_eq (run_from_eq row30373Orientation.signs 32 16 0xa37232a1a3203120321021a7a2b6b2a6a19471a2a972a372ba62a942a081a271ba80a180a870b297a2b6a194a972a072a942a081ba80a2b6a194a972a072a942a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983 box30373_12_gram27_run32_eq (box30373_12_gram27_run64_eq))

def box30373_12_gram27 : Tree 12 := .close 80 0xa37232a1a3203120321021a7a2b6b2a6a19471a2a972a372ba62a942a081a271ba80a180a870b297a2b6a194a972a072a942a081ba80a2b6a194a972a072a942a081ba80b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b780b097a2b67285a0848253a0818490ba80b7807180815092303210b297b097a08480939783985392537153425140518490549031909530
private theorem box30373_12_gram27_checked : box30373_12_gram27.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram27_run (by decide +kernel)

def box30373_12_gram23 : Tree 12 := .split 21 0x7285985382539532923091303210a0814051549081503150841080737053405154903190915021509530 0 9 (137396293973818) box30373_12_gram24 box30373_12_gram27
private theorem box30373_12_gram23_checked : box30373_12_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram23_run box30373_12_gram23_left_eq box30373_12_gram23_right_eq box30373_12_gram24_checked box30373_12_gram27_checked

def box30373_12_gram21 : Tree 12 := .split 2 0x91809870 0 5 (83929424102467) box30373_12_gram22 box30373_12_gram23
private theorem box30373_12_gram21_checked : box30373_12_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram21_run box30373_12_gram21_left_eq box30373_12_gram21_right_eq box30373_12_gram22_checked box30373_12_gram23_checked

private def box30373_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram20_right.bind (run row30373Orientation.signs 6 0x918098539172925095309210))).map Grid.toRows)
private def box30373_12_gram28_run0 : Option (Grid 12) := box30373_12_gram28_run0Rows.map Grid.ofRows
private theorem box30373_12_gram28_run0_eq : (box30373_12_gram20_right.bind (run row30373Orientation.signs 6 0x918098539172925095309210)) = box30373_12_gram28_run0 := by decide +kernel

private theorem box30373_12_gram28_run : box30373_12_gram20_right.bind (run row30373Orientation.signs 6 0x918098539172925095309210) = box30373_12_gram28_run0 :=
  box30373_12_gram28_run0_eq

private def box30373_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram28_run0 0 0 0 5 (83929424102467) false).map Grid.toRows)
private def box30373_12_gram28_left : Option (Grid 12) := box30373_12_gram28_leftRows.map Grid.ofRows
private theorem box30373_12_gram28_left_eq : splitChild? row30373Orientation.signs box30373_12_gram28_run0 0 0 0 5 (83929424102467) false = box30373_12_gram28_left := by decide +kernel

private def box30373_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram28_run0 0 0 0 5 (83929424102467) true).map Grid.toRows)
private def box30373_12_gram28_right : Option (Grid 12) := box30373_12_gram28_rightRows.map Grid.ofRows
private theorem box30373_12_gram28_right_eq : splitChild? row30373Orientation.signs box30373_12_gram28_run0 0 0 0 5 (83929424102467) true = box30373_12_gram28_right := by decide +kernel

private def box30373_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram28_left.bind (run row30373Orientation.signs 9 0x321032753150723031207053315232502150))).map Grid.toRows)
private def box30373_12_gram29_run0 : Option (Grid 12) := box30373_12_gram29_run0Rows.map Grid.ofRows
private theorem box30373_12_gram29_run0_eq : (box30373_12_gram28_left.bind (run row30373Orientation.signs 9 0x321032753150723031207053315232502150)) = box30373_12_gram29_run0 := by decide +kernel

private theorem box30373_12_gram29_run : box30373_12_gram28_left.bind (run row30373Orientation.signs 9 0x321032753150723031207053315232502150) = box30373_12_gram29_run0 :=
  box30373_12_gram29_run0_eq

def box30373_12_gram29 : Tree 12 := .close 9 0x321032753150723031207053315232502150
private theorem box30373_12_gram29_checked : box30373_12_gram29.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram29_run (by decide +kernel)

private def box30373_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram28_right.bind (run row30373Orientation.signs 32 0xa2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b6a084a0818490ba80b78084508150b297b097a0848093978398538490b780845095109210b0977285825343924091a0818490b7808150923091303210b097809397839853b78031509510b09780939783985370534251405154903190985092509150215095309510))).map Grid.toRows)
private def box30373_12_gram30_run0 : Option (Grid 12) := box30373_12_gram30_run0Rows.map Grid.ofRows
private theorem box30373_12_gram30_run0_eq : (box30373_12_gram28_right.bind (run row30373Orientation.signs 32 0xa2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b6a084a0818490ba80b78084508150b297b097a0848093978398538490b780845095109210b0977285825343924091a0818490b7808150923091303210b097809397839853b78031509510b09780939783985370534251405154903190985092509150215095309510)) = box30373_12_gram30_run0 := by decide +kernel

private def box30373_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram30_run0.bind (run row30373Orientation.signs 32 0xa2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b6a084a0818490ba80b78084508150b297b097a0848093978398538490b780845095109210b0977285))).map Grid.toRows)
private def box30373_12_gram30_run32 : Option (Grid 12) := box30373_12_gram30_run32Rows.map Grid.ofRows
private theorem box30373_12_gram30_run32_eq : (box30373_12_gram30_run0.bind (run row30373Orientation.signs 32 0xa2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b6a084a0818490ba80b78084508150b297b097a0848093978398538490b780845095109210b0977285)) = box30373_12_gram30_run32 := by decide +kernel

private def box30373_12_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram30_run32.bind (run row30373Orientation.signs 26 0xa2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072))).map Grid.toRows)
private def box30373_12_gram30_run64 : Option (Grid 12) := box30373_12_gram30_run64Rows.map Grid.ofRows
private theorem box30373_12_gram30_run64_eq : (box30373_12_gram30_run32.bind (run row30373Orientation.signs 26 0xa2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072)) = box30373_12_gram30_run64 := by decide +kernel

private theorem box30373_12_gram30_run : box30373_12_gram28_right.bind (run row30373Orientation.signs 90 0xa2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b6a084a0818490ba80b78084508150b297b097a0848093978398538490b780845095109210b0977285825343924091a0818490b7808150923091303210b097809397839853b78031509510b09780939783985370534251405154903190985092509150215095309510) = box30373_12_gram30_run64 :=
  run_from_eq row30373Orientation.signs 32 58 0xa2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b6a084a0818490ba80b78084508150b297b097a0848093978398538490b780845095109210b0977285825343924091a0818490b7808150923091303210b097809397839853b78031509510b09780939783985370534251405154903190985092509150215095309510 box30373_12_gram30_run0_eq (run_from_eq row30373Orientation.signs 32 26 0xa2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b6a084a0818490ba80b78084508150b297b097a0848093978398538490b780845095109210b0977285 box30373_12_gram30_run32_eq (box30373_12_gram30_run64_eq))

private def box30373_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram30_run64 0 0 0 9 (157737509960910) false).map Grid.toRows)
private def box30373_12_gram30_left : Option (Grid 12) := box30373_12_gram30_leftRows.map Grid.ofRows
private theorem box30373_12_gram30_left_eq : splitChild? row30373Orientation.signs box30373_12_gram30_run64 0 0 0 9 (157737509960910) false = box30373_12_gram30_left := by decide +kernel

private def box30373_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram30_run64 0 0 0 9 (157737509960910) true).map Grid.toRows)
private def box30373_12_gram30_right : Option (Grid 12) := box30373_12_gram30_rightRows.map Grid.ofRows
private theorem box30373_12_gram30_right_eq : splitChild? row30373Orientation.signs box30373_12_gram30_run64 0 0 0 9 (157737509960910) true = box30373_12_gram30_right := by decide +kernel

private def box30373_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram30_left.bind (run row30373Orientation.signs 32 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a180a870b297b097a2b6a194a972a072a942a081ba80b780b097a2b67285a1948093978398538253a972a072a942a081ba80b78071808150923095103210b097a2b6a1948093a983978398539253a972a372a072a0814251423154903190ba809530923091309510))).map Grid.toRows)
private def box30373_12_gram31_run0 : Option (Grid 12) := box30373_12_gram31_run0Rows.map Grid.ofRows
private theorem box30373_12_gram31_run0_eq : (box30373_12_gram30_left.bind (run row30373Orientation.signs 32 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a180a870b297b097a2b6a194a972a072a942a081ba80b780b097a2b67285a1948093978398538253a972a072a942a081ba80b78071808150923095103210b097a2b6a1948093a983978398539253a972a372a072a0814251423154903190ba809530923091309510)) = box30373_12_gram31_run0 := by decide +kernel

private def box30373_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram31_run0.bind (run row30373Orientation.signs 31 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a180a870b297b097a2b6a194a972a072a942a081ba80b780b097a2b67285a1948093978398538253))).map Grid.toRows)
private def box30373_12_gram31_run32 : Option (Grid 12) := box30373_12_gram31_run32Rows.map Grid.ofRows
private theorem box30373_12_gram31_run32_eq : (box30373_12_gram31_run0.bind (run row30373Orientation.signs 31 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a180a870b297b097a2b6a194a972a072a942a081ba80b780b097a2b67285a1948093978398538253)) = box30373_12_gram31_run32 := by decide +kernel

private theorem box30373_12_gram31_run : box30373_12_gram30_left.bind (run row30373Orientation.signs 63 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a180a870b297b097a2b6a194a972a072a942a081ba80b780b097a2b67285a1948093978398538253a972a072a942a081ba80b78071808150923095103210b097a2b6a1948093a983978398539253a972a372a072a0814251423154903190ba809530923091309510) = box30373_12_gram31_run32 :=
  run_from_eq row30373Orientation.signs 32 31 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a180a870b297b097a2b6a194a972a072a942a081ba80b780b097a2b67285a1948093978398538253a972a072a942a081ba80b78071808150923095103210b097a2b6a1948093a983978398539253a972a372a072a0814251423154903190ba809530923091309510 box30373_12_gram31_run0_eq (box30373_12_gram31_run32_eq)

def box30373_12_gram31 : Tree 12 := .close 63 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a180a870b297b097a2b6a194a972a072a942a081ba80b780b097a2b67285a1948093978398538253a972a072a942a081ba80b78071808150923095103210b097a2b6a1948093a983978398539253a972a372a072a0814251423154903190ba809530923091309510
private theorem box30373_12_gram31_checked : box30373_12_gram31.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram31_run (by decide +kernel)

private def box30373_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram30_right.bind (run row30373Orientation.signs 32 0xb2a6ba94a2434392a972a372a3424231b4809210321084b942a7b297b097a2b6215374924392ba71b431843142318490b780b180718092103210b39842a7b197b097a2b6a194809397839853925381537153215374924392a972a942409142313190ba80b18092509530913095109210))).map Grid.toRows)
private def box30373_12_gram32_run0 : Option (Grid 12) := box30373_12_gram32_run0Rows.map Grid.ofRows
private theorem box30373_12_gram32_run0_eq : (box30373_12_gram30_right.bind (run row30373Orientation.signs 32 0xb2a6ba94a2434392a972a372a3424231b4809210321084b942a7b297b097a2b6215374924392ba71b431843142318490b780b180718092103210b39842a7b197b097a2b6a194809397839853925381537153215374924392a972a942409142313190ba80b18092509530913095109210)) = box30373_12_gram32_run0 := by decide +kernel

private def box30373_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram32_run0.bind (run row30373Orientation.signs 24 0xb2a6ba94a2434392a972a372a3424231b4809210321084b942a7b297b097a2b6215374924392ba71b431843142318490))).map Grid.toRows)
private def box30373_12_gram32_run32 : Option (Grid 12) := box30373_12_gram32_run32Rows.map Grid.ofRows
private theorem box30373_12_gram32_run32_eq : (box30373_12_gram32_run0.bind (run row30373Orientation.signs 24 0xb2a6ba94a2434392a972a372a3424231b4809210321084b942a7b297b097a2b6215374924392ba71b431843142318490)) = box30373_12_gram32_run32 := by decide +kernel

private theorem box30373_12_gram32_run : box30373_12_gram30_right.bind (run row30373Orientation.signs 56 0xb2a6ba94a2434392a972a372a3424231b4809210321084b942a7b297b097a2b6215374924392ba71b431843142318490b780b180718092103210b39842a7b197b097a2b6a194809397839853925381537153215374924392a972a942409142313190ba80b18092509530913095109210) = box30373_12_gram32_run32 :=
  run_from_eq row30373Orientation.signs 32 24 0xb2a6ba94a2434392a972a372a3424231b4809210321084b942a7b297b097a2b6215374924392ba71b431843142318490b780b180718092103210b39842a7b197b097a2b6a194809397839853925381537153215374924392a972a942409142313190ba80b18092509530913095109210 box30373_12_gram32_run0_eq (box30373_12_gram32_run32_eq)

def box30373_12_gram32 : Tree 12 := .close 56 0xb2a6ba94a2434392a972a372a3424231b4809210321084b942a7b297b097a2b6215374924392ba71b431843142318490b780b180718092103210b39842a7b197b097a2b6a194809397839853925381537153215374924392a972a942409142313190ba80b18092509530913095109210
private theorem box30373_12_gram32_checked : box30373_12_gram32.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram32_run (by decide +kernel)

def box30373_12_gram30 : Tree 12 := .split 90 0xa2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b6a084a0818490ba80b78084508150b297b097a0848093978398538490b780845095109210b0977285825343924091a0818490b7808150923091303210b097809397839853b78031509510b09780939783985370534251405154903190985092509150215095309510 0 9 (157737509960910) box30373_12_gram31 box30373_12_gram32
private theorem box30373_12_gram30_checked : box30373_12_gram30.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram30_run box30373_12_gram30_left_eq box30373_12_gram30_right_eq box30373_12_gram31_checked box30373_12_gram32_checked

def box30373_12_gram28 : Tree 12 := .split 6 0x918098539172925095309210 0 5 (83929424102467) box30373_12_gram29 box30373_12_gram30
private theorem box30373_12_gram28_checked : box30373_12_gram28.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram28_run box30373_12_gram28_left_eq box30373_12_gram28_right_eq box30373_12_gram29_checked box30373_12_gram30_checked

def box30373_12_gram20 : Tree 12 := .split 9 0x328571808250821080737053708580532150 0 9 (147566901967364) box30373_12_gram21 box30373_12_gram28
private theorem box30373_12_gram20_checked : box30373_12_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram20_run box30373_12_gram20_left_eq box30373_12_gram20_right_eq box30373_12_gram21_checked box30373_12_gram28_checked

def box30373_12_gram18 : Tree 12 := .split 0 0x0 0 5 (64815669896464) box30373_12_gram19 box30373_12_gram20
private theorem box30373_12_gram18_checked : box30373_12_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram18_run box30373_12_gram18_left_eq box30373_12_gram18_right_eq box30373_12_gram19_checked box30373_12_gram20_checked

private theorem box30373_12_gram33_run : box30373_12_gram17_right.bind (run row30373Orientation.signs 0 0x0) = box30373_12_gram17_right :=
  run_from_zero row30373Orientation.signs 0 box30373_12_gram17_right

private def box30373_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram17_right 0 0 0 5 (64815669896464) false).map Grid.toRows)
private def box30373_12_gram33_left : Option (Grid 12) := box30373_12_gram33_leftRows.map Grid.ofRows
private theorem box30373_12_gram33_left_eq : splitChild? row30373Orientation.signs box30373_12_gram17_right 0 0 0 5 (64815669896464) false = box30373_12_gram33_left := by decide +kernel

private def box30373_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram17_right 0 0 0 5 (64815669896464) true).map Grid.toRows)
private def box30373_12_gram33_right : Option (Grid 12) := box30373_12_gram33_rightRows.map Grid.ofRows
private theorem box30373_12_gram33_right_eq : splitChild? row30373Orientation.signs box30373_12_gram17_right 0 0 0 5 (64815669896464) true = box30373_12_gram33_right := by decide +kernel

private def box30373_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram33_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_12_gram34_run0 : Option (Grid 12) := box30373_12_gram34_run0Rows.map Grid.ofRows
private theorem box30373_12_gram34_run0_eq : (box30373_12_gram33_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_12_gram34_run0 := by decide +kernel

private theorem box30373_12_gram34_run : box30373_12_gram33_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_12_gram34_run0 :=
  box30373_12_gram34_run0_eq

def box30373_12_gram34 : Tree 12 := .close 1 0x2150
private theorem box30373_12_gram34_checked : box30373_12_gram34.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram34_run (by decide +kernel)

private def box30373_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram33_right.bind (run row30373Orientation.signs 22 0x9172921091729210728582539172718082509230728532858073825370538210708598539253805321509530))).map Grid.toRows)
private def box30373_12_gram35_run0 : Option (Grid 12) := box30373_12_gram35_run0Rows.map Grid.ofRows
private theorem box30373_12_gram35_run0_eq : (box30373_12_gram33_right.bind (run row30373Orientation.signs 22 0x9172921091729210728582539172718082509230728532858073825370538210708598539253805321509530)) = box30373_12_gram35_run0 := by decide +kernel

private theorem box30373_12_gram35_run : box30373_12_gram33_right.bind (run row30373Orientation.signs 22 0x9172921091729210728582539172718082509230728532858073825370538210708598539253805321509530) = box30373_12_gram35_run0 :=
  box30373_12_gram35_run0_eq

private def box30373_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram35_run0 0 0 0 9 (188249333941548) false).map Grid.toRows)
private def box30373_12_gram35_left : Option (Grid 12) := box30373_12_gram35_leftRows.map Grid.ofRows
private theorem box30373_12_gram35_left_eq : splitChild? row30373Orientation.signs box30373_12_gram35_run0 0 0 0 9 (188249333941548) false = box30373_12_gram35_left := by decide +kernel

private def box30373_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram35_run0 0 0 0 9 (188249333941548) true).map Grid.toRows)
private def box30373_12_gram35_right : Option (Grid 12) := box30373_12_gram35_rightRows.map Grid.ofRows
private theorem box30373_12_gram35_right_eq : splitChild? row30373Orientation.signs box30373_12_gram35_run0 0 0 0 9 (188249333941548) true = box30373_12_gram35_right := by decide +kernel

private def box30373_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram35_left.bind (run row30373Orientation.signs 2 0x91809810))).map Grid.toRows)
private def box30373_12_gram36_run0 : Option (Grid 12) := box30373_12_gram36_run0Rows.map Grid.ofRows
private theorem box30373_12_gram36_run0_eq : (box30373_12_gram35_left.bind (run row30373Orientation.signs 2 0x91809810)) = box30373_12_gram36_run0 := by decide +kernel

private theorem box30373_12_gram36_run : box30373_12_gram35_left.bind (run row30373Orientation.signs 2 0x91809810) = box30373_12_gram36_run0 :=
  box30373_12_gram36_run0_eq

private def box30373_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram36_run0 0 0 0 5 (83929424102467) false).map Grid.toRows)
private def box30373_12_gram36_left : Option (Grid 12) := box30373_12_gram36_leftRows.map Grid.ofRows
private theorem box30373_12_gram36_left_eq : splitChild? row30373Orientation.signs box30373_12_gram36_run0 0 0 0 5 (83929424102467) false = box30373_12_gram36_left := by decide +kernel

private def box30373_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram36_run0 0 0 0 5 (83929424102467) true).map Grid.toRows)
private def box30373_12_gram36_right : Option (Grid 12) := box30373_12_gram36_rightRows.map Grid.ofRows
private theorem box30373_12_gram36_right_eq : splitChild? row30373Orientation.signs box30373_12_gram36_run0 0 0 0 5 (83929424102467) true = box30373_12_gram36_right := by decide +kernel

private def box30373_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram36_left.bind (run row30373Orientation.signs 4 0x9051915095309510))).map Grid.toRows)
private def box30373_12_gram37_run0 : Option (Grid 12) := box30373_12_gram37_run0Rows.map Grid.ofRows
private theorem box30373_12_gram37_run0_eq : (box30373_12_gram36_left.bind (run row30373Orientation.signs 4 0x9051915095309510)) = box30373_12_gram37_run0 := by decide +kernel

private theorem box30373_12_gram37_run : box30373_12_gram36_left.bind (run row30373Orientation.signs 4 0x9051915095309510) = box30373_12_gram37_run0 :=
  box30373_12_gram37_run0_eq

def box30373_12_gram37 : Tree 12 := .close 4 0x9051915095309510
private theorem box30373_12_gram37_checked : box30373_12_gram37.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram37_run (by decide +kernel)

private def box30373_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram36_right.bind (run row30373Orientation.signs 10 0x9530951050939051953095109051915095309510))).map Grid.toRows)
private def box30373_12_gram38_run0 : Option (Grid 12) := box30373_12_gram38_run0Rows.map Grid.ofRows
private theorem box30373_12_gram38_run0_eq : (box30373_12_gram36_right.bind (run row30373Orientation.signs 10 0x9530951050939051953095109051915095309510)) = box30373_12_gram38_run0 := by decide +kernel

private theorem box30373_12_gram38_run : box30373_12_gram36_right.bind (run row30373Orientation.signs 10 0x9530951050939051953095109051915095309510) = box30373_12_gram38_run0 :=
  box30373_12_gram38_run0_eq

def box30373_12_gram38 : Tree 12 := .close 10 0x9530951050939051953095109051915095309510
private theorem box30373_12_gram38_checked : box30373_12_gram38.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram38_run (by decide +kernel)

def box30373_12_gram36 : Tree 12 := .split 2 0x91809810 0 5 (83929424102467) box30373_12_gram37 box30373_12_gram38
private theorem box30373_12_gram36_checked : box30373_12_gram36.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram36_run box30373_12_gram36_left_eq box30373_12_gram36_right_eq box30373_12_gram37_checked box30373_12_gram38_checked

private def box30373_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram35_right.bind (run row30373Orientation.signs 10 0x9051915095105093905395109152925095309510))).map Grid.toRows)
private def box30373_12_gram39_run0 : Option (Grid 12) := box30373_12_gram39_run0Rows.map Grid.ofRows
private theorem box30373_12_gram39_run0_eq : (box30373_12_gram35_right.bind (run row30373Orientation.signs 10 0x9051915095105093905395109152925095309510)) = box30373_12_gram39_run0 := by decide +kernel

private theorem box30373_12_gram39_run : box30373_12_gram35_right.bind (run row30373Orientation.signs 10 0x9051915095105093905395109152925095309510) = box30373_12_gram39_run0 :=
  box30373_12_gram39_run0_eq

def box30373_12_gram39 : Tree 12 := .close 10 0x9051915095105093905395109152925095309510
private theorem box30373_12_gram39_checked : box30373_12_gram39.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram39_run (by decide +kernel)

def box30373_12_gram35 : Tree 12 := .split 22 0x9172921091729210728582539172718082509230728532858073825370538210708598539253805321509530 0 9 (188249333941548) box30373_12_gram36 box30373_12_gram39
private theorem box30373_12_gram35_checked : box30373_12_gram35.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram35_run box30373_12_gram35_left_eq box30373_12_gram35_right_eq box30373_12_gram36_checked box30373_12_gram39_checked

def box30373_12_gram33 : Tree 12 := .split 0 0x0 0 5 (64815669896464) box30373_12_gram34 box30373_12_gram35
private theorem box30373_12_gram33_checked : box30373_12_gram33.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram33_run box30373_12_gram33_left_eq box30373_12_gram33_right_eq box30373_12_gram34_checked box30373_12_gram35_checked

def box30373_12_gram17 : Tree 12 := .split 0 0x0 0 9 (167908117954456) box30373_12_gram18 box30373_12_gram33
theorem box30373_12_gram17_checked : box30373_12_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram17_run box30373_12_gram17_left_eq box30373_12_gram17_right_eq box30373_12_gram18_checked box30373_12_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
