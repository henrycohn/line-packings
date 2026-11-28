module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box07.Bounds

/-! # Gram checks for row 30373 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30373_7_gram9_run : box30373_7_gram8_left.bind (run row30373Orientation.signs 0 0x0) = box30373_7_gram8_left :=
  run_from_zero row30373Orientation.signs 0 box30373_7_gram8_left

private def box30373_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram8_left 0 0 0 9 (164288144777968) false).map Grid.toRows)
private def box30373_7_gram9_left : Option (Grid 12) := box30373_7_gram9_leftRows.map Grid.ofRows
private theorem box30373_7_gram9_left_eq : splitChild? row30373Orientation.signs box30373_7_gram8_left 0 0 0 9 (164288144777968) false = box30373_7_gram9_left := by decide +kernel

private def box30373_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram8_left 0 0 0 9 (164288144777968) true).map Grid.toRows)
private def box30373_7_gram9_right : Option (Grid 12) := box30373_7_gram9_rightRows.map Grid.ofRows
private theorem box30373_7_gram9_right_eq : splitChild? row30373Orientation.signs box30373_7_gram8_left 0 0 0 9 (164288144777968) true = box30373_7_gram9_right := by decide +kernel

private theorem box30373_7_gram10_run : box30373_7_gram9_left.bind (run row30373Orientation.signs 0 0x0) = box30373_7_gram9_left :=
  run_from_zero row30373Orientation.signs 0 box30373_7_gram9_left

private def box30373_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram9_left 0 0 0 5 (62564718581196) false).map Grid.toRows)
private def box30373_7_gram10_left : Option (Grid 12) := box30373_7_gram10_leftRows.map Grid.ofRows
private theorem box30373_7_gram10_left_eq : splitChild? row30373Orientation.signs box30373_7_gram9_left 0 0 0 5 (62564718581196) false = box30373_7_gram10_left := by decide +kernel

private def box30373_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram9_left 0 0 0 5 (62564718581196) true).map Grid.toRows)
private def box30373_7_gram10_right : Option (Grid 12) := box30373_7_gram10_rightRows.map Grid.ofRows
private theorem box30373_7_gram10_right_eq : splitChild? row30373Orientation.signs box30373_7_gram9_left 0 0 0 5 (62564718581196) true = box30373_7_gram10_right := by decide +kernel

private def box30373_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram10_left.bind (run row30373Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box30373_7_gram11_run0 : Option (Grid 12) := box30373_7_gram11_run0Rows.map Grid.ofRows
private theorem box30373_7_gram11_run0_eq : (box30373_7_gram10_left.bind (run row30373Orientation.signs 2 0x50212150)) = box30373_7_gram11_run0 := by decide +kernel

private theorem box30373_7_gram11_run : box30373_7_gram10_left.bind (run row30373Orientation.signs 2 0x50212150) = box30373_7_gram11_run0 :=
  box30373_7_gram11_run0_eq

def box30373_7_gram11 : Tree 12 := .close 2 0x50212150
private theorem box30373_7_gram11_checked : box30373_7_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram11_run (by decide +kernel)

private def box30373_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram10_right.bind (run row30373Orientation.signs 15 0x728582533270728582538210328580737053821070859853805321509530))).map Grid.toRows)
private def box30373_7_gram12_run0 : Option (Grid 12) := box30373_7_gram12_run0Rows.map Grid.ofRows
private theorem box30373_7_gram12_run0_eq : (box30373_7_gram10_right.bind (run row30373Orientation.signs 15 0x728582533270728582538210328580737053821070859853805321509530)) = box30373_7_gram12_run0 := by decide +kernel

private theorem box30373_7_gram12_run : box30373_7_gram10_right.bind (run row30373Orientation.signs 15 0x728582533270728582538210328580737053821070859853805321509530) = box30373_7_gram12_run0 :=
  box30373_7_gram12_run0_eq

private def box30373_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram12_run0 0 0 0 9 (143060531969964) false).map Grid.toRows)
private def box30373_7_gram12_left : Option (Grid 12) := box30373_7_gram12_leftRows.map Grid.ofRows
private theorem box30373_7_gram12_left_eq : splitChild? row30373Orientation.signs box30373_7_gram12_run0 0 0 0 9 (143060531969964) false = box30373_7_gram12_left := by decide +kernel

private def box30373_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram12_run0 0 0 0 9 (143060531969964) true).map Grid.toRows)
private def box30373_7_gram12_right : Option (Grid 12) := box30373_7_gram12_rightRows.map Grid.ofRows
private theorem box30373_7_gram12_right_eq : splitChild? row30373Orientation.signs box30373_7_gram12_run0 0 0 0 9 (143060531969964) true = box30373_7_gram12_right := by decide +kernel

private def box30373_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram12_left.bind (run row30373Orientation.signs 13 0x72858253a0724051549032103190915095324091918098709210))).map Grid.toRows)
private def box30373_7_gram13_run0 : Option (Grid 12) := box30373_7_gram13_run0Rows.map Grid.ofRows
private theorem box30373_7_gram13_run0_eq : (box30373_7_gram12_left.bind (run row30373Orientation.signs 13 0x72858253a0724051549032103190915095324091918098709210)) = box30373_7_gram13_run0 := by decide +kernel

private theorem box30373_7_gram13_run : box30373_7_gram12_left.bind (run row30373Orientation.signs 13 0x72858253a0724051549032103190915095324091918098709210) = box30373_7_gram13_run0 :=
  box30373_7_gram13_run0_eq

private def box30373_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram13_run0 0 0 0 5 (83273777135404) false).map Grid.toRows)
private def box30373_7_gram13_left : Option (Grid 12) := box30373_7_gram13_leftRows.map Grid.ofRows
private theorem box30373_7_gram13_left_eq : splitChild? row30373Orientation.signs box30373_7_gram13_run0 0 0 0 5 (83273777135404) false = box30373_7_gram13_left := by decide +kernel

private def box30373_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram13_run0 0 0 0 5 (83273777135404) true).map Grid.toRows)
private def box30373_7_gram13_right : Option (Grid 12) := box30373_7_gram13_rightRows.map Grid.ofRows
private theorem box30373_7_gram13_right_eq : splitChild? row30373Orientation.signs box30373_7_gram13_run0 0 0 0 5 (83273777135404) true = box30373_7_gram13_right := by decide +kernel

private def box30373_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram13_left.bind (run row30373Orientation.signs 10 0x1053503131503120507370533152703232502150))).map Grid.toRows)
private def box30373_7_gram14_run0 : Option (Grid 12) := box30373_7_gram14_run0Rows.map Grid.ofRows
private theorem box30373_7_gram14_run0_eq : (box30373_7_gram13_left.bind (run row30373Orientation.signs 10 0x1053503131503120507370533152703232502150)) = box30373_7_gram14_run0 := by decide +kernel

private theorem box30373_7_gram14_run : box30373_7_gram13_left.bind (run row30373Orientation.signs 10 0x1053503131503120507370533152703232502150) = box30373_7_gram14_run0 :=
  box30373_7_gram14_run0_eq

def box30373_7_gram14 : Tree 12 := .close 10 0x1053503131503120507370533152703232502150
private theorem box30373_7_gram14_checked : box30373_7_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram14_run (by decide +kernel)

private def box30373_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram13_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba807180b297b097a2b6a194a98397839853a972a372a07295327032a081ba80a2b67285a194a9838253a372a072ba80923091307130321092b7a2b6a084a0818490ba808450815031508430b297b097728597838073985382537053a0814251405154903190925032509150815021509530))).map Grid.toRows)
private def box30373_7_gram15_run0 : Option (Grid 12) := box30373_7_gram15_run0Rows.map Grid.ofRows
private theorem box30373_7_gram15_run0_eq : (box30373_7_gram13_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba807180b297b097a2b6a194a98397839853a972a372a07295327032a081ba80a2b67285a194a9838253a372a072ba80923091307130321092b7a2b6a084a0818490ba808450815031508430b297b097728597838073985382537053a0814251405154903190925032509150815021509530)) = box30373_7_gram15_run0 := by decide +kernel

private def box30373_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram15_run0.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba807180b297b097a2b6a194a98397839853a972a372a07295327032a081ba80a2b67285a194a9838253a372a072ba809230))).map Grid.toRows)
private def box30373_7_gram15_run32 : Option (Grid 12) := box30373_7_gram15_run32Rows.map Grid.ofRows
private theorem box30373_7_gram15_run32_eq : (box30373_7_gram15_run0.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba807180b297b097a2b6a194a98397839853a972a372a07295327032a081ba80a2b67285a194a9838253a372a072ba809230)) = box30373_7_gram15_run32 := by decide +kernel

private def box30373_7_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram15_run32.bind (run row30373Orientation.signs 2 0x21a7a2b6))).map Grid.toRows)
private def box30373_7_gram15_run64 : Option (Grid 12) := box30373_7_gram15_run64Rows.map Grid.ofRows
private theorem box30373_7_gram15_run64_eq : (box30373_7_gram15_run32.bind (run row30373Orientation.signs 2 0x21a7a2b6)) = box30373_7_gram15_run64 := by decide +kernel

private theorem box30373_7_gram15_run : box30373_7_gram13_right.bind (run row30373Orientation.signs 66 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba807180b297b097a2b6a194a98397839853a972a372a07295327032a081ba80a2b67285a194a9838253a372a072ba80923091307130321092b7a2b6a084a0818490ba808450815031508430b297b097728597838073985382537053a0814251405154903190925032509150815021509530) = box30373_7_gram15_run64 :=
  run_from_eq row30373Orientation.signs 32 34 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba807180b297b097a2b6a194a98397839853a972a372a07295327032a081ba80a2b67285a194a9838253a372a072ba80923091307130321092b7a2b6a084a0818490ba808450815031508430b297b097728597838073985382537053a0814251405154903190925032509150815021509530 box30373_7_gram15_run0_eq (run_from_eq row30373Orientation.signs 32 2 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba807180b297b097a2b6a194a98397839853a972a372a07295327032a081ba80a2b67285a194a9838253a372a072ba809230 box30373_7_gram15_run32_eq (box30373_7_gram15_run64_eq))

def box30373_7_gram15 : Tree 12 := .close 66 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba807180b297b097a2b6a194a98397839853a972a372a07295327032a081ba80a2b67285a194a9838253a372a072ba80923091307130321092b7a2b6a084a0818490ba808450815031508430b297b097728597838073985382537053a0814251405154903190925032509150815021509530
private theorem box30373_7_gram15_checked : box30373_7_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box30373_7_gram15_run (by decide +kernel)

def box30373_7_gram13 : Tree 12 := .split 13 0x72858253a0724051549032103190915095324091918098709210 0 5 (83273777135404) box30373_7_gram14 box30373_7_gram15
private theorem box30373_7_gram13_checked : box30373_7_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box30373_7_gram13_run box30373_7_gram13_left_eq box30373_7_gram13_right_eq box30373_7_gram14_checked box30373_7_gram15_checked

private def box30373_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram12_right.bind (run row30373Orientation.signs 32 0x809398539541549091808093985395415490918080939853954154909180954154908093985395415490b172409191807180b29780939783985392539530981095109210))).map Grid.toRows)
private def box30373_7_gram16_run0 : Option (Grid 12) := box30373_7_gram16_run0Rows.map Grid.ofRows
private theorem box30373_7_gram16_run0_eq : (box30373_7_gram12_right.bind (run row30373Orientation.signs 32 0x809398539541549091808093985395415490918080939853954154909180954154908093985395415490b172409191807180b29780939783985392539530981095109210)) = box30373_7_gram16_run0 := by decide +kernel

private def box30373_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram16_run0.bind (run row30373Orientation.signs 2 0x80939853))).map Grid.toRows)
private def box30373_7_gram16_run32 : Option (Grid 12) := box30373_7_gram16_run32Rows.map Grid.ofRows
private theorem box30373_7_gram16_run32_eq : (box30373_7_gram16_run0.bind (run row30373Orientation.signs 2 0x80939853)) = box30373_7_gram16_run32 := by decide +kernel

private theorem box30373_7_gram16_run : box30373_7_gram12_right.bind (run row30373Orientation.signs 34 0x809398539541549091808093985395415490918080939853954154909180954154908093985395415490b172409191807180b29780939783985392539530981095109210) = box30373_7_gram16_run32 :=
  run_from_eq row30373Orientation.signs 32 2 0x809398539541549091808093985395415490918080939853954154909180954154908093985395415490b172409191807180b29780939783985392539530981095109210 box30373_7_gram16_run0_eq (box30373_7_gram16_run32_eq)

private def box30373_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram16_run32 0 0 0 5 (83273777135404) false).map Grid.toRows)
private def box30373_7_gram16_left : Option (Grid 12) := box30373_7_gram16_leftRows.map Grid.ofRows
private theorem box30373_7_gram16_left_eq : splitChild? row30373Orientation.signs box30373_7_gram16_run32 0 0 0 5 (83273777135404) false = box30373_7_gram16_left := by decide +kernel

private def box30373_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram16_run32 0 0 0 5 (83273777135404) true).map Grid.toRows)
private def box30373_7_gram16_right : Option (Grid 12) := box30373_7_gram16_rightRows.map Grid.ofRows
private theorem box30373_7_gram16_right_eq : splitChild? row30373Orientation.signs box30373_7_gram16_run32 0 0 0 5 (83273777135404) true = box30373_7_gram16_right := by decide +kernel

private def box30373_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram16_left.bind (run row30373Orientation.signs 7 0x5031319031509051319091509530))).map Grid.toRows)
private def box30373_7_gram17_run0 : Option (Grid 12) := box30373_7_gram17_run0Rows.map Grid.ofRows
private theorem box30373_7_gram17_run0_eq : (box30373_7_gram16_left.bind (run row30373Orientation.signs 7 0x5031319031509051319091509530)) = box30373_7_gram17_run0 := by decide +kernel

private theorem box30373_7_gram17_run : box30373_7_gram16_left.bind (run row30373Orientation.signs 7 0x5031319031509051319091509530) = box30373_7_gram17_run0 :=
  box30373_7_gram17_run0_eq

def box30373_7_gram17 : Tree 12 := .close 7 0x5031319031509051319091509530
private theorem box30373_7_gram17_checked : box30373_7_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram17_run (by decide +kernel)

private def box30373_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram16_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a67285a194a9838253a2434392a372a942a3424391ba81b180718081509130321042a7b297b197a2b6a1848093a983978398537492a372ba8142318490b780b1807180845081503150843095109210b297b197b0977285a1948093a98397839853925382537053425140515490439031907180325091508150215095309510))).map Grid.toRows)
private def box30373_7_gram18_run0 : Option (Grid 12) := box30373_7_gram18_run0Rows.map Grid.ofRows
private theorem box30373_7_gram18_run0_eq : (box30373_7_gram16_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a67285a194a9838253a2434392a372a942a3424391ba81b180718081509130321042a7b297b197a2b6a1848093a983978398537492a372ba8142318490b780b1807180845081503150843095109210b297b197b0977285a1948093a98397839853925382537053425140515490439031907180325091508150215095309510)) = box30373_7_gram18_run0 := by decide +kernel

private def box30373_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram18_run0.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a67285a194a9838253a2434392a372a942a3424391ba81b180718081509130321042a7b297b197a2b6a1848093a983978398537492a372ba8142318490b780))).map Grid.toRows)
private def box30373_7_gram18_run32 : Option (Grid 12) := box30373_7_gram18_run32Rows.map Grid.ofRows
private theorem box30373_7_gram18_run32_eq : (box30373_7_gram18_run0.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a67285a194a9838253a2434392a372a942a3424391ba81b180718081509130321042a7b297b197a2b6a1848093a983978398537492a372ba8142318490b780)) = box30373_7_gram18_run32 := by decide +kernel

private def box30373_7_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram18_run32.bind (run row30373Orientation.signs 2 0x21a7a2b6))).map Grid.toRows)
private def box30373_7_gram18_run64 : Option (Grid 12) := box30373_7_gram18_run64Rows.map Grid.ofRows
private theorem box30373_7_gram18_run64_eq : (box30373_7_gram18_run32.bind (run row30373Orientation.signs 2 0x21a7a2b6)) = box30373_7_gram18_run64 := by decide +kernel

private theorem box30373_7_gram18_run : box30373_7_gram16_right.bind (run row30373Orientation.signs 66 0x21a7a2b6b2a67285a194a9838253a2434392a372a942a3424391ba81b180718081509130321042a7b297b197a2b6a1848093a983978398537492a372ba8142318490b780b1807180845081503150843095109210b297b197b0977285a1948093a98397839853925382537053425140515490439031907180325091508150215095309510) = box30373_7_gram18_run64 :=
  run_from_eq row30373Orientation.signs 32 34 0x21a7a2b6b2a67285a194a9838253a2434392a372a942a3424391ba81b180718081509130321042a7b297b197a2b6a1848093a983978398537492a372ba8142318490b780b1807180845081503150843095109210b297b197b0977285a1948093a98397839853925382537053425140515490439031907180325091508150215095309510 box30373_7_gram18_run0_eq (run_from_eq row30373Orientation.signs 32 2 0x21a7a2b6b2a67285a194a9838253a2434392a372a942a3424391ba81b180718081509130321042a7b297b197a2b6a1848093a983978398537492a372ba8142318490b780 box30373_7_gram18_run32_eq (box30373_7_gram18_run64_eq))

def box30373_7_gram18 : Tree 12 := .close 66 0x21a7a2b6b2a67285a194a9838253a2434392a372a942a3424391ba81b180718081509130321042a7b297b197a2b6a1848093a983978398537492a372ba8142318490b780b1807180845081503150843095109210b297b197b0977285a1948093a98397839853925382537053425140515490439031907180325091508150215095309510
private theorem box30373_7_gram18_checked : box30373_7_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box30373_7_gram18_run (by decide +kernel)

def box30373_7_gram16 : Tree 12 := .split 34 0x809398539541549091808093985395415490918080939853954154909180954154908093985395415490b172409191807180b29780939783985392539530981095109210 0 5 (83273777135404) box30373_7_gram17 box30373_7_gram18
private theorem box30373_7_gram16_checked : box30373_7_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box30373_7_gram16_run box30373_7_gram16_left_eq box30373_7_gram16_right_eq box30373_7_gram17_checked box30373_7_gram18_checked

def box30373_7_gram12 : Tree 12 := .split 15 0x728582533270728582538210328580737053821070859853805321509530 0 9 (143060531969964) box30373_7_gram13 box30373_7_gram16
private theorem box30373_7_gram12_checked : box30373_7_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box30373_7_gram12_run box30373_7_gram12_left_eq box30373_7_gram12_right_eq box30373_7_gram13_checked box30373_7_gram16_checked

def box30373_7_gram10 : Tree 12 := .split 0 0x0 0 5 (62564718581196) box30373_7_gram11 box30373_7_gram12
private theorem box30373_7_gram10_checked : box30373_7_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box30373_7_gram10_run box30373_7_gram10_left_eq box30373_7_gram10_right_eq box30373_7_gram11_checked box30373_7_gram12_checked

private theorem box30373_7_gram19_run : box30373_7_gram9_right.bind (run row30373Orientation.signs 0 0x0) = box30373_7_gram9_right :=
  run_from_zero row30373Orientation.signs 0 box30373_7_gram9_right

private def box30373_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram9_right 0 0 0 5 (62564718581196) false).map Grid.toRows)
private def box30373_7_gram19_left : Option (Grid 12) := box30373_7_gram19_leftRows.map Grid.ofRows
private theorem box30373_7_gram19_left_eq : splitChild? row30373Orientation.signs box30373_7_gram9_right 0 0 0 5 (62564718581196) false = box30373_7_gram19_left := by decide +kernel

private def box30373_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram9_right 0 0 0 5 (62564718581196) true).map Grid.toRows)
private def box30373_7_gram19_right : Option (Grid 12) := box30373_7_gram19_rightRows.map Grid.ofRows
private theorem box30373_7_gram19_right_eq : splitChild? row30373Orientation.signs box30373_7_gram9_right 0 0 0 5 (62564718581196) true = box30373_7_gram19_right := by decide +kernel

private def box30373_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram19_left.bind (run row30373Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box30373_7_gram20_run0 : Option (Grid 12) := box30373_7_gram20_run0Rows.map Grid.ofRows
private theorem box30373_7_gram20_run0_eq : (box30373_7_gram19_left.bind (run row30373Orientation.signs 2 0x50212150)) = box30373_7_gram20_run0 := by decide +kernel

private theorem box30373_7_gram20_run : box30373_7_gram19_left.bind (run row30373Orientation.signs 2 0x50212150) = box30373_7_gram20_run0 :=
  box30373_7_gram20_run0_eq

def box30373_7_gram20 : Tree 12 := .close 2 0x50212150
private theorem box30373_7_gram20_checked : box30373_7_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram20_run (by decide +kernel)

private def box30373_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram19_right.bind (run row30373Orientation.signs 8 0x91303180807370537085985380539530))).map Grid.toRows)
private def box30373_7_gram21_run0 : Option (Grid 12) := box30373_7_gram21_run0Rows.map Grid.ofRows
private theorem box30373_7_gram21_run0_eq : (box30373_7_gram19_right.bind (run row30373Orientation.signs 8 0x91303180807370537085985380539530)) = box30373_7_gram21_run0 := by decide +kernel

private theorem box30373_7_gram21_run : box30373_7_gram19_right.bind (run row30373Orientation.signs 8 0x91303180807370537085985380539530) = box30373_7_gram21_run0 :=
  box30373_7_gram21_run0_eq

private def box30373_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram21_run0 0 0 0 9 (185515757585972) false).map Grid.toRows)
private def box30373_7_gram21_left : Option (Grid 12) := box30373_7_gram21_leftRows.map Grid.ofRows
private theorem box30373_7_gram21_left_eq : splitChild? row30373Orientation.signs box30373_7_gram21_run0 0 0 0 9 (185515757585972) false = box30373_7_gram21_left := by decide +kernel

private def box30373_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram21_run0 0 0 0 9 (185515757585972) true).map Grid.toRows)
private def box30373_7_gram21_right : Option (Grid 12) := box30373_7_gram21_rightRows.map Grid.ofRows
private theorem box30373_7_gram21_right_eq : splitChild? row30373Orientation.signs box30373_7_gram21_run0 0 0 0 9 (185515757585972) true = box30373_7_gram21_right := by decide +kernel

private def box30373_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram21_left.bind (run row30373Orientation.signs 7 0x9051915095305093918095309510))).map Grid.toRows)
private def box30373_7_gram22_run0 : Option (Grid 12) := box30373_7_gram22_run0Rows.map Grid.ofRows
private theorem box30373_7_gram22_run0_eq : (box30373_7_gram21_left.bind (run row30373Orientation.signs 7 0x9051915095305093918095309510)) = box30373_7_gram22_run0 := by decide +kernel

private theorem box30373_7_gram22_run : box30373_7_gram21_left.bind (run row30373Orientation.signs 7 0x9051915095305093918095309510) = box30373_7_gram22_run0 :=
  box30373_7_gram22_run0_eq

def box30373_7_gram22 : Tree 12 := .close 7 0x9051915095305093918095309510
private theorem box30373_7_gram22_checked : box30373_7_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram22_run (by decide +kernel)

private def box30373_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram21_right.bind (run row30373Orientation.signs 2 0x90539510))).map Grid.toRows)
private def box30373_7_gram23_run0 : Option (Grid 12) := box30373_7_gram23_run0Rows.map Grid.ofRows
private theorem box30373_7_gram23_run0_eq : (box30373_7_gram21_right.bind (run row30373Orientation.signs 2 0x90539510)) = box30373_7_gram23_run0 := by decide +kernel

private theorem box30373_7_gram23_run : box30373_7_gram21_right.bind (run row30373Orientation.signs 2 0x90539510) = box30373_7_gram23_run0 :=
  box30373_7_gram23_run0_eq

def box30373_7_gram23 : Tree 12 := .close 2 0x90539510
private theorem box30373_7_gram23_checked : box30373_7_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box30373_7_gram23_run (by decide +kernel)

def box30373_7_gram21 : Tree 12 := .split 8 0x91303180807370537085985380539530 0 9 (185515757585972) box30373_7_gram22 box30373_7_gram23
private theorem box30373_7_gram21_checked : box30373_7_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box30373_7_gram21_run box30373_7_gram21_left_eq box30373_7_gram21_right_eq box30373_7_gram22_checked box30373_7_gram23_checked

def box30373_7_gram19 : Tree 12 := .split 0 0x0 0 5 (62564718581196) box30373_7_gram20 box30373_7_gram21
private theorem box30373_7_gram19_checked : box30373_7_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box30373_7_gram19_run box30373_7_gram19_left_eq box30373_7_gram19_right_eq box30373_7_gram20_checked box30373_7_gram21_checked

def box30373_7_gram9 : Tree 12 := .split 0 0x0 0 9 (164288144777968) box30373_7_gram10 box30373_7_gram19
theorem box30373_7_gram9_checked : box30373_7_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box30373_7_gram9_run box30373_7_gram9_left_eq box30373_7_gram9_right_eq box30373_7_gram10_checked box30373_7_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
