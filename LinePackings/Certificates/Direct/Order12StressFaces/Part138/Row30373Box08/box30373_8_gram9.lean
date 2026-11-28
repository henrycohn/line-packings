module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box08.Bounds

/-! # Gram checks for row 30373 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram8_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_8_gram9_run0 : Option (Grid 12) := box30373_8_gram9_run0Rows.map Grid.ofRows
private theorem box30373_8_gram9_run0_eq : (box30373_8_gram8_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_8_gram9_run0 := by decide +kernel

private theorem box30373_8_gram9_run : box30373_8_gram8_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_8_gram9_run0 :=
  box30373_8_gram9_run0_eq

private def box30373_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram9_run0 0 0 0 9 (165000623800119) false).map Grid.toRows)
private def box30373_8_gram9_left : Option (Grid 12) := box30373_8_gram9_leftRows.map Grid.ofRows
private theorem box30373_8_gram9_left_eq : splitChild? row30373Orientation.signs box30373_8_gram9_run0 0 0 0 9 (165000623800119) false = box30373_8_gram9_left := by decide +kernel

private def box30373_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram9_run0 0 0 0 9 (165000623800119) true).map Grid.toRows)
private def box30373_8_gram9_right : Option (Grid 12) := box30373_8_gram9_rightRows.map Grid.ofRows
private theorem box30373_8_gram9_right_eq : splitChild? row30373Orientation.signs box30373_8_gram9_run0 0 0 0 9 (165000623800119) true = box30373_8_gram9_right := by decide +kernel

private def box30373_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram9_left.bind (run row30373Orientation.signs 1 0x9210))).map Grid.toRows)
private def box30373_8_gram10_run0 : Option (Grid 12) := box30373_8_gram10_run0Rows.map Grid.ofRows
private theorem box30373_8_gram10_run0_eq : (box30373_8_gram9_left.bind (run row30373Orientation.signs 1 0x9210)) = box30373_8_gram10_run0 := by decide +kernel

private theorem box30373_8_gram10_run : box30373_8_gram9_left.bind (run row30373Orientation.signs 1 0x9210) = box30373_8_gram10_run0 :=
  box30373_8_gram10_run0_eq

private def box30373_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram10_run0 0 0 0 5 (63016036071739) false).map Grid.toRows)
private def box30373_8_gram10_left : Option (Grid 12) := box30373_8_gram10_leftRows.map Grid.ofRows
private theorem box30373_8_gram10_left_eq : splitChild? row30373Orientation.signs box30373_8_gram10_run0 0 0 0 5 (63016036071739) false = box30373_8_gram10_left := by decide +kernel

private def box30373_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram10_run0 0 0 0 5 (63016036071739) true).map Grid.toRows)
private def box30373_8_gram10_right : Option (Grid 12) := box30373_8_gram10_rightRows.map Grid.ofRows
private theorem box30373_8_gram10_right_eq : splitChild? row30373Orientation.signs box30373_8_gram10_run0 0 0 0 5 (63016036071739) true = box30373_8_gram10_right := by decide +kernel

private def box30373_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram10_left.bind (run row30373Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box30373_8_gram11_run0 : Option (Grid 12) := box30373_8_gram11_run0Rows.map Grid.ofRows
private theorem box30373_8_gram11_run0_eq : (box30373_8_gram10_left.bind (run row30373Orientation.signs 2 0x50212150)) = box30373_8_gram11_run0 := by decide +kernel

private theorem box30373_8_gram11_run : box30373_8_gram10_left.bind (run row30373Orientation.signs 2 0x50212150) = box30373_8_gram11_run0 :=
  box30373_8_gram11_run0_eq

def box30373_8_gram11 : Tree 12 := .close 2 0x50212150
private theorem box30373_8_gram11_checked : box30373_8_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box30373_8_gram11_run (by decide +kernel)

private def box30373_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram10_right.bind (run row30373Orientation.signs 12 0x9172718092b7328580737053825082107085985380539530))).map Grid.toRows)
private def box30373_8_gram12_run0 : Option (Grid 12) := box30373_8_gram12_run0Rows.map Grid.ofRows
private theorem box30373_8_gram12_run0_eq : (box30373_8_gram10_right.bind (run row30373Orientation.signs 12 0x9172718092b7328580737053825082107085985380539530)) = box30373_8_gram12_run0 := by decide +kernel

private theorem box30373_8_gram12_run : box30373_8_gram10_right.bind (run row30373Orientation.signs 12 0x9172718092b7328580737053825082107085985380539530) = box30373_8_gram12_run0 :=
  box30373_8_gram12_run0_eq

private def box30373_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram12_run0 0 0 0 9 (143944532549725) false).map Grid.toRows)
private def box30373_8_gram12_left : Option (Grid 12) := box30373_8_gram12_leftRows.map Grid.ofRows
private theorem box30373_8_gram12_left_eq : splitChild? row30373Orientation.signs box30373_8_gram12_run0 0 0 0 9 (143944532549725) false = box30373_8_gram12_left := by decide +kernel

private def box30373_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram12_run0 0 0 0 9 (143944532549725) true).map Grid.toRows)
private def box30373_8_gram12_right : Option (Grid 12) := box30373_8_gram12_rightRows.map Grid.ofRows
private theorem box30373_8_gram12_right_eq : splitChild? row30373Orientation.signs box30373_8_gram12_run0 0 0 0 9 (143944532549725) true = box30373_8_gram12_right := by decide +kernel

private def box30373_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram12_left.bind (run row30373Orientation.signs 12 0x321072858253a07240515490409131909150918098709530))).map Grid.toRows)
private def box30373_8_gram13_run0 : Option (Grid 12) := box30373_8_gram13_run0Rows.map Grid.ofRows
private theorem box30373_8_gram13_run0_eq : (box30373_8_gram12_left.bind (run row30373Orientation.signs 12 0x321072858253a07240515490409131909150918098709530)) = box30373_8_gram13_run0 := by decide +kernel

private theorem box30373_8_gram13_run : box30373_8_gram12_left.bind (run row30373Orientation.signs 12 0x321072858253a07240515490409131909150918098709530) = box30373_8_gram13_run0 :=
  box30373_8_gram13_run0_eq

private def box30373_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram13_run0 0 0 0 5 (83408536908562) false).map Grid.toRows)
private def box30373_8_gram13_left : Option (Grid 12) := box30373_8_gram13_leftRows.map Grid.ofRows
private theorem box30373_8_gram13_left_eq : splitChild? row30373Orientation.signs box30373_8_gram13_run0 0 0 0 5 (83408536908562) false = box30373_8_gram13_left := by decide +kernel

private def box30373_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram13_run0 0 0 0 5 (83408536908562) true).map Grid.toRows)
private def box30373_8_gram13_right : Option (Grid 12) := box30373_8_gram13_rightRows.map Grid.ofRows
private theorem box30373_8_gram13_right_eq : splitChild? row30373Orientation.signs box30373_8_gram13_run0 0 0 0 5 (83408536908562) true = box30373_8_gram13_right := by decide +kernel

private def box30373_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram13_left.bind (run row30373Orientation.signs 8 0x32753270723072858253705370323250))).map Grid.toRows)
private def box30373_8_gram14_run0 : Option (Grid 12) := box30373_8_gram14_run0Rows.map Grid.ofRows
private theorem box30373_8_gram14_run0_eq : (box30373_8_gram13_left.bind (run row30373Orientation.signs 8 0x32753270723072858253705370323250)) = box30373_8_gram14_run0 := by decide +kernel

private theorem box30373_8_gram14_run : box30373_8_gram13_left.bind (run row30373Orientation.signs 8 0x32753270723072858253705370323250) = box30373_8_gram14_run0 :=
  box30373_8_gram14_run0_eq

def box30373_8_gram14 : Tree 12 := .close 8 0x32753270723072858253705370323250
private theorem box30373_8_gram14_checked : box30373_8_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box30373_8_gram14_run (by decide +kernel)

private def box30373_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram13_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba80a2b6a194a972a072a942ba8092b742a7b297a2b6a072a081ba80b097a2b67285a194a084a9839783985382537492a972a372a0729532ba80845092309130321092b7a2b6a0818490ba80718081503150b297b09772858493978380739853825370534392a0814251405154903190925032509150815021509530))).map Grid.toRows)
private def box30373_8_gram15_run0 : Option (Grid 12) := box30373_8_gram15_run0Rows.map Grid.ofRows
private theorem box30373_8_gram15_run0_eq : (box30373_8_gram13_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba80a2b6a194a972a072a942ba8092b742a7b297a2b6a072a081ba80b097a2b67285a194a084a9839783985382537492a972a372a0729532ba80845092309130321092b7a2b6a0818490ba80718081503150b297b09772858493978380739853825370534392a0814251405154903190925032509150815021509530)) = box30373_8_gram15_run0 := by decide +kernel

private def box30373_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram15_run0.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba80a2b6a194a972a072a942ba8092b742a7b297a2b6a072a081ba80b097a2b67285a194a084a9839783985382537492a972a372a0729532ba808450))).map Grid.toRows)
private def box30373_8_gram15_run32 : Option (Grid 12) := box30373_8_gram15_run32Rows.map Grid.ofRows
private theorem box30373_8_gram15_run32_eq : (box30373_8_gram15_run0.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba80a2b6a194a972a072a942ba8092b742a7b297a2b6a072a081ba80b097a2b67285a194a084a9839783985382537492a972a372a0729532ba808450)) = box30373_8_gram15_run32 := by decide +kernel

private def box30373_8_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram15_run32.bind (run row30373Orientation.signs 7 0x21a7a2b6b2a6a19471a2a972ba62))).map Grid.toRows)
private def box30373_8_gram15_run64 : Option (Grid 12) := box30373_8_gram15_run64Rows.map Grid.ofRows
private theorem box30373_8_gram15_run64_eq : (box30373_8_gram15_run32.bind (run row30373Orientation.signs 7 0x21a7a2b6b2a6a19471a2a972ba62)) = box30373_8_gram15_run64 := by decide +kernel

private theorem box30373_8_gram15_run : box30373_8_gram13_right.bind (run row30373Orientation.signs 71 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba80a2b6a194a972a072a942ba8092b742a7b297a2b6a072a081ba80b097a2b67285a194a084a9839783985382537492a972a372a0729532ba80845092309130321092b7a2b6a0818490ba80718081503150b297b09772858493978380739853825370534392a0814251405154903190925032509150815021509530) = box30373_8_gram15_run64 :=
  run_from_eq row30373Orientation.signs 32 39 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba80a2b6a194a972a072a942ba8092b742a7b297a2b6a072a081ba80b097a2b67285a194a084a9839783985382537492a972a372a0729532ba80845092309130321092b7a2b6a0818490ba80718081503150b297b09772858493978380739853825370534392a0814251405154903190925032509150815021509530 box30373_8_gram15_run0_eq (run_from_eq row30373Orientation.signs 32 7 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba80a2b6a194a972a072a942ba8092b742a7b297a2b6a072a081ba80b097a2b67285a194a084a9839783985382537492a972a372a0729532ba808450 box30373_8_gram15_run32_eq (box30373_8_gram15_run64_eq))

def box30373_8_gram15 : Tree 12 := .close 71 0x21a7a2b6b2a6a19471a2a972ba62a942a271ba80a2b6a194a972a072a942ba8092b742a7b297a2b6a072a081ba80b097a2b67285a194a084a9839783985382537492a972a372a0729532ba80845092309130321092b7a2b6a0818490ba80718081503150b297b09772858493978380739853825370534392a0814251405154903190925032509150815021509530
private theorem box30373_8_gram15_checked : box30373_8_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box30373_8_gram15_run (by decide +kernel)

def box30373_8_gram13 : Tree 12 := .split 12 0x321072858253a07240515490409131909150918098709530 0 5 (83408536908562) box30373_8_gram14 box30373_8_gram15
private theorem box30373_8_gram13_checked : box30373_8_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box30373_8_gram13_run box30373_8_gram13_left_eq box30373_8_gram13_right_eq box30373_8_gram14_checked box30373_8_gram15_checked

private def box30373_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram12_right.bind (run row30373Orientation.signs 2 0x91809810))).map Grid.toRows)
private def box30373_8_gram16_run0 : Option (Grid 12) := box30373_8_gram16_run0Rows.map Grid.ofRows
private theorem box30373_8_gram16_run0_eq : (box30373_8_gram12_right.bind (run row30373Orientation.signs 2 0x91809810)) = box30373_8_gram16_run0 := by decide +kernel

private theorem box30373_8_gram16_run : box30373_8_gram12_right.bind (run row30373Orientation.signs 2 0x91809810) = box30373_8_gram16_run0 :=
  box30373_8_gram16_run0_eq

private def box30373_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram16_run0 0 0 0 5 (83408536908562) false).map Grid.toRows)
private def box30373_8_gram16_left : Option (Grid 12) := box30373_8_gram16_leftRows.map Grid.ofRows
private theorem box30373_8_gram16_left_eq : splitChild? row30373Orientation.signs box30373_8_gram16_run0 0 0 0 5 (83408536908562) false = box30373_8_gram16_left := by decide +kernel

private def box30373_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram16_run0 0 0 0 5 (83408536908562) true).map Grid.toRows)
private def box30373_8_gram16_right : Option (Grid 12) := box30373_8_gram16_rightRows.map Grid.ofRows
private theorem box30373_8_gram16_right_eq : splitChild? row30373Orientation.signs box30373_8_gram16_run0 0 0 0 5 (83408536908562) true = box30373_8_gram16_right := by decide +kernel

private def box30373_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram16_left.bind (run row30373Orientation.signs 13 0x9051503131503120509395415490319032509150215095309510))).map Grid.toRows)
private def box30373_8_gram17_run0 : Option (Grid 12) := box30373_8_gram17_run0Rows.map Grid.ofRows
private theorem box30373_8_gram17_run0_eq : (box30373_8_gram16_left.bind (run row30373Orientation.signs 13 0x9051503131503120509395415490319032509150215095309510)) = box30373_8_gram17_run0 := by decide +kernel

private theorem box30373_8_gram17_run : box30373_8_gram16_left.bind (run row30373Orientation.signs 13 0x9051503131503120509395415490319032509150215095309510) = box30373_8_gram17_run0 :=
  box30373_8_gram17_run0_eq

def box30373_8_gram17 : Tree 12 := .close 13 0x9051503131503120509395415490319032509150215095309510
private theorem box30373_8_gram17_checked : box30373_8_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box30373_8_gram17_run (by decide +kernel)

private def box30373_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram16_right.bind (run row30373Orientation.signs 32 0x91a4a983a372a172a2b672858253ba81b1807180815091303210b297b197b097a184a17480939783985384907490b780b1807180845081503150843095109210b09780939783985370534051549031909150215095309510))).map Grid.toRows)
private def box30373_8_gram18_run0 : Option (Grid 12) := box30373_8_gram18_run0Rows.map Grid.ofRows
private theorem box30373_8_gram18_run0_eq : (box30373_8_gram16_right.bind (run row30373Orientation.signs 32 0x91a4a983a372a172a2b672858253ba81b1807180815091303210b297b197b097a184a17480939783985384907490b780b1807180845081503150843095109210b09780939783985370534051549031909150215095309510)) = box30373_8_gram18_run0 := by decide +kernel

private def box30373_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram18_run0.bind (run row30373Orientation.signs 12 0x91a4a983a372a172a2b672858253ba81b180718081509130))).map Grid.toRows)
private def box30373_8_gram18_run32 : Option (Grid 12) := box30373_8_gram18_run32Rows.map Grid.ofRows
private theorem box30373_8_gram18_run32_eq : (box30373_8_gram18_run0.bind (run row30373Orientation.signs 12 0x91a4a983a372a172a2b672858253ba81b180718081509130)) = box30373_8_gram18_run32 := by decide +kernel

private theorem box30373_8_gram18_run : box30373_8_gram16_right.bind (run row30373Orientation.signs 44 0x91a4a983a372a172a2b672858253ba81b1807180815091303210b297b197b097a184a17480939783985384907490b780b1807180845081503150843095109210b09780939783985370534051549031909150215095309510) = box30373_8_gram18_run32 :=
  run_from_eq row30373Orientation.signs 32 12 0x91a4a983a372a172a2b672858253ba81b1807180815091303210b297b197b097a184a17480939783985384907490b780b1807180845081503150843095109210b09780939783985370534051549031909150215095309510 box30373_8_gram18_run0_eq (box30373_8_gram18_run32_eq)

def box30373_8_gram18 : Tree 12 := .close 44 0x91a4a983a372a172a2b672858253ba81b1807180815091303210b297b197b097a184a17480939783985384907490b780b1807180845081503150843095109210b09780939783985370534051549031909150215095309510
private theorem box30373_8_gram18_checked : box30373_8_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box30373_8_gram18_run (by decide +kernel)

def box30373_8_gram16 : Tree 12 := .split 2 0x91809810 0 5 (83408536908562) box30373_8_gram17 box30373_8_gram18
private theorem box30373_8_gram16_checked : box30373_8_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box30373_8_gram16_run box30373_8_gram16_left_eq box30373_8_gram16_right_eq box30373_8_gram17_checked box30373_8_gram18_checked

def box30373_8_gram12 : Tree 12 := .split 12 0x9172718092b7328580737053825082107085985380539530 0 9 (143944532549725) box30373_8_gram13 box30373_8_gram16
private theorem box30373_8_gram12_checked : box30373_8_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box30373_8_gram12_run box30373_8_gram12_left_eq box30373_8_gram12_right_eq box30373_8_gram13_checked box30373_8_gram16_checked

def box30373_8_gram10 : Tree 12 := .split 1 0x9210 0 5 (63016036071739) box30373_8_gram11 box30373_8_gram12
private theorem box30373_8_gram10_checked : box30373_8_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box30373_8_gram10_run box30373_8_gram10_left_eq box30373_8_gram10_right_eq box30373_8_gram11_checked box30373_8_gram12_checked

private theorem box30373_8_gram19_run : box30373_8_gram9_right.bind (run row30373Orientation.signs 0 0x0) = box30373_8_gram9_right :=
  run_from_zero row30373Orientation.signs 0 box30373_8_gram9_right

private def box30373_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram9_right 0 0 0 5 (63016036071739) false).map Grid.toRows)
private def box30373_8_gram19_left : Option (Grid 12) := box30373_8_gram19_leftRows.map Grid.ofRows
private theorem box30373_8_gram19_left_eq : splitChild? row30373Orientation.signs box30373_8_gram9_right 0 0 0 5 (63016036071739) false = box30373_8_gram19_left := by decide +kernel

private def box30373_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram9_right 0 0 0 5 (63016036071739) true).map Grid.toRows)
private def box30373_8_gram19_right : Option (Grid 12) := box30373_8_gram19_rightRows.map Grid.ofRows
private theorem box30373_8_gram19_right_eq : splitChild? row30373Orientation.signs box30373_8_gram9_right 0 0 0 5 (63016036071739) true = box30373_8_gram19_right := by decide +kernel

private def box30373_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram19_left.bind (run row30373Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box30373_8_gram20_run0 : Option (Grid 12) := box30373_8_gram20_run0Rows.map Grid.ofRows
private theorem box30373_8_gram20_run0_eq : (box30373_8_gram19_left.bind (run row30373Orientation.signs 2 0x50212150)) = box30373_8_gram20_run0 := by decide +kernel

private theorem box30373_8_gram20_run : box30373_8_gram19_left.bind (run row30373Orientation.signs 2 0x50212150) = box30373_8_gram20_run0 :=
  box30373_8_gram20_run0_eq

def box30373_8_gram20 : Tree 12 := .close 2 0x50212150
private theorem box30373_8_gram20_checked : box30373_8_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box30373_8_gram20_run (by decide +kernel)

private def box30373_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram19_right.bind (run row30373Orientation.signs 8 0x91303180807370537085985380539530))).map Grid.toRows)
private def box30373_8_gram21_run0 : Option (Grid 12) := box30373_8_gram21_run0Rows.map Grid.ofRows
private theorem box30373_8_gram21_run0_eq : (box30373_8_gram19_right.bind (run row30373Orientation.signs 8 0x91303180807370537085985380539530)) = box30373_8_gram21_run0 := by decide +kernel

private theorem box30373_8_gram21_run : box30373_8_gram19_right.bind (run row30373Orientation.signs 8 0x91303180807370537085985380539530) = box30373_8_gram21_run0 :=
  box30373_8_gram21_run0_eq

private def box30373_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram21_run0 0 0 0 9 (186056715050513) false).map Grid.toRows)
private def box30373_8_gram21_left : Option (Grid 12) := box30373_8_gram21_leftRows.map Grid.ofRows
private theorem box30373_8_gram21_left_eq : splitChild? row30373Orientation.signs box30373_8_gram21_run0 0 0 0 9 (186056715050513) false = box30373_8_gram21_left := by decide +kernel

private def box30373_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram21_run0 0 0 0 9 (186056715050513) true).map Grid.toRows)
private def box30373_8_gram21_right : Option (Grid 12) := box30373_8_gram21_rightRows.map Grid.ofRows
private theorem box30373_8_gram21_right_eq : splitChild? row30373Orientation.signs box30373_8_gram21_run0 0 0 0 9 (186056715050513) true = box30373_8_gram21_right := by decide +kernel

private def box30373_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram21_left.bind (run row30373Orientation.signs 9 0x905191509530509395105093918095309510))).map Grid.toRows)
private def box30373_8_gram22_run0 : Option (Grid 12) := box30373_8_gram22_run0Rows.map Grid.ofRows
private theorem box30373_8_gram22_run0_eq : (box30373_8_gram21_left.bind (run row30373Orientation.signs 9 0x905191509530509395105093918095309510)) = box30373_8_gram22_run0 := by decide +kernel

private theorem box30373_8_gram22_run : box30373_8_gram21_left.bind (run row30373Orientation.signs 9 0x905191509530509395105093918095309510) = box30373_8_gram22_run0 :=
  box30373_8_gram22_run0_eq

def box30373_8_gram22 : Tree 12 := .close 9 0x905191509530509395105093918095309510
private theorem box30373_8_gram22_checked : box30373_8_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box30373_8_gram22_run (by decide +kernel)

private def box30373_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram21_right.bind (run row30373Orientation.signs 5 0x95105093905395309510))).map Grid.toRows)
private def box30373_8_gram23_run0 : Option (Grid 12) := box30373_8_gram23_run0Rows.map Grid.ofRows
private theorem box30373_8_gram23_run0_eq : (box30373_8_gram21_right.bind (run row30373Orientation.signs 5 0x95105093905395309510)) = box30373_8_gram23_run0 := by decide +kernel

private theorem box30373_8_gram23_run : box30373_8_gram21_right.bind (run row30373Orientation.signs 5 0x95105093905395309510) = box30373_8_gram23_run0 :=
  box30373_8_gram23_run0_eq

def box30373_8_gram23 : Tree 12 := .close 5 0x95105093905395309510
private theorem box30373_8_gram23_checked : box30373_8_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box30373_8_gram23_run (by decide +kernel)

def box30373_8_gram21 : Tree 12 := .split 8 0x91303180807370537085985380539530 0 9 (186056715050513) box30373_8_gram22 box30373_8_gram23
private theorem box30373_8_gram21_checked : box30373_8_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box30373_8_gram21_run box30373_8_gram21_left_eq box30373_8_gram21_right_eq box30373_8_gram22_checked box30373_8_gram23_checked

def box30373_8_gram19 : Tree 12 := .split 0 0x0 0 5 (63016036071739) box30373_8_gram20 box30373_8_gram21
private theorem box30373_8_gram19_checked : box30373_8_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box30373_8_gram19_run box30373_8_gram19_left_eq box30373_8_gram19_right_eq box30373_8_gram20_checked box30373_8_gram21_checked

def box30373_8_gram9 : Tree 12 := .split 1 0x2150 0 9 (165000623800119) box30373_8_gram10 box30373_8_gram19
theorem box30373_8_gram9_checked : box30373_8_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box30373_8_gram9_run box30373_8_gram9_left_eq box30373_8_gram9_right_eq box30373_8_gram10_checked box30373_8_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
