module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box10.Bounds

/-! # Gram checks for row 30373 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram10_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_10_gram11_run0 : Option (Grid 12) := box30373_10_gram11_run0Rows.map Grid.ofRows
private theorem box30373_10_gram11_run0_eq : (box30373_10_gram10_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_10_gram11_run0 := by decide +kernel

private theorem box30373_10_gram11_run : box30373_10_gram10_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_10_gram11_run0 :=
  box30373_10_gram11_run0_eq

private def box30373_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram11_run0 0 0 0 9 (166442494877996) false).map Grid.toRows)
private def box30373_10_gram11_left : Option (Grid 12) := box30373_10_gram11_leftRows.map Grid.ofRows
private theorem box30373_10_gram11_left_eq : splitChild? row30373Orientation.signs box30373_10_gram11_run0 0 0 0 9 (166442494877996) false = box30373_10_gram11_left := by decide +kernel

private def box30373_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram11_run0 0 0 0 9 (166442494877996) true).map Grid.toRows)
private def box30373_10_gram11_right : Option (Grid 12) := box30373_10_gram11_rightRows.map Grid.ofRows
private theorem box30373_10_gram11_right_eq : splitChild? row30373Orientation.signs box30373_10_gram11_run0 0 0 0 9 (166442494877996) true = box30373_10_gram11_right := by decide +kernel

private def box30373_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram11_left.bind (run row30373Orientation.signs 1 0x9210))).map Grid.toRows)
private def box30373_10_gram12_run0 : Option (Grid 12) := box30373_10_gram12_run0Rows.map Grid.ofRows
private theorem box30373_10_gram12_run0_eq : (box30373_10_gram11_left.bind (run row30373Orientation.signs 1 0x9210)) = box30373_10_gram12_run0 := by decide +kernel

private theorem box30373_10_gram12_run : box30373_10_gram11_left.bind (run row30373Orientation.signs 1 0x9210) = box30373_10_gram12_run0 :=
  box30373_10_gram12_run0_eq

private def box30373_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram12_run0 0 0 0 5 (63916981968821) false).map Grid.toRows)
private def box30373_10_gram12_left : Option (Grid 12) := box30373_10_gram12_leftRows.map Grid.ofRows
private theorem box30373_10_gram12_left_eq : splitChild? row30373Orientation.signs box30373_10_gram12_run0 0 0 0 5 (63916981968821) false = box30373_10_gram12_left := by decide +kernel

private def box30373_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram12_run0 0 0 0 5 (63916981968821) true).map Grid.toRows)
private def box30373_10_gram12_right : Option (Grid 12) := box30373_10_gram12_rightRows.map Grid.ofRows
private theorem box30373_10_gram12_right_eq : splitChild? row30373Orientation.signs box30373_10_gram12_run0 0 0 0 5 (63916981968821) true = box30373_10_gram12_right := by decide +kernel

private def box30373_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram12_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_10_gram13_run0 : Option (Grid 12) := box30373_10_gram13_run0Rows.map Grid.ofRows
private theorem box30373_10_gram13_run0_eq : (box30373_10_gram12_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_10_gram13_run0 := by decide +kernel

private theorem box30373_10_gram13_run : box30373_10_gram12_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_10_gram13_run0 :=
  box30373_10_gram13_run0_eq

def box30373_10_gram13 : Tree 12 := .close 1 0x2150
private theorem box30373_10_gram13_checked : box30373_10_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram13_run (by decide +kernel)

private def box30373_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram12_right.bind (run row30373Orientation.signs 12 0x328591727180821080737053708598539253805321509530))).map Grid.toRows)
private def box30373_10_gram14_run0 : Option (Grid 12) := box30373_10_gram14_run0Rows.map Grid.ofRows
private theorem box30373_10_gram14_run0_eq : (box30373_10_gram12_right.bind (run row30373Orientation.signs 12 0x328591727180821080737053708598539253805321509530)) = box30373_10_gram14_run0 := by decide +kernel

private theorem box30373_10_gram14_run : box30373_10_gram12_right.bind (run row30373Orientation.signs 12 0x328591727180821080737053708598539253805321509530) = box30373_10_gram14_run0 :=
  box30373_10_gram14_run0_eq

private def box30373_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram14_run0 0 0 0 9 (145737903259607) false).map Grid.toRows)
private def box30373_10_gram14_left : Option (Grid 12) := box30373_10_gram14_leftRows.map Grid.ofRows
private theorem box30373_10_gram14_left_eq : splitChild? row30373Orientation.signs box30373_10_gram14_run0 0 0 0 9 (145737903259607) false = box30373_10_gram14_left := by decide +kernel

private def box30373_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram14_run0 0 0 0 9 (145737903259607) true).map Grid.toRows)
private def box30373_10_gram14_right : Option (Grid 12) := box30373_10_gram14_rightRows.map Grid.ofRows
private theorem box30373_10_gram14_right_eq : splitChild? row30373Orientation.signs box30373_10_gram14_run0 0 0 0 9 (145737903259607) true = box30373_10_gram14_right := by decide +kernel

private def box30373_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram14_left.bind (run row30373Orientation.signs 15 0xa07240515490439072858253953232104091319091509180987095309210))).map Grid.toRows)
private def box30373_10_gram15_run0 : Option (Grid 12) := box30373_10_gram15_run0Rows.map Grid.ofRows
private theorem box30373_10_gram15_run0_eq : (box30373_10_gram14_left.bind (run row30373Orientation.signs 15 0xa07240515490439072858253953232104091319091509180987095309210)) = box30373_10_gram15_run0 := by decide +kernel

private theorem box30373_10_gram15_run : box30373_10_gram14_left.bind (run row30373Orientation.signs 15 0xa07240515490439072858253953232104091319091509180987095309210) = box30373_10_gram15_run0 :=
  box30373_10_gram15_run0_eq

private def box30373_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram15_run0 0 0 0 5 (83672613521106) false).map Grid.toRows)
private def box30373_10_gram15_left : Option (Grid 12) := box30373_10_gram15_leftRows.map Grid.ofRows
private theorem box30373_10_gram15_left_eq : splitChild? row30373Orientation.signs box30373_10_gram15_run0 0 0 0 5 (83672613521106) false = box30373_10_gram15_left := by decide +kernel

private def box30373_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram15_run0 0 0 0 5 (83672613521106) true).map Grid.toRows)
private def box30373_10_gram15_right : Option (Grid 12) := box30373_10_gram15_rightRows.map Grid.ofRows
private theorem box30373_10_gram15_right_eq : splitChild? row30373Orientation.signs box30373_10_gram15_run0 0 0 0 5 (83672613521106) true = box30373_10_gram15_right := by decide +kernel

private def box30373_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram15_left.bind (run row30373Orientation.signs 7 0x3210327531507230705331523250))).map Grid.toRows)
private def box30373_10_gram16_run0 : Option (Grid 12) := box30373_10_gram16_run0Rows.map Grid.ofRows
private theorem box30373_10_gram16_run0_eq : (box30373_10_gram15_left.bind (run row30373Orientation.signs 7 0x3210327531507230705331523250)) = box30373_10_gram16_run0 := by decide +kernel

private theorem box30373_10_gram16_run : box30373_10_gram15_left.bind (run row30373Orientation.signs 7 0x3210327531507230705331523250) = box30373_10_gram16_run0 :=
  box30373_10_gram16_run0_eq

def box30373_10_gram16 : Tree 12 := .close 7 0x3210327531507230705331523250
private theorem box30373_10_gram16_checked : box30373_10_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram16_run (by decide +kernel)

private def box30373_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram15_right.bind (run row30373Orientation.signs 32 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a870a2b6a19471a2a972a072ba62a942a081a271ba80a870a2b6a194a972a072a942a081ba80a97042a7a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a0727490ba8092b7b297b097a2b67285a084978398538253a0729532ba808450923091303210b097a2b6a0849783985371539532a0818490ba807180815031509230b297b097728597838073985384538253705343923152a08142514051549092503250815021509530))).map Grid.toRows)
private def box30373_10_gram17_run0 : Option (Grid 12) := box30373_10_gram17_run0Rows.map Grid.ofRows
private theorem box30373_10_gram17_run0_eq : (box30373_10_gram15_right.bind (run row30373Orientation.signs 32 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a870a2b6a19471a2a972a072ba62a942a081a271ba80a870a2b6a194a972a072a942a081ba80a97042a7a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a0727490ba8092b7b297b097a2b67285a084978398538253a0729532ba808450923091303210b097a2b6a0849783985371539532a0818490ba807180815031509230b297b097728597838073985384538253705343923152a08142514051549092503250815021509530)) = box30373_10_gram17_run0 := by decide +kernel

private def box30373_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram17_run0.bind (run row30373Orientation.signs 32 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a870a2b6a19471a2a972a072ba62a942a081a271ba80a870a2b6a194a972a072a942a081ba80a97042a7a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a0727490ba8092b7b297b097a2b67285a084978398538253a0729532ba808450923091303210b097a2b6))).map Grid.toRows)
private def box30373_10_gram17_run32 : Option (Grid 12) := box30373_10_gram17_run32Rows.map Grid.ofRows
private theorem box30373_10_gram17_run32_eq : (box30373_10_gram17_run0.bind (run row30373Orientation.signs 32 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a870a2b6a19471a2a972a072ba62a942a081a271ba80a870a2b6a194a972a072a942a081ba80a97042a7a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a0727490ba8092b7b297b097a2b67285a084978398538253a0729532ba808450923091303210b097a2b6)) = box30373_10_gram17_run32 := by decide +kernel

private def box30373_10_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram17_run32.bind (run row30373Orientation.signs 32 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a870a2b6a19471a2a972a072ba62a942a081a271ba80a870a2b6a194a972a072a942a081ba80a97042a7a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194))).map Grid.toRows)
private def box30373_10_gram17_run64 : Option (Grid 12) := box30373_10_gram17_run64Rows.map Grid.ofRows
private theorem box30373_10_gram17_run64_eq : (box30373_10_gram17_run32.bind (run row30373Orientation.signs 32 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a870a2b6a19471a2a972a072ba62a942a081a271ba80a870a2b6a194a972a072a942a081ba80a97042a7a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194)) = box30373_10_gram17_run64 := by decide +kernel

private def box30373_10_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram17_run64.bind (run row30373Orientation.signs 25 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a870a2b6a19471a2a972a072ba62a942a081a271ba80a870a2b6a194))).map Grid.toRows)
private def box30373_10_gram17_run96 : Option (Grid 12) := box30373_10_gram17_run96Rows.map Grid.ofRows
private theorem box30373_10_gram17_run96_eq : (box30373_10_gram17_run64.bind (run row30373Orientation.signs 25 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a870a2b6a19471a2a972a072ba62a942a081a271ba80a870a2b6a194)) = box30373_10_gram17_run96 := by decide +kernel

private theorem box30373_10_gram17_run : box30373_10_gram15_right.bind (run row30373Orientation.signs 121 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a870a2b6a19471a2a972a072ba62a942a081a271ba80a870a2b6a194a972a072a942a081ba80a97042a7a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a0727490ba8092b7b297b097a2b67285a084978398538253a0729532ba808450923091303210b097a2b6a0849783985371539532a0818490ba807180815031509230b297b097728597838073985384538253705343923152a08142514051549092503250815021509530) = box30373_10_gram17_run96 :=
  run_from_eq row30373Orientation.signs 32 89 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a870a2b6a19471a2a972a072ba62a942a081a271ba80a870a2b6a194a972a072a942a081ba80a97042a7a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a0727490ba8092b7b297b097a2b67285a084978398538253a0729532ba808450923091303210b097a2b6a0849783985371539532a0818490ba807180815031509230b297b097728597838073985384538253705343923152a08142514051549092503250815021509530 box30373_10_gram17_run0_eq (run_from_eq row30373Orientation.signs 32 57 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a870a2b6a19471a2a972a072ba62a942a081a271ba80a870a2b6a194a972a072a942a081ba80a97042a7a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a0727490ba8092b7b297b097a2b67285a084978398538253a0729532ba808450923091303210b097a2b6 box30373_10_gram17_run32_eq (run_from_eq row30373Orientation.signs 32 25 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a870a2b6a19471a2a972a072ba62a942a081a271ba80a870a2b6a194a972a072a942a081ba80a97042a7a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194 box30373_10_gram17_run64_eq (box30373_10_gram17_run96_eq)))

def box30373_10_gram17 : Tree 12 := .close 121 0x521021a7a2b6b2a6a19471a2a972ba62a942a271ba80a870a2b6a19471a2a972a072ba62a942a081a271ba80a870a2b6a194a972a072a942a081ba80a97042a7a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a0727490ba8092b7b297b097a2b67285a084978398538253a0729532ba808450923091303210b097a2b6a0849783985371539532a0818490ba807180815031509230b297b097728597838073985384538253705343923152a08142514051549092503250815021509530
private theorem box30373_10_gram17_checked : box30373_10_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram17_run (by decide +kernel)

def box30373_10_gram15 : Tree 12 := .split 15 0xa07240515490439072858253953232104091319091509180987095309210 0 5 (83672613521106) box30373_10_gram16 box30373_10_gram17
private theorem box30373_10_gram15_checked : box30373_10_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram15_run box30373_10_gram15_left_eq box30373_10_gram15_right_eq box30373_10_gram16_checked box30373_10_gram17_checked

private def box30373_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram14_right.bind (run row30373Orientation.signs 3 0x918098539530))).map Grid.toRows)
private def box30373_10_gram18_run0 : Option (Grid 12) := box30373_10_gram18_run0Rows.map Grid.ofRows
private theorem box30373_10_gram18_run0_eq : (box30373_10_gram14_right.bind (run row30373Orientation.signs 3 0x918098539530)) = box30373_10_gram18_run0 := by decide +kernel

private theorem box30373_10_gram18_run : box30373_10_gram14_right.bind (run row30373Orientation.signs 3 0x918098539530) = box30373_10_gram18_run0 :=
  box30373_10_gram18_run0_eq

private def box30373_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram18_run0 0 0 0 5 (83672613521106) false).map Grid.toRows)
private def box30373_10_gram18_left : Option (Grid 12) := box30373_10_gram18_leftRows.map Grid.ofRows
private theorem box30373_10_gram18_left_eq : splitChild? row30373Orientation.signs box30373_10_gram18_run0 0 0 0 5 (83672613521106) false = box30373_10_gram18_left := by decide +kernel

private def box30373_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram18_run0 0 0 0 5 (83672613521106) true).map Grid.toRows)
private def box30373_10_gram18_right : Option (Grid 12) := box30373_10_gram18_rightRows.map Grid.ofRows
private theorem box30373_10_gram18_right_eq : splitChild? row30373Orientation.signs box30373_10_gram18_run0 0 0 0 5 (83672613521106) true = box30373_10_gram18_right := by decide +kernel

private def box30373_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram18_left.bind (run row30373Orientation.signs 14 0x20858275807350737032723032107285825370533152319032502150))).map Grid.toRows)
private def box30373_10_gram19_run0 : Option (Grid 12) := box30373_10_gram19_run0Rows.map Grid.ofRows
private theorem box30373_10_gram19_run0_eq : (box30373_10_gram18_left.bind (run row30373Orientation.signs 14 0x20858275807350737032723032107285825370533152319032502150)) = box30373_10_gram19_run0 := by decide +kernel

private theorem box30373_10_gram19_run : box30373_10_gram18_left.bind (run row30373Orientation.signs 14 0x20858275807350737032723032107285825370533152319032502150) = box30373_10_gram19_run0 :=
  box30373_10_gram19_run0_eq

def box30373_10_gram19 : Tree 12 := .close 14 0x20858275807350737032723032107285825370533152319032502150
private theorem box30373_10_gram19_checked : box30373_10_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram19_run (by decide +kernel)

private def box30373_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram18_right.bind (run row30373Orientation.signs 32 0x43213120321042a721a7a2b6b2a6a194a98371a27492a372ba62a942a271ba80a87042a7a2b6a194a9837492a372a072a942a081ba8042a7b297b097a2b6a194a983a372a072a081ba80b780b097a2b6a194a0848093a98397839853a372a0728490ba80b780845095109210b097a2b67285a084825374924091a0818490ba80b78071808450815091303210b297b09772858093978398538253a081423184904390b7808150315095109210b097a1948093a9839783985392537053425140515490319098509150215095309510))).map Grid.toRows)
private def box30373_10_gram20_run0 : Option (Grid 12) := box30373_10_gram20_run0Rows.map Grid.ofRows
private theorem box30373_10_gram20_run0_eq : (box30373_10_gram18_right.bind (run row30373Orientation.signs 32 0x43213120321042a721a7a2b6b2a6a194a98371a27492a372ba62a942a271ba80a87042a7a2b6a194a9837492a372a072a942a081ba8042a7b297b097a2b6a194a983a372a072a081ba80b780b097a2b6a194a0848093a98397839853a372a0728490ba80b780845095109210b097a2b67285a084825374924091a0818490ba80b78071808450815091303210b297b09772858093978398538253a081423184904390b7808150315095109210b097a1948093a9839783985392537053425140515490319098509150215095309510)) = box30373_10_gram20_run0 := by decide +kernel

private def box30373_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram20_run0.bind (run row30373Orientation.signs 32 0x43213120321042a721a7a2b6b2a6a194a98371a27492a372ba62a942a271ba80a87042a7a2b6a194a9837492a372a072a942a081ba8042a7b297b097a2b6a194a983a372a072a081ba80b780b097a2b6a194a0848093a98397839853a372a0728490ba80b780845095109210b097a2b67285a084825374924091a0818490ba80b78071808450815091303210b297))).map Grid.toRows)
private def box30373_10_gram20_run32 : Option (Grid 12) := box30373_10_gram20_run32Rows.map Grid.ofRows
private theorem box30373_10_gram20_run32_eq : (box30373_10_gram20_run0.bind (run row30373Orientation.signs 32 0x43213120321042a721a7a2b6b2a6a194a98371a27492a372ba62a942a271ba80a87042a7a2b6a194a9837492a372a072a942a081ba8042a7b297b097a2b6a194a983a372a072a081ba80b780b097a2b6a194a0848093a98397839853a372a0728490ba80b780845095109210b097a2b67285a084825374924091a0818490ba80b78071808450815091303210b297)) = box30373_10_gram20_run32 := by decide +kernel

private def box30373_10_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram20_run32.bind (run row30373Orientation.signs 32 0x43213120321042a721a7a2b6b2a6a194a98371a27492a372ba62a942a271ba80a87042a7a2b6a194a9837492a372a072a942a081ba8042a7b297b097a2b6a194a983a372a072a081ba80b780b097))).map Grid.toRows)
private def box30373_10_gram20_run64 : Option (Grid 12) := box30373_10_gram20_run64Rows.map Grid.ofRows
private theorem box30373_10_gram20_run64_eq : (box30373_10_gram20_run32.bind (run row30373Orientation.signs 32 0x43213120321042a721a7a2b6b2a6a194a98371a27492a372ba62a942a271ba80a87042a7a2b6a194a9837492a372a072a942a081ba8042a7b297b097a2b6a194a983a372a072a081ba80b780b097)) = box30373_10_gram20_run64 := by decide +kernel

private def box30373_10_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram20_run64.bind (run row30373Orientation.signs 7 0x43213120321042a721a7a2b6b2a6))).map Grid.toRows)
private def box30373_10_gram20_run96 : Option (Grid 12) := box30373_10_gram20_run96Rows.map Grid.ofRows
private theorem box30373_10_gram20_run96_eq : (box30373_10_gram20_run64.bind (run row30373Orientation.signs 7 0x43213120321042a721a7a2b6b2a6)) = box30373_10_gram20_run96 := by decide +kernel

private theorem box30373_10_gram20_run : box30373_10_gram18_right.bind (run row30373Orientation.signs 103 0x43213120321042a721a7a2b6b2a6a194a98371a27492a372ba62a942a271ba80a87042a7a2b6a194a9837492a372a072a942a081ba8042a7b297b097a2b6a194a983a372a072a081ba80b780b097a2b6a194a0848093a98397839853a372a0728490ba80b780845095109210b097a2b67285a084825374924091a0818490ba80b78071808450815091303210b297b09772858093978398538253a081423184904390b7808150315095109210b097a1948093a9839783985392537053425140515490319098509150215095309510) = box30373_10_gram20_run96 :=
  run_from_eq row30373Orientation.signs 32 71 0x43213120321042a721a7a2b6b2a6a194a98371a27492a372ba62a942a271ba80a87042a7a2b6a194a9837492a372a072a942a081ba8042a7b297b097a2b6a194a983a372a072a081ba80b780b097a2b6a194a0848093a98397839853a372a0728490ba80b780845095109210b097a2b67285a084825374924091a0818490ba80b78071808450815091303210b297b09772858093978398538253a081423184904390b7808150315095109210b097a1948093a9839783985392537053425140515490319098509150215095309510 box30373_10_gram20_run0_eq (run_from_eq row30373Orientation.signs 32 39 0x43213120321042a721a7a2b6b2a6a194a98371a27492a372ba62a942a271ba80a87042a7a2b6a194a9837492a372a072a942a081ba8042a7b297b097a2b6a194a983a372a072a081ba80b780b097a2b6a194a0848093a98397839853a372a0728490ba80b780845095109210b097a2b67285a084825374924091a0818490ba80b78071808450815091303210b297 box30373_10_gram20_run32_eq (run_from_eq row30373Orientation.signs 32 7 0x43213120321042a721a7a2b6b2a6a194a98371a27492a372ba62a942a271ba80a87042a7a2b6a194a9837492a372a072a942a081ba8042a7b297b097a2b6a194a983a372a072a081ba80b780b097 box30373_10_gram20_run64_eq (box30373_10_gram20_run96_eq)))

def box30373_10_gram20 : Tree 12 := .close 103 0x43213120321042a721a7a2b6b2a6a194a98371a27492a372ba62a942a271ba80a87042a7a2b6a194a9837492a372a072a942a081ba8042a7b297b097a2b6a194a983a372a072a081ba80b780b097a2b6a194a0848093a98397839853a372a0728490ba80b780845095109210b097a2b67285a084825374924091a0818490ba80b78071808450815091303210b297b09772858093978398538253a081423184904390b7808150315095109210b097a1948093a9839783985392537053425140515490319098509150215095309510
private theorem box30373_10_gram20_checked : box30373_10_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram20_run (by decide +kernel)

def box30373_10_gram18 : Tree 12 := .split 3 0x918098539530 0 5 (83672613521106) box30373_10_gram19 box30373_10_gram20
private theorem box30373_10_gram18_checked : box30373_10_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram18_run box30373_10_gram18_left_eq box30373_10_gram18_right_eq box30373_10_gram19_checked box30373_10_gram20_checked

def box30373_10_gram14 : Tree 12 := .split 12 0x328591727180821080737053708598539253805321509530 0 9 (145737903259607) box30373_10_gram15 box30373_10_gram18
private theorem box30373_10_gram14_checked : box30373_10_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram14_run box30373_10_gram14_left_eq box30373_10_gram14_right_eq box30373_10_gram15_checked box30373_10_gram18_checked

def box30373_10_gram12 : Tree 12 := .split 1 0x9210 0 5 (63916981968821) box30373_10_gram13 box30373_10_gram14
private theorem box30373_10_gram12_checked : box30373_10_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram12_run box30373_10_gram12_left_eq box30373_10_gram12_right_eq box30373_10_gram13_checked box30373_10_gram14_checked

private theorem box30373_10_gram21_run : box30373_10_gram11_right.bind (run row30373Orientation.signs 0 0x0) = box30373_10_gram11_right :=
  run_from_zero row30373Orientation.signs 0 box30373_10_gram11_right

private def box30373_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram11_right 0 0 0 5 (63916981968821) false).map Grid.toRows)
private def box30373_10_gram21_left : Option (Grid 12) := box30373_10_gram21_leftRows.map Grid.ofRows
private theorem box30373_10_gram21_left_eq : splitChild? row30373Orientation.signs box30373_10_gram11_right 0 0 0 5 (63916981968821) false = box30373_10_gram21_left := by decide +kernel

private def box30373_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram11_right 0 0 0 5 (63916981968821) true).map Grid.toRows)
private def box30373_10_gram21_right : Option (Grid 12) := box30373_10_gram21_rightRows.map Grid.ofRows
private theorem box30373_10_gram21_right_eq : splitChild? row30373Orientation.signs box30373_10_gram11_right 0 0 0 5 (63916981968821) true = box30373_10_gram21_right := by decide +kernel

private def box30373_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram21_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_10_gram22_run0 : Option (Grid 12) := box30373_10_gram22_run0Rows.map Grid.ofRows
private theorem box30373_10_gram22_run0_eq : (box30373_10_gram21_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_10_gram22_run0 := by decide +kernel

private theorem box30373_10_gram22_run : box30373_10_gram21_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_10_gram22_run0 :=
  box30373_10_gram22_run0_eq

def box30373_10_gram22 : Tree 12 := .close 1 0x2150
private theorem box30373_10_gram22_checked : box30373_10_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram22_run (by decide +kernel)

private def box30373_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram21_right.bind (run row30373Orientation.signs 8 0x91303180807370537085985380539530))).map Grid.toRows)
private def box30373_10_gram23_run0 : Option (Grid 12) := box30373_10_gram23_run0Rows.map Grid.ofRows
private theorem box30373_10_gram23_run0_eq : (box30373_10_gram21_right.bind (run row30373Orientation.signs 8 0x91303180807370537085985380539530)) = box30373_10_gram23_run0 := by decide +kernel

private theorem box30373_10_gram23_run : box30373_10_gram21_right.bind (run row30373Orientation.signs 8 0x91303180807370537085985380539530) = box30373_10_gram23_run0 :=
  box30373_10_gram23_run0_eq

private def box30373_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram23_run0 0 0 0 9 (187147086496385) false).map Grid.toRows)
private def box30373_10_gram23_left : Option (Grid 12) := box30373_10_gram23_leftRows.map Grid.ofRows
private theorem box30373_10_gram23_left_eq : splitChild? row30373Orientation.signs box30373_10_gram23_run0 0 0 0 9 (187147086496385) false = box30373_10_gram23_left := by decide +kernel

private def box30373_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram23_run0 0 0 0 9 (187147086496385) true).map Grid.toRows)
private def box30373_10_gram23_right : Option (Grid 12) := box30373_10_gram23_rightRows.map Grid.ofRows
private theorem box30373_10_gram23_right_eq : splitChild? row30373Orientation.signs box30373_10_gram23_run0 0 0 0 9 (187147086496385) true = box30373_10_gram23_right := by decide +kernel

private def box30373_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram23_left.bind (run row30373Orientation.signs 1 0x9180))).map Grid.toRows)
private def box30373_10_gram24_run0 : Option (Grid 12) := box30373_10_gram24_run0Rows.map Grid.ofRows
private theorem box30373_10_gram24_run0_eq : (box30373_10_gram23_left.bind (run row30373Orientation.signs 1 0x9180)) = box30373_10_gram24_run0 := by decide +kernel

private theorem box30373_10_gram24_run : box30373_10_gram23_left.bind (run row30373Orientation.signs 1 0x9180) = box30373_10_gram24_run0 :=
  box30373_10_gram24_run0_eq

private def box30373_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram24_run0 0 0 0 5 (83672613521106) false).map Grid.toRows)
private def box30373_10_gram24_left : Option (Grid 12) := box30373_10_gram24_leftRows.map Grid.ofRows
private theorem box30373_10_gram24_left_eq : splitChild? row30373Orientation.signs box30373_10_gram24_run0 0 0 0 5 (83672613521106) false = box30373_10_gram24_left := by decide +kernel

private def box30373_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram24_run0 0 0 0 5 (83672613521106) true).map Grid.toRows)
private def box30373_10_gram24_right : Option (Grid 12) := box30373_10_gram24_rightRows.map Grid.ofRows
private theorem box30373_10_gram24_right_eq : splitChild? row30373Orientation.signs box30373_10_gram24_run0 0 0 0 5 (83672613521106) true = box30373_10_gram24_right := by decide +kernel

private def box30373_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram24_left.bind (run row30373Orientation.signs 4 0x9051915095309510))).map Grid.toRows)
private def box30373_10_gram25_run0 : Option (Grid 12) := box30373_10_gram25_run0Rows.map Grid.ofRows
private theorem box30373_10_gram25_run0_eq : (box30373_10_gram24_left.bind (run row30373Orientation.signs 4 0x9051915095309510)) = box30373_10_gram25_run0 := by decide +kernel

private theorem box30373_10_gram25_run : box30373_10_gram24_left.bind (run row30373Orientation.signs 4 0x9051915095309510) = box30373_10_gram25_run0 :=
  box30373_10_gram25_run0_eq

def box30373_10_gram25 : Tree 12 := .close 4 0x9051915095309510
private theorem box30373_10_gram25_checked : box30373_10_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram25_run (by decide +kernel)

private def box30373_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram24_right.bind (run row30373Orientation.signs 3 0x905191509530))).map Grid.toRows)
private def box30373_10_gram26_run0 : Option (Grid 12) := box30373_10_gram26_run0Rows.map Grid.ofRows
private theorem box30373_10_gram26_run0_eq : (box30373_10_gram24_right.bind (run row30373Orientation.signs 3 0x905191509530)) = box30373_10_gram26_run0 := by decide +kernel

private theorem box30373_10_gram26_run : box30373_10_gram24_right.bind (run row30373Orientation.signs 3 0x905191509530) = box30373_10_gram26_run0 :=
  box30373_10_gram26_run0_eq

def box30373_10_gram26 : Tree 12 := .close 3 0x905191509530
private theorem box30373_10_gram26_checked : box30373_10_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram26_run (by decide +kernel)

def box30373_10_gram24 : Tree 12 := .split 1 0x9180 0 5 (83672613521106) box30373_10_gram25 box30373_10_gram26
private theorem box30373_10_gram24_checked : box30373_10_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram24_run box30373_10_gram24_left_eq box30373_10_gram24_right_eq box30373_10_gram25_checked box30373_10_gram26_checked

private def box30373_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram23_right.bind (run row30373Orientation.signs 8 0x90519150953050939053918091309510))).map Grid.toRows)
private def box30373_10_gram27_run0 : Option (Grid 12) := box30373_10_gram27_run0Rows.map Grid.ofRows
private theorem box30373_10_gram27_run0_eq : (box30373_10_gram23_right.bind (run row30373Orientation.signs 8 0x90519150953050939053918091309510)) = box30373_10_gram27_run0 := by decide +kernel

private theorem box30373_10_gram27_run : box30373_10_gram23_right.bind (run row30373Orientation.signs 8 0x90519150953050939053918091309510) = box30373_10_gram27_run0 :=
  box30373_10_gram27_run0_eq

def box30373_10_gram27 : Tree 12 := .close 8 0x90519150953050939053918091309510
private theorem box30373_10_gram27_checked : box30373_10_gram27.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram27_run (by decide +kernel)

def box30373_10_gram23 : Tree 12 := .split 8 0x91303180807370537085985380539530 0 9 (187147086496385) box30373_10_gram24 box30373_10_gram27
private theorem box30373_10_gram23_checked : box30373_10_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram23_run box30373_10_gram23_left_eq box30373_10_gram23_right_eq box30373_10_gram24_checked box30373_10_gram27_checked

def box30373_10_gram21 : Tree 12 := .split 0 0x0 0 5 (63916981968821) box30373_10_gram22 box30373_10_gram23
private theorem box30373_10_gram21_checked : box30373_10_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram21_run box30373_10_gram21_left_eq box30373_10_gram21_right_eq box30373_10_gram22_checked box30373_10_gram23_checked

def box30373_10_gram11 : Tree 12 := .split 1 0x2150 0 9 (166442494877996) box30373_10_gram12 box30373_10_gram21
theorem box30373_10_gram11_checked : box30373_10_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram11_run box30373_10_gram11_left_eq box30373_10_gram11_right_eq box30373_10_gram12_checked box30373_10_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
