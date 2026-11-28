module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box09.Bounds

/-! # Gram checks for row 30373 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram8_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_9_gram9_run0 : Option (Grid 12) := box30373_9_gram9_run0Rows.map Grid.ofRows
private theorem box30373_9_gram9_run0_eq : (box30373_9_gram8_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_9_gram9_run0 := by decide +kernel

private theorem box30373_9_gram9_run : box30373_9_gram8_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_9_gram9_run0 :=
  box30373_9_gram9_run0_eq

private def box30373_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram9_run0 0 0 0 9 (165718683127337) false).map Grid.toRows)
private def box30373_9_gram9_left : Option (Grid 12) := box30373_9_gram9_leftRows.map Grid.ofRows
private theorem box30373_9_gram9_left_eq : splitChild? row30373Orientation.signs box30373_9_gram9_run0 0 0 0 9 (165718683127337) false = box30373_9_gram9_left := by decide +kernel

private def box30373_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram9_run0 0 0 0 9 (165718683127337) true).map Grid.toRows)
private def box30373_9_gram9_right : Option (Grid 12) := box30373_9_gram9_rightRows.map Grid.ofRows
private theorem box30373_9_gram9_right_eq : splitChild? row30373Orientation.signs box30373_9_gram9_run0 0 0 0 9 (165718683127337) true = box30373_9_gram9_right := by decide +kernel

private def box30373_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram9_left.bind (run row30373Orientation.signs 1 0x9210))).map Grid.toRows)
private def box30373_9_gram10_run0 : Option (Grid 12) := box30373_9_gram10_run0Rows.map Grid.ofRows
private theorem box30373_9_gram10_run0_eq : (box30373_9_gram9_left.bind (run row30373Orientation.signs 1 0x9210)) = box30373_9_gram10_run0 := by decide +kernel

private theorem box30373_9_gram10_run : box30373_9_gram9_left.bind (run row30373Orientation.signs 1 0x9210) = box30373_9_gram10_run0 :=
  box30373_9_gram10_run0_eq

private def box30373_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram10_run0 0 0 0 5 (63466790828425) false).map Grid.toRows)
private def box30373_9_gram10_left : Option (Grid 12) := box30373_9_gram10_leftRows.map Grid.ofRows
private theorem box30373_9_gram10_left_eq : splitChild? row30373Orientation.signs box30373_9_gram10_run0 0 0 0 5 (63466790828425) false = box30373_9_gram10_left := by decide +kernel

private def box30373_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram10_run0 0 0 0 5 (63466790828425) true).map Grid.toRows)
private def box30373_9_gram10_right : Option (Grid 12) := box30373_9_gram10_rightRows.map Grid.ofRows
private theorem box30373_9_gram10_right_eq : splitChild? row30373Orientation.signs box30373_9_gram10_run0 0 0 0 5 (63466790828425) true = box30373_9_gram10_right := by decide +kernel

private def box30373_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram10_left.bind (run row30373Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box30373_9_gram11_run0 : Option (Grid 12) := box30373_9_gram11_run0Rows.map Grid.ofRows
private theorem box30373_9_gram11_run0_eq : (box30373_9_gram10_left.bind (run row30373Orientation.signs 2 0x50212150)) = box30373_9_gram11_run0 := by decide +kernel

private theorem box30373_9_gram11_run : box30373_9_gram10_left.bind (run row30373Orientation.signs 2 0x50212150) = box30373_9_gram11_run0 :=
  box30373_9_gram11_run0_eq

def box30373_9_gram11 : Tree 12 := .close 2 0x50212150
private theorem box30373_9_gram11_checked : box30373_9_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box30373_9_gram11_run (by decide +kernel)

private def box30373_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram10_right.bind (run row30373Orientation.signs 12 0x328591727180821092b78073705370859853805321509530))).map Grid.toRows)
private def box30373_9_gram12_run0 : Option (Grid 12) := box30373_9_gram12_run0Rows.map Grid.ofRows
private theorem box30373_9_gram12_run0_eq : (box30373_9_gram10_right.bind (run row30373Orientation.signs 12 0x328591727180821092b78073705370859853805321509530)) = box30373_9_gram12_run0 := by decide +kernel

private theorem box30373_9_gram12_run : box30373_9_gram10_right.bind (run row30373Orientation.signs 12 0x328591727180821092b78073705370859853805321509530) = box30373_9_gram12_run0 :=
  box30373_9_gram12_run0_eq

private def box30373_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram12_run0 0 0 0 9 (144836903587085) false).map Grid.toRows)
private def box30373_9_gram12_left : Option (Grid 12) := box30373_9_gram12_leftRows.map Grid.ofRows
private theorem box30373_9_gram12_left_eq : splitChild? row30373Orientation.signs box30373_9_gram12_run0 0 0 0 9 (144836903587085) false = box30373_9_gram12_left := by decide +kernel

private def box30373_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram12_run0 0 0 0 9 (144836903587085) true).map Grid.toRows)
private def box30373_9_gram12_right : Option (Grid 12) := box30373_9_gram12_rightRows.map Grid.ofRows
private theorem box30373_9_gram12_right_eq : splitChild? row30373Orientation.signs box30373_9_gram12_run0 0 0 0 9 (144836903587085) true = box30373_9_gram12_right := by decide +kernel

private def box30373_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram12_left.bind (run row30373Orientation.signs 11 0x3210a072405154904390319040919150918098709530))).map Grid.toRows)
private def box30373_9_gram13_run0 : Option (Grid 12) := box30373_9_gram13_run0Rows.map Grid.ofRows
private theorem box30373_9_gram13_run0_eq : (box30373_9_gram12_left.bind (run row30373Orientation.signs 11 0x3210a072405154904390319040919150918098709530)) = box30373_9_gram13_run0 := by decide +kernel

private theorem box30373_9_gram13_run : box30373_9_gram12_left.bind (run row30373Orientation.signs 11 0x3210a072405154904390319040919150918098709530) = box30373_9_gram13_run0 :=
  box30373_9_gram13_run0_eq

private def box30373_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram13_run0 0 0 0 5 (83541482811681) false).map Grid.toRows)
private def box30373_9_gram13_left : Option (Grid 12) := box30373_9_gram13_leftRows.map Grid.ofRows
private theorem box30373_9_gram13_left_eq : splitChild? row30373Orientation.signs box30373_9_gram13_run0 0 0 0 5 (83541482811681) false = box30373_9_gram13_left := by decide +kernel

private def box30373_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram13_run0 0 0 0 5 (83541482811681) true).map Grid.toRows)
private def box30373_9_gram13_right : Option (Grid 12) := box30373_9_gram13_rightRows.map Grid.ofRows
private theorem box30373_9_gram13_right_eq : splitChild? row30373Orientation.signs box30373_9_gram13_run0 0 0 0 5 (83541482811681) true = box30373_9_gram13_right := by decide +kernel

private def box30373_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram13_left.bind (run row30373Orientation.signs 10 0x2085827580735073703272307285825370533250))).map Grid.toRows)
private def box30373_9_gram14_run0 : Option (Grid 12) := box30373_9_gram14_run0Rows.map Grid.ofRows
private theorem box30373_9_gram14_run0_eq : (box30373_9_gram13_left.bind (run row30373Orientation.signs 10 0x2085827580735073703272307285825370533250)) = box30373_9_gram14_run0 := by decide +kernel

private theorem box30373_9_gram14_run : box30373_9_gram13_left.bind (run row30373Orientation.signs 10 0x2085827580735073703272307285825370533250) = box30373_9_gram14_run0 :=
  box30373_9_gram14_run0_eq

def box30373_9_gram14 : Tree 12 := .close 10 0x2085827580735073703272307285825370533250
private theorem box30373_9_gram14_checked : box30373_9_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box30373_9_gram14_run (by decide +kernel)

private def box30373_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram13_right.bind (run row30373Orientation.signs 32 0x91a4a972a172a2b671a2ba62a271ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba8092b7b097a2b67285a194a084a983978398538253a972a372a0729532ba80845092309130321092b7b097a2b6a0849783985371539532a0818490ba807180815031509230b297b097728584939783807398538253705343923152a08142514051549092503250815021509530))).map Grid.toRows)
private def box30373_9_gram15_run0 : Option (Grid 12) := box30373_9_gram15_run0Rows.map Grid.ofRows
private theorem box30373_9_gram15_run0_eq : (box30373_9_gram13_right.bind (run row30373Orientation.signs 32 0x91a4a972a172a2b671a2ba62a271ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba8092b7b097a2b67285a194a084a983978398538253a972a372a0729532ba80845092309130321092b7b097a2b6a0849783985371539532a0818490ba807180815031509230b297b097728584939783807398538253705343923152a08142514051549092503250815021509530)) = box30373_9_gram15_run0 := by decide +kernel

private def box30373_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram15_run0.bind (run row30373Orientation.signs 32 0x91a4a972a172a2b671a2ba62a271ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba8092b7b097a2b67285a194a084a983978398538253a972a372a0729532ba80845092309130321092b7b097a2b6))).map Grid.toRows)
private def box30373_9_gram15_run32 : Option (Grid 12) := box30373_9_gram15_run32Rows.map Grid.ofRows
private theorem box30373_9_gram15_run32_eq : (box30373_9_gram15_run0.bind (run row30373Orientation.signs 32 0x91a4a972a172a2b671a2ba62a271ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba8092b7b097a2b67285a194a084a983978398538253a972a372a0729532ba80845092309130321092b7b097a2b6)) = box30373_9_gram15_run32 := by decide +kernel

private def box30373_9_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram15_run32.bind (run row30373Orientation.signs 23 0x91a4a972a172a2b671a2ba62a271ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072))).map Grid.toRows)
private def box30373_9_gram15_run64 : Option (Grid 12) := box30373_9_gram15_run64Rows.map Grid.ofRows
private theorem box30373_9_gram15_run64_eq : (box30373_9_gram15_run32.bind (run row30373Orientation.signs 23 0x91a4a972a172a2b671a2ba62a271ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072)) = box30373_9_gram15_run64 := by decide +kernel

private theorem box30373_9_gram15_run : box30373_9_gram13_right.bind (run row30373Orientation.signs 87 0x91a4a972a172a2b671a2ba62a271ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba8092b7b097a2b67285a194a084a983978398538253a972a372a0729532ba80845092309130321092b7b097a2b6a0849783985371539532a0818490ba807180815031509230b297b097728584939783807398538253705343923152a08142514051549092503250815021509530) = box30373_9_gram15_run64 :=
  run_from_eq row30373Orientation.signs 32 55 0x91a4a972a172a2b671a2ba62a271ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba8092b7b097a2b67285a194a084a983978398538253a972a372a0729532ba80845092309130321092b7b097a2b6a0849783985371539532a0818490ba807180815031509230b297b097728584939783807398538253705343923152a08142514051549092503250815021509530 box30373_9_gram15_run0_eq (run_from_eq row30373Orientation.signs 32 23 0x91a4a972a172a2b671a2ba62a271ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba8092b7b097a2b67285a194a084a983978398538253a972a372a0729532ba80845092309130321092b7b097a2b6 box30373_9_gram15_run32_eq (box30373_9_gram15_run64_eq))

def box30373_9_gram15 : Tree 12 := .close 87 0x91a4a972a172a2b671a2ba62a271ba80a2b6a194a983a972a372a072a081ba80b297a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba8092b7b097a2b67285a194a084a983978398538253a972a372a0729532ba80845092309130321092b7b097a2b6a0849783985371539532a0818490ba807180815031509230b297b097728584939783807398538253705343923152a08142514051549092503250815021509530
private theorem box30373_9_gram15_checked : box30373_9_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box30373_9_gram15_run (by decide +kernel)

def box30373_9_gram13 : Tree 12 := .split 11 0x3210a072405154904390319040919150918098709530 0 5 (83541482811681) box30373_9_gram14 box30373_9_gram15
private theorem box30373_9_gram13_checked : box30373_9_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box30373_9_gram13_run box30373_9_gram13_left_eq box30373_9_gram13_right_eq box30373_9_gram14_checked box30373_9_gram15_checked

private def box30373_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram12_right.bind (run row30373Orientation.signs 5 0x43904091918098539530))).map Grid.toRows)
private def box30373_9_gram16_run0 : Option (Grid 12) := box30373_9_gram16_run0Rows.map Grid.ofRows
private theorem box30373_9_gram16_run0_eq : (box30373_9_gram12_right.bind (run row30373Orientation.signs 5 0x43904091918098539530)) = box30373_9_gram16_run0 := by decide +kernel

private theorem box30373_9_gram16_run : box30373_9_gram12_right.bind (run row30373Orientation.signs 5 0x43904091918098539530) = box30373_9_gram16_run0 :=
  box30373_9_gram16_run0_eq

private def box30373_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram16_run0 0 0 0 5 (83541482811681) false).map Grid.toRows)
private def box30373_9_gram16_left : Option (Grid 12) := box30373_9_gram16_leftRows.map Grid.ofRows
private theorem box30373_9_gram16_left_eq : splitChild? row30373Orientation.signs box30373_9_gram16_run0 0 0 0 5 (83541482811681) false = box30373_9_gram16_left := by decide +kernel

private def box30373_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram16_run0 0 0 0 5 (83541482811681) true).map Grid.toRows)
private def box30373_9_gram16_right : Option (Grid 12) := box30373_9_gram16_rightRows.map Grid.ofRows
private theorem box30373_9_gram16_right_eq : splitChild? row30373Orientation.signs box30373_9_gram16_run0 0 0 0 5 (83541482811681) true = box30373_9_gram16_right := by decide +kernel

private def box30373_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram16_left.bind (run row30373Orientation.signs 8 0x32757230321070533152319032502150))).map Grid.toRows)
private def box30373_9_gram17_run0 : Option (Grid 12) := box30373_9_gram17_run0Rows.map Grid.ofRows
private theorem box30373_9_gram17_run0_eq : (box30373_9_gram16_left.bind (run row30373Orientation.signs 8 0x32757230321070533152319032502150)) = box30373_9_gram17_run0 := by decide +kernel

private theorem box30373_9_gram17_run : box30373_9_gram16_left.bind (run row30373Orientation.signs 8 0x32757230321070533152319032502150) = box30373_9_gram17_run0 :=
  box30373_9_gram17_run0_eq

def box30373_9_gram17 : Tree 12 := .close 8 0x32757230321070533152319032502150
private theorem box30373_9_gram17_checked : box30373_9_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box30373_9_gram17_run (by decide +kernel)

private def box30373_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram16_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a98371a2a372a942ba81a871a2717180b297b197a2b6a1948093a98397839853a372a942ba81b780b1809510921042a7b097a2b67285a184a98382537492a372ba81815091303210b297b197a2b6a18480939783985342318490ba80b780b1807180845081503150843095109210b297b197b0977285a194809397839853925382537053a081425140515490319098509250825091508150215095309510))).map Grid.toRows)
private def box30373_9_gram18_run0 : Option (Grid 12) := box30373_9_gram18_run0Rows.map Grid.ofRows
private theorem box30373_9_gram18_run0_eq : (box30373_9_gram16_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a98371a2a372a942ba81a871a2717180b297b197a2b6a1948093a98397839853a372a942ba81b780b1809510921042a7b097a2b67285a184a98382537492a372ba81815091303210b297b197a2b6a18480939783985342318490ba80b780b1807180845081503150843095109210b297b197b0977285a194809397839853925382537053a081425140515490319098509250825091508150215095309510)) = box30373_9_gram18_run0 := by decide +kernel

private def box30373_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram18_run0.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a98371a2a372a942ba81a871a2717180b297b197a2b6a1948093a98397839853a372a942ba81b780b1809510921042a7b097a2b67285a184a98382537492a372ba81815091303210b297b197a2b6a18480939783985342318490ba80b780))).map Grid.toRows)
private def box30373_9_gram18_run32 : Option (Grid 12) := box30373_9_gram18_run32Rows.map Grid.ofRows
private theorem box30373_9_gram18_run32_eq : (box30373_9_gram18_run0.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a98371a2a372a942ba81a871a2717180b297b197a2b6a1948093a98397839853a372a942ba81b780b1809510921042a7b097a2b67285a184a98382537492a372ba81815091303210b297b197a2b6a18480939783985342318490ba80b780)) = box30373_9_gram18_run32 := by decide +kernel

private def box30373_9_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram18_run32.bind (run row30373Orientation.signs 19 0x21a7a2b6b2a6a194a98371a2a372a942ba81a871a2717180b297b197a2b6a1948093a9839783))).map Grid.toRows)
private def box30373_9_gram18_run64 : Option (Grid 12) := box30373_9_gram18_run64Rows.map Grid.ofRows
private theorem box30373_9_gram18_run64_eq : (box30373_9_gram18_run32.bind (run row30373Orientation.signs 19 0x21a7a2b6b2a6a194a98371a2a372a942ba81a871a2717180b297b197a2b6a1948093a9839783)) = box30373_9_gram18_run64 := by decide +kernel

private theorem box30373_9_gram18_run : box30373_9_gram16_right.bind (run row30373Orientation.signs 83 0x21a7a2b6b2a6a194a98371a2a372a942ba81a871a2717180b297b197a2b6a1948093a98397839853a372a942ba81b780b1809510921042a7b097a2b67285a184a98382537492a372ba81815091303210b297b197a2b6a18480939783985342318490ba80b780b1807180845081503150843095109210b297b197b0977285a194809397839853925382537053a081425140515490319098509250825091508150215095309510) = box30373_9_gram18_run64 :=
  run_from_eq row30373Orientation.signs 32 51 0x21a7a2b6b2a6a194a98371a2a372a942ba81a871a2717180b297b197a2b6a1948093a98397839853a372a942ba81b780b1809510921042a7b097a2b67285a184a98382537492a372ba81815091303210b297b197a2b6a18480939783985342318490ba80b780b1807180845081503150843095109210b297b197b0977285a194809397839853925382537053a081425140515490319098509250825091508150215095309510 box30373_9_gram18_run0_eq (run_from_eq row30373Orientation.signs 32 19 0x21a7a2b6b2a6a194a98371a2a372a942ba81a871a2717180b297b197a2b6a1948093a98397839853a372a942ba81b780b1809510921042a7b097a2b67285a184a98382537492a372ba81815091303210b297b197a2b6a18480939783985342318490ba80b780 box30373_9_gram18_run32_eq (box30373_9_gram18_run64_eq))

def box30373_9_gram18 : Tree 12 := .close 83 0x21a7a2b6b2a6a194a98371a2a372a942ba81a871a2717180b297b197a2b6a1948093a98397839853a372a942ba81b780b1809510921042a7b097a2b67285a184a98382537492a372ba81815091303210b297b197a2b6a18480939783985342318490ba80b780b1807180845081503150843095109210b297b197b0977285a194809397839853925382537053a081425140515490319098509250825091508150215095309510
private theorem box30373_9_gram18_checked : box30373_9_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box30373_9_gram18_run (by decide +kernel)

def box30373_9_gram16 : Tree 12 := .split 5 0x43904091918098539530 0 5 (83541482811681) box30373_9_gram17 box30373_9_gram18
private theorem box30373_9_gram16_checked : box30373_9_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box30373_9_gram16_run box30373_9_gram16_left_eq box30373_9_gram16_right_eq box30373_9_gram17_checked box30373_9_gram18_checked

def box30373_9_gram12 : Tree 12 := .split 12 0x328591727180821092b78073705370859853805321509530 0 9 (144836903587085) box30373_9_gram13 box30373_9_gram16
private theorem box30373_9_gram12_checked : box30373_9_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box30373_9_gram12_run box30373_9_gram12_left_eq box30373_9_gram12_right_eq box30373_9_gram13_checked box30373_9_gram16_checked

def box30373_9_gram10 : Tree 12 := .split 1 0x9210 0 5 (63466790828425) box30373_9_gram11 box30373_9_gram12
private theorem box30373_9_gram10_checked : box30373_9_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box30373_9_gram10_run box30373_9_gram10_left_eq box30373_9_gram10_right_eq box30373_9_gram11_checked box30373_9_gram12_checked

private theorem box30373_9_gram19_run : box30373_9_gram9_right.bind (run row30373Orientation.signs 0 0x0) = box30373_9_gram9_right :=
  run_from_zero row30373Orientation.signs 0 box30373_9_gram9_right

private def box30373_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram9_right 0 0 0 5 (63466790828425) false).map Grid.toRows)
private def box30373_9_gram19_left : Option (Grid 12) := box30373_9_gram19_leftRows.map Grid.ofRows
private theorem box30373_9_gram19_left_eq : splitChild? row30373Orientation.signs box30373_9_gram9_right 0 0 0 5 (63466790828425) false = box30373_9_gram19_left := by decide +kernel

private def box30373_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram9_right 0 0 0 5 (63466790828425) true).map Grid.toRows)
private def box30373_9_gram19_right : Option (Grid 12) := box30373_9_gram19_rightRows.map Grid.ofRows
private theorem box30373_9_gram19_right_eq : splitChild? row30373Orientation.signs box30373_9_gram9_right 0 0 0 5 (63466790828425) true = box30373_9_gram19_right := by decide +kernel

private def box30373_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram19_left.bind (run row30373Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box30373_9_gram20_run0 : Option (Grid 12) := box30373_9_gram20_run0Rows.map Grid.ofRows
private theorem box30373_9_gram20_run0_eq : (box30373_9_gram19_left.bind (run row30373Orientation.signs 2 0x50212150)) = box30373_9_gram20_run0 := by decide +kernel

private theorem box30373_9_gram20_run : box30373_9_gram19_left.bind (run row30373Orientation.signs 2 0x50212150) = box30373_9_gram20_run0 :=
  box30373_9_gram20_run0_eq

def box30373_9_gram20 : Tree 12 := .close 2 0x50212150
private theorem box30373_9_gram20_checked : box30373_9_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box30373_9_gram20_run (by decide +kernel)

private def box30373_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram19_right.bind (run row30373Orientation.signs 8 0x91303180807370537085985380539530))).map Grid.toRows)
private def box30373_9_gram21_run0 : Option (Grid 12) := box30373_9_gram21_run0Rows.map Grid.ofRows
private theorem box30373_9_gram21_run0_eq : (box30373_9_gram19_right.bind (run row30373Orientation.signs 8 0x91303180807370537085985380539530)) = box30373_9_gram21_run0 := by decide +kernel

private theorem box30373_9_gram21_run : box30373_9_gram19_right.bind (run row30373Orientation.signs 8 0x91303180807370537085985380539530) = box30373_9_gram21_run0 :=
  box30373_9_gram21_run0_eq

private def box30373_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram21_run0 0 0 0 9 (186600462667589) false).map Grid.toRows)
private def box30373_9_gram21_left : Option (Grid 12) := box30373_9_gram21_leftRows.map Grid.ofRows
private theorem box30373_9_gram21_left_eq : splitChild? row30373Orientation.signs box30373_9_gram21_run0 0 0 0 9 (186600462667589) false = box30373_9_gram21_left := by decide +kernel

private def box30373_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram21_run0 0 0 0 9 (186600462667589) true).map Grid.toRows)
private def box30373_9_gram21_right : Option (Grid 12) := box30373_9_gram21_rightRows.map Grid.ofRows
private theorem box30373_9_gram21_right_eq : splitChild? row30373Orientation.signs box30373_9_gram21_run0 0 0 0 9 (186600462667589) true = box30373_9_gram21_right := by decide +kernel

private def box30373_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram21_left.bind (run row30373Orientation.signs 32 0x90515031915031509530509331523250215095103285509382509510821080935093985395309510509395309510509395309510509331909180953098109510))).map Grid.toRows)
private def box30373_9_gram22_run0 : Option (Grid 12) := box30373_9_gram22_run0Rows.map Grid.ofRows
private theorem box30373_9_gram22_run0_eq : (box30373_9_gram21_left.bind (run row30373Orientation.signs 32 0x90515031915031509530509331523250215095103285509382509510821080935093985395309510509395309510509395309510509331909180953098109510)) = box30373_9_gram22_run0 := by decide +kernel

private theorem box30373_9_gram22_run : box30373_9_gram21_left.bind (run row30373Orientation.signs 32 0x90515031915031509530509331523250215095103285509382509510821080935093985395309510509395309510509395309510509331909180953098109510) = box30373_9_gram22_run0 :=
  box30373_9_gram22_run0_eq

def box30373_9_gram22 : Tree 12 := .close 32 0x90515031915031509530509331523250215095103285509382509510821080935093985395309510509395309510509395309510509331909180953098109510
private theorem box30373_9_gram22_checked : box30373_9_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box30373_9_gram22_run (by decide +kernel)

private def box30373_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram21_right.bind (run row30373Orientation.signs 5 0x95309510509390539510))).map Grid.toRows)
private def box30373_9_gram23_run0 : Option (Grid 12) := box30373_9_gram23_run0Rows.map Grid.ofRows
private theorem box30373_9_gram23_run0_eq : (box30373_9_gram21_right.bind (run row30373Orientation.signs 5 0x95309510509390539510)) = box30373_9_gram23_run0 := by decide +kernel

private theorem box30373_9_gram23_run : box30373_9_gram21_right.bind (run row30373Orientation.signs 5 0x95309510509390539510) = box30373_9_gram23_run0 :=
  box30373_9_gram23_run0_eq

def box30373_9_gram23 : Tree 12 := .close 5 0x95309510509390539510
private theorem box30373_9_gram23_checked : box30373_9_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box30373_9_gram23_run (by decide +kernel)

def box30373_9_gram21 : Tree 12 := .split 8 0x91303180807370537085985380539530 0 9 (186600462667589) box30373_9_gram22 box30373_9_gram23
private theorem box30373_9_gram21_checked : box30373_9_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box30373_9_gram21_run box30373_9_gram21_left_eq box30373_9_gram21_right_eq box30373_9_gram22_checked box30373_9_gram23_checked

def box30373_9_gram19 : Tree 12 := .split 0 0x0 0 5 (63466790828425) box30373_9_gram20 box30373_9_gram21
private theorem box30373_9_gram19_checked : box30373_9_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box30373_9_gram19_run box30373_9_gram19_left_eq box30373_9_gram19_right_eq box30373_9_gram20_checked box30373_9_gram21_checked

def box30373_9_gram9 : Tree 12 := .split 1 0x2150 0 9 (165718683127337) box30373_9_gram10 box30373_9_gram19
theorem box30373_9_gram9_checked : box30373_9_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box30373_9_gram9_run box30373_9_gram9_left_eq box30373_9_gram9_right_eq box30373_9_gram10_checked box30373_9_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
