module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box06.Bounds

/-! # Gram checks for row 30373 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30373_6_gram8_run : box30373_6_gram0_right.bind (run row30373Orientation.signs 0 0x0) = box30373_6_gram0_right :=
  run_from_zero row30373Orientation.signs 0 box30373_6_gram0_right

private def box30373_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram0_right 0 0 0 5 (104161570402685) false).map Grid.toRows)
private def box30373_6_gram8_left : Option (Grid 12) := box30373_6_gram8_leftRows.map Grid.ofRows
private theorem box30373_6_gram8_left_eq : splitChild? row30373Orientation.signs box30373_6_gram0_right 0 0 0 5 (104161570402685) false = box30373_6_gram8_left := by decide +kernel

private def box30373_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram0_right 0 0 0 5 (104161570402685) true).map Grid.toRows)
private def box30373_6_gram8_right : Option (Grid 12) := box30373_6_gram8_rightRows.map Grid.ofRows
private theorem box30373_6_gram8_right_eq : splitChild? row30373Orientation.signs box30373_6_gram0_right 0 0 0 5 (104161570402685) true = box30373_6_gram8_right := by decide +kernel

private def box30373_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram8_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_6_gram9_run0 : Option (Grid 12) := box30373_6_gram9_run0Rows.map Grid.ofRows
private theorem box30373_6_gram9_run0_eq : (box30373_6_gram8_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_6_gram9_run0 := by decide +kernel

private theorem box30373_6_gram9_run : box30373_6_gram8_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_6_gram9_run0 :=
  box30373_6_gram9_run0_eq

private def box30373_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram9_run0 0 0 0 9 (163581083691880) false).map Grid.toRows)
private def box30373_6_gram9_left : Option (Grid 12) := box30373_6_gram9_leftRows.map Grid.ofRows
private theorem box30373_6_gram9_left_eq : splitChild? row30373Orientation.signs box30373_6_gram9_run0 0 0 0 9 (163581083691880) false = box30373_6_gram9_left := by decide +kernel

private def box30373_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram9_run0 0 0 0 9 (163581083691880) true).map Grid.toRows)
private def box30373_6_gram9_right : Option (Grid 12) := box30373_6_gram9_rightRows.map Grid.ofRows
private theorem box30373_6_gram9_right_eq : splitChild? row30373Orientation.signs box30373_6_gram9_run0 0 0 0 9 (163581083691880) true = box30373_6_gram9_right := by decide +kernel

private def box30373_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram9_left.bind (run row30373Orientation.signs 1 0x9210))).map Grid.toRows)
private def box30373_6_gram10_run0 : Option (Grid 12) := box30373_6_gram10_run0Rows.map Grid.ofRows
private theorem box30373_6_gram10_run0_eq : (box30373_6_gram9_left.bind (run row30373Orientation.signs 1 0x9210)) = box30373_6_gram10_run0 := by decide +kernel

private theorem box30373_6_gram10_run : box30373_6_gram9_left.bind (run row30373Orientation.signs 1 0x9210) = box30373_6_gram10_run0 :=
  box30373_6_gram10_run0_eq

private def box30373_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram10_run0 0 0 0 5 (62112839244331) false).map Grid.toRows)
private def box30373_6_gram10_left : Option (Grid 12) := box30373_6_gram10_leftRows.map Grid.ofRows
private theorem box30373_6_gram10_left_eq : splitChild? row30373Orientation.signs box30373_6_gram10_run0 0 0 0 5 (62112839244331) false = box30373_6_gram10_left := by decide +kernel

private def box30373_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram10_run0 0 0 0 5 (62112839244331) true).map Grid.toRows)
private def box30373_6_gram10_right : Option (Grid 12) := box30373_6_gram10_rightRows.map Grid.ofRows
private theorem box30373_6_gram10_right_eq : splitChild? row30373Orientation.signs box30373_6_gram10_run0 0 0 0 5 (62112839244331) true = box30373_6_gram10_right := by decide +kernel

private def box30373_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram10_left.bind (run row30373Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box30373_6_gram11_run0 : Option (Grid 12) := box30373_6_gram11_run0Rows.map Grid.ofRows
private theorem box30373_6_gram11_run0_eq : (box30373_6_gram10_left.bind (run row30373Orientation.signs 2 0x50212150)) = box30373_6_gram11_run0 := by decide +kernel

private theorem box30373_6_gram11_run : box30373_6_gram10_left.bind (run row30373Orientation.signs 2 0x50212150) = box30373_6_gram11_run0 :=
  box30373_6_gram11_run0_eq

def box30373_6_gram11 : Tree 12 := .close 2 0x50212150
private theorem box30373_6_gram11_checked : box30373_6_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box30373_6_gram11_run (by decide +kernel)

private def box30373_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram10_right.bind (run row30373Orientation.signs 12 0x918091727180821092b78073705370859853805321509530))).map Grid.toRows)
private def box30373_6_gram12_run0 : Option (Grid 12) := box30373_6_gram12_run0Rows.map Grid.ofRows
private theorem box30373_6_gram12_run0_eq : (box30373_6_gram10_right.bind (run row30373Orientation.signs 12 0x918091727180821092b78073705370859853805321509530)) = box30373_6_gram12_run0 := by decide +kernel

private theorem box30373_6_gram12_run : box30373_6_gram10_right.bind (run row30373Orientation.signs 12 0x918091727180821092b78073705370859853805321509530) = box30373_6_gram12_run0 :=
  box30373_6_gram12_run0_eq

private def box30373_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram12_run0 0 0 0 9 (142184658294298) false).map Grid.toRows)
private def box30373_6_gram12_left : Option (Grid 12) := box30373_6_gram12_leftRows.map Grid.ofRows
private theorem box30373_6_gram12_left_eq : splitChild? row30373Orientation.signs box30373_6_gram12_run0 0 0 0 9 (142184658294298) false = box30373_6_gram12_left := by decide +kernel

private def box30373_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram12_run0 0 0 0 9 (142184658294298) true).map Grid.toRows)
private def box30373_6_gram12_right : Option (Grid 12) := box30373_6_gram12_rightRows.map Grid.ofRows
private theorem box30373_6_gram12_right_eq : splitChild? row30373Orientation.signs box30373_6_gram12_run0 0 0 0 9 (142184658294298) true = box30373_6_gram12_right := by decide +kernel

private def box30373_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram12_left.bind (run row30373Orientation.signs 19 0x849092b7b2977285845382534051549043909210321040519541549031904091915098309510))).map Grid.toRows)
private def box30373_6_gram13_run0 : Option (Grid 12) := box30373_6_gram13_run0Rows.map Grid.ofRows
private theorem box30373_6_gram13_run0_eq : (box30373_6_gram12_left.bind (run row30373Orientation.signs 19 0x849092b7b2977285845382534051549043909210321040519541549031904091915098309510)) = box30373_6_gram13_run0 := by decide +kernel

private theorem box30373_6_gram13_run : box30373_6_gram12_left.bind (run row30373Orientation.signs 19 0x849092b7b2977285845382534051549043909210321040519541549031904091915098309510) = box30373_6_gram13_run0 :=
  box30373_6_gram13_run0_eq

private def box30373_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram13_run0 0 0 0 5 (83137204823508) false).map Grid.toRows)
private def box30373_6_gram13_left : Option (Grid 12) := box30373_6_gram13_leftRows.map Grid.ofRows
private theorem box30373_6_gram13_left_eq : splitChild? row30373Orientation.signs box30373_6_gram13_run0 0 0 0 5 (83137204823508) false = box30373_6_gram13_left := by decide +kernel

private def box30373_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram13_run0 0 0 0 5 (83137204823508) true).map Grid.toRows)
private def box30373_6_gram13_right : Option (Grid 12) := box30373_6_gram13_rightRows.map Grid.ofRows
private theorem box30373_6_gram13_right_eq : splitChild? row30373Orientation.signs box30373_6_gram13_run0 0 0 0 5 (83137204823508) true = box30373_6_gram13_right := by decide +kernel

private def box30373_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram13_left.bind (run row30373Orientation.signs 10 0x5031315031203210507370533152703232502150))).map Grid.toRows)
private def box30373_6_gram14_run0 : Option (Grid 12) := box30373_6_gram14_run0Rows.map Grid.ofRows
private theorem box30373_6_gram14_run0_eq : (box30373_6_gram13_left.bind (run row30373Orientation.signs 10 0x5031315031203210507370533152703232502150)) = box30373_6_gram14_run0 := by decide +kernel

private theorem box30373_6_gram14_run : box30373_6_gram13_left.bind (run row30373Orientation.signs 10 0x5031315031203210507370533152703232502150) = box30373_6_gram14_run0 :=
  box30373_6_gram14_run0_eq

def box30373_6_gram14 : Tree 12 := .close 10 0x5031315031203210507370533152703232502150
private theorem box30373_6_gram14_checked : box30373_6_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box30373_6_gram14_run (by decide +kernel)

private def box30373_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram13_right.bind (run row30373Orientation.signs 32 0x4321312042a721a7a2b6b2a6a1947492a972ba62a942a271ba809230321092b742a7b297b097a2b67285a194a9839783985382537492a972a372a072973295324251ba809230913071302130321092b742a7b297b097a2b6a08497839853a08184907490ba8071808450815031508430923031209510b297b0977285a0848493978380739853825370534392a081425140515490319032509150815021509530))).map Grid.toRows)
private def box30373_6_gram15_run0 : Option (Grid 12) := box30373_6_gram15_run0Rows.map Grid.ofRows
private theorem box30373_6_gram15_run0_eq : (box30373_6_gram13_right.bind (run row30373Orientation.signs 32 0x4321312042a721a7a2b6b2a6a1947492a972ba62a942a271ba809230321092b742a7b297b097a2b67285a194a9839783985382537492a972a372a072973295324251ba809230913071302130321092b742a7b297b097a2b6a08497839853a08184907490ba8071808450815031508430923031209510b297b0977285a0848493978380739853825370534392a081425140515490319032509150815021509530)) = box30373_6_gram15_run0 := by decide +kernel

private def box30373_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram15_run0.bind (run row30373Orientation.signs 32 0x4321312042a721a7a2b6b2a6a1947492a972ba62a942a271ba809230321092b742a7b297b097a2b67285a194a9839783985382537492a972a372a072973295324251ba809230913071302130321092b742a7b297b097a2b6a08497839853a081))).map Grid.toRows)
private def box30373_6_gram15_run32 : Option (Grid 12) := box30373_6_gram15_run32Rows.map Grid.ofRows
private theorem box30373_6_gram15_run32_eq : (box30373_6_gram15_run0.bind (run row30373Orientation.signs 32 0x4321312042a721a7a2b6b2a6a1947492a972ba62a942a271ba809230321092b742a7b297b097a2b67285a194a9839783985382537492a972a372a072973295324251ba809230913071302130321092b742a7b297b097a2b6a08497839853a081)) = box30373_6_gram15_run32 := by decide +kernel

private def box30373_6_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram15_run32.bind (run row30373Orientation.signs 16 0x4321312042a721a7a2b6b2a6a1947492a972ba62a942a271ba809230321092b7))).map Grid.toRows)
private def box30373_6_gram15_run64 : Option (Grid 12) := box30373_6_gram15_run64Rows.map Grid.ofRows
private theorem box30373_6_gram15_run64_eq : (box30373_6_gram15_run32.bind (run row30373Orientation.signs 16 0x4321312042a721a7a2b6b2a6a1947492a972ba62a942a271ba809230321092b7)) = box30373_6_gram15_run64 := by decide +kernel

private theorem box30373_6_gram15_run : box30373_6_gram13_right.bind (run row30373Orientation.signs 80 0x4321312042a721a7a2b6b2a6a1947492a972ba62a942a271ba809230321092b742a7b297b097a2b67285a194a9839783985382537492a972a372a072973295324251ba809230913071302130321092b742a7b297b097a2b6a08497839853a08184907490ba8071808450815031508430923031209510b297b0977285a0848493978380739853825370534392a081425140515490319032509150815021509530) = box30373_6_gram15_run64 :=
  run_from_eq row30373Orientation.signs 32 48 0x4321312042a721a7a2b6b2a6a1947492a972ba62a942a271ba809230321092b742a7b297b097a2b67285a194a9839783985382537492a972a372a072973295324251ba809230913071302130321092b742a7b297b097a2b6a08497839853a08184907490ba8071808450815031508430923031209510b297b0977285a0848493978380739853825370534392a081425140515490319032509150815021509530 box30373_6_gram15_run0_eq (run_from_eq row30373Orientation.signs 32 16 0x4321312042a721a7a2b6b2a6a1947492a972ba62a942a271ba809230321092b742a7b297b097a2b67285a194a9839783985382537492a972a372a072973295324251ba809230913071302130321092b742a7b297b097a2b6a08497839853a081 box30373_6_gram15_run32_eq (box30373_6_gram15_run64_eq))

def box30373_6_gram15 : Tree 12 := .close 80 0x4321312042a721a7a2b6b2a6a1947492a972ba62a942a271ba809230321092b742a7b297b097a2b67285a194a9839783985382537492a972a372a072973295324251ba809230913071302130321092b742a7b297b097a2b6a08497839853a08184907490ba8071808450815031508430923031209510b297b0977285a0848493978380739853825370534392a081425140515490319032509150815021509530
private theorem box30373_6_gram15_checked : box30373_6_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box30373_6_gram15_run (by decide +kernel)

def box30373_6_gram13 : Tree 12 := .split 19 0x849092b7b2977285845382534051549043909210321040519541549031904091915098309510 0 5 (83137204823508) box30373_6_gram14 box30373_6_gram15
private theorem box30373_6_gram13_checked : box30373_6_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box30373_6_gram13_run box30373_6_gram13_left_eq box30373_6_gram13_right_eq box30373_6_gram14_checked box30373_6_gram15_checked

private def box30373_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram12_right.bind (run row30373Orientation.signs 17 0x318080939853b172954154909150b297978398534091319091809530981095109210))).map Grid.toRows)
private def box30373_6_gram16_run0 : Option (Grid 12) := box30373_6_gram16_run0Rows.map Grid.ofRows
private theorem box30373_6_gram16_run0_eq : (box30373_6_gram12_right.bind (run row30373Orientation.signs 17 0x318080939853b172954154909150b297978398534091319091809530981095109210)) = box30373_6_gram16_run0 := by decide +kernel

private theorem box30373_6_gram16_run : box30373_6_gram12_right.bind (run row30373Orientation.signs 17 0x318080939853b172954154909150b297978398534091319091809530981095109210) = box30373_6_gram16_run0 :=
  box30373_6_gram16_run0_eq

private def box30373_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram16_run0 0 0 0 5 (83137204823508) false).map Grid.toRows)
private def box30373_6_gram16_left : Option (Grid 12) := box30373_6_gram16_leftRows.map Grid.ofRows
private theorem box30373_6_gram16_left_eq : splitChild? row30373Orientation.signs box30373_6_gram16_run0 0 0 0 5 (83137204823508) false = box30373_6_gram16_left := by decide +kernel

private def box30373_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram16_run0 0 0 0 5 (83137204823508) true).map Grid.toRows)
private def box30373_6_gram16_right : Option (Grid 12) := box30373_6_gram16_rightRows.map Grid.ofRows
private theorem box30373_6_gram16_right_eq : splitChild? row30373Orientation.signs box30373_6_gram16_run0 0 0 0 5 (83137204823508) true = box30373_6_gram16_right := by decide +kernel

private def box30373_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram16_left.bind (run row30373Orientation.signs 7 0x9510509390519541549091509530))).map Grid.toRows)
private def box30373_6_gram17_run0 : Option (Grid 12) := box30373_6_gram17_run0Rows.map Grid.ofRows
private theorem box30373_6_gram17_run0_eq : (box30373_6_gram16_left.bind (run row30373Orientation.signs 7 0x9510509390519541549091509530)) = box30373_6_gram17_run0 := by decide +kernel

private theorem box30373_6_gram17_run : box30373_6_gram16_left.bind (run row30373Orientation.signs 7 0x9510509390519541549091509530) = box30373_6_gram17_run0 :=
  box30373_6_gram17_run0_eq

def box30373_6_gram17 : Tree 12 := .close 7 0x9510509390519541549091509530
private theorem box30373_6_gram17_checked : box30373_6_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box30373_6_gram17_run (by decide +kernel)

private def box30373_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram16_right.bind (run row30373Orientation.signs 32 0x904343a24392a372a342405142312150321042a7a2b6728550938253749243925491ba8142515490b180815091302130951092103210b297b197b0977285a1948093a983978398539253825371537053a37291503150215095309510))).map Grid.toRows)
private def box30373_6_gram18_run0 : Option (Grid 12) := box30373_6_gram18_run0Rows.map Grid.ofRows
private theorem box30373_6_gram18_run0_eq : (box30373_6_gram16_right.bind (run row30373Orientation.signs 32 0x904343a24392a372a342405142312150321042a7a2b6728550938253749243925491ba8142515490b180815091302130951092103210b297b197b0977285a1948093a983978398539253825371537053a37291503150215095309510)) = box30373_6_gram18_run0 := by decide +kernel

private def box30373_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram18_run0.bind (run row30373Orientation.signs 14 0x904343a24392a372a342405142312150321042a7a2b6728550938253))).map Grid.toRows)
private def box30373_6_gram18_run32 : Option (Grid 12) := box30373_6_gram18_run32Rows.map Grid.ofRows
private theorem box30373_6_gram18_run32_eq : (box30373_6_gram18_run0.bind (run row30373Orientation.signs 14 0x904343a24392a372a342405142312150321042a7a2b6728550938253)) = box30373_6_gram18_run32 := by decide +kernel

private theorem box30373_6_gram18_run : box30373_6_gram16_right.bind (run row30373Orientation.signs 46 0x904343a24392a372a342405142312150321042a7a2b6728550938253749243925491ba8142515490b180815091302130951092103210b297b197b0977285a1948093a983978398539253825371537053a37291503150215095309510) = box30373_6_gram18_run32 :=
  run_from_eq row30373Orientation.signs 32 14 0x904343a24392a372a342405142312150321042a7a2b6728550938253749243925491ba8142515490b180815091302130951092103210b297b197b0977285a1948093a983978398539253825371537053a37291503150215095309510 box30373_6_gram18_run0_eq (box30373_6_gram18_run32_eq)

def box30373_6_gram18 : Tree 12 := .close 46 0x904343a24392a372a342405142312150321042a7a2b6728550938253749243925491ba8142515490b180815091302130951092103210b297b197b0977285a1948093a983978398539253825371537053a37291503150215095309510
private theorem box30373_6_gram18_checked : box30373_6_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box30373_6_gram18_run (by decide +kernel)

def box30373_6_gram16 : Tree 12 := .split 17 0x318080939853b172954154909150b297978398534091319091809530981095109210 0 5 (83137204823508) box30373_6_gram17 box30373_6_gram18
private theorem box30373_6_gram16_checked : box30373_6_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box30373_6_gram16_run box30373_6_gram16_left_eq box30373_6_gram16_right_eq box30373_6_gram17_checked box30373_6_gram18_checked

def box30373_6_gram12 : Tree 12 := .split 12 0x918091727180821092b78073705370859853805321509530 0 9 (142184658294298) box30373_6_gram13 box30373_6_gram16
private theorem box30373_6_gram12_checked : box30373_6_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box30373_6_gram12_run box30373_6_gram12_left_eq box30373_6_gram12_right_eq box30373_6_gram13_checked box30373_6_gram16_checked

def box30373_6_gram10 : Tree 12 := .split 1 0x9210 0 5 (62112839244331) box30373_6_gram11 box30373_6_gram12
private theorem box30373_6_gram10_checked : box30373_6_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box30373_6_gram10_run box30373_6_gram10_left_eq box30373_6_gram10_right_eq box30373_6_gram11_checked box30373_6_gram12_checked

private theorem box30373_6_gram19_run : box30373_6_gram9_right.bind (run row30373Orientation.signs 0 0x0) = box30373_6_gram9_right :=
  run_from_zero row30373Orientation.signs 0 box30373_6_gram9_right

private def box30373_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram9_right 0 0 0 5 (62112839244331) false).map Grid.toRows)
private def box30373_6_gram19_left : Option (Grid 12) := box30373_6_gram19_leftRows.map Grid.ofRows
private theorem box30373_6_gram19_left_eq : splitChild? row30373Orientation.signs box30373_6_gram9_right 0 0 0 5 (62112839244331) false = box30373_6_gram19_left := by decide +kernel

private def box30373_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram9_right 0 0 0 5 (62112839244331) true).map Grid.toRows)
private def box30373_6_gram19_right : Option (Grid 12) := box30373_6_gram19_rightRows.map Grid.ofRows
private theorem box30373_6_gram19_right_eq : splitChild? row30373Orientation.signs box30373_6_gram9_right 0 0 0 5 (62112839244331) true = box30373_6_gram19_right := by decide +kernel

private def box30373_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram19_left.bind (run row30373Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box30373_6_gram20_run0 : Option (Grid 12) := box30373_6_gram20_run0Rows.map Grid.ofRows
private theorem box30373_6_gram20_run0_eq : (box30373_6_gram19_left.bind (run row30373Orientation.signs 2 0x50212150)) = box30373_6_gram20_run0 := by decide +kernel

private theorem box30373_6_gram20_run : box30373_6_gram19_left.bind (run row30373Orientation.signs 2 0x50212150) = box30373_6_gram20_run0 :=
  box30373_6_gram20_run0_eq

def box30373_6_gram20 : Tree 12 := .close 2 0x50212150
private theorem box30373_6_gram20_checked : box30373_6_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box30373_6_gram20_run (by decide +kernel)

private def box30373_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram19_right.bind (run row30373Orientation.signs 15 0x918091309810318791727180923080737053327070859853925380539530))).map Grid.toRows)
private def box30373_6_gram21_run0 : Option (Grid 12) := box30373_6_gram21_run0Rows.map Grid.ofRows
private theorem box30373_6_gram21_run0_eq : (box30373_6_gram19_right.bind (run row30373Orientation.signs 15 0x918091309810318791727180923080737053327070859853925380539530)) = box30373_6_gram21_run0 := by decide +kernel

private theorem box30373_6_gram21_run : box30373_6_gram19_right.bind (run row30373Orientation.signs 15 0x918091309810318791727180923080737053327070859853925380539530) = box30373_6_gram21_run0 :=
  box30373_6_gram21_run0_eq

private def box30373_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram21_run0 0 0 0 9 (184977509089461) false).map Grid.toRows)
private def box30373_6_gram21_left : Option (Grid 12) := box30373_6_gram21_leftRows.map Grid.ofRows
private theorem box30373_6_gram21_left_eq : splitChild? row30373Orientation.signs box30373_6_gram21_run0 0 0 0 9 (184977509089461) false = box30373_6_gram21_left := by decide +kernel

private def box30373_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram21_run0 0 0 0 9 (184977509089461) true).map Grid.toRows)
private def box30373_6_gram21_right : Option (Grid 12) := box30373_6_gram21_rightRows.map Grid.ofRows
private theorem box30373_6_gram21_right_eq : splitChild? row30373Orientation.signs box30373_6_gram21_run0 0 0 0 9 (184977509089461) true = box30373_6_gram21_right := by decide +kernel

private def box30373_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram21_left.bind (run row30373Orientation.signs 5 0x90519150509395309510))).map Grid.toRows)
private def box30373_6_gram22_run0 : Option (Grid 12) := box30373_6_gram22_run0Rows.map Grid.ofRows
private theorem box30373_6_gram22_run0_eq : (box30373_6_gram21_left.bind (run row30373Orientation.signs 5 0x90519150509395309510)) = box30373_6_gram22_run0 := by decide +kernel

private theorem box30373_6_gram22_run : box30373_6_gram21_left.bind (run row30373Orientation.signs 5 0x90519150509395309510) = box30373_6_gram22_run0 :=
  box30373_6_gram22_run0_eq

def box30373_6_gram22 : Tree 12 := .close 5 0x90519150509395309510
private theorem box30373_6_gram22_checked : box30373_6_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box30373_6_gram22_run (by decide +kernel)

private def box30373_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram21_right.bind (run row30373Orientation.signs 8 0x90525091925190519150953095109210))).map Grid.toRows)
private def box30373_6_gram23_run0 : Option (Grid 12) := box30373_6_gram23_run0Rows.map Grid.ofRows
private theorem box30373_6_gram23_run0_eq : (box30373_6_gram21_right.bind (run row30373Orientation.signs 8 0x90525091925190519150953095109210)) = box30373_6_gram23_run0 := by decide +kernel

private theorem box30373_6_gram23_run : box30373_6_gram21_right.bind (run row30373Orientation.signs 8 0x90525091925190519150953095109210) = box30373_6_gram23_run0 :=
  box30373_6_gram23_run0_eq

def box30373_6_gram23 : Tree 12 := .close 8 0x90525091925190519150953095109210
private theorem box30373_6_gram23_checked : box30373_6_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box30373_6_gram23_run (by decide +kernel)

def box30373_6_gram21 : Tree 12 := .split 15 0x918091309810318791727180923080737053327070859853925380539530 0 9 (184977509089461) box30373_6_gram22 box30373_6_gram23
private theorem box30373_6_gram21_checked : box30373_6_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box30373_6_gram21_run box30373_6_gram21_left_eq box30373_6_gram21_right_eq box30373_6_gram22_checked box30373_6_gram23_checked

def box30373_6_gram19 : Tree 12 := .split 0 0x0 0 5 (62112839244331) box30373_6_gram20 box30373_6_gram21
private theorem box30373_6_gram19_checked : box30373_6_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box30373_6_gram19_run box30373_6_gram19_left_eq box30373_6_gram19_right_eq box30373_6_gram20_checked box30373_6_gram21_checked

def box30373_6_gram9 : Tree 12 := .split 1 0x2150 0 9 (163581083691880) box30373_6_gram10 box30373_6_gram19
private theorem box30373_6_gram9_checked : box30373_6_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box30373_6_gram9_run box30373_6_gram9_left_eq box30373_6_gram9_right_eq box30373_6_gram10_checked box30373_6_gram19_checked

private def box30373_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram8_right.bind (run row30373Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box30373_6_gram24_run0 : Option (Grid 12) := box30373_6_gram24_run0Rows.map Grid.ofRows
private theorem box30373_6_gram24_run0_eq : (box30373_6_gram8_right.bind (run row30373Orientation.signs 2 0x32707053)) = box30373_6_gram24_run0 := by decide +kernel

private theorem box30373_6_gram24_run : box30373_6_gram8_right.bind (run row30373Orientation.signs 2 0x32707053) = box30373_6_gram24_run0 :=
  box30373_6_gram24_run0_eq

private def box30373_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram24_run0 0 0 0 9 (163581083691880) false).map Grid.toRows)
private def box30373_6_gram24_left : Option (Grid 12) := box30373_6_gram24_leftRows.map Grid.ofRows
private theorem box30373_6_gram24_left_eq : splitChild? row30373Orientation.signs box30373_6_gram24_run0 0 0 0 9 (163581083691880) false = box30373_6_gram24_left := by decide +kernel

private def box30373_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram24_run0 0 0 0 9 (163581083691880) true).map Grid.toRows)
private def box30373_6_gram24_right : Option (Grid 12) := box30373_6_gram24_rightRows.map Grid.ofRows
private theorem box30373_6_gram24_right_eq : splitChild? row30373Orientation.signs box30373_6_gram24_run0 0 0 0 9 (163581083691880) true = box30373_6_gram24_right := by decide +kernel

private def box30373_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram24_left.bind (run row30373Orientation.signs 8 0x80935093b07292b7b297958398709230))).map Grid.toRows)
private def box30373_6_gram25_run0 : Option (Grid 12) := box30373_6_gram25_run0Rows.map Grid.ofRows
private theorem box30373_6_gram25_run0_eq : (box30373_6_gram24_left.bind (run row30373Orientation.signs 8 0x80935093b07292b7b297958398709230)) = box30373_6_gram25_run0 := by decide +kernel

private theorem box30373_6_gram25_run : box30373_6_gram24_left.bind (run row30373Orientation.signs 8 0x80935093b07292b7b297958398709230) = box30373_6_gram25_run0 :=
  box30373_6_gram25_run0_eq

private def box30373_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram25_run0 0 0 0 5 (127987618979038) false).map Grid.toRows)
private def box30373_6_gram25_left : Option (Grid 12) := box30373_6_gram25_leftRows.map Grid.ofRows
private theorem box30373_6_gram25_left_eq : splitChild? row30373Orientation.signs box30373_6_gram25_run0 0 0 0 5 (127987618979038) false = box30373_6_gram25_left := by decide +kernel

private def box30373_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram25_run0 0 0 0 5 (127987618979038) true).map Grid.toRows)
private def box30373_6_gram25_right : Option (Grid 12) := box30373_6_gram25_rightRows.map Grid.ofRows
private theorem box30373_6_gram25_right_eq : splitChild? row30373Orientation.signs box30373_6_gram25_run0 0 0 0 5 (127987618979038) true = box30373_6_gram25_right := by decide +kernel

private def box30373_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram25_left.bind (run row30373Orientation.signs 32 0xa2b691a4a081ba80a180a194a972a072a2b6ba80a072a2b6ba80a072a2b6ba80a0819210a194b0729150b2977285825391803285917271808250815092108210b097708580532150))).map Grid.toRows)
private def box30373_6_gram26_run0 : Option (Grid 12) := box30373_6_gram26_run0Rows.map Grid.ofRows
private theorem box30373_6_gram26_run0_eq : (box30373_6_gram25_left.bind (run row30373Orientation.signs 32 0xa2b691a4a081ba80a180a194a972a072a2b6ba80a072a2b6ba80a072a2b6ba80a0819210a194b0729150b2977285825391803285917271808250815092108210b097708580532150)) = box30373_6_gram26_run0 := by decide +kernel

private def box30373_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram26_run0.bind (run row30373Orientation.signs 4 0xa2b691a4a081ba80))).map Grid.toRows)
private def box30373_6_gram26_run32 : Option (Grid 12) := box30373_6_gram26_run32Rows.map Grid.ofRows
private theorem box30373_6_gram26_run32_eq : (box30373_6_gram26_run0.bind (run row30373Orientation.signs 4 0xa2b691a4a081ba80)) = box30373_6_gram26_run32 := by decide +kernel

private theorem box30373_6_gram26_run : box30373_6_gram25_left.bind (run row30373Orientation.signs 36 0xa2b691a4a081ba80a180a194a972a072a2b6ba80a072a2b6ba80a072a2b6ba80a0819210a194b0729150b2977285825391803285917271808250815092108210b097708580532150) = box30373_6_gram26_run32 :=
  run_from_eq row30373Orientation.signs 32 4 0xa2b691a4a081ba80a180a194a972a072a2b6ba80a072a2b6ba80a072a2b6ba80a0819210a194b0729150b2977285825391803285917271808250815092108210b097708580532150 box30373_6_gram26_run0_eq (box30373_6_gram26_run32_eq)

private def box30373_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram26_run32 0 0 0 9 (142184658294298) false).map Grid.toRows)
private def box30373_6_gram26_left : Option (Grid 12) := box30373_6_gram26_leftRows.map Grid.ofRows
private theorem box30373_6_gram26_left_eq : splitChild? row30373Orientation.signs box30373_6_gram26_run32 0 0 0 9 (142184658294298) false = box30373_6_gram26_left := by decide +kernel

private def box30373_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram26_run32 0 0 0 9 (142184658294298) true).map Grid.toRows)
private def box30373_6_gram26_right : Option (Grid 12) := box30373_6_gram26_rightRows.map Grid.ofRows
private theorem box30373_6_gram26_right_eq : splitChild? row30373Orientation.signs box30373_6_gram26_run32 0 0 0 9 (142184658294298) true = box30373_6_gram26_right := by decide +kernel

private def box30373_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram26_left.bind (run row30373Orientation.signs 19 0xa941a9212190a18092b7a2b691a4a194809397839853a972a072a941ba80a180915095309210))).map Grid.toRows)
private def box30373_6_gram27_run0 : Option (Grid 12) := box30373_6_gram27_run0Rows.map Grid.ofRows
private theorem box30373_6_gram27_run0_eq : (box30373_6_gram26_left.bind (run row30373Orientation.signs 19 0xa941a9212190a18092b7a2b691a4a194809397839853a972a072a941ba80a180915095309210)) = box30373_6_gram27_run0 := by decide +kernel

private theorem box30373_6_gram27_run : box30373_6_gram26_left.bind (run row30373Orientation.signs 19 0xa941a9212190a18092b7a2b691a4a194809397839853a972a072a941ba80a180915095309210) = box30373_6_gram27_run0 :=
  box30373_6_gram27_run0_eq

def box30373_6_gram27 : Tree 12 := .close 19 0xa941a9212190a18092b7a2b691a4a194809397839853a972a072a941ba80a180915095309210
private theorem box30373_6_gram27_checked : box30373_6_gram27.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box30373_6_gram27_run (by decide +kernel)

private def box30373_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram26_right.bind (run row30373Orientation.signs 14 0x31a2a37232a13190a2b691a4a194a972a372a941ba80915095309210))).map Grid.toRows)
private def box30373_6_gram28_run0 : Option (Grid 12) := box30373_6_gram28_run0Rows.map Grid.ofRows
private theorem box30373_6_gram28_run0_eq : (box30373_6_gram26_right.bind (run row30373Orientation.signs 14 0x31a2a37232a13190a2b691a4a194a972a372a941ba80915095309210)) = box30373_6_gram28_run0 := by decide +kernel

private theorem box30373_6_gram28_run : box30373_6_gram26_right.bind (run row30373Orientation.signs 14 0x31a2a37232a13190a2b691a4a194a972a372a941ba80915095309210) = box30373_6_gram28_run0 :=
  box30373_6_gram28_run0_eq

def box30373_6_gram28 : Tree 12 := .close 14 0x31a2a37232a13190a2b691a4a194a972a372a941ba80915095309210
private theorem box30373_6_gram28_checked : box30373_6_gram28.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box30373_6_gram28_run (by decide +kernel)

def box30373_6_gram26 : Tree 12 := .split 36 0xa2b691a4a081ba80a180a194a972a072a2b6ba80a072a2b6ba80a072a2b6ba80a0819210a194b0729150b2977285825391803285917271808250815092108210b097708580532150 0 9 (142184658294298) box30373_6_gram27 box30373_6_gram28
private theorem box30373_6_gram26_checked : box30373_6_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box30373_6_gram26_run box30373_6_gram26_left_eq box30373_6_gram26_right_eq box30373_6_gram27_checked box30373_6_gram28_checked

private def box30373_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram25_right.bind (run row30373Orientation.signs 32 0xa194a972a17271807120a2b67285ba80927082702150b072a072a081a27676957285a19450938270915095308210b297b09780937093509397839853905370539152925021509530))).map Grid.toRows)
private def box30373_6_gram29_run0 : Option (Grid 12) := box30373_6_gram29_run0Rows.map Grid.ofRows
private theorem box30373_6_gram29_run0_eq : (box30373_6_gram25_right.bind (run row30373Orientation.signs 32 0xa194a972a17271807120a2b67285ba80927082702150b072a072a081a27676957285a19450938270915095308210b297b09780937093509397839853905370539152925021509530)) = box30373_6_gram29_run0 := by decide +kernel

private def box30373_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram29_run0.bind (run row30373Orientation.signs 4 0xa194a972a1727180))).map Grid.toRows)
private def box30373_6_gram29_run32 : Option (Grid 12) := box30373_6_gram29_run32Rows.map Grid.ofRows
private theorem box30373_6_gram29_run32_eq : (box30373_6_gram29_run0.bind (run row30373Orientation.signs 4 0xa194a972a1727180)) = box30373_6_gram29_run32 := by decide +kernel

private theorem box30373_6_gram29_run : box30373_6_gram25_right.bind (run row30373Orientation.signs 36 0xa194a972a17271807120a2b67285ba80927082702150b072a072a081a27676957285a19450938270915095308210b297b09780937093509397839853905370539152925021509530) = box30373_6_gram29_run32 :=
  run_from_eq row30373Orientation.signs 32 4 0xa194a972a17271807120a2b67285ba80927082702150b072a072a081a27676957285a19450938270915095308210b297b09780937093509397839853905370539152925021509530 box30373_6_gram29_run0_eq (box30373_6_gram29_run32_eq)

def box30373_6_gram29 : Tree 12 := .close 36 0xa194a972a17271807120a2b67285ba80927082702150b072a072a081a27676957285a19450938270915095308210b297b09780937093509397839853905370539152925021509530
private theorem box30373_6_gram29_checked : box30373_6_gram29.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box30373_6_gram29_run (by decide +kernel)

def box30373_6_gram25 : Tree 12 := .split 8 0x80935093b07292b7b297958398709230 0 5 (127987618979038) box30373_6_gram26 box30373_6_gram29
private theorem box30373_6_gram25_checked : box30373_6_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box30373_6_gram25_run box30373_6_gram25_left_eq box30373_6_gram25_right_eq box30373_6_gram26_checked box30373_6_gram29_checked

private def box30373_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram24_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
private def box30373_6_gram30_run0 : Option (Grid 12) := box30373_6_gram30_run0Rows.map Grid.ofRows
private theorem box30373_6_gram30_run0_eq : (box30373_6_gram24_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_6_gram30_run0 := by decide +kernel

private theorem box30373_6_gram30_run : box30373_6_gram24_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_6_gram30_run0 :=
  box30373_6_gram30_run0_eq

private def box30373_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram30_run0 0 0 0 5 (141904389958707) false).map Grid.toRows)
private def box30373_6_gram30_left : Option (Grid 12) := box30373_6_gram30_leftRows.map Grid.ofRows
private theorem box30373_6_gram30_left_eq : splitChild? row30373Orientation.signs box30373_6_gram30_run0 0 0 0 5 (141904389958707) false = box30373_6_gram30_left := by decide +kernel

private def box30373_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram30_run0 0 0 0 5 (141904389958707) true).map Grid.toRows)
private def box30373_6_gram30_right : Option (Grid 12) := box30373_6_gram30_rightRows.map Grid.ofRows
private theorem box30373_6_gram30_right_eq : splitChild? row30373Orientation.signs box30373_6_gram30_run0 0 0 0 5 (141904389958707) true = box30373_6_gram30_right := by decide +kernel

private def box30373_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram30_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_6_gram31_run0 : Option (Grid 12) := box30373_6_gram31_run0Rows.map Grid.ofRows
private theorem box30373_6_gram31_run0_eq : (box30373_6_gram30_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_6_gram31_run0 := by decide +kernel

private theorem box30373_6_gram31_run : box30373_6_gram30_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_6_gram31_run0 :=
  box30373_6_gram31_run0_eq

private def box30373_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram31_run0 0 0 0 9 (184977509089461) false).map Grid.toRows)
private def box30373_6_gram31_left : Option (Grid 12) := box30373_6_gram31_leftRows.map Grid.ofRows
private theorem box30373_6_gram31_left_eq : splitChild? row30373Orientation.signs box30373_6_gram31_run0 0 0 0 9 (184977509089461) false = box30373_6_gram31_left := by decide +kernel

private def box30373_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram31_run0 0 0 0 9 (184977509089461) true).map Grid.toRows)
private def box30373_6_gram31_right : Option (Grid 12) := box30373_6_gram31_rightRows.map Grid.ofRows
private theorem box30373_6_gram31_right_eq : splitChild? row30373Orientation.signs box30373_6_gram31_run0 0 0 0 9 (184977509089461) true = box30373_6_gram31_right := by decide +kernel

private def box30373_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram31_left.bind (run row30373Orientation.signs 5 0x80939853987095109210))).map Grid.toRows)
private def box30373_6_gram32_run0 : Option (Grid 12) := box30373_6_gram32_run0Rows.map Grid.ofRows
private theorem box30373_6_gram32_run0_eq : (box30373_6_gram31_left.bind (run row30373Orientation.signs 5 0x80939853987095109210)) = box30373_6_gram32_run0 := by decide +kernel

private theorem box30373_6_gram32_run : box30373_6_gram31_left.bind (run row30373Orientation.signs 5 0x80939853987095109210) = box30373_6_gram32_run0 :=
  box30373_6_gram32_run0_eq

private def box30373_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram32_run0 0 0 0 5 (123032980180696) false).map Grid.toRows)
private def box30373_6_gram32_left : Option (Grid 12) := box30373_6_gram32_leftRows.map Grid.ofRows
private theorem box30373_6_gram32_left_eq : splitChild? row30373Orientation.signs box30373_6_gram32_run0 0 0 0 5 (123032980180696) false = box30373_6_gram32_left := by decide +kernel

private def box30373_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram32_run0 0 0 0 5 (123032980180696) true).map Grid.toRows)
private def box30373_6_gram32_right : Option (Grid 12) := box30373_6_gram32_rightRows.map Grid.ofRows
private theorem box30373_6_gram32_right_eq : splitChild? row30373Orientation.signs box30373_6_gram32_run0 0 0 0 5 (123032980180696) true = box30373_6_gram32_right := by decide +kernel

private def box30373_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram32_left.bind (run row30373Orientation.signs 32 0x74a2749242313190927031502150921042a7a2b6728550938253905374929531423143903190ba80927032503150b297b0977285328540939783985382539053705343914091a081b7803180327091508150951092108210b0977085a19480939783985391529250215095309510))).map Grid.toRows)
private def box30373_6_gram33_run0 : Option (Grid 12) := box30373_6_gram33_run0Rows.map Grid.ofRows
private theorem box30373_6_gram33_run0_eq : (box30373_6_gram32_left.bind (run row30373Orientation.signs 32 0x74a2749242313190927031502150921042a7a2b6728550938253905374929531423143903190ba80927032503150b297b0977285328540939783985382539053705343914091a081b7803180327091508150951092108210b0977085a19480939783985391529250215095309510)) = box30373_6_gram33_run0 := by decide +kernel

private def box30373_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram33_run0.bind (run row30373Orientation.signs 23 0x74a2749242313190927031502150921042a7a2b6728550938253905374929531423143903190ba80927032503150))).map Grid.toRows)
private def box30373_6_gram33_run32 : Option (Grid 12) := box30373_6_gram33_run32Rows.map Grid.ofRows
private theorem box30373_6_gram33_run32_eq : (box30373_6_gram33_run0.bind (run row30373Orientation.signs 23 0x74a2749242313190927031502150921042a7a2b6728550938253905374929531423143903190ba80927032503150)) = box30373_6_gram33_run32 := by decide +kernel

private theorem box30373_6_gram33_run : box30373_6_gram32_left.bind (run row30373Orientation.signs 55 0x74a2749242313190927031502150921042a7a2b6728550938253905374929531423143903190ba80927032503150b297b0977285328540939783985382539053705343914091a081b7803180327091508150951092108210b0977085a19480939783985391529250215095309510) = box30373_6_gram33_run32 :=
  run_from_eq row30373Orientation.signs 32 23 0x74a2749242313190927031502150921042a7a2b6728550938253905374929531423143903190ba80927032503150b297b0977285328540939783985382539053705343914091a081b7803180327091508150951092108210b0977085a19480939783985391529250215095309510 box30373_6_gram33_run0_eq (box30373_6_gram33_run32_eq)

def box30373_6_gram33 : Tree 12 := .close 55 0x74a2749242313190927031502150921042a7a2b6728550938253905374929531423143903190ba80927032503150b297b0977285328540939783985382539053705343914091a081b7803180327091508150951092108210b0977085a19480939783985391529250215095309510
private theorem box30373_6_gram33_checked : box30373_6_gram33.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box30373_6_gram33_run (by decide +kernel)

private def box30373_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram32_right.bind (run row30373Orientation.signs 32 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180a970a2b6a194a972a072ba62a281a081a941ba80a180b297a2b6a194a972a072ba8092b7a2b67285a072ba80a9708270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80b780a9708270b297b0977285a081b78082709210b097a0977285a19497839853b780827091509510b09772859783985391728270925071208210705321509510))).map Grid.toRows)
private def box30373_6_gram34_run0 : Option (Grid 12) := box30373_6_gram34_run0Rows.map Grid.ofRows
private theorem box30373_6_gram34_run0_eq : (box30373_6_gram32_right.bind (run row30373Orientation.signs 32 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180a970a2b6a194a972a072ba62a281a081a941ba80a180b297a2b6a194a972a072ba8092b7a2b67285a072ba80a9708270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80b780a9708270b297b0977285a081b78082709210b097a0977285a19497839853b780827091509510b09772859783985391728270925071208210705321509510)) = box30373_6_gram34_run0 := by decide +kernel

private def box30373_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram34_run0.bind (run row30373Orientation.signs 32 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180a970a2b6a194a972a072ba62a281a081a941ba80a180b297a2b6a194a972a072ba8092b7a2b67285a072ba80a9708270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80))).map Grid.toRows)
private def box30373_6_gram34_run32 : Option (Grid 12) := box30373_6_gram34_run32Rows.map Grid.ofRows
private theorem box30373_6_gram34_run32_eq : (box30373_6_gram34_run0.bind (run row30373Orientation.signs 32 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180a970a2b6a194a972a072ba62a281a081a941ba80a180b297a2b6a194a972a072ba8092b7a2b67285a072ba80a9708270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80)) = box30373_6_gram34_run32 := by decide +kernel

private def box30373_6_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram34_run32.bind (run row30373Orientation.signs 16 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180a970a2b6a194a972a072))).map Grid.toRows)
private def box30373_6_gram34_run64 : Option (Grid 12) := box30373_6_gram34_run64Rows.map Grid.ofRows
private theorem box30373_6_gram34_run64_eq : (box30373_6_gram34_run32.bind (run row30373Orientation.signs 16 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180a970a2b6a194a972a072)) = box30373_6_gram34_run64 := by decide +kernel

private theorem box30373_6_gram34_run : box30373_6_gram32_right.bind (run row30373Orientation.signs 80 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180a970a2b6a194a972a072ba62a281a081a941ba80a180b297a2b6a194a972a072ba8092b7a2b67285a072ba80a9708270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80b780a9708270b297b0977285a081b78082709210b097a0977285a19497839853b780827091509510b09772859783985391728270925071208210705321509510) = box30373_6_gram34_run64 :=
  run_from_eq row30373Orientation.signs 32 48 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180a970a2b6a194a972a072ba62a281a081a941ba80a180b297a2b6a194a972a072ba8092b7a2b67285a072ba80a9708270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80b780a9708270b297b0977285a081b78082709210b097a0977285a19497839853b780827091509510b09772859783985391728270925071208210705321509510 box30373_6_gram34_run0_eq (run_from_eq row30373Orientation.signs 32 16 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180a970a2b6a194a972a072ba62a281a081a941ba80a180b297a2b6a194a972a072ba8092b7a2b67285a072ba80a9708270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80 box30373_6_gram34_run32_eq (box30373_6_gram34_run64_eq))

def box30373_6_gram34 : Tree 12 := .close 80 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180a970a2b6a194a972a072ba62a281a081a941ba80a180b297a2b6a194a972a072ba8092b7a2b67285a072ba80a9708270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80b780a9708270b297b0977285a081b78082709210b097a0977285a19497839853b780827091509510b09772859783985391728270925071208210705321509510
private theorem box30373_6_gram34_checked : box30373_6_gram34.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box30373_6_gram34_run (by decide +kernel)

def box30373_6_gram32 : Tree 12 := .split 5 0x80939853987095109210 0 5 (123032980180696) box30373_6_gram33 box30373_6_gram34
private theorem box30373_6_gram32_checked : box30373_6_gram32.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box30373_6_gram32_run box30373_6_gram32_left_eq box30373_6_gram32_right_eq box30373_6_gram33_checked box30373_6_gram34_checked

private def box30373_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram31_right.bind (run row30373Orientation.signs 2 0x91309210))).map Grid.toRows)
private def box30373_6_gram35_run0 : Option (Grid 12) := box30373_6_gram35_run0Rows.map Grid.ofRows
private theorem box30373_6_gram35_run0_eq : (box30373_6_gram31_right.bind (run row30373Orientation.signs 2 0x91309210)) = box30373_6_gram35_run0 := by decide +kernel

private theorem box30373_6_gram35_run : box30373_6_gram31_right.bind (run row30373Orientation.signs 2 0x91309210) = box30373_6_gram35_run0 :=
  box30373_6_gram35_run0_eq

private def box30373_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram35_run0 0 0 0 5 (123032980180696) false).map Grid.toRows)
private def box30373_6_gram35_left : Option (Grid 12) := box30373_6_gram35_leftRows.map Grid.ofRows
private theorem box30373_6_gram35_left_eq : splitChild? row30373Orientation.signs box30373_6_gram35_run0 0 0 0 5 (123032980180696) false = box30373_6_gram35_left := by decide +kernel

private def box30373_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram35_run0 0 0 0 5 (123032980180696) true).map Grid.toRows)
private def box30373_6_gram35_right : Option (Grid 12) := box30373_6_gram35_rightRows.map Grid.ofRows
private theorem box30373_6_gram35_right_eq : splitChild? row30373Orientation.signs box30373_6_gram35_run0 0 0 0 5 (123032980180696) true = box30373_6_gram35_right := by decide +kernel

private def box30373_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram35_left.bind (run row30373Orientation.signs 7 0x9510509390539152925095309510))).map Grid.toRows)
private def box30373_6_gram36_run0 : Option (Grid 12) := box30373_6_gram36_run0Rows.map Grid.ofRows
private theorem box30373_6_gram36_run0_eq : (box30373_6_gram35_left.bind (run row30373Orientation.signs 7 0x9510509390539152925095309510)) = box30373_6_gram36_run0 := by decide +kernel

private theorem box30373_6_gram36_run : box30373_6_gram35_left.bind (run row30373Orientation.signs 7 0x9510509390539152925095309510) = box30373_6_gram36_run0 :=
  box30373_6_gram36_run0_eq

def box30373_6_gram36 : Tree 12 := .close 7 0x9510509390539152925095309510
private theorem box30373_6_gram36_checked : box30373_6_gram36.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box30373_6_gram36_run (by decide +kernel)

private def box30373_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram35_right.bind (run row30373Orientation.signs 7 0x9583987091303120705332502150))).map Grid.toRows)
private def box30373_6_gram37_run0 : Option (Grid 12) := box30373_6_gram37_run0Rows.map Grid.ofRows
private theorem box30373_6_gram37_run0_eq : (box30373_6_gram35_right.bind (run row30373Orientation.signs 7 0x9583987091303120705332502150)) = box30373_6_gram37_run0 := by decide +kernel

private theorem box30373_6_gram37_run : box30373_6_gram35_right.bind (run row30373Orientation.signs 7 0x9583987091303120705332502150) = box30373_6_gram37_run0 :=
  box30373_6_gram37_run0_eq

private def box30373_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram37_run0 0 0 0 9 (195675721788252) false).map Grid.toRows)
private def box30373_6_gram37_left : Option (Grid 12) := box30373_6_gram37_leftRows.map Grid.ofRows
private theorem box30373_6_gram37_left_eq : splitChild? row30373Orientation.signs box30373_6_gram37_run0 0 0 0 9 (195675721788252) false = box30373_6_gram37_left := by decide +kernel

private def box30373_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram37_run0 0 0 0 9 (195675721788252) true).map Grid.toRows)
private def box30373_6_gram37_right : Option (Grid 12) := box30373_6_gram37_rightRows.map Grid.ofRows
private theorem box30373_6_gram37_right_eq : splitChild? row30373Orientation.signs box30373_6_gram37_run0 0 0 0 9 (195675721788252) true = box30373_6_gram37_right := by decide +kernel

private def box30373_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram37_left.bind (run row30373Orientation.signs 32 0xa194a183815391a231a2a972a37292a132a1a281a941a821a3213190a12021a8a397a2b691a4a194a182a972a072ba80a2b6a072ba80a970b097a2b6a072a081ba80b780b097a2b6a194ba80b780a970b297b097a081b7808270921082103210b097a097a194809397839853319091509510))).map Grid.toRows)
private def box30373_6_gram38_run0 : Option (Grid 12) := box30373_6_gram38_run0Rows.map Grid.ofRows
private theorem box30373_6_gram38_run0_eq : (box30373_6_gram37_left.bind (run row30373Orientation.signs 32 0xa194a183815391a231a2a972a37292a132a1a281a941a821a3213190a12021a8a397a2b691a4a194a182a972a072ba80a2b6a072ba80a970b097a2b6a072a081ba80b780b097a2b6a194ba80b780a970b297b097a081b7808270921082103210b097a097a194809397839853319091509510)) = box30373_6_gram38_run0 := by decide +kernel

private def box30373_6_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram38_run0.bind (run row30373Orientation.signs 25 0xa194a183815391a231a2a972a37292a132a1a281a941a821a3213190a12021a8a397a2b691a4a194a182a972a072ba80a2b6))).map Grid.toRows)
private def box30373_6_gram38_run32 : Option (Grid 12) := box30373_6_gram38_run32Rows.map Grid.ofRows
private theorem box30373_6_gram38_run32_eq : (box30373_6_gram38_run0.bind (run row30373Orientation.signs 25 0xa194a183815391a231a2a972a37292a132a1a281a941a821a3213190a12021a8a397a2b691a4a194a182a972a072ba80a2b6)) = box30373_6_gram38_run32 := by decide +kernel

private theorem box30373_6_gram38_run : box30373_6_gram37_left.bind (run row30373Orientation.signs 57 0xa194a183815391a231a2a972a37292a132a1a281a941a821a3213190a12021a8a397a2b691a4a194a182a972a072ba80a2b6a072ba80a970b097a2b6a072a081ba80b780b097a2b6a194ba80b780a970b297b097a081b7808270921082103210b097a097a194809397839853319091509510) = box30373_6_gram38_run32 :=
  run_from_eq row30373Orientation.signs 32 25 0xa194a183815391a231a2a972a37292a132a1a281a941a821a3213190a12021a8a397a2b691a4a194a182a972a072ba80a2b6a072ba80a970b097a2b6a072a081ba80b780b097a2b6a194ba80b780a970b297b097a081b7808270921082103210b097a097a194809397839853319091509510 box30373_6_gram38_run0_eq (box30373_6_gram38_run32_eq)

def box30373_6_gram38 : Tree 12 := .close 57 0xa194a183815391a231a2a972a37292a132a1a281a941a821a3213190a12021a8a397a2b691a4a194a182a972a072ba80a2b6a072ba80a970b097a2b6a072a081ba80b780b097a2b6a194ba80b780a970b297b097a081b7808270921082103210b097a097a194809397839853319091509510
private theorem box30373_6_gram38_checked : box30373_6_gram38.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box30373_6_gram38_run (by decide +kernel)

private def box30373_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram37_right.bind (run row30373Orientation.signs 32 0x32a7a397a387a2b6b2a672853285a97282a1a281a821a321a2b6a194a182a972ba70a2b6a072b780ba70b097a2b6a072ba80b780a2b6a072ba80a2b6a072ba80b297a2b6a072ba80b097a2b6a072ba80b780b297b097a2b6ba80b7808210b297b097a097809397839853a081b780951092103210b097a1948093978398533190915091309510))).map Grid.toRows)
private def box30373_6_gram39_run0 : Option (Grid 12) := box30373_6_gram39_run0Rows.map Grid.ofRows
private theorem box30373_6_gram39_run0_eq : (box30373_6_gram37_right.bind (run row30373Orientation.signs 32 0x32a7a397a387a2b6b2a672853285a97282a1a281a821a321a2b6a194a182a972ba70a2b6a072b780ba70b097a2b6a072ba80b780a2b6a072ba80a2b6a072ba80b297a2b6a072ba80b097a2b6a072ba80b780b297b097a2b6ba80b7808210b297b097a097809397839853a081b780951092103210b097a1948093978398533190915091309510)) = box30373_6_gram39_run0 := by decide +kernel

private def box30373_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram39_run0.bind (run row30373Orientation.signs 32 0x32a7a397a387a2b6b2a672853285a97282a1a281a821a321a2b6a194a182a972ba70a2b6a072b780ba70b097a2b6a072ba80b780a2b6a072ba80a2b6a072ba80b297a2b6a072))).map Grid.toRows)
private def box30373_6_gram39_run32 : Option (Grid 12) := box30373_6_gram39_run32Rows.map Grid.ofRows
private theorem box30373_6_gram39_run32_eq : (box30373_6_gram39_run0.bind (run row30373Orientation.signs 32 0x32a7a397a387a2b6b2a672853285a97282a1a281a821a321a2b6a194a182a972ba70a2b6a072b780ba70b097a2b6a072ba80b780a2b6a072ba80a2b6a072ba80b297a2b6a072)) = box30373_6_gram39_run32 := by decide +kernel

private def box30373_6_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram39_run32.bind (run row30373Orientation.signs 3 0x32a7a397a387))).map Grid.toRows)
private def box30373_6_gram39_run64 : Option (Grid 12) := box30373_6_gram39_run64Rows.map Grid.ofRows
private theorem box30373_6_gram39_run64_eq : (box30373_6_gram39_run32.bind (run row30373Orientation.signs 3 0x32a7a397a387)) = box30373_6_gram39_run64 := by decide +kernel

private theorem box30373_6_gram39_run : box30373_6_gram37_right.bind (run row30373Orientation.signs 67 0x32a7a397a387a2b6b2a672853285a97282a1a281a821a321a2b6a194a182a972ba70a2b6a072b780ba70b097a2b6a072ba80b780a2b6a072ba80a2b6a072ba80b297a2b6a072ba80b097a2b6a072ba80b780b297b097a2b6ba80b7808210b297b097a097809397839853a081b780951092103210b097a1948093978398533190915091309510) = box30373_6_gram39_run64 :=
  run_from_eq row30373Orientation.signs 32 35 0x32a7a397a387a2b6b2a672853285a97282a1a281a821a321a2b6a194a182a972ba70a2b6a072b780ba70b097a2b6a072ba80b780a2b6a072ba80a2b6a072ba80b297a2b6a072ba80b097a2b6a072ba80b780b297b097a2b6ba80b7808210b297b097a097809397839853a081b780951092103210b097a1948093978398533190915091309510 box30373_6_gram39_run0_eq (run_from_eq row30373Orientation.signs 32 3 0x32a7a397a387a2b6b2a672853285a97282a1a281a821a321a2b6a194a182a972ba70a2b6a072b780ba70b097a2b6a072ba80b780a2b6a072ba80a2b6a072ba80b297a2b6a072 box30373_6_gram39_run32_eq (box30373_6_gram39_run64_eq))

def box30373_6_gram39 : Tree 12 := .close 67 0x32a7a397a387a2b6b2a672853285a97282a1a281a821a321a2b6a194a182a972ba70a2b6a072b780ba70b097a2b6a072ba80b780a2b6a072ba80a2b6a072ba80b297a2b6a072ba80b097a2b6a072ba80b780b297b097a2b6ba80b7808210b297b097a097809397839853a081b780951092103210b097a1948093978398533190915091309510
private theorem box30373_6_gram39_checked : box30373_6_gram39.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box30373_6_gram39_run (by decide +kernel)

def box30373_6_gram37 : Tree 12 := .split 7 0x9583987091303120705332502150 0 9 (195675721788252) box30373_6_gram38 box30373_6_gram39
private theorem box30373_6_gram37_checked : box30373_6_gram37.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box30373_6_gram37_run box30373_6_gram37_left_eq box30373_6_gram37_right_eq box30373_6_gram38_checked box30373_6_gram39_checked

def box30373_6_gram35 : Tree 12 := .split 2 0x91309210 0 5 (123032980180696) box30373_6_gram36 box30373_6_gram37
private theorem box30373_6_gram35_checked : box30373_6_gram35.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box30373_6_gram35_run box30373_6_gram35_left_eq box30373_6_gram35_right_eq box30373_6_gram36_checked box30373_6_gram37_checked

def box30373_6_gram31 : Tree 12 := .split 1 0x2150 0 9 (184977509089461) box30373_6_gram32 box30373_6_gram35
private theorem box30373_6_gram31_checked : box30373_6_gram31.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box30373_6_gram31_run box30373_6_gram31_left_eq box30373_6_gram31_right_eq box30373_6_gram32_checked box30373_6_gram35_checked

private def box30373_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram30_right.bind (run row30373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30373_6_gram40_run0 : Option (Grid 12) := box30373_6_gram40_run0Rows.map Grid.ofRows
private theorem box30373_6_gram40_run0_eq : (box30373_6_gram30_right.bind (run row30373Orientation.signs 1 0x5130)) = box30373_6_gram40_run0 := by decide +kernel

private theorem box30373_6_gram40_run : box30373_6_gram30_right.bind (run row30373Orientation.signs 1 0x5130) = box30373_6_gram40_run0 :=
  box30373_6_gram40_run0_eq

def box30373_6_gram40 : Tree 12 := .close 1 0x5130
private theorem box30373_6_gram40_checked : box30373_6_gram40.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box30373_6_gram40_run (by decide +kernel)

def box30373_6_gram30 : Tree 12 := .split 1 0x9130 0 5 (141904389958707) box30373_6_gram31 box30373_6_gram40
private theorem box30373_6_gram30_checked : box30373_6_gram30.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box30373_6_gram30_run box30373_6_gram30_left_eq box30373_6_gram30_right_eq box30373_6_gram31_checked box30373_6_gram40_checked

def box30373_6_gram24 : Tree 12 := .split 2 0x32707053 0 9 (163581083691880) box30373_6_gram25 box30373_6_gram30
private theorem box30373_6_gram24_checked : box30373_6_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box30373_6_gram24_run box30373_6_gram24_left_eq box30373_6_gram24_right_eq box30373_6_gram25_checked box30373_6_gram30_checked

def box30373_6_gram8 : Tree 12 := .split 0 0x0 0 5 (104161570402685) box30373_6_gram9 box30373_6_gram24
theorem box30373_6_gram8_checked : box30373_6_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_6_gram8_run box30373_6_gram8_left_eq box30373_6_gram8_right_eq box30373_6_gram9_checked box30373_6_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
