module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.Bounds

/-! # Gram checks for row 30373 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram32_left.bind (run row30373Orientation.signs 6 0x809350939530509398709230))).map Grid.toRows)
private def box30373_11_gram33_run0 : Option (Grid 12) := box30373_11_gram33_run0Rows.map Grid.ofRows
private theorem box30373_11_gram33_run0_eq : (box30373_11_gram32_left.bind (run row30373Orientation.signs 6 0x809350939530509398709230)) = box30373_11_gram33_run0 := by decide +kernel

private theorem box30373_11_gram33_run : box30373_11_gram32_left.bind (run row30373Orientation.signs 6 0x809350939530509398709230) = box30373_11_gram33_run0 :=
  box30373_11_gram33_run0_eq

private def box30373_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram33_run0 0 0 0 5 (124229587129584) false).map Grid.toRows)
private def box30373_11_gram33_left : Option (Grid 12) := box30373_11_gram33_leftRows.map Grid.ofRows
private theorem box30373_11_gram33_left_eq : splitChild? row30373Orientation.signs box30373_11_gram33_run0 0 0 0 5 (124229587129584) false = box30373_11_gram33_left := by decide +kernel

private def box30373_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram33_run0 0 0 0 5 (124229587129584) true).map Grid.toRows)
private def box30373_11_gram33_right : Option (Grid 12) := box30373_11_gram33_rightRows.map Grid.ofRows
private theorem box30373_11_gram33_right_eq : splitChild? row30373Orientation.signs box30373_11_gram33_run0 0 0 0 5 (124229587129584) true = box30373_11_gram33_right := by decide +kernel

private def box30373_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram33_left.bind (run row30373Orientation.signs 6 0x92b7b2977285921082102150))).map Grid.toRows)
private def box30373_11_gram34_run0 : Option (Grid 12) := box30373_11_gram34_run0Rows.map Grid.ofRows
private theorem box30373_11_gram34_run0_eq : (box30373_11_gram33_left.bind (run row30373Orientation.signs 6 0x92b7b2977285921082102150)) = box30373_11_gram34_run0 := by decide +kernel

private theorem box30373_11_gram34_run : box30373_11_gram33_left.bind (run row30373Orientation.signs 6 0x92b7b2977285921082102150) = box30373_11_gram34_run0 :=
  box30373_11_gram34_run0_eq

private def box30373_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram34_run0 0 0 0 9 (146647805616409) false).map Grid.toRows)
private def box30373_11_gram34_left : Option (Grid 12) := box30373_11_gram34_leftRows.map Grid.ofRows
private theorem box30373_11_gram34_left_eq : splitChild? row30373Orientation.signs box30373_11_gram34_run0 0 0 0 9 (146647805616409) false = box30373_11_gram34_left := by decide +kernel

private def box30373_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram34_run0 0 0 0 9 (146647805616409) true).map Grid.toRows)
private def box30373_11_gram34_right : Option (Grid 12) := box30373_11_gram34_rightRows.map Grid.ofRows
private theorem box30373_11_gram34_right_eq : splitChild? row30373Orientation.signs box30373_11_gram34_run0 0 0 0 9 (146647805616409) true = box30373_11_gram34_right := by decide +kernel

private def box30373_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram34_left.bind (run row30373Orientation.signs 32 0x92b7b072b780b297b097b072b78072858253b07243909270327092b7b297b0977285825370534051549032708250809370939783985340913190915095309210))).map Grid.toRows)
private def box30373_11_gram35_run0 : Option (Grid 12) := box30373_11_gram35_run0Rows.map Grid.ofRows
private theorem box30373_11_gram35_run0_eq : (box30373_11_gram34_left.bind (run row30373Orientation.signs 32 0x92b7b072b780b297b097b072b78072858253b07243909270327092b7b297b0977285825370534051549032708250809370939783985340913190915095309210)) = box30373_11_gram35_run0 := by decide +kernel

private theorem box30373_11_gram35_run : box30373_11_gram34_left.bind (run row30373Orientation.signs 32 0x92b7b072b780b297b097b072b78072858253b07243909270327092b7b297b0977285825370534051549032708250809370939783985340913190915095309210) = box30373_11_gram35_run0 :=
  box30373_11_gram35_run0_eq

private def box30373_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram35_run0 0 0 0 5 (113733416977835) false).map Grid.toRows)
private def box30373_11_gram35_left : Option (Grid 12) := box30373_11_gram35_leftRows.map Grid.ofRows
private theorem box30373_11_gram35_left_eq : splitChild? row30373Orientation.signs box30373_11_gram35_run0 0 0 0 5 (113733416977835) false = box30373_11_gram35_left := by decide +kernel

private def box30373_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram35_run0 0 0 0 5 (113733416977835) true).map Grid.toRows)
private def box30373_11_gram35_right : Option (Grid 12) := box30373_11_gram35_rightRows.map Grid.ofRows
private theorem box30373_11_gram35_right_eq : splitChild? row30373Orientation.signs box30373_11_gram35_run0 0 0 0 5 (113733416977835) true = box30373_11_gram35_right := by decide +kernel

private def box30373_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram35_left.bind (run row30373Orientation.signs 32 0x217442a3a24374a243a24392a372a342743292b742a7a2b697839853749243929532ba814231b780b180927092b7b297b0977285a174825374924392b172b07274324231b780718092708150321092b7b297b097728597839853825371538053705343924231b78092503250315021509530))).map Grid.toRows)
private def box30373_11_gram36_run0 : Option (Grid 12) := box30373_11_gram36_run0Rows.map Grid.ofRows
private theorem box30373_11_gram36_run0_eq : (box30373_11_gram35_left.bind (run row30373Orientation.signs 32 0x217442a3a24374a243a24392a372a342743292b742a7a2b697839853749243929532ba814231b780b180927092b7b297b0977285a174825374924392b172b07274324231b780718092708150321092b7b297b097728597839853825371538053705343924231b78092503250315021509530)) = box30373_11_gram36_run0 := by decide +kernel

private def box30373_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram36_run0.bind (run row30373Orientation.signs 25 0x217442a3a24374a243a24392a372a342743292b742a7a2b697839853749243929532ba814231b780b180927092b7b297b097))).map Grid.toRows)
private def box30373_11_gram36_run32 : Option (Grid 12) := box30373_11_gram36_run32Rows.map Grid.ofRows
private theorem box30373_11_gram36_run32_eq : (box30373_11_gram36_run0.bind (run row30373Orientation.signs 25 0x217442a3a24374a243a24392a372a342743292b742a7a2b697839853749243929532ba814231b780b180927092b7b297b097)) = box30373_11_gram36_run32 := by decide +kernel

private theorem box30373_11_gram36_run : box30373_11_gram35_left.bind (run row30373Orientation.signs 57 0x217442a3a24374a243a24392a372a342743292b742a7a2b697839853749243929532ba814231b780b180927092b7b297b0977285a174825374924392b172b07274324231b780718092708150321092b7b297b097728597839853825371538053705343924231b78092503250315021509530) = box30373_11_gram36_run32 :=
  run_from_eq row30373Orientation.signs 32 25 0x217442a3a24374a243a24392a372a342743292b742a7a2b697839853749243929532ba814231b780b180927092b7b297b0977285a174825374924392b172b07274324231b780718092708150321092b7b297b097728597839853825371538053705343924231b78092503250315021509530 box30373_11_gram36_run0_eq (box30373_11_gram36_run32_eq)

def box30373_11_gram36 : Tree 12 := .close 57 0x217442a3a24374a243a24392a372a342743292b742a7a2b697839853749243929532ba814231b780b180927092b7b297b0977285a174825374924392b172b07274324231b780718092708150321092b7b297b097728597839853825371538053705343924231b78092503250315021509530
private theorem box30373_11_gram36_checked : box30373_11_gram36.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram36_run (by decide +kernel)

private def box30373_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram35_right.bind (run row30373Orientation.signs 32 0x927442a3a24374a274924392a372a34292b742a7b297a2b67285749243924231ba80b78092704392b072a072a0814231b780815031508210b097a27676957285a19497839853825380537053315232509150815021509530))).map Grid.toRows)
private def box30373_11_gram37_run0 : Option (Grid 12) := box30373_11_gram37_run0Rows.map Grid.ofRows
private theorem box30373_11_gram37_run0_eq : (box30373_11_gram35_right.bind (run row30373Orientation.signs 32 0x927442a3a24374a274924392a372a34292b742a7b297a2b67285749243924231ba80b78092704392b072a072a0814231b780815031508210b097a27676957285a19497839853825380537053315232509150815021509530)) = box30373_11_gram37_run0 := by decide +kernel

private def box30373_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram37_run0.bind (run row30373Orientation.signs 12 0x927442a3a24374a274924392a372a34292b742a7b297a2b6))).map Grid.toRows)
private def box30373_11_gram37_run32 : Option (Grid 12) := box30373_11_gram37_run32Rows.map Grid.ofRows
private theorem box30373_11_gram37_run32_eq : (box30373_11_gram37_run0.bind (run row30373Orientation.signs 12 0x927442a3a24374a274924392a372a34292b742a7b297a2b6)) = box30373_11_gram37_run32 := by decide +kernel

private theorem box30373_11_gram37_run : box30373_11_gram35_right.bind (run row30373Orientation.signs 44 0x927442a3a24374a274924392a372a34292b742a7b297a2b67285749243924231ba80b78092704392b072a072a0814231b780815031508210b097a27676957285a19497839853825380537053315232509150815021509530) = box30373_11_gram37_run32 :=
  run_from_eq row30373Orientation.signs 32 12 0x927442a3a24374a274924392a372a34292b742a7b297a2b67285749243924231ba80b78092704392b072a072a0814231b780815031508210b097a27676957285a19497839853825380537053315232509150815021509530 box30373_11_gram37_run0_eq (box30373_11_gram37_run32_eq)

def box30373_11_gram37 : Tree 12 := .close 44 0x927442a3a24374a274924392a372a34292b742a7b297a2b67285749243924231ba80b78092704392b072a072a0814231b780815031508210b097a27676957285a19497839853825380537053315232509150815021509530
private theorem box30373_11_gram37_checked : box30373_11_gram37.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram37_run (by decide +kernel)

def box30373_11_gram35 : Tree 12 := .split 32 0x92b7b072b780b297b097b072b78072858253b07243909270327092b7b297b0977285825370534051549032708250809370939783985340913190915095309210 0 5 (113733416977835) box30373_11_gram36 box30373_11_gram37
private theorem box30373_11_gram35_checked : box30373_11_gram35.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram35_run box30373_11_gram35_left_eq box30373_11_gram35_right_eq box30373_11_gram36_checked box30373_11_gram37_checked

private def box30373_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram34_right.bind (run row30373Orientation.signs 12 0xa19491503285918082508150809370939853915295109210))).map Grid.toRows)
private def box30373_11_gram38_run0 : Option (Grid 12) := box30373_11_gram38_run0Rows.map Grid.ofRows
private theorem box30373_11_gram38_run0_eq : (box30373_11_gram34_right.bind (run row30373Orientation.signs 12 0xa19491503285918082508150809370939853915295109210)) = box30373_11_gram38_run0 := by decide +kernel

private theorem box30373_11_gram38_run : box30373_11_gram34_right.bind (run row30373Orientation.signs 12 0xa19491503285918082508150809370939853915295109210) = box30373_11_gram38_run0 :=
  box30373_11_gram38_run0_eq

private def box30373_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram38_run0 0 0 0 5 (113733416977835) false).map Grid.toRows)
private def box30373_11_gram38_left : Option (Grid 12) := box30373_11_gram38_leftRows.map Grid.ofRows
private theorem box30373_11_gram38_left_eq : splitChild? row30373Orientation.signs box30373_11_gram38_run0 0 0 0 5 (113733416977835) false = box30373_11_gram38_left := by decide +kernel

private def box30373_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram38_run0 0 0 0 5 (113733416977835) true).map Grid.toRows)
private def box30373_11_gram38_right : Option (Grid 12) := box30373_11_gram38_rightRows.map Grid.ofRows
private theorem box30373_11_gram38_right_eq : splitChild? row30373Orientation.signs box30373_11_gram38_run0 0 0 0 5 (113733416977835) true = box30373_11_gram38_right := by decide +kernel

private def box30373_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram38_left.bind (run row30373Orientation.signs 32 0x927442a3a24374a274924392a372921042a7a2b6728582537492ba8091303210b297b09797839853a0814231b7808150315095109210b0977285a194a9839783985380537053439243914251549031903250915021509530))).map Grid.toRows)
private def box30373_11_gram39_run0 : Option (Grid 12) := box30373_11_gram39_run0Rows.map Grid.ofRows
private theorem box30373_11_gram39_run0_eq : (box30373_11_gram38_left.bind (run row30373Orientation.signs 32 0x927442a3a24374a274924392a372921042a7a2b6728582537492ba8091303210b297b09797839853a0814231b7808150315095109210b0977285a194a9839783985380537053439243914251549031903250915021509530)) = box30373_11_gram39_run0 := by decide +kernel

private def box30373_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram39_run0.bind (run row30373Orientation.signs 12 0x927442a3a24374a274924392a372921042a7a2b672858253))).map Grid.toRows)
private def box30373_11_gram39_run32 : Option (Grid 12) := box30373_11_gram39_run32Rows.map Grid.ofRows
private theorem box30373_11_gram39_run32_eq : (box30373_11_gram39_run0.bind (run row30373Orientation.signs 12 0x927442a3a24374a274924392a372921042a7a2b672858253)) = box30373_11_gram39_run32 := by decide +kernel

private theorem box30373_11_gram39_run : box30373_11_gram38_left.bind (run row30373Orientation.signs 44 0x927442a3a24374a274924392a372921042a7a2b6728582537492ba8091303210b297b09797839853a0814231b7808150315095109210b0977285a194a9839783985380537053439243914251549031903250915021509530) = box30373_11_gram39_run32 :=
  run_from_eq row30373Orientation.signs 32 12 0x927442a3a24374a274924392a372921042a7a2b6728582537492ba8091303210b297b09797839853a0814231b7808150315095109210b0977285a194a9839783985380537053439243914251549031903250915021509530 box30373_11_gram39_run0_eq (box30373_11_gram39_run32_eq)

def box30373_11_gram39 : Tree 12 := .close 44 0x927442a3a24374a274924392a372921042a7a2b6728582537492ba8091303210b297b09797839853a0814231b7808150315095109210b0977285a194a9839783985380537053439243914251549031903250915021509530
private theorem box30373_11_gram39_checked : box30373_11_gram39.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram39_run (by decide +kernel)

private def box30373_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram38_right.bind (run row30373Orientation.signs 32 0x74a2749242a7a2b674924231ba80315092b7b097728582534392b072a0723152a0814231b78032508210b297b097a2b672853285a19470534390ba80b780a97082508150921082104210b297b097708597839853805370534091a08191508150315021509530))).map Grid.toRows)
private def box30373_11_gram40_run0 : Option (Grid 12) := box30373_11_gram40_run0Rows.map Grid.ofRows
private theorem box30373_11_gram40_run0_eq : (box30373_11_gram38_right.bind (run row30373Orientation.signs 32 0x74a2749242a7a2b674924231ba80315092b7b097728582534392b072a0723152a0814231b78032508210b297b097a2b672853285a19470534390ba80b780a97082508150921082104210b297b097708597839853805370534091a08191508150315021509530)) = box30373_11_gram40_run0 := by decide +kernel

private def box30373_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram40_run0.bind (run row30373Orientation.signs 19 0x74a2749242a7a2b674924231ba80315092b7b097728582534392b072a0723152a0814231b780))).map Grid.toRows)
private def box30373_11_gram40_run32 : Option (Grid 12) := box30373_11_gram40_run32Rows.map Grid.ofRows
private theorem box30373_11_gram40_run32_eq : (box30373_11_gram40_run0.bind (run row30373Orientation.signs 19 0x74a2749242a7a2b674924231ba80315092b7b097728582534392b072a0723152a0814231b780)) = box30373_11_gram40_run32 := by decide +kernel

private theorem box30373_11_gram40_run : box30373_11_gram38_right.bind (run row30373Orientation.signs 51 0x74a2749242a7a2b674924231ba80315092b7b097728582534392b072a0723152a0814231b78032508210b297b097a2b672853285a19470534390ba80b780a97082508150921082104210b297b097708597839853805370534091a08191508150315021509530) = box30373_11_gram40_run32 :=
  run_from_eq row30373Orientation.signs 32 19 0x74a2749242a7a2b674924231ba80315092b7b097728582534392b072a0723152a0814231b78032508210b297b097a2b672853285a19470534390ba80b780a97082508150921082104210b297b097708597839853805370534091a08191508150315021509530 box30373_11_gram40_run0_eq (box30373_11_gram40_run32_eq)

def box30373_11_gram40 : Tree 12 := .close 51 0x74a2749242a7a2b674924231ba80315092b7b097728582534392b072a0723152a0814231b78032508210b297b097a2b672853285a19470534390ba80b780a97082508150921082104210b297b097708597839853805370534091a08191508150315021509530
private theorem box30373_11_gram40_checked : box30373_11_gram40.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram40_run (by decide +kernel)

def box30373_11_gram38 : Tree 12 := .split 12 0xa19491503285918082508150809370939853915295109210 0 5 (113733416977835) box30373_11_gram39 box30373_11_gram40
private theorem box30373_11_gram38_checked : box30373_11_gram38.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram38_run box30373_11_gram38_left_eq box30373_11_gram38_right_eq box30373_11_gram39_checked box30373_11_gram40_checked

def box30373_11_gram34 : Tree 12 := .split 6 0x92b7b2977285921082102150 0 9 (146647805616409) box30373_11_gram35 box30373_11_gram38
private theorem box30373_11_gram34_checked : box30373_11_gram34.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram34_run box30373_11_gram34_left_eq box30373_11_gram34_right_eq box30373_11_gram35_checked box30373_11_gram38_checked

private def box30373_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram33_right.bind (run row30373Orientation.signs 32 0xa194a972a172718092709150712092b7b297a2b67285ba70927082702150821092b7b097728581757093509397839853b072a072a081b78071808270215095307120b297b097a2b672858175b072ba80b780718092708270821092b7b297b09772858175a1947093509397839853b072a072b052a0817180927082709150215095307120821092b7b297a276769572858175a194509371809270825091508150215095307120821092b7809370935093978398539053705321509530))).map Grid.toRows)
private def box30373_11_gram41_run0 : Option (Grid 12) := box30373_11_gram41_run0Rows.map Grid.ofRows
private theorem box30373_11_gram41_run0_eq : (box30373_11_gram33_right.bind (run row30373Orientation.signs 32 0xa194a972a172718092709150712092b7b297a2b67285ba70927082702150821092b7b097728581757093509397839853b072a072a081b78071808270215095307120b297b097a2b672858175b072ba80b780718092708270821092b7b297b09772858175a1947093509397839853b072a072b052a0817180927082709150215095307120821092b7b297a276769572858175a194509371809270825091508150215095307120821092b7809370935093978398539053705321509530)) = box30373_11_gram41_run0 := by decide +kernel

private def box30373_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram41_run0.bind (run row30373Orientation.signs 32 0xa194a972a172718092709150712092b7b297a2b67285ba70927082702150821092b7b097728581757093509397839853b072a072a081b78071808270215095307120b297b097a2b672858175b072ba80b780718092708270821092b7b297b09772858175a1947093509397839853b072a072b052a081718092708270))).map Grid.toRows)
private def box30373_11_gram41_run32 : Option (Grid 12) := box30373_11_gram41_run32Rows.map Grid.ofRows
private theorem box30373_11_gram41_run32_eq : (box30373_11_gram41_run0.bind (run row30373Orientation.signs 32 0xa194a972a172718092709150712092b7b297a2b67285ba70927082702150821092b7b097728581757093509397839853b072a072a081b78071808270215095307120b297b097a2b672858175b072ba80b780718092708270821092b7b297b09772858175a1947093509397839853b072a072b052a081718092708270)) = box30373_11_gram41_run32 := by decide +kernel

private def box30373_11_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram41_run32.bind (run row30373Orientation.signs 30 0xa194a972a172718092709150712092b7b297a2b67285ba70927082702150821092b7b097728581757093509397839853b072a072a081b78071808270))).map Grid.toRows)
private def box30373_11_gram41_run64 : Option (Grid 12) := box30373_11_gram41_run64Rows.map Grid.ofRows
private theorem box30373_11_gram41_run64_eq : (box30373_11_gram41_run32.bind (run row30373Orientation.signs 30 0xa194a972a172718092709150712092b7b297a2b67285ba70927082702150821092b7b097728581757093509397839853b072a072a081b78071808270)) = box30373_11_gram41_run64 := by decide +kernel

private theorem box30373_11_gram41_run : box30373_11_gram33_right.bind (run row30373Orientation.signs 94 0xa194a972a172718092709150712092b7b297a2b67285ba70927082702150821092b7b097728581757093509397839853b072a072a081b78071808270215095307120b297b097a2b672858175b072ba80b780718092708270821092b7b297b09772858175a1947093509397839853b072a072b052a0817180927082709150215095307120821092b7b297a276769572858175a194509371809270825091508150215095307120821092b7809370935093978398539053705321509530) = box30373_11_gram41_run64 :=
  run_from_eq row30373Orientation.signs 32 62 0xa194a972a172718092709150712092b7b297a2b67285ba70927082702150821092b7b097728581757093509397839853b072a072a081b78071808270215095307120b297b097a2b672858175b072ba80b780718092708270821092b7b297b09772858175a1947093509397839853b072a072b052a0817180927082709150215095307120821092b7b297a276769572858175a194509371809270825091508150215095307120821092b7809370935093978398539053705321509530 box30373_11_gram41_run0_eq (run_from_eq row30373Orientation.signs 32 30 0xa194a972a172718092709150712092b7b297a2b67285ba70927082702150821092b7b097728581757093509397839853b072a072a081b78071808270215095307120b297b097a2b672858175b072ba80b780718092708270821092b7b297b09772858175a1947093509397839853b072a072b052a081718092708270 box30373_11_gram41_run32_eq (box30373_11_gram41_run64_eq))

def box30373_11_gram41 : Tree 12 := .close 94 0xa194a972a172718092709150712092b7b297a2b67285ba70927082702150821092b7b097728581757093509397839853b072a072a081b78071808270215095307120b297b097a2b672858175b072ba80b780718092708270821092b7b297b09772858175a1947093509397839853b072a072b052a0817180927082709150215095307120821092b7b297a276769572858175a194509371809270825091508150215095307120821092b7809370935093978398539053705321509530
private theorem box30373_11_gram41_checked : box30373_11_gram41.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram41_run (by decide +kernel)

def box30373_11_gram33 : Tree 12 := .split 6 0x809350939530509398709230 0 5 (124229587129584) box30373_11_gram34 box30373_11_gram41
theorem box30373_11_gram33_checked : box30373_11_gram33.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram33_run box30373_11_gram33_left_eq box30373_11_gram33_right_eq box30373_11_gram34_checked box30373_11_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
