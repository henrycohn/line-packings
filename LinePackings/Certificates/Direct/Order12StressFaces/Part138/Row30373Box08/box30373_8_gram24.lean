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
private def box30373_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram8_right.bind (run row30373Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box30373_8_gram24_run0 : Option (Grid 12) := box30373_8_gram24_run0Rows.map Grid.ofRows
private theorem box30373_8_gram24_run0_eq : (box30373_8_gram8_right.bind (run row30373Orientation.signs 2 0x32707053)) = box30373_8_gram24_run0 := by decide +kernel

private theorem box30373_8_gram24_run : box30373_8_gram8_right.bind (run row30373Orientation.signs 2 0x32707053) = box30373_8_gram24_run0 :=
  box30373_8_gram24_run0_eq

private def box30373_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram24_run0 0 0 0 9 (165000623800119) false).map Grid.toRows)
private def box30373_8_gram24_left : Option (Grid 12) := box30373_8_gram24_leftRows.map Grid.ofRows
private theorem box30373_8_gram24_left_eq : splitChild? row30373Orientation.signs box30373_8_gram24_run0 0 0 0 9 (165000623800119) false = box30373_8_gram24_left := by decide +kernel

private def box30373_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram24_run0 0 0 0 9 (165000623800119) true).map Grid.toRows)
private def box30373_8_gram24_right : Option (Grid 12) := box30373_8_gram24_rightRows.map Grid.ofRows
private theorem box30373_8_gram24_right_eq : splitChild? row30373Orientation.signs box30373_8_gram24_run0 0 0 0 9 (165000623800119) true = box30373_8_gram24_right := by decide +kernel

private def box30373_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram24_left.bind (run row30373Orientation.signs 8 0x80935093953092b75093958398709230))).map Grid.toRows)
private def box30373_8_gram25_run0 : Option (Grid 12) := box30373_8_gram25_run0Rows.map Grid.ofRows
private theorem box30373_8_gram25_run0_eq : (box30373_8_gram24_left.bind (run row30373Orientation.signs 8 0x80935093953092b75093958398709230)) = box30373_8_gram25_run0 := by decide +kernel

private theorem box30373_8_gram25_run : box30373_8_gram24_left.bind (run row30373Orientation.signs 8 0x80935093953092b75093958398709230) = box30373_8_gram25_run0 :=
  box30373_8_gram25_run0_eq

private def box30373_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram25_run0 0 0 0 5 (126506561157211) false).map Grid.toRows)
private def box30373_8_gram25_left : Option (Grid 12) := box30373_8_gram25_leftRows.map Grid.ofRows
private theorem box30373_8_gram25_left_eq : splitChild? row30373Orientation.signs box30373_8_gram25_run0 0 0 0 5 (126506561157211) false = box30373_8_gram25_left := by decide +kernel

private def box30373_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram25_run0 0 0 0 5 (126506561157211) true).map Grid.toRows)
private def box30373_8_gram25_right : Option (Grid 12) := box30373_8_gram25_rightRows.map Grid.ofRows
private theorem box30373_8_gram25_right_eq : splitChild? row30373Orientation.signs box30373_8_gram25_run0 0 0 0 5 (126506561157211) true = box30373_8_gram25_right := by decide +kernel

private def box30373_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram25_left.bind (run row30373Orientation.signs 13 0x915292b7b2977285825332808250921082108053315021509530))).map Grid.toRows)
private def box30373_8_gram26_run0 : Option (Grid 12) := box30373_8_gram26_run0Rows.map Grid.ofRows
private theorem box30373_8_gram26_run0_eq : (box30373_8_gram25_left.bind (run row30373Orientation.signs 13 0x915292b7b2977285825332808250921082108053315021509530)) = box30373_8_gram26_run0 := by decide +kernel

private theorem box30373_8_gram26_run : box30373_8_gram25_left.bind (run row30373Orientation.signs 13 0x915292b7b2977285825332808250921082108053315021509530) = box30373_8_gram26_run0 :=
  box30373_8_gram26_run0_eq

private def box30373_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram26_run0 0 0 0 9 (143944532549725) false).map Grid.toRows)
private def box30373_8_gram26_left : Option (Grid 12) := box30373_8_gram26_leftRows.map Grid.ofRows
private theorem box30373_8_gram26_left_eq : splitChild? row30373Orientation.signs box30373_8_gram26_run0 0 0 0 9 (143944532549725) false = box30373_8_gram26_left := by decide +kernel

private def box30373_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram26_run0 0 0 0 9 (143944532549725) true).map Grid.toRows)
private def box30373_8_gram26_right : Option (Grid 12) := box30373_8_gram26_rightRows.map Grid.ofRows
private theorem box30373_8_gram26_right_eq : splitChild? row30373Orientation.signs box30373_8_gram26_run0 0 0 0 9 (143944532549725) true = box30373_8_gram26_right := by decide +kernel

private def box30373_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram26_left.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a67492ba62ba80a27092b742a7a2b67492b072a072a081ba8042a7b297b097a2b6a1947492a972b072a072ba80b78092b742a7b297a2b6b072a0724231ba809270728582534392b072a0723152b780325092b7b097a2b672858253b072423174904390ba80b78032707285825342537053b072a081425140515490327082508150b297b097a19480937093978398534091915095309210))).map Grid.toRows)
private def box30373_8_gram27_run0 : Option (Grid 12) := box30373_8_gram27_run0Rows.map Grid.ofRows
private theorem box30373_8_gram27_run0_eq : (box30373_8_gram26_left.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a67492ba62ba80a27092b742a7a2b67492b072a072a081ba8042a7b297b097a2b6a1947492a972b072a072ba80b78092b742a7b297a2b6b072a0724231ba809270728582534392b072a0723152b780325092b7b097a2b672858253b072423174904390ba80b78032707285825342537053b072a081425140515490327082508150b297b097a19480937093978398534091915095309210)) = box30373_8_gram27_run0 := by decide +kernel

private def box30373_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram27_run0.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a67492ba62ba80a27092b742a7a2b67492b072a072a081ba8042a7b297b097a2b6a1947492a972b072a072ba80b78092b742a7b297a2b6b072a0724231ba809270728582534392b072a0723152b780325092b7b097a2b6))).map Grid.toRows)
private def box30373_8_gram27_run32 : Option (Grid 12) := box30373_8_gram27_run32Rows.map Grid.ofRows
private theorem box30373_8_gram27_run32_eq : (box30373_8_gram27_run0.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a67492ba62ba80a27092b742a7a2b67492b072a072a081ba8042a7b297b097a2b6a1947492a972b072a072ba80b78092b742a7b297a2b6b072a0724231ba809270728582534392b072a0723152b780325092b7b097a2b6)) = box30373_8_gram27_run32 := by decide +kernel

private def box30373_8_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram27_run32.bind (run row30373Orientation.signs 14 0x42a7a2b6b2a67492ba62ba80a27092b742a7a2b67492b072a072a081))).map Grid.toRows)
private def box30373_8_gram27_run64 : Option (Grid 12) := box30373_8_gram27_run64Rows.map Grid.ofRows
private theorem box30373_8_gram27_run64_eq : (box30373_8_gram27_run32.bind (run row30373Orientation.signs 14 0x42a7a2b6b2a67492ba62ba80a27092b742a7a2b67492b072a072a081)) = box30373_8_gram27_run64 := by decide +kernel

private theorem box30373_8_gram27_run : box30373_8_gram26_left.bind (run row30373Orientation.signs 78 0x42a7a2b6b2a67492ba62ba80a27092b742a7a2b67492b072a072a081ba8042a7b297b097a2b6a1947492a972b072a072ba80b78092b742a7b297a2b6b072a0724231ba809270728582534392b072a0723152b780325092b7b097a2b672858253b072423174904390ba80b78032707285825342537053b072a081425140515490327082508150b297b097a19480937093978398534091915095309210) = box30373_8_gram27_run64 :=
  run_from_eq row30373Orientation.signs 32 46 0x42a7a2b6b2a67492ba62ba80a27092b742a7a2b67492b072a072a081ba8042a7b297b097a2b6a1947492a972b072a072ba80b78092b742a7b297a2b6b072a0724231ba809270728582534392b072a0723152b780325092b7b097a2b672858253b072423174904390ba80b78032707285825342537053b072a081425140515490327082508150b297b097a19480937093978398534091915095309210 box30373_8_gram27_run0_eq (run_from_eq row30373Orientation.signs 32 14 0x42a7a2b6b2a67492ba62ba80a27092b742a7a2b67492b072a072a081ba8042a7b297b097a2b6a1947492a972b072a072ba80b78092b742a7b297a2b6b072a0724231ba809270728582534392b072a0723152b780325092b7b097a2b6 box30373_8_gram27_run32_eq (box30373_8_gram27_run64_eq))

def box30373_8_gram27 : Tree 12 := .close 78 0x42a7a2b6b2a67492ba62ba80a27092b742a7a2b67492b072a072a081ba8042a7b297b097a2b6a1947492a972b072a072ba80b78092b742a7b297a2b6b072a0724231ba809270728582534392b072a0723152b780325092b7b097a2b672858253b072423174904390ba80b78032707285825342537053b072a081425140515490327082508150b297b097a19480937093978398534091915095309210
private theorem box30373_8_gram27_checked : box30373_8_gram27.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box30373_8_gram27_run (by decide +kernel)

private def box30373_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram26_right.bind (run row30373Orientation.signs 8 0x328542107085a1948093915095309510))).map Grid.toRows)
private def box30373_8_gram28_run0 : Option (Grid 12) := box30373_8_gram28_run0Rows.map Grid.ofRows
private theorem box30373_8_gram28_run0_eq : (box30373_8_gram26_right.bind (run row30373Orientation.signs 8 0x328542107085a1948093915095309510)) = box30373_8_gram28_run0 := by decide +kernel

private theorem box30373_8_gram28_run : box30373_8_gram26_right.bind (run row30373Orientation.signs 8 0x328542107085a1948093915095309510) = box30373_8_gram28_run0 :=
  box30373_8_gram28_run0_eq

private def box30373_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram28_run0 0 0 0 5 (115153799451298) false).map Grid.toRows)
private def box30373_8_gram28_left : Option (Grid 12) := box30373_8_gram28_leftRows.map Grid.ofRows
private theorem box30373_8_gram28_left_eq : splitChild? row30373Orientation.signs box30373_8_gram28_run0 0 0 0 5 (115153799451298) false = box30373_8_gram28_left := by decide +kernel

private def box30373_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram28_run0 0 0 0 5 (115153799451298) true).map Grid.toRows)
private def box30373_8_gram28_right : Option (Grid 12) := box30373_8_gram28_rightRows.map Grid.ofRows
private theorem box30373_8_gram28_right_eq : splitChild? row30373Orientation.signs box30373_8_gram28_run0 0 0 0 5 (115153799451298) true = box30373_8_gram28_right := by decide +kernel

private def box30373_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram28_left.bind (run row30373Orientation.signs 30 0x74a2749292b742a7a2b674924231ba80b78031509210b09772858093978398538253705343924391a081425154903190325091508150215095309510))).map Grid.toRows)
private def box30373_8_gram29_run0 : Option (Grid 12) := box30373_8_gram29_run0Rows.map Grid.ofRows
private theorem box30373_8_gram29_run0_eq : (box30373_8_gram28_left.bind (run row30373Orientation.signs 30 0x74a2749292b742a7a2b674924231ba80b78031509210b09772858093978398538253705343924391a081425154903190325091508150215095309510)) = box30373_8_gram29_run0 := by decide +kernel

private theorem box30373_8_gram29_run : box30373_8_gram28_left.bind (run row30373Orientation.signs 30 0x74a2749292b742a7a2b674924231ba80b78031509210b09772858093978398538253705343924391a081425154903190325091508150215095309510) = box30373_8_gram29_run0 :=
  box30373_8_gram29_run0_eq

def box30373_8_gram29 : Tree 12 := .close 30 0x74a2749292b742a7a2b674924231ba80b78031509210b09772858093978398538253705343924391a081425154903190325091508150215095309510
private theorem box30373_8_gram29_checked : box30373_8_gram29.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box30373_8_gram29_run (by decide +kernel)

private def box30373_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram28_right.bind (run row30373Orientation.signs 32 0x91a49174715374a27492a972a172743242313150a2b67285439242314390ba8071803180825032508150712092108210b097328597839853805370534091a081825091508150315021509530))).map Grid.toRows)
private def box30373_8_gram30_run0 : Option (Grid 12) := box30373_8_gram30_run0Rows.map Grid.ofRows
private theorem box30373_8_gram30_run0_eq : (box30373_8_gram28_right.bind (run row30373Orientation.signs 32 0x91a49174715374a27492a972a172743242313150a2b67285439242314390ba8071803180825032508150712092108210b097328597839853805370534091a081825091508150315021509530)) = box30373_8_gram30_run0 := by decide +kernel

private def box30373_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram30_run0.bind (run row30373Orientation.signs 6 0x91a49174715374a27492a972))).map Grid.toRows)
private def box30373_8_gram30_run32 : Option (Grid 12) := box30373_8_gram30_run32Rows.map Grid.ofRows
private theorem box30373_8_gram30_run32_eq : (box30373_8_gram30_run0.bind (run row30373Orientation.signs 6 0x91a49174715374a27492a972)) = box30373_8_gram30_run32 := by decide +kernel

private theorem box30373_8_gram30_run : box30373_8_gram28_right.bind (run row30373Orientation.signs 38 0x91a49174715374a27492a972a172743242313150a2b67285439242314390ba8071803180825032508150712092108210b097328597839853805370534091a081825091508150315021509530) = box30373_8_gram30_run32 :=
  run_from_eq row30373Orientation.signs 32 6 0x91a49174715374a27492a972a172743242313150a2b67285439242314390ba8071803180825032508150712092108210b097328597839853805370534091a081825091508150315021509530 box30373_8_gram30_run0_eq (box30373_8_gram30_run32_eq)

def box30373_8_gram30 : Tree 12 := .close 38 0x91a49174715374a27492a972a172743242313150a2b67285439242314390ba8071803180825032508150712092108210b097328597839853805370534091a081825091508150315021509530
private theorem box30373_8_gram30_checked : box30373_8_gram30.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box30373_8_gram30_run (by decide +kernel)

def box30373_8_gram28 : Tree 12 := .split 8 0x328542107085a1948093915095309510 0 5 (115153799451298) box30373_8_gram29 box30373_8_gram30
private theorem box30373_8_gram28_checked : box30373_8_gram28.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box30373_8_gram28_run box30373_8_gram28_left_eq box30373_8_gram28_right_eq box30373_8_gram29_checked box30373_8_gram30_checked

def box30373_8_gram26 : Tree 12 := .split 13 0x915292b7b2977285825332808250921082108053315021509530 0 9 (143944532549725) box30373_8_gram27 box30373_8_gram28
private theorem box30373_8_gram26_checked : box30373_8_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box30373_8_gram26_run box30373_8_gram26_left_eq box30373_8_gram26_right_eq box30373_8_gram27_checked box30373_8_gram28_checked

private def box30373_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram25_right.bind (run row30373Orientation.signs 32 0x219591a4a972a172927021507120a2b672857093509397839853ba80b072a072a081827072858175a1947180825091502150953071208210b297b097a276769580937093509397839853905370539152925021509530))).map Grid.toRows)
private def box30373_8_gram31_run0 : Option (Grid 12) := box30373_8_gram31_run0Rows.map Grid.ofRows
private theorem box30373_8_gram31_run0_eq : (box30373_8_gram25_right.bind (run row30373Orientation.signs 32 0x219591a4a972a172927021507120a2b672857093509397839853ba80b072a072a081827072858175a1947180825091502150953071208210b297b097a276769580937093509397839853905370539152925021509530)) = box30373_8_gram31_run0 := by decide +kernel

private def box30373_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram31_run0.bind (run row30373Orientation.signs 11 0x219591a4a972a172927021507120a2b6728570935093))).map Grid.toRows)
private def box30373_8_gram31_run32 : Option (Grid 12) := box30373_8_gram31_run32Rows.map Grid.ofRows
private theorem box30373_8_gram31_run32_eq : (box30373_8_gram31_run0.bind (run row30373Orientation.signs 11 0x219591a4a972a172927021507120a2b6728570935093)) = box30373_8_gram31_run32 := by decide +kernel

private theorem box30373_8_gram31_run : box30373_8_gram25_right.bind (run row30373Orientation.signs 43 0x219591a4a972a172927021507120a2b672857093509397839853ba80b072a072a081827072858175a1947180825091502150953071208210b297b097a276769580937093509397839853905370539152925021509530) = box30373_8_gram31_run32 :=
  run_from_eq row30373Orientation.signs 32 11 0x219591a4a972a172927021507120a2b672857093509397839853ba80b072a072a081827072858175a1947180825091502150953071208210b297b097a276769580937093509397839853905370539152925021509530 box30373_8_gram31_run0_eq (box30373_8_gram31_run32_eq)

def box30373_8_gram31 : Tree 12 := .close 43 0x219591a4a972a172927021507120a2b672857093509397839853ba80b072a072a081827072858175a1947180825091502150953071208210b297b097a276769580937093509397839853905370539152925021509530
private theorem box30373_8_gram31_checked : box30373_8_gram31.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box30373_8_gram31_run (by decide +kernel)

def box30373_8_gram25 : Tree 12 := .split 8 0x80935093953092b75093958398709230 0 5 (126506561157211) box30373_8_gram26 box30373_8_gram31
private theorem box30373_8_gram25_checked : box30373_8_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box30373_8_gram25_run box30373_8_gram25_left_eq box30373_8_gram25_right_eq box30373_8_gram26_checked box30373_8_gram31_checked

private def box30373_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram24_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
private def box30373_8_gram32_run0 : Option (Grid 12) := box30373_8_gram32_run0Rows.map Grid.ofRows
private theorem box30373_8_gram32_run0_eq : (box30373_8_gram24_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_8_gram32_run0 := by decide +kernel

private theorem box30373_8_gram32_run : box30373_8_gram24_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_8_gram32_run0 :=
  box30373_8_gram32_run0_eq

private def box30373_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram32_run0 0 0 0 5 (139948943295066) false).map Grid.toRows)
private def box30373_8_gram32_left : Option (Grid 12) := box30373_8_gram32_leftRows.map Grid.ofRows
private theorem box30373_8_gram32_left_eq : splitChild? row30373Orientation.signs box30373_8_gram32_run0 0 0 0 5 (139948943295066) false = box30373_8_gram32_left := by decide +kernel

private def box30373_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram32_run0 0 0 0 5 (139948943295066) true).map Grid.toRows)
private def box30373_8_gram32_right : Option (Grid 12) := box30373_8_gram32_rightRows.map Grid.ofRows
private theorem box30373_8_gram32_right_eq : splitChild? row30373Orientation.signs box30373_8_gram32_run0 0 0 0 5 (139948943295066) true = box30373_8_gram32_right := by decide +kernel

private def box30373_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram32_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_8_gram33_run0 : Option (Grid 12) := box30373_8_gram33_run0Rows.map Grid.ofRows
private theorem box30373_8_gram33_run0_eq : (box30373_8_gram32_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_8_gram33_run0 := by decide +kernel

private theorem box30373_8_gram33_run : box30373_8_gram32_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_8_gram33_run0 :=
  box30373_8_gram33_run0_eq

private def box30373_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram33_run0 0 0 0 9 (186056715050513) false).map Grid.toRows)
private def box30373_8_gram33_left : Option (Grid 12) := box30373_8_gram33_leftRows.map Grid.ofRows
private theorem box30373_8_gram33_left_eq : splitChild? row30373Orientation.signs box30373_8_gram33_run0 0 0 0 9 (186056715050513) false = box30373_8_gram33_left := by decide +kernel

private def box30373_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram33_run0 0 0 0 9 (186056715050513) true).map Grid.toRows)
private def box30373_8_gram33_right : Option (Grid 12) := box30373_8_gram33_rightRows.map Grid.ofRows
private theorem box30373_8_gram33_right_eq : splitChild? row30373Orientation.signs box30373_8_gram33_run0 0 0 0 9 (186056715050513) true = box30373_8_gram33_right := by decide +kernel

private def box30373_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram33_left.bind (run row30373Orientation.signs 6 0x809395839853987095109210))).map Grid.toRows)
private def box30373_8_gram34_run0 : Option (Grid 12) := box30373_8_gram34_run0Rows.map Grid.ofRows
private theorem box30373_8_gram34_run0_eq : (box30373_8_gram33_left.bind (run row30373Orientation.signs 6 0x809395839853987095109210)) = box30373_8_gram34_run0 := by decide +kernel

private theorem box30373_8_gram34_run : box30373_8_gram33_left.bind (run row30373Orientation.signs 6 0x809395839853987095109210) = box30373_8_gram34_run0 :=
  box30373_8_gram34_run0_eq

private def box30373_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram34_run0 0 0 0 5 (121874990520226) false).map Grid.toRows)
private def box30373_8_gram34_left : Option (Grid 12) := box30373_8_gram34_leftRows.map Grid.ofRows
private theorem box30373_8_gram34_left_eq : splitChild? row30373Orientation.signs box30373_8_gram34_run0 0 0 0 5 (121874990520226) false = box30373_8_gram34_left := by decide +kernel

private def box30373_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram34_run0 0 0 0 5 (121874990520226) true).map Grid.toRows)
private def box30373_8_gram34_right : Option (Grid 12) := box30373_8_gram34_rightRows.map Grid.ofRows
private theorem box30373_8_gram34_right_eq : splitChild? row30373Orientation.signs box30373_8_gram34_run0 0 0 0 5 (121874990520226) true = box30373_8_gram34_right := by decide +kernel

private def box30373_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram34_left.bind (run row30373Orientation.signs 32 0x432142a721a7a2b67285a194a9838253a972a172ba62a3424391a271ba809130321074b9b297b097a2b6a194a9837153a972a372a072b4314231ba80b780b1803150b397b197b097a2b6728582533152a0814390ba80b780b180718032504210b398b297b0973285a1949783985370534091a0813190b780825091508150951092108297b0977085a194a98397839853805391529250215095309510))).map Grid.toRows)
private def box30373_8_gram35_run0 : Option (Grid 12) := box30373_8_gram35_run0Rows.map Grid.ofRows
private theorem box30373_8_gram35_run0_eq : (box30373_8_gram34_left.bind (run row30373Orientation.signs 32 0x432142a721a7a2b67285a194a9838253a972a172ba62a3424391a271ba809130321074b9b297b097a2b6a194a9837153a972a372a072b4314231ba80b780b1803150b397b197b097a2b6728582533152a0814390ba80b780b180718032504210b398b297b0973285a1949783985370534091a0813190b780825091508150951092108297b0977085a194a98397839853805391529250215095309510)) = box30373_8_gram35_run0 := by decide +kernel

private def box30373_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram35_run0.bind (run row30373Orientation.signs 32 0x432142a721a7a2b67285a194a9838253a972a172ba62a3424391a271ba809130321074b9b297b097a2b6a194a9837153a972a372a072b4314231ba80b780b1803150b397b197b097a2b6728582533152a0814390ba80b780b1807180))).map Grid.toRows)
private def box30373_8_gram35_run32 : Option (Grid 12) := box30373_8_gram35_run32Rows.map Grid.ofRows
private theorem box30373_8_gram35_run32_eq : (box30373_8_gram35_run0.bind (run row30373Orientation.signs 32 0x432142a721a7a2b67285a194a9838253a972a172ba62a3424391a271ba809130321074b9b297b097a2b6a194a9837153a972a372a072b4314231ba80b780b1803150b397b197b097a2b6728582533152a0814390ba80b780b1807180)) = box30373_8_gram35_run32 := by decide +kernel

private def box30373_8_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram35_run32.bind (run row30373Orientation.signs 14 0x432142a721a7a2b67285a194a9838253a972a172ba62a3424391a271))).map Grid.toRows)
private def box30373_8_gram35_run64 : Option (Grid 12) := box30373_8_gram35_run64Rows.map Grid.ofRows
private theorem box30373_8_gram35_run64_eq : (box30373_8_gram35_run32.bind (run row30373Orientation.signs 14 0x432142a721a7a2b67285a194a9838253a972a172ba62a3424391a271)) = box30373_8_gram35_run64 := by decide +kernel

private theorem box30373_8_gram35_run : box30373_8_gram34_left.bind (run row30373Orientation.signs 78 0x432142a721a7a2b67285a194a9838253a972a172ba62a3424391a271ba809130321074b9b297b097a2b6a194a9837153a972a372a072b4314231ba80b780b1803150b397b197b097a2b6728582533152a0814390ba80b780b180718032504210b398b297b0973285a1949783985370534091a0813190b780825091508150951092108297b0977085a194a98397839853805391529250215095309510) = box30373_8_gram35_run64 :=
  run_from_eq row30373Orientation.signs 32 46 0x432142a721a7a2b67285a194a9838253a972a172ba62a3424391a271ba809130321074b9b297b097a2b6a194a9837153a972a372a072b4314231ba80b780b1803150b397b197b097a2b6728582533152a0814390ba80b780b180718032504210b398b297b0973285a1949783985370534091a0813190b780825091508150951092108297b0977085a194a98397839853805391529250215095309510 box30373_8_gram35_run0_eq (run_from_eq row30373Orientation.signs 32 14 0x432142a721a7a2b67285a194a9838253a972a172ba62a3424391a271ba809130321074b9b297b097a2b6a194a9837153a972a372a072b4314231ba80b780b1803150b397b197b097a2b6728582533152a0814390ba80b780b1807180 box30373_8_gram35_run32_eq (box30373_8_gram35_run64_eq))

def box30373_8_gram35 : Tree 12 := .close 78 0x432142a721a7a2b67285a194a9838253a972a172ba62a3424391a271ba809130321074b9b297b097a2b6a194a9837153a972a372a072b4314231ba80b780b1803150b397b197b097a2b6728582533152a0814390ba80b780b180718032504210b398b297b0973285a1949783985370534091a0813190b780825091508150951092108297b0977085a194a98397839853805391529250215095309510
private theorem box30373_8_gram35_checked : box30373_8_gram35.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box30373_8_gram35_run (by decide +kernel)

private def box30373_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram34_right.bind (run row30373Orientation.signs 18 0xa081b780b0977285a1949783985382709150951091727120921082107053925021509510))).map Grid.toRows)
private def box30373_8_gram36_run0 : Option (Grid 12) := box30373_8_gram36_run0Rows.map Grid.ofRows
private theorem box30373_8_gram36_run0_eq : (box30373_8_gram34_right.bind (run row30373Orientation.signs 18 0xa081b780b0977285a1949783985382709150951091727120921082107053925021509510)) = box30373_8_gram36_run0 := by decide +kernel

private theorem box30373_8_gram36_run : box30373_8_gram34_right.bind (run row30373Orientation.signs 18 0xa081b780b0977285a1949783985382709150951091727120921082107053925021509510) = box30373_8_gram36_run0 :=
  box30373_8_gram36_run0_eq

private def box30373_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram36_run0 0 0 0 9 (175528669425316) false).map Grid.toRows)
private def box30373_8_gram36_left : Option (Grid 12) := box30373_8_gram36_leftRows.map Grid.ofRows
private theorem box30373_8_gram36_left_eq : splitChild? row30373Orientation.signs box30373_8_gram36_run0 0 0 0 9 (175528669425316) false = box30373_8_gram36_left := by decide +kernel

private def box30373_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram36_run0 0 0 0 9 (175528669425316) true).map Grid.toRows)
private def box30373_8_gram36_right : Option (Grid 12) := box30373_8_gram36_rightRows.map Grid.ofRows
private theorem box30373_8_gram36_right_eq : splitChild? row30373Orientation.signs box30373_8_gram36_run0 0 0 0 9 (175528669425316) true = box30373_8_gram36_right := by decide +kernel

private def box30373_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram36_left.bind (run row30373Orientation.signs 32 0x521021a8a2b6b2a6a194a972ba62a281a941a180ba70a2b6a194a972a072a081ba80b780a970b097a2b67285a194a081ba80b780a9708250821092b7b297b097a0978093709397839853915095109210))).map Grid.toRows)
private def box30373_8_gram37_run0 : Option (Grid 12) := box30373_8_gram37_run0Rows.map Grid.ofRows
private theorem box30373_8_gram37_run0_eq : (box30373_8_gram36_left.bind (run row30373Orientation.signs 32 0x521021a8a2b6b2a6a194a972ba62a281a941a180ba70a2b6a194a972a072a081ba80b780a970b097a2b67285a194a081ba80b780a9708250821092b7b297b097a0978093709397839853915095109210)) = box30373_8_gram37_run0 := by decide +kernel

private def box30373_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram37_run0.bind (run row30373Orientation.signs 8 0x521021a8a2b6b2a6a194a972ba62a281))).map Grid.toRows)
private def box30373_8_gram37_run32 : Option (Grid 12) := box30373_8_gram37_run32Rows.map Grid.ofRows
private theorem box30373_8_gram37_run32_eq : (box30373_8_gram37_run0.bind (run row30373Orientation.signs 8 0x521021a8a2b6b2a6a194a972ba62a281)) = box30373_8_gram37_run32 := by decide +kernel

private theorem box30373_8_gram37_run : box30373_8_gram36_left.bind (run row30373Orientation.signs 40 0x521021a8a2b6b2a6a194a972ba62a281a941a180ba70a2b6a194a972a072a081ba80b780a970b097a2b67285a194a081ba80b780a9708250821092b7b297b097a0978093709397839853915095109210) = box30373_8_gram37_run32 :=
  run_from_eq row30373Orientation.signs 32 8 0x521021a8a2b6b2a6a194a972ba62a281a941a180ba70a2b6a194a972a072a081ba80b780a970b097a2b67285a194a081ba80b780a9708250821092b7b297b097a0978093709397839853915095109210 box30373_8_gram37_run0_eq (box30373_8_gram37_run32_eq)

def box30373_8_gram37 : Tree 12 := .close 40 0x521021a8a2b6b2a6a194a972ba62a281a941a180ba70a2b6a194a972a072a081ba80b780a970b097a2b67285a194a081ba80b780a9708250821092b7b297b097a0978093709397839853915095109210
private theorem box30373_8_gram37_checked : box30373_8_gram37.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box30373_8_gram37_run (by decide +kernel)

private def box30373_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram36_right.bind (run row30373Orientation.signs 32 0x72b9b2a6728582a1a281a180ba70b097a2b6a194a972a072ba80b780a970b097a2b67285a072a081ba80b7808270b097a2b67285a194a072a081ba80b780a9708270b097a2b67285a194a081ba80b780a970827092108210b297b097a0977285a194809397839853a9708270915095109210))).map Grid.toRows)
private def box30373_8_gram38_run0 : Option (Grid 12) := box30373_8_gram38_run0Rows.map Grid.ofRows
private theorem box30373_8_gram38_run0_eq : (box30373_8_gram36_right.bind (run row30373Orientation.signs 32 0x72b9b2a6728582a1a281a180ba70b097a2b6a194a972a072ba80b780a970b097a2b67285a072a081ba80b7808270b097a2b67285a194a072a081ba80b780a9708270b097a2b67285a194a081ba80b780a970827092108210b297b097a0977285a194809397839853a9708270915095109210)) = box30373_8_gram38_run0 := by decide +kernel

private def box30373_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram38_run0.bind (run row30373Orientation.signs 25 0x72b9b2a6728582a1a281a180ba70b097a2b6a194a972a072ba80b780a970b097a2b67285a072a081ba80b7808270b097a2b6))).map Grid.toRows)
private def box30373_8_gram38_run32 : Option (Grid 12) := box30373_8_gram38_run32Rows.map Grid.ofRows
private theorem box30373_8_gram38_run32_eq : (box30373_8_gram38_run0.bind (run row30373Orientation.signs 25 0x72b9b2a6728582a1a281a180ba70b097a2b6a194a972a072ba80b780a970b097a2b67285a072a081ba80b7808270b097a2b6)) = box30373_8_gram38_run32 := by decide +kernel

private theorem box30373_8_gram38_run : box30373_8_gram36_right.bind (run row30373Orientation.signs 57 0x72b9b2a6728582a1a281a180ba70b097a2b6a194a972a072ba80b780a970b097a2b67285a072a081ba80b7808270b097a2b67285a194a072a081ba80b780a9708270b097a2b67285a194a081ba80b780a970827092108210b297b097a0977285a194809397839853a9708270915095109210) = box30373_8_gram38_run32 :=
  run_from_eq row30373Orientation.signs 32 25 0x72b9b2a6728582a1a281a180ba70b097a2b6a194a972a072ba80b780a970b097a2b67285a072a081ba80b7808270b097a2b67285a194a072a081ba80b780a9708270b097a2b67285a194a081ba80b780a970827092108210b297b097a0977285a194809397839853a9708270915095109210 box30373_8_gram38_run0_eq (box30373_8_gram38_run32_eq)

def box30373_8_gram38 : Tree 12 := .close 57 0x72b9b2a6728582a1a281a180ba70b097a2b6a194a972a072ba80b780a970b097a2b67285a072a081ba80b7808270b097a2b67285a194a072a081ba80b780a9708270b097a2b67285a194a081ba80b780a970827092108210b297b097a0977285a194809397839853a9708270915095109210
private theorem box30373_8_gram38_checked : box30373_8_gram38.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box30373_8_gram38_run (by decide +kernel)

def box30373_8_gram36 : Tree 12 := .split 18 0xa081b780b0977285a1949783985382709150951091727120921082107053925021509510 0 9 (175528669425316) box30373_8_gram37 box30373_8_gram38
private theorem box30373_8_gram36_checked : box30373_8_gram36.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box30373_8_gram36_run box30373_8_gram36_left_eq box30373_8_gram36_right_eq box30373_8_gram37_checked box30373_8_gram38_checked

def box30373_8_gram34 : Tree 12 := .split 6 0x809395839853987095109210 0 5 (121874990520226) box30373_8_gram35 box30373_8_gram36
private theorem box30373_8_gram34_checked : box30373_8_gram34.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box30373_8_gram34_run box30373_8_gram34_left_eq box30373_8_gram34_right_eq box30373_8_gram35_checked box30373_8_gram36_checked

private theorem box30373_8_gram39_run : box30373_8_gram33_right.bind (run row30373Orientation.signs 0 0x0) = box30373_8_gram33_right :=
  run_from_zero row30373Orientation.signs 0 box30373_8_gram33_right

private def box30373_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram33_right 0 0 0 5 (121874990520226) false).map Grid.toRows)
private def box30373_8_gram39_left : Option (Grid 12) := box30373_8_gram39_leftRows.map Grid.ofRows
private theorem box30373_8_gram39_left_eq : splitChild? row30373Orientation.signs box30373_8_gram33_right 0 0 0 5 (121874990520226) false = box30373_8_gram39_left := by decide +kernel

private def box30373_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram33_right 0 0 0 5 (121874990520226) true).map Grid.toRows)
private def box30373_8_gram39_right : Option (Grid 12) := box30373_8_gram39_rightRows.map Grid.ofRows
private theorem box30373_8_gram39_right_eq : splitChild? row30373Orientation.signs box30373_8_gram33_right 0 0 0 5 (121874990520226) true = box30373_8_gram39_right := by decide +kernel

private def box30373_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram39_left.bind (run row30373Orientation.signs 16 0x9051915095309130951095839172718031809870815098309210708580532150))).map Grid.toRows)
private def box30373_8_gram40_run0 : Option (Grid 12) := box30373_8_gram40_run0Rows.map Grid.ofRows
private theorem box30373_8_gram40_run0_eq : (box30373_8_gram39_left.bind (run row30373Orientation.signs 16 0x9051915095309130951095839172718031809870815098309210708580532150)) = box30373_8_gram40_run0 := by decide +kernel

private theorem box30373_8_gram40_run : box30373_8_gram39_left.bind (run row30373Orientation.signs 16 0x9051915095309130951095839172718031809870815098309210708580532150) = box30373_8_gram40_run0 :=
  box30373_8_gram40_run0_eq

def box30373_8_gram40 : Tree 12 := .close 16 0x9051915095309130951095839172718031809870815098309210708580532150
private theorem box30373_8_gram40_checked : box30373_8_gram40.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box30373_8_gram40_run (by decide +kernel)

private def box30373_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram39_right.bind (run row30373Orientation.signs 11 0x91729210a27695839172987092707120921070532150))).map Grid.toRows)
private def box30373_8_gram41_run0 : Option (Grid 12) := box30373_8_gram41_run0Rows.map Grid.ofRows
private theorem box30373_8_gram41_run0_eq : (box30373_8_gram39_right.bind (run row30373Orientation.signs 11 0x91729210a27695839172987092707120921070532150)) = box30373_8_gram41_run0 := by decide +kernel

private theorem box30373_8_gram41_run : box30373_8_gram39_right.bind (run row30373Orientation.signs 11 0x91729210a27695839172987092707120921070532150) = box30373_8_gram41_run0 :=
  box30373_8_gram41_run0_eq

private def box30373_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram41_run0 0 0 0 9 (196584760675710) false).map Grid.toRows)
private def box30373_8_gram41_left : Option (Grid 12) := box30373_8_gram41_leftRows.map Grid.ofRows
private theorem box30373_8_gram41_left_eq : splitChild? row30373Orientation.signs box30373_8_gram41_run0 0 0 0 9 (196584760675710) false = box30373_8_gram41_left := by decide +kernel

private def box30373_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram41_run0 0 0 0 9 (196584760675710) true).map Grid.toRows)
private def box30373_8_gram41_right : Option (Grid 12) := box30373_8_gram41_rightRows.map Grid.ofRows
private theorem box30373_8_gram41_right_eq : splitChild? row30373Orientation.signs box30373_8_gram41_run0 0 0 0 9 (196584760675710) true = box30373_8_gram41_right := by decide +kernel

private def box30373_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram41_left.bind (run row30373Orientation.signs 32 0xa821a120821021a8a2b6b2a6a19481a2a182a972a07282a1a281a081ba70b297b097a2b67285a194a182a972a07282a1ba80b780a2b6a194a972a072a081ba70a2b6a194a972a072ba80a2b6a072ba80a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b6ba80b780b297b097a081b78092108210b097a097a194809397839853a97291509510))).map Grid.toRows)
private def box30373_8_gram42_run0 : Option (Grid 12) := box30373_8_gram42_run0Rows.map Grid.ofRows
private theorem box30373_8_gram42_run0_eq : (box30373_8_gram41_left.bind (run row30373Orientation.signs 32 0xa821a120821021a8a2b6b2a6a19481a2a182a972a07282a1a281a081ba70b297b097a2b67285a194a182a972a07282a1ba80b780a2b6a194a972a072a081ba70a2b6a194a972a072ba80a2b6a072ba80a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b6ba80b780b297b097a081b78092108210b097a097a194809397839853a97291509510)) = box30373_8_gram42_run0 := by decide +kernel

private def box30373_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram42_run0.bind (run row30373Orientation.signs 32 0xa821a120821021a8a2b6b2a6a19481a2a182a972a07282a1a281a081ba70b297b097a2b67285a194a182a972a07282a1ba80b780a2b6a194a972a072a081ba70a2b6a194a972a072))).map Grid.toRows)
private def box30373_8_gram42_run32 : Option (Grid 12) := box30373_8_gram42_run32Rows.map Grid.ofRows
private theorem box30373_8_gram42_run32_eq : (box30373_8_gram42_run0.bind (run row30373Orientation.signs 32 0xa821a120821021a8a2b6b2a6a19481a2a182a972a07282a1a281a081ba70b297b097a2b67285a194a182a972a07282a1ba80b780a2b6a194a972a072a081ba70a2b6a194a972a072)) = box30373_8_gram42_run32 := by decide +kernel

private def box30373_8_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram42_run32.bind (run row30373Orientation.signs 4 0xa821a120821021a8))).map Grid.toRows)
private def box30373_8_gram42_run64 : Option (Grid 12) := box30373_8_gram42_run64Rows.map Grid.ofRows
private theorem box30373_8_gram42_run64_eq : (box30373_8_gram42_run32.bind (run row30373Orientation.signs 4 0xa821a120821021a8)) = box30373_8_gram42_run64 := by decide +kernel

private theorem box30373_8_gram42_run : box30373_8_gram41_left.bind (run row30373Orientation.signs 68 0xa821a120821021a8a2b6b2a6a19481a2a182a972a07282a1a281a081ba70b297b097a2b67285a194a182a972a07282a1ba80b780a2b6a194a972a072a081ba70a2b6a194a972a072ba80a2b6a072ba80a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b6ba80b780b297b097a081b78092108210b097a097a194809397839853a97291509510) = box30373_8_gram42_run64 :=
  run_from_eq row30373Orientation.signs 32 36 0xa821a120821021a8a2b6b2a6a19481a2a182a972a07282a1a281a081ba70b297b097a2b67285a194a182a972a07282a1ba80b780a2b6a194a972a072a081ba70a2b6a194a972a072ba80a2b6a072ba80a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b6ba80b780b297b097a081b78092108210b097a097a194809397839853a97291509510 box30373_8_gram42_run0_eq (run_from_eq row30373Orientation.signs 32 4 0xa821a120821021a8a2b6b2a6a19481a2a182a972a07282a1a281a081ba70b297b097a2b67285a194a182a972a07282a1ba80b780a2b6a194a972a072a081ba70a2b6a194a972a072 box30373_8_gram42_run32_eq (box30373_8_gram42_run64_eq))

def box30373_8_gram42 : Tree 12 := .close 68 0xa821a120821021a8a2b6b2a6a19481a2a182a972a07282a1a281a081ba70b297b097a2b67285a194a182a972a07282a1ba80b780a2b6a194a972a072a081ba70a2b6a194a972a072ba80a2b6a072ba80a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b6ba80b780b297b097a081b78092108210b097a097a194809397839853a97291509510
private theorem box30373_8_gram42_checked : box30373_8_gram42.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box30373_8_gram42_run (by decide +kernel)

private def box30373_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram41_right.bind (run row30373Orientation.signs 14 0xa972a081b7809210b097a19480939783985331909150951091729210))).map Grid.toRows)
private def box30373_8_gram43_run0 : Option (Grid 12) := box30373_8_gram43_run0Rows.map Grid.ofRows
private theorem box30373_8_gram43_run0_eq : (box30373_8_gram41_right.bind (run row30373Orientation.signs 14 0xa972a081b7809210b097a19480939783985331909150951091729210)) = box30373_8_gram43_run0 := by decide +kernel

private theorem box30373_8_gram43_run : box30373_8_gram41_right.bind (run row30373Orientation.signs 14 0xa972a081b7809210b097a19480939783985331909150951091729210) = box30373_8_gram43_run0 :=
  box30373_8_gram43_run0_eq

private def box30373_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram43_run0 0 0 0 5 (130911966907646) false).map Grid.toRows)
private def box30373_8_gram43_left : Option (Grid 12) := box30373_8_gram43_leftRows.map Grid.ofRows
private theorem box30373_8_gram43_left_eq : splitChild? row30373Orientation.signs box30373_8_gram43_run0 0 0 0 5 (130911966907646) false = box30373_8_gram43_left := by decide +kernel

private def box30373_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_8_gram43_run0 0 0 0 5 (130911966907646) true).map Grid.toRows)
private def box30373_8_gram43_right : Option (Grid 12) := box30373_8_gram43_rightRows.map Grid.ofRows
private theorem box30373_8_gram43_right_eq : splitChild? row30373Orientation.signs box30373_8_gram43_run0 0 0 0 5 (130911966907646) true = box30373_8_gram43_right := by decide +kernel

private def box30373_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram43_left.bind (run row30373Orientation.signs 32 0x32a7a387a2b6b2a67285328582a1a281a821a321ba70a120a194a972a072a2b6ba70a397a072a2b6ba80a072b097a2b6ba80b780ba70a072b097a2b6ba80b780b297b0977295a081b780921082103210b097a097a194809397839853915021509510))).map Grid.toRows)
private def box30373_8_gram44_run0 : Option (Grid 12) := box30373_8_gram44_run0Rows.map Grid.ofRows
private theorem box30373_8_gram44_run0_eq : (box30373_8_gram43_left.bind (run row30373Orientation.signs 32 0x32a7a387a2b6b2a67285328582a1a281a821a321ba70a120a194a972a072a2b6ba70a397a072a2b6ba80a072b097a2b6ba80b780ba70a072b097a2b6ba80b780b297b0977295a081b780921082103210b097a097a194809397839853915021509510)) = box30373_8_gram44_run0 := by decide +kernel

private def box30373_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram44_run0.bind (run row30373Orientation.signs 17 0x32a7a387a2b6b2a67285328582a1a281a821a321ba70a120a194a972a072a2b6ba70))).map Grid.toRows)
private def box30373_8_gram44_run32 : Option (Grid 12) := box30373_8_gram44_run32Rows.map Grid.ofRows
private theorem box30373_8_gram44_run32_eq : (box30373_8_gram44_run0.bind (run row30373Orientation.signs 17 0x32a7a387a2b6b2a67285328582a1a281a821a321ba70a120a194a972a072a2b6ba70)) = box30373_8_gram44_run32 := by decide +kernel

private theorem box30373_8_gram44_run : box30373_8_gram43_left.bind (run row30373Orientation.signs 49 0x32a7a387a2b6b2a67285328582a1a281a821a321ba70a120a194a972a072a2b6ba70a397a072a2b6ba80a072b097a2b6ba80b780ba70a072b097a2b6ba80b780b297b0977295a081b780921082103210b097a097a194809397839853915021509510) = box30373_8_gram44_run32 :=
  run_from_eq row30373Orientation.signs 32 17 0x32a7a387a2b6b2a67285328582a1a281a821a321ba70a120a194a972a072a2b6ba70a397a072a2b6ba80a072b097a2b6ba80b780ba70a072b097a2b6ba80b780b297b0977295a081b780921082103210b097a097a194809397839853915021509510 box30373_8_gram44_run0_eq (box30373_8_gram44_run32_eq)

def box30373_8_gram44 : Tree 12 := .close 49 0x32a7a387a2b6b2a67285328582a1a281a821a321ba70a120a194a972a072a2b6ba70a397a072a2b6ba80a072b097a2b6ba80b780ba70a072b097a2b6ba80b780b297b0977295a081b780921082103210b097a097a194809397839853915021509510
private theorem box30373_8_gram44_checked : box30373_8_gram44.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box30373_8_gram44_run (by decide +kernel)

private def box30373_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram43_right.bind (run row30373Orientation.signs 32 0x521021a7a2b6a194a182a972ba70a9709210b297b097a2b6728582537153a081ba80b780913071203120921082103210b297b097a097a194809397839853725381538053705332509150315021509510))).map Grid.toRows)
private def box30373_8_gram45_run0 : Option (Grid 12) := box30373_8_gram45_run0Rows.map Grid.ofRows
private theorem box30373_8_gram45_run0_eq : (box30373_8_gram43_right.bind (run row30373Orientation.signs 32 0x521021a7a2b6a194a182a972ba70a9709210b297b097a2b6728582537153a081ba80b780913071203120921082103210b297b097a097a194809397839853725381538053705332509150315021509510)) = box30373_8_gram45_run0 := by decide +kernel

private def box30373_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram45_run0.bind (run row30373Orientation.signs 8 0x521021a7a2b6a194a182a972ba70a970))).map Grid.toRows)
private def box30373_8_gram45_run32 : Option (Grid 12) := box30373_8_gram45_run32Rows.map Grid.ofRows
private theorem box30373_8_gram45_run32_eq : (box30373_8_gram45_run0.bind (run row30373Orientation.signs 8 0x521021a7a2b6a194a182a972ba70a970)) = box30373_8_gram45_run32 := by decide +kernel

private theorem box30373_8_gram45_run : box30373_8_gram43_right.bind (run row30373Orientation.signs 40 0x521021a7a2b6a194a182a972ba70a9709210b297b097a2b6728582537153a081ba80b780913071203120921082103210b297b097a097a194809397839853725381538053705332509150315021509510) = box30373_8_gram45_run32 :=
  run_from_eq row30373Orientation.signs 32 8 0x521021a7a2b6a194a182a972ba70a9709210b297b097a2b6728582537153a081ba80b780913071203120921082103210b297b097a097a194809397839853725381538053705332509150315021509510 box30373_8_gram45_run0_eq (box30373_8_gram45_run32_eq)

def box30373_8_gram45 : Tree 12 := .close 40 0x521021a7a2b6a194a182a972ba70a9709210b297b097a2b6728582537153a081ba80b780913071203120921082103210b297b097a097a194809397839853725381538053705332509150315021509510
private theorem box30373_8_gram45_checked : box30373_8_gram45.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box30373_8_gram45_run (by decide +kernel)

def box30373_8_gram43 : Tree 12 := .split 14 0xa972a081b7809210b097a19480939783985331909150951091729210 0 5 (130911966907646) box30373_8_gram44 box30373_8_gram45
private theorem box30373_8_gram43_checked : box30373_8_gram43.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box30373_8_gram43_run box30373_8_gram43_left_eq box30373_8_gram43_right_eq box30373_8_gram44_checked box30373_8_gram45_checked

def box30373_8_gram41 : Tree 12 := .split 11 0x91729210a27695839172987092707120921070532150 0 9 (196584760675710) box30373_8_gram42 box30373_8_gram43
private theorem box30373_8_gram41_checked : box30373_8_gram41.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box30373_8_gram41_run box30373_8_gram41_left_eq box30373_8_gram41_right_eq box30373_8_gram42_checked box30373_8_gram43_checked

def box30373_8_gram39 : Tree 12 := .split 0 0x0 0 5 (121874990520226) box30373_8_gram40 box30373_8_gram41
private theorem box30373_8_gram39_checked : box30373_8_gram39.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box30373_8_gram39_run box30373_8_gram39_left_eq box30373_8_gram39_right_eq box30373_8_gram40_checked box30373_8_gram41_checked

def box30373_8_gram33 : Tree 12 := .split 1 0x2150 0 9 (186056715050513) box30373_8_gram34 box30373_8_gram39
private theorem box30373_8_gram33_checked : box30373_8_gram33.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box30373_8_gram33_run box30373_8_gram33_left_eq box30373_8_gram33_right_eq box30373_8_gram34_checked box30373_8_gram39_checked

private def box30373_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_8_gram32_right.bind (run row30373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30373_8_gram46_run0 : Option (Grid 12) := box30373_8_gram46_run0Rows.map Grid.ofRows
private theorem box30373_8_gram46_run0_eq : (box30373_8_gram32_right.bind (run row30373Orientation.signs 1 0x5130)) = box30373_8_gram46_run0 := by decide +kernel

private theorem box30373_8_gram46_run : box30373_8_gram32_right.bind (run row30373Orientation.signs 1 0x5130) = box30373_8_gram46_run0 :=
  box30373_8_gram46_run0_eq

def box30373_8_gram46 : Tree 12 := .close 1 0x5130
private theorem box30373_8_gram46_checked : box30373_8_gram46.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box30373_8_gram46_run (by decide +kernel)

def box30373_8_gram32 : Tree 12 := .split 1 0x9130 0 5 (139948943295066) box30373_8_gram33 box30373_8_gram46
private theorem box30373_8_gram32_checked : box30373_8_gram32.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box30373_8_gram32_run box30373_8_gram32_left_eq box30373_8_gram32_right_eq box30373_8_gram33_checked box30373_8_gram46_checked

def box30373_8_gram24 : Tree 12 := .split 2 0x32707053 0 9 (165000623800119) box30373_8_gram25 box30373_8_gram32
theorem box30373_8_gram24_checked : box30373_8_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box30373_8_gram24_run box30373_8_gram24_left_eq box30373_8_gram24_right_eq box30373_8_gram25_checked box30373_8_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
