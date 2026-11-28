module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.Bounds

/-! # Gram checks for row 30373 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram42_left.bind (run row30373Orientation.signs 7 0x8093509321509530509395839870))).map Grid.toRows)
private def box30373_13_gram43_run0 : Option (Grid 12) := box30373_13_gram43_run0Rows.map Grid.ofRows
private theorem box30373_13_gram43_run0_eq : (box30373_13_gram42_left.bind (run row30373Orientation.signs 7 0x8093509321509530509395839870)) = box30373_13_gram43_run0 := by decide +kernel

private theorem box30373_13_gram43_run : box30373_13_gram42_left.bind (run row30373Orientation.signs 7 0x8093509321509530509395839870) = box30373_13_gram43_run0 :=
  box30373_13_gram43_run0_eq

private def box30373_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram43_run0 0 0 0 9 (148495502434183) false).map Grid.toRows)
private def box30373_13_gram43_left : Option (Grid 12) := box30373_13_gram43_leftRows.map Grid.ofRows
private theorem box30373_13_gram43_left_eq : splitChild? row30373Orientation.signs box30373_13_gram43_run0 0 0 0 9 (148495502434183) false = box30373_13_gram43_left := by decide +kernel

private def box30373_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram43_run0 0 0 0 9 (148495502434183) true).map Grid.toRows)
private def box30373_13_gram43_right : Option (Grid 12) := box30373_13_gram43_rightRows.map Grid.ofRows
private theorem box30373_13_gram43_right_eq : splitChild? row30373Orientation.signs box30373_13_gram43_run0 0 0 0 9 (148495502434183) true = box30373_13_gram43_right := by decide +kernel

private def box30373_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram43_left.bind (run row30373Orientation.signs 17 0x32707285425154904390821040919150215080937093509398539180987095309210))).map Grid.toRows)
private def box30373_13_gram44_run0 : Option (Grid 12) := box30373_13_gram44_run0Rows.map Grid.ofRows
private theorem box30373_13_gram44_run0_eq : (box30373_13_gram43_left.bind (run row30373Orientation.signs 17 0x32707285425154904390821040919150215080937093509398539180987095309210)) = box30373_13_gram44_run0 := by decide +kernel

private theorem box30373_13_gram44_run : box30373_13_gram43_left.bind (run row30373Orientation.signs 17 0x32707285425154904390821040919150215080937093509398539180987095309210) = box30373_13_gram44_run0 :=
  box30373_13_gram44_run0_eq

private def box30373_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram44_run0 0 0 0 5 (114604449846098) false).map Grid.toRows)
private def box30373_13_gram44_left : Option (Grid 12) := box30373_13_gram44_leftRows.map Grid.ofRows
private theorem box30373_13_gram44_left_eq : splitChild? row30373Orientation.signs box30373_13_gram44_run0 0 0 0 5 (114604449846098) false = box30373_13_gram44_left := by decide +kernel

private def box30373_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram44_run0 0 0 0 5 (114604449846098) true).map Grid.toRows)
private def box30373_13_gram44_right : Option (Grid 12) := box30373_13_gram44_rightRows.map Grid.ofRows
private theorem box30373_13_gram44_right_eq : splitChild? row30373Orientation.signs box30373_13_gram44_run0 0 0 0 5 (114604449846098) true = box30373_13_gram44_right := by decide +kernel

private def box30373_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram44_left.bind (run row30373Orientation.signs 32 0xb2a6a271ba80a194a873a073a972a372a172a072a942a34292b742a7b297a2b674924392ba70b072a072a0814231b78092b7b297b097a2b67285a174825374924392b07274324231ba80b7809130321092b771534392b072a072a0814231b780718092708150315092b7b297b097728597839853825380537053439242313190925032509150315021509530))).map Grid.toRows)
private def box30373_13_gram45_run0 : Option (Grid 12) := box30373_13_gram45_run0Rows.map Grid.ofRows
private theorem box30373_13_gram45_run0_eq : (box30373_13_gram44_left.bind (run row30373Orientation.signs 32 0xb2a6a271ba80a194a873a073a972a372a172a072a942a34292b742a7b297a2b674924392ba70b072a072a0814231b78092b7b297b097a2b67285a174825374924392b07274324231ba80b7809130321092b771534392b072a072a0814231b780718092708150315092b7b297b097728597839853825380537053439242313190925032509150315021509530)) = box30373_13_gram45_run0 := by decide +kernel

private def box30373_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram45_run0.bind (run row30373Orientation.signs 32 0xb2a6a271ba80a194a873a073a972a372a172a072a942a34292b742a7b297a2b674924392ba70b072a072a0814231b78092b7b297b097a2b67285a174825374924392b07274324231ba80b780))).map Grid.toRows)
private def box30373_13_gram45_run32 : Option (Grid 12) := box30373_13_gram45_run32Rows.map Grid.ofRows
private theorem box30373_13_gram45_run32_eq : (box30373_13_gram45_run0.bind (run row30373Orientation.signs 32 0xb2a6a271ba80a194a873a073a972a372a172a072a942a34292b742a7b297a2b674924392ba70b072a072a0814231b78092b7b297b097a2b67285a174825374924392b07274324231ba80b780)) = box30373_13_gram45_run32 := by decide +kernel

private def box30373_13_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram45_run32.bind (run row30373Orientation.signs 6 0xb2a6a271ba80a194a873a073))).map Grid.toRows)
private def box30373_13_gram45_run64 : Option (Grid 12) := box30373_13_gram45_run64Rows.map Grid.ofRows
private theorem box30373_13_gram45_run64_eq : (box30373_13_gram45_run32.bind (run row30373Orientation.signs 6 0xb2a6a271ba80a194a873a073)) = box30373_13_gram45_run64 := by decide +kernel

private theorem box30373_13_gram45_run : box30373_13_gram44_left.bind (run row30373Orientation.signs 70 0xb2a6a271ba80a194a873a073a972a372a172a072a942a34292b742a7b297a2b674924392ba70b072a072a0814231b78092b7b297b097a2b67285a174825374924392b07274324231ba80b7809130321092b771534392b072a072a0814231b780718092708150315092b7b297b097728597839853825380537053439242313190925032509150315021509530) = box30373_13_gram45_run64 :=
  run_from_eq row30373Orientation.signs 32 38 0xb2a6a271ba80a194a873a073a972a372a172a072a942a34292b742a7b297a2b674924392ba70b072a072a0814231b78092b7b297b097a2b67285a174825374924392b07274324231ba80b7809130321092b771534392b072a072a0814231b780718092708150315092b7b297b097728597839853825380537053439242313190925032509150315021509530 box30373_13_gram45_run0_eq (run_from_eq row30373Orientation.signs 32 6 0xb2a6a271ba80a194a873a073a972a372a172a072a942a34292b742a7b297a2b674924392ba70b072a072a0814231b78092b7b297b097a2b67285a174825374924392b07274324231ba80b780 box30373_13_gram45_run32_eq (box30373_13_gram45_run64_eq))

def box30373_13_gram45 : Tree 12 := .close 70 0xb2a6a271ba80a194a873a073a972a372a172a072a942a34292b742a7b297a2b674924392ba70b072a072a0814231b78092b7b297b097a2b67285a174825374924392b07274324231ba80b7809130321092b771534392b072a072a0814231b780718092708150315092b7b297b097728597839853825380537053439242313190925032509150315021509530
private theorem box30373_13_gram45_checked : box30373_13_gram45.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram45_run (by decide +kernel)

private def box30373_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram44_right.bind (run row30373Orientation.signs 32 0xb2a6a294a9724231ba7092b742a7b297a2b64392b072a0724231b780ba7092b7b297b097a2b674924392b072a0724231ba80b78092b7b097a2b672854392b072a0724231ba80b780927032708210a27676957285b052a081b58082508150821092b7b297b0977285a194809397839853705331909250825091508150315021509530))).map Grid.toRows)
private def box30373_13_gram46_run0 : Option (Grid 12) := box30373_13_gram46_run0Rows.map Grid.ofRows
private theorem box30373_13_gram46_run0_eq : (box30373_13_gram44_right.bind (run row30373Orientation.signs 32 0xb2a6a294a9724231ba7092b742a7b297a2b64392b072a0724231b780ba7092b7b297b097a2b674924392b072a0724231ba80b78092b7b097a2b672854392b072a0724231ba80b780927032708210a27676957285b052a081b58082508150821092b7b297b0977285a194809397839853705331909250825091508150315021509530)) = box30373_13_gram46_run0 := by decide +kernel

private def box30373_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram46_run0.bind (run row30373Orientation.signs 32 0xb2a6a294a9724231ba7092b742a7b297a2b64392b072a0724231b780ba7092b7b297b097a2b674924392b072a0724231ba80b78092b7b097a2b672854392b072a072))).map Grid.toRows)
private def box30373_13_gram46_run32 : Option (Grid 12) := box30373_13_gram46_run32Rows.map Grid.ofRows
private theorem box30373_13_gram46_run32_eq : (box30373_13_gram46_run0.bind (run row30373Orientation.signs 32 0xb2a6a294a9724231ba7092b742a7b297a2b64392b072a0724231b780ba7092b7b297b097a2b674924392b072a0724231ba80b78092b7b097a2b672854392b072a072)) = box30373_13_gram46_run32 := by decide +kernel

private def box30373_13_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram46_run32.bind (run row30373Orientation.signs 1 0xb2a6))).map Grid.toRows)
private def box30373_13_gram46_run64 : Option (Grid 12) := box30373_13_gram46_run64Rows.map Grid.ofRows
private theorem box30373_13_gram46_run64_eq : (box30373_13_gram46_run32.bind (run row30373Orientation.signs 1 0xb2a6)) = box30373_13_gram46_run64 := by decide +kernel

private theorem box30373_13_gram46_run : box30373_13_gram44_right.bind (run row30373Orientation.signs 65 0xb2a6a294a9724231ba7092b742a7b297a2b64392b072a0724231b780ba7092b7b297b097a2b674924392b072a0724231ba80b78092b7b097a2b672854392b072a0724231ba80b780927032708210a27676957285b052a081b58082508150821092b7b297b0977285a194809397839853705331909250825091508150315021509530) = box30373_13_gram46_run64 :=
  run_from_eq row30373Orientation.signs 32 33 0xb2a6a294a9724231ba7092b742a7b297a2b64392b072a0724231b780ba7092b7b297b097a2b674924392b072a0724231ba80b78092b7b097a2b672854392b072a0724231ba80b780927032708210a27676957285b052a081b58082508150821092b7b297b0977285a194809397839853705331909250825091508150315021509530 box30373_13_gram46_run0_eq (run_from_eq row30373Orientation.signs 32 1 0xb2a6a294a9724231ba7092b742a7b297a2b64392b072a0724231b780ba7092b7b297b097a2b674924392b072a0724231ba80b78092b7b097a2b672854392b072a072 box30373_13_gram46_run32_eq (box30373_13_gram46_run64_eq))

def box30373_13_gram46 : Tree 12 := .close 65 0xb2a6a294a9724231ba7092b742a7b297a2b64392b072a0724231b780ba7092b7b297b097a2b674924392b072a0724231ba80b78092b7b097a2b672854392b072a0724231ba80b780927032708210a27676957285b052a081b58082508150821092b7b297b0977285a194809397839853705331909250825091508150315021509530
private theorem box30373_13_gram46_checked : box30373_13_gram46.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram46_run (by decide +kernel)

def box30373_13_gram44 : Tree 12 := .split 17 0x32707285425154904390821040919150215080937093509398539180987095309210 0 5 (114604449846098) box30373_13_gram45 box30373_13_gram46
private theorem box30373_13_gram44_checked : box30373_13_gram44.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram44_run box30373_13_gram44_left_eq box30373_13_gram44_right_eq box30373_13_gram45_checked box30373_13_gram46_checked

private def box30373_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram43_right.bind (run row30373Orientation.signs 2 0x80939210))).map Grid.toRows)
private def box30373_13_gram47_run0 : Option (Grid 12) := box30373_13_gram47_run0Rows.map Grid.ofRows
private theorem box30373_13_gram47_run0_eq : (box30373_13_gram43_right.bind (run row30373Orientation.signs 2 0x80939210)) = box30373_13_gram47_run0 := by decide +kernel

private theorem box30373_13_gram47_run : box30373_13_gram43_right.bind (run row30373Orientation.signs 2 0x80939210) = box30373_13_gram47_run0 :=
  box30373_13_gram47_run0_eq

private def box30373_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram47_run0 0 0 0 5 (122672034607742) false).map Grid.toRows)
private def box30373_13_gram47_left : Option (Grid 12) := box30373_13_gram47_leftRows.map Grid.ofRows
private theorem box30373_13_gram47_left_eq : splitChild? row30373Orientation.signs box30373_13_gram47_run0 0 0 0 5 (122672034607742) false = box30373_13_gram47_left := by decide +kernel

private def box30373_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram47_run0 0 0 0 5 (122672034607742) true).map Grid.toRows)
private def box30373_13_gram47_right : Option (Grid 12) := box30373_13_gram47_rightRows.map Grid.ofRows
private theorem box30373_13_gram47_right_eq : splitChild? row30373Orientation.signs box30373_13_gram47_run0 0 0 0 5 (122672034607742) true = box30373_13_gram47_right := by decide +kernel

private def box30373_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram47_left.bind (run row30373Orientation.signs 22 0xa9729180b152915292b7b297a276769572858253b5803280825092108210b597b09797839853815021509530))).map Grid.toRows)
private def box30373_13_gram48_run0 : Option (Grid 12) := box30373_13_gram48_run0Rows.map Grid.ofRows
private theorem box30373_13_gram48_run0_eq : (box30373_13_gram47_left.bind (run row30373Orientation.signs 22 0xa9729180b152915292b7b297a276769572858253b5803280825092108210b597b09797839853815021509530)) = box30373_13_gram48_run0 := by decide +kernel

private theorem box30373_13_gram48_run : box30373_13_gram47_left.bind (run row30373Orientation.signs 22 0xa9729180b152915292b7b297a276769572858253b5803280825092108210b597b09797839853815021509530) = box30373_13_gram48_run0 :=
  box30373_13_gram48_run0_eq

private def box30373_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram48_run0 0 0 0 9 (158572916334414) false).map Grid.toRows)
private def box30373_13_gram48_left : Option (Grid 12) := box30373_13_gram48_leftRows.map Grid.ofRows
private theorem box30373_13_gram48_left_eq : splitChild? row30373Orientation.signs box30373_13_gram48_run0 0 0 0 9 (158572916334414) false = box30373_13_gram48_left := by decide +kernel

private def box30373_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram48_run0 0 0 0 9 (158572916334414) true).map Grid.toRows)
private def box30373_13_gram48_right : Option (Grid 12) := box30373_13_gram48_rightRows.map Grid.ofRows
private theorem box30373_13_gram48_right_eq : splitChild? row30373Orientation.signs box30373_13_gram48_run0 0 0 0 9 (158572916334414) true = box30373_13_gram48_right := by decide +kernel

private def box30373_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram48_left.bind (run row30373Orientation.signs 16 0xb097b780b0973285705343904210a19480937093978398534091319091509530))).map Grid.toRows)
private def box30373_13_gram49_run0 : Option (Grid 12) := box30373_13_gram49_run0Rows.map Grid.ofRows
private theorem box30373_13_gram49_run0_eq : (box30373_13_gram48_left.bind (run row30373Orientation.signs 16 0xb097b780b0973285705343904210a19480937093978398534091319091509530)) = box30373_13_gram49_run0 := by decide +kernel

private theorem box30373_13_gram49_run : box30373_13_gram48_left.bind (run row30373Orientation.signs 16 0xb097b780b0973285705343904210a19480937093978398534091319091509530) = box30373_13_gram49_run0 :=
  box30373_13_gram49_run0_eq

private def box30373_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram49_run0 0 0 0 5 (112759036196922) false).map Grid.toRows)
private def box30373_13_gram49_left : Option (Grid 12) := box30373_13_gram49_leftRows.map Grid.ofRows
private theorem box30373_13_gram49_left_eq : splitChild? row30373Orientation.signs box30373_13_gram49_run0 0 0 0 5 (112759036196922) false = box30373_13_gram49_left := by decide +kernel

private def box30373_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram49_run0 0 0 0 5 (112759036196922) true).map Grid.toRows)
private def box30373_13_gram49_right : Option (Grid 12) := box30373_13_gram49_rightRows.map Grid.ofRows
private theorem box30373_13_gram49_right_eq : splitChild? row30373Orientation.signs box30373_13_gram49_run0 0 0 0 5 (112759036196922) true = box30373_13_gram49_right := by decide +kernel

private def box30373_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram49_left.bind (run row30373Orientation.signs 32 0xa297a2b6b2a6a2434392a372a942a342ba71b780b180921042a7b097a2b6a17474924231ba80b78071808150913092103210b297b0977285a084809397839853845382537153705384924392a08142514051423154909250825032508150315021509530))).map Grid.toRows)
private def box30373_13_gram50_run0 : Option (Grid 12) := box30373_13_gram50_run0Rows.map Grid.ofRows
private theorem box30373_13_gram50_run0_eq : (box30373_13_gram49_left.bind (run row30373Orientation.signs 32 0xa297a2b6b2a6a2434392a372a942a342ba71b780b180921042a7b097a2b6a17474924231ba80b78071808150913092103210b297b0977285a084809397839853845382537153705384924392a08142514051423154909250825032508150315021509530)) = box30373_13_gram50_run0 := by decide +kernel

private def box30373_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram50_run0.bind (run row30373Orientation.signs 18 0xa297a2b6b2a6a2434392a372a942a342ba71b780b180921042a7b097a2b6a17474924231))).map Grid.toRows)
private def box30373_13_gram50_run32 : Option (Grid 12) := box30373_13_gram50_run32Rows.map Grid.ofRows
private theorem box30373_13_gram50_run32_eq : (box30373_13_gram50_run0.bind (run row30373Orientation.signs 18 0xa297a2b6b2a6a2434392a372a942a342ba71b780b180921042a7b097a2b6a17474924231)) = box30373_13_gram50_run32 := by decide +kernel

private theorem box30373_13_gram50_run : box30373_13_gram49_left.bind (run row30373Orientation.signs 50 0xa297a2b6b2a6a2434392a372a942a342ba71b780b180921042a7b097a2b6a17474924231ba80b78071808150913092103210b297b0977285a084809397839853845382537153705384924392a08142514051423154909250825032508150315021509530) = box30373_13_gram50_run32 :=
  run_from_eq row30373Orientation.signs 32 18 0xa297a2b6b2a6a2434392a372a942a342ba71b780b180921042a7b097a2b6a17474924231ba80b78071808150913092103210b297b0977285a084809397839853845382537153705384924392a08142514051423154909250825032508150315021509530 box30373_13_gram50_run0_eq (box30373_13_gram50_run32_eq)

def box30373_13_gram50 : Tree 12 := .close 50 0xa297a2b6b2a6a2434392a372a942a342ba71b780b180921042a7b097a2b6a17474924231ba80b78071808150913092103210b297b0977285a084809397839853845382537153705384924392a08142514051423154909250825032508150315021509530
private theorem box30373_13_gram50_checked : box30373_13_gram50.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram50_run (by decide +kernel)

private def box30373_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram49_right.bind (run row30373Orientation.signs 32 0x907470934093407397a274a243a274924392a972a372a942a34292b742a7b297a2b674924231ba704392b072a072a0814231b780927092b7b297b097a2b67285a194825343923152ba80b780a970325092108210b297b0973285978398537053a0814231b780825091508150315021509530))).map Grid.toRows)
private def box30373_13_gram51_run0 : Option (Grid 12) := box30373_13_gram51_run0Rows.map Grid.ofRows
private theorem box30373_13_gram51_run0_eq : (box30373_13_gram49_right.bind (run row30373Orientation.signs 32 0x907470934093407397a274a243a274924392a972a372a942a34292b742a7b297a2b674924231ba704392b072a072a0814231b780927092b7b297b097a2b67285a194825343923152ba80b780a970325092108210b297b0973285978398537053a0814231b780825091508150315021509530)) = box30373_13_gram51_run0 := by decide +kernel

private def box30373_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram51_run0.bind (run row30373Orientation.signs 25 0x907470934093407397a274a243a274924392a972a372a942a34292b742a7b297a2b674924231ba704392b072a072a0814231))).map Grid.toRows)
private def box30373_13_gram51_run32 : Option (Grid 12) := box30373_13_gram51_run32Rows.map Grid.ofRows
private theorem box30373_13_gram51_run32_eq : (box30373_13_gram51_run0.bind (run row30373Orientation.signs 25 0x907470934093407397a274a243a274924392a972a372a942a34292b742a7b297a2b674924231ba704392b072a072a0814231)) = box30373_13_gram51_run32 := by decide +kernel

private theorem box30373_13_gram51_run : box30373_13_gram49_right.bind (run row30373Orientation.signs 57 0x907470934093407397a274a243a274924392a972a372a942a34292b742a7b297a2b674924231ba704392b072a072a0814231b780927092b7b297b097a2b67285a194825343923152ba80b780a970325092108210b297b0973285978398537053a0814231b780825091508150315021509530) = box30373_13_gram51_run32 :=
  run_from_eq row30373Orientation.signs 32 25 0x907470934093407397a274a243a274924392a972a372a942a34292b742a7b297a2b674924231ba704392b072a072a0814231b780927092b7b297b097a2b67285a194825343923152ba80b780a970325092108210b297b0973285978398537053a0814231b780825091508150315021509530 box30373_13_gram51_run0_eq (box30373_13_gram51_run32_eq)

def box30373_13_gram51 : Tree 12 := .close 57 0x907470934093407397a274a243a274924392a972a372a942a34292b742a7b297a2b674924231ba704392b072a072a0814231b780927092b7b297b097a2b67285a194825343923152ba80b780a970325092108210b297b0973285978398537053a0814231b780825091508150315021509530
private theorem box30373_13_gram51_checked : box30373_13_gram51.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram51_run (by decide +kernel)

def box30373_13_gram49 : Tree 12 := .split 16 0xb097b780b0973285705343904210a19480937093978398534091319091509530 0 5 (112759036196922) box30373_13_gram50 box30373_13_gram51
private theorem box30373_13_gram49_checked : box30373_13_gram49.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram49_run box30373_13_gram49_left_eq box30373_13_gram49_right_eq box30373_13_gram50_checked box30373_13_gram51_checked

private def box30373_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram48_right.bind (run row30373Orientation.signs 9 0xa194809370939853a9723190915095309210))).map Grid.toRows)
private def box30373_13_gram52_run0 : Option (Grid 12) := box30373_13_gram52_run0Rows.map Grid.ofRows
private theorem box30373_13_gram52_run0_eq : (box30373_13_gram48_right.bind (run row30373Orientation.signs 9 0xa194809370939853a9723190915095309210)) = box30373_13_gram52_run0 := by decide +kernel

private theorem box30373_13_gram52_run : box30373_13_gram48_right.bind (run row30373Orientation.signs 9 0xa194809370939853a9723190915095309210) = box30373_13_gram52_run0 :=
  box30373_13_gram52_run0_eq

private def box30373_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram52_run0 0 0 0 5 (112759036196922) false).map Grid.toRows)
private def box30373_13_gram52_left : Option (Grid 12) := box30373_13_gram52_leftRows.map Grid.ofRows
private theorem box30373_13_gram52_left_eq : splitChild? row30373Orientation.signs box30373_13_gram52_run0 0 0 0 5 (112759036196922) false = box30373_13_gram52_left := by decide +kernel

private def box30373_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram52_run0 0 0 0 5 (112759036196922) true).map Grid.toRows)
private def box30373_13_gram52_right : Option (Grid 12) := box30373_13_gram52_rightRows.map Grid.ofRows
private theorem box30373_13_gram52_right_eq : splitChild? row30373Orientation.signs box30373_13_gram52_run0 0 0 0 5 (112759036196922) true = box30373_13_gram52_right := by decide +kernel

private def box30373_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram52_left.bind (run row30373Orientation.signs 32 0xb2a6a2434392a372a342ba71b780b180921042a7b297b097a2b67285a1748253749243924231ba80b78071808150913092103210b297b0977285809397839853715370534391a0818250915081503150215095309510))).map Grid.toRows)
private def box30373_13_gram53_run0 : Option (Grid 12) := box30373_13_gram53_run0Rows.map Grid.ofRows
private theorem box30373_13_gram53_run0_eq : (box30373_13_gram52_left.bind (run row30373Orientation.signs 32 0xb2a6a2434392a372a342ba71b780b180921042a7b297b097a2b67285a1748253749243924231ba80b78071808150913092103210b297b0977285809397839853715370534391a0818250915081503150215095309510)) = box30373_13_gram53_run0 := by decide +kernel

private def box30373_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram53_run0.bind (run row30373Orientation.signs 11 0xb2a6a2434392a372a342ba71b780b180921042a7b297))).map Grid.toRows)
private def box30373_13_gram53_run32 : Option (Grid 12) := box30373_13_gram53_run32Rows.map Grid.ofRows
private theorem box30373_13_gram53_run32_eq : (box30373_13_gram53_run0.bind (run row30373Orientation.signs 11 0xb2a6a2434392a372a342ba71b780b180921042a7b297)) = box30373_13_gram53_run32 := by decide +kernel

private theorem box30373_13_gram53_run : box30373_13_gram52_left.bind (run row30373Orientation.signs 43 0xb2a6a2434392a372a342ba71b780b180921042a7b297b097a2b67285a1748253749243924231ba80b78071808150913092103210b297b0977285809397839853715370534391a0818250915081503150215095309510) = box30373_13_gram53_run32 :=
  run_from_eq row30373Orientation.signs 32 11 0xb2a6a2434392a372a342ba71b780b180921042a7b297b097a2b67285a1748253749243924231ba80b78071808150913092103210b297b0977285809397839853715370534391a0818250915081503150215095309510 box30373_13_gram53_run0_eq (box30373_13_gram53_run32_eq)

def box30373_13_gram53 : Tree 12 := .close 43 0xb2a6a2434392a372a342ba71b780b180921042a7b297b097a2b67285a1748253749243924231ba80b78071808150913092103210b297b0977285809397839853715370534391a0818250915081503150215095309510
private theorem box30373_13_gram53_checked : box30373_13_gram53.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram53_run (by decide +kernel)

private def box30373_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram52_right.bind (run row30373Orientation.signs 32 0x74a2749242a7a2b64231ba707285825374924392a072a0814231b7803250b097a2b672853285a19470534390ba80b780a970825092108210b297b097708597839853805370534091a081319091508150315021509530))).map Grid.toRows)
private def box30373_13_gram54_run0 : Option (Grid 12) := box30373_13_gram54_run0Rows.map Grid.ofRows
private theorem box30373_13_gram54_run0_eq : (box30373_13_gram52_right.bind (run row30373Orientation.signs 32 0x74a2749242a7a2b64231ba707285825374924392a072a0814231b7803250b097a2b672853285a19470534390ba80b780a970825092108210b297b097708597839853805370534091a081319091508150315021509530)) = box30373_13_gram54_run0 := by decide +kernel

private def box30373_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram54_run0.bind (run row30373Orientation.signs 11 0x74a2749242a7a2b64231ba707285825374924392a072))).map Grid.toRows)
private def box30373_13_gram54_run32 : Option (Grid 12) := box30373_13_gram54_run32Rows.map Grid.ofRows
private theorem box30373_13_gram54_run32_eq : (box30373_13_gram54_run0.bind (run row30373Orientation.signs 11 0x74a2749242a7a2b64231ba707285825374924392a072)) = box30373_13_gram54_run32 := by decide +kernel

private theorem box30373_13_gram54_run : box30373_13_gram52_right.bind (run row30373Orientation.signs 43 0x74a2749242a7a2b64231ba707285825374924392a072a0814231b7803250b097a2b672853285a19470534390ba80b780a970825092108210b297b097708597839853805370534091a081319091508150315021509530) = box30373_13_gram54_run32 :=
  run_from_eq row30373Orientation.signs 32 11 0x74a2749242a7a2b64231ba707285825374924392a072a0814231b7803250b097a2b672853285a19470534390ba80b780a970825092108210b297b097708597839853805370534091a081319091508150315021509530 box30373_13_gram54_run0_eq (box30373_13_gram54_run32_eq)

def box30373_13_gram54 : Tree 12 := .close 43 0x74a2749242a7a2b64231ba707285825374924392a072a0814231b7803250b097a2b672853285a19470534390ba80b780a970825092108210b297b097708597839853805370534091a081319091508150315021509530
private theorem box30373_13_gram54_checked : box30373_13_gram54.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram54_run (by decide +kernel)

def box30373_13_gram52 : Tree 12 := .split 9 0xa194809370939853a9723190915095309210 0 5 (112759036196922) box30373_13_gram53 box30373_13_gram54
private theorem box30373_13_gram52_checked : box30373_13_gram52.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram48_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram52_run box30373_13_gram52_left_eq box30373_13_gram52_right_eq box30373_13_gram53_checked box30373_13_gram54_checked

def box30373_13_gram48 : Tree 12 := .split 22 0xa9729180b152915292b7b297a276769572858253b5803280825092108210b597b09797839853815021509530 0 9 (158572916334414) box30373_13_gram49 box30373_13_gram52
private theorem box30373_13_gram48_checked : box30373_13_gram48.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram48_run box30373_13_gram48_left_eq box30373_13_gram48_right_eq box30373_13_gram49_checked box30373_13_gram52_checked

private def box30373_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram47_right.bind (run row30373Orientation.signs 32 0x219591a4a972a17292b7a2b6ba709270b072a072a081b7807180a2b672858175a194b072ba80b78071808270915071208210b297b097a09772858175b072a081b780718092708270215071208210b297b09772858175a19470935093978398537153319071809270825091508150315021509530712082107093509397839853705321509530))).map Grid.toRows)
private def box30373_13_gram55_run0 : Option (Grid 12) := box30373_13_gram55_run0Rows.map Grid.ofRows
private theorem box30373_13_gram55_run0_eq : (box30373_13_gram47_right.bind (run row30373Orientation.signs 32 0x219591a4a972a17292b7a2b6ba709270b072a072a081b7807180a2b672858175a194b072ba80b78071808270915071208210b297b097a09772858175b072a081b780718092708270215071208210b297b09772858175a19470935093978398537153319071809270825091508150315021509530712082107093509397839853705321509530)) = box30373_13_gram55_run0 := by decide +kernel

private def box30373_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram55_run0.bind (run row30373Orientation.signs 32 0x219591a4a972a17292b7a2b6ba709270b072a072a081b7807180a2b672858175a194b072ba80b78071808270915071208210b297b097a09772858175b072a081b78071809270))).map Grid.toRows)
private def box30373_13_gram55_run32 : Option (Grid 12) := box30373_13_gram55_run32Rows.map Grid.ofRows
private theorem box30373_13_gram55_run32_eq : (box30373_13_gram55_run0.bind (run row30373Orientation.signs 32 0x219591a4a972a17292b7a2b6ba709270b072a072a081b7807180a2b672858175a194b072ba80b78071808270915071208210b297b097a09772858175b072a081b78071809270)) = box30373_13_gram55_run32 := by decide +kernel

private def box30373_13_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram55_run32.bind (run row30373Orientation.signs 3 0x219591a4a972))).map Grid.toRows)
private def box30373_13_gram55_run64 : Option (Grid 12) := box30373_13_gram55_run64Rows.map Grid.ofRows
private theorem box30373_13_gram55_run64_eq : (box30373_13_gram55_run32.bind (run row30373Orientation.signs 3 0x219591a4a972)) = box30373_13_gram55_run64 := by decide +kernel

private theorem box30373_13_gram55_run : box30373_13_gram47_right.bind (run row30373Orientation.signs 67 0x219591a4a972a17292b7a2b6ba709270b072a072a081b7807180a2b672858175a194b072ba80b78071808270915071208210b297b097a09772858175b072a081b780718092708270215071208210b297b09772858175a19470935093978398537153319071809270825091508150315021509530712082107093509397839853705321509530) = box30373_13_gram55_run64 :=
  run_from_eq row30373Orientation.signs 32 35 0x219591a4a972a17292b7a2b6ba709270b072a072a081b7807180a2b672858175a194b072ba80b78071808270915071208210b297b097a09772858175b072a081b780718092708270215071208210b297b09772858175a19470935093978398537153319071809270825091508150315021509530712082107093509397839853705321509530 box30373_13_gram55_run0_eq (run_from_eq row30373Orientation.signs 32 3 0x219591a4a972a17292b7a2b6ba709270b072a072a081b7807180a2b672858175a194b072ba80b78071808270915071208210b297b097a09772858175b072a081b78071809270 box30373_13_gram55_run32_eq (box30373_13_gram55_run64_eq))

def box30373_13_gram55 : Tree 12 := .close 67 0x219591a4a972a17292b7a2b6ba709270b072a072a081b7807180a2b672858175a194b072ba80b78071808270915071208210b297b097a09772858175b072a081b780718092708270215071208210b297b09772858175a19470935093978398537153319071809270825091508150315021509530712082107093509397839853705321509530
private theorem box30373_13_gram55_checked : box30373_13_gram55.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram55_run (by decide +kernel)

def box30373_13_gram47 : Tree 12 := .split 2 0x80939210 0 5 (122672034607742) box30373_13_gram48 box30373_13_gram55
private theorem box30373_13_gram47_checked : box30373_13_gram47.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram47_run box30373_13_gram47_left_eq box30373_13_gram47_right_eq box30373_13_gram48_checked box30373_13_gram55_checked

def box30373_13_gram43 : Tree 12 := .split 7 0x8093509321509530509395839870 0 9 (148495502434183) box30373_13_gram44 box30373_13_gram47
theorem box30373_13_gram43_checked : box30373_13_gram43.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram43_run box30373_13_gram43_left_eq box30373_13_gram43_right_eq box30373_13_gram44_checked box30373_13_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
