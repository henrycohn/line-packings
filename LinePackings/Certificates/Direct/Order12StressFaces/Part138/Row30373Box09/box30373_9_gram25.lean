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
private def box30373_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram24_left.bind (run row30373Orientation.signs 9 0x8093509398709270953092b7509395309230))).map Grid.toRows)
private def box30373_9_gram25_run0 : Option (Grid 12) := box30373_9_gram25_run0Rows.map Grid.ofRows
private theorem box30373_9_gram25_run0_eq : (box30373_9_gram24_left.bind (run row30373Orientation.signs 9 0x8093509398709270953092b7509395309230)) = box30373_9_gram25_run0 := by decide +kernel

private theorem box30373_9_gram25_run : box30373_9_gram24_left.bind (run row30373Orientation.signs 9 0x8093509398709270953092b7509395309230) = box30373_9_gram25_run0 :=
  box30373_9_gram25_run0_eq

private def box30373_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram25_run0 0 0 0 5 (125755201216436) false).map Grid.toRows)
private def box30373_9_gram25_left : Option (Grid 12) := box30373_9_gram25_leftRows.map Grid.ofRows
private theorem box30373_9_gram25_left_eq : splitChild? row30373Orientation.signs box30373_9_gram25_run0 0 0 0 5 (125755201216436) false = box30373_9_gram25_left := by decide +kernel

private def box30373_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram25_run0 0 0 0 5 (125755201216436) true).map Grid.toRows)
private def box30373_9_gram25_right : Option (Grid 12) := box30373_9_gram25_rightRows.map Grid.ofRows
private theorem box30373_9_gram25_right_eq : splitChild? row30373Orientation.signs box30373_9_gram25_run0 0 0 0 5 (125755201216436) true = box30373_9_gram25_right := by decide +kernel

private def box30373_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram25_left.bind (run row30373Orientation.signs 16 0x9180915292b7b297728582533280825081509210821098538053315021509530))).map Grid.toRows)
private def box30373_9_gram26_run0 : Option (Grid 12) := box30373_9_gram26_run0Rows.map Grid.ofRows
private theorem box30373_9_gram26_run0_eq : (box30373_9_gram25_left.bind (run row30373Orientation.signs 16 0x9180915292b7b297728582533280825081509210821098538053315021509530)) = box30373_9_gram26_run0 := by decide +kernel

private theorem box30373_9_gram26_run : box30373_9_gram25_left.bind (run row30373Orientation.signs 16 0x9180915292b7b297728582533280825081509210821098538053315021509530) = box30373_9_gram26_run0 :=
  box30373_9_gram26_run0_eq

private def box30373_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram26_run0 0 0 0 9 (144836903587085) false).map Grid.toRows)
private def box30373_9_gram26_left : Option (Grid 12) := box30373_9_gram26_leftRows.map Grid.ofRows
private theorem box30373_9_gram26_left_eq : splitChild? row30373Orientation.signs box30373_9_gram26_run0 0 0 0 9 (144836903587085) false = box30373_9_gram26_left := by decide +kernel

private def box30373_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram26_run0 0 0 0 9 (144836903587085) true).map Grid.toRows)
private def box30373_9_gram26_right : Option (Grid 12) := box30373_9_gram26_rightRows.map Grid.ofRows
private theorem box30373_9_gram26_right_eq : splitChild? row30373Orientation.signs box30373_9_gram26_run0 0 0 0 9 (144836903587085) true = box30373_9_gram26_right := by decide +kernel

private def box30373_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram26_left.bind (run row30373Orientation.signs 32 0x92b742a7a2b6a19474924392a972a0724231ba8042a7b097a2b64392a072a0814231ba80b78092b742a7b097a2b6a194a972b072a072a081ba80b297a2b6a194a972a072ba80b78092b7b097a2b6a072ba80a2b6a072ba80a2b6b072a072ba80b780b297b097a2b672858253b072a072ba80b7809270327092b7b097a2b6b072ba80b780b297b09772858253b07274904390b7803270b297b097728582537053b072a0814251405154903270825081509210b297b097a194809370939783985340913190915095309210))).map Grid.toRows)
private def box30373_9_gram27_run0 : Option (Grid 12) := box30373_9_gram27_run0Rows.map Grid.ofRows
private theorem box30373_9_gram27_run0_eq : (box30373_9_gram26_left.bind (run row30373Orientation.signs 32 0x92b742a7a2b6a19474924392a972a0724231ba8042a7b097a2b64392a072a0814231ba80b78092b742a7b097a2b6a194a972b072a072a081ba80b297a2b6a194a972a072ba80b78092b7b097a2b6a072ba80a2b6a072ba80a2b6b072a072ba80b780b297b097a2b672858253b072a072ba80b7809270327092b7b097a2b6b072ba80b780b297b09772858253b07274904390b7803270b297b097728582537053b072a0814251405154903270825081509210b297b097a194809370939783985340913190915095309210)) = box30373_9_gram27_run0 := by decide +kernel

private def box30373_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram27_run0.bind (run row30373Orientation.signs 32 0x92b742a7a2b6a19474924392a972a0724231ba8042a7b097a2b64392a072a0814231ba80b78092b742a7b097a2b6a194a972b072a072a081ba80b297a2b6a194a972a072ba80b78092b7b097a2b6a072ba80a2b6a072ba80a2b6b072a072ba80b780b297b097a2b672858253b072a072ba80b7809270327092b7b097a2b6b072ba80b780b297b0977285))).map Grid.toRows)
private def box30373_9_gram27_run32 : Option (Grid 12) := box30373_9_gram27_run32Rows.map Grid.ofRows
private theorem box30373_9_gram27_run32_eq : (box30373_9_gram27_run0.bind (run row30373Orientation.signs 32 0x92b742a7a2b6a19474924392a972a0724231ba8042a7b097a2b64392a072a0814231ba80b78092b742a7b097a2b6a194a972b072a072a081ba80b297a2b6a194a972a072ba80b78092b7b097a2b6a072ba80a2b6a072ba80a2b6b072a072ba80b780b297b097a2b672858253b072a072ba80b7809270327092b7b097a2b6b072ba80b780b297b0977285)) = box30373_9_gram27_run32 := by decide +kernel

private def box30373_9_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram27_run32.bind (run row30373Orientation.signs 32 0x92b742a7a2b6a19474924392a972a0724231ba8042a7b097a2b64392a072a0814231ba80b78092b742a7b097a2b6a194a972b072a072a081ba80b297a2b6a194a972a072ba80b78092b7))).map Grid.toRows)
private def box30373_9_gram27_run64 : Option (Grid 12) := box30373_9_gram27_run64Rows.map Grid.ofRows
private theorem box30373_9_gram27_run64_eq : (box30373_9_gram27_run32.bind (run row30373Orientation.signs 32 0x92b742a7a2b6a19474924392a972a0724231ba8042a7b097a2b64392a072a0814231ba80b78092b742a7b097a2b6a194a972b072a072a081ba80b297a2b6a194a972a072ba80b78092b7)) = box30373_9_gram27_run64 := by decide +kernel

private def box30373_9_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram27_run64.bind (run row30373Orientation.signs 5 0x92b742a7a2b6a1947492))).map Grid.toRows)
private def box30373_9_gram27_run96 : Option (Grid 12) := box30373_9_gram27_run96Rows.map Grid.ofRows
private theorem box30373_9_gram27_run96_eq : (box30373_9_gram27_run64.bind (run row30373Orientation.signs 5 0x92b742a7a2b6a1947492)) = box30373_9_gram27_run96 := by decide +kernel

private theorem box30373_9_gram27_run : box30373_9_gram26_left.bind (run row30373Orientation.signs 101 0x92b742a7a2b6a19474924392a972a0724231ba8042a7b097a2b64392a072a0814231ba80b78092b742a7b097a2b6a194a972b072a072a081ba80b297a2b6a194a972a072ba80b78092b7b097a2b6a072ba80a2b6a072ba80a2b6b072a072ba80b780b297b097a2b672858253b072a072ba80b7809270327092b7b097a2b6b072ba80b780b297b09772858253b07274904390b7803270b297b097728582537053b072a0814251405154903270825081509210b297b097a194809370939783985340913190915095309210) = box30373_9_gram27_run96 :=
  run_from_eq row30373Orientation.signs 32 69 0x92b742a7a2b6a19474924392a972a0724231ba8042a7b097a2b64392a072a0814231ba80b78092b742a7b097a2b6a194a972b072a072a081ba80b297a2b6a194a972a072ba80b78092b7b097a2b6a072ba80a2b6a072ba80a2b6b072a072ba80b780b297b097a2b672858253b072a072ba80b7809270327092b7b097a2b6b072ba80b780b297b09772858253b07274904390b7803270b297b097728582537053b072a0814251405154903270825081509210b297b097a194809370939783985340913190915095309210 box30373_9_gram27_run0_eq (run_from_eq row30373Orientation.signs 32 37 0x92b742a7a2b6a19474924392a972a0724231ba8042a7b097a2b64392a072a0814231ba80b78092b742a7b097a2b6a194a972b072a072a081ba80b297a2b6a194a972a072ba80b78092b7b097a2b6a072ba80a2b6a072ba80a2b6b072a072ba80b780b297b097a2b672858253b072a072ba80b7809270327092b7b097a2b6b072ba80b780b297b0977285 box30373_9_gram27_run32_eq (run_from_eq row30373Orientation.signs 32 5 0x92b742a7a2b6a19474924392a972a0724231ba8042a7b097a2b64392a072a0814231ba80b78092b742a7b097a2b6a194a972b072a072a081ba80b297a2b6a194a972a072ba80b78092b7 box30373_9_gram27_run64_eq (box30373_9_gram27_run96_eq)))

private def box30373_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram27_run96 0 0 0 5 (114685688005686) false).map Grid.toRows)
private def box30373_9_gram27_left : Option (Grid 12) := box30373_9_gram27_leftRows.map Grid.ofRows
private theorem box30373_9_gram27_left_eq : splitChild? row30373Orientation.signs box30373_9_gram27_run96 0 0 0 5 (114685688005686) false = box30373_9_gram27_left := by decide +kernel

private def box30373_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram27_run96 0 0 0 5 (114685688005686) true).map Grid.toRows)
private def box30373_9_gram27_right : Option (Grid 12) := box30373_9_gram27_rightRows.map Grid.ofRows
private theorem box30373_9_gram27_right_eq : splitChild? row30373Orientation.signs box30373_9_gram27_run96 0 0 0 5 (114685688005686) true = box30373_9_gram27_right := by decide +kernel

private def box30373_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram27_left.bind (run row30373Orientation.signs 14 0xa24343a2a3924392a372a942a2714231a18071803250815031502150))).map Grid.toRows)
private def box30373_9_gram28_run0 : Option (Grid 12) := box30373_9_gram28_run0Rows.map Grid.ofRows
private theorem box30373_9_gram28_run0_eq : (box30373_9_gram27_left.bind (run row30373Orientation.signs 14 0xa24343a2a3924392a372a942a2714231a18071803250815031502150)) = box30373_9_gram28_run0 := by decide +kernel

private theorem box30373_9_gram28_run : box30373_9_gram27_left.bind (run row30373Orientation.signs 14 0xa24343a2a3924392a372a942a2714231a18071803250815031502150) = box30373_9_gram28_run0 :=
  box30373_9_gram28_run0_eq

def box30373_9_gram28 : Tree 12 := .close 14 0xa24343a2a3924392a372a942a2714231a18071803250815031502150
private theorem box30373_9_gram28_checked : box30373_9_gram28.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box30373_9_gram28_run (by decide +kernel)

private def box30373_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram27_right.bind (run row30373Orientation.signs 10 0xa972a94242313190925032509150315021509530))).map Grid.toRows)
private def box30373_9_gram29_run0 : Option (Grid 12) := box30373_9_gram29_run0Rows.map Grid.ofRows
private theorem box30373_9_gram29_run0_eq : (box30373_9_gram27_right.bind (run row30373Orientation.signs 10 0xa972a94242313190925032509150315021509530)) = box30373_9_gram29_run0 := by decide +kernel

private theorem box30373_9_gram29_run : box30373_9_gram27_right.bind (run row30373Orientation.signs 10 0xa972a94242313190925032509150315021509530) = box30373_9_gram29_run0 :=
  box30373_9_gram29_run0_eq

def box30373_9_gram29 : Tree 12 := .close 10 0xa972a94242313190925032509150315021509530
private theorem box30373_9_gram29_checked : box30373_9_gram29.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box30373_9_gram29_run (by decide +kernel)

def box30373_9_gram27 : Tree 12 := .split 101 0x92b742a7a2b6a19474924392a972a0724231ba8042a7b097a2b64392a072a0814231ba80b78092b742a7b097a2b6a194a972b072a072a081ba80b297a2b6a194a972a072ba80b78092b7b097a2b6a072ba80a2b6a072ba80a2b6b072a072ba80b780b297b097a2b672858253b072a072ba80b7809270327092b7b097a2b6b072ba80b780b297b09772858253b07274904390b7803270b297b097728582537053b072a0814251405154903270825081509210b297b097a194809370939783985340913190915095309210 0 5 (114685688005686) box30373_9_gram28 box30373_9_gram29
private theorem box30373_9_gram27_checked : box30373_9_gram27.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box30373_9_gram27_run box30373_9_gram27_left_eq box30373_9_gram27_right_eq box30373_9_gram28_checked box30373_9_gram29_checked

private def box30373_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram26_right.bind (run row30373Orientation.signs 7 0x328542107085a194809391509530))).map Grid.toRows)
private def box30373_9_gram30_run0 : Option (Grid 12) := box30373_9_gram30_run0Rows.map Grid.ofRows
private theorem box30373_9_gram30_run0_eq : (box30373_9_gram26_right.bind (run row30373Orientation.signs 7 0x328542107085a194809391509530)) = box30373_9_gram30_run0 := by decide +kernel

private theorem box30373_9_gram30_run : box30373_9_gram26_right.bind (run row30373Orientation.signs 7 0x328542107085a194809391509530) = box30373_9_gram30_run0 :=
  box30373_9_gram30_run0_eq

private def box30373_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram30_run0 0 0 0 5 (114685688005686) false).map Grid.toRows)
private def box30373_9_gram30_left : Option (Grid 12) := box30373_9_gram30_leftRows.map Grid.ofRows
private theorem box30373_9_gram30_left_eq : splitChild? row30373Orientation.signs box30373_9_gram30_run0 0 0 0 5 (114685688005686) false = box30373_9_gram30_left := by decide +kernel

private def box30373_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram30_run0 0 0 0 5 (114685688005686) true).map Grid.toRows)
private def box30373_9_gram30_right : Option (Grid 12) := box30373_9_gram30_rightRows.map Grid.ofRows
private theorem box30373_9_gram30_right_eq : splitChild? row30373Orientation.signs box30373_9_gram30_run0 0 0 0 5 (114685688005686) true = box30373_9_gram30_right := by decide +kernel

private def box30373_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram30_left.bind (run row30373Orientation.signs 32 0x927442a374a274924392a37242a7a2b674924231ba8031509210b297b09772858093978398539253825370534391a08131903250915081503150215095309510))).map Grid.toRows)
private def box30373_9_gram31_run0 : Option (Grid 12) := box30373_9_gram31_run0Rows.map Grid.ofRows
private theorem box30373_9_gram31_run0_eq : (box30373_9_gram30_left.bind (run row30373Orientation.signs 32 0x927442a374a274924392a37242a7a2b674924231ba8031509210b297b09772858093978398539253825370534391a08131903250915081503150215095309510)) = box30373_9_gram31_run0 := by decide +kernel

private theorem box30373_9_gram31_run : box30373_9_gram30_left.bind (run row30373Orientation.signs 32 0x927442a374a274924392a37242a7a2b674924231ba8031509210b297b09772858093978398539253825370534391a08131903250915081503150215095309510) = box30373_9_gram31_run0 :=
  box30373_9_gram31_run0_eq

def box30373_9_gram31 : Tree 12 := .close 32 0x927442a374a274924392a37242a7a2b674924231ba8031509210b297b09772858093978398539253825370534391a08131903250915081503150215095309510
private theorem box30373_9_gram31_checked : box30373_9_gram31.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box30373_9_gram31_run (by decide +kernel)

private def box30373_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram30_right.bind (run row30373Orientation.signs 32 0x74a27492921042a74297a2b6728591a474a27492ba72a972a17274324231b78031507120821092b7b297b097a2b6728582534392b07242314390ba80b780718031803250815092108210b297b0977285328597839853805370534091a081825091508150315021509530))).map Grid.toRows)
private def box30373_9_gram32_run0 : Option (Grid 12) := box30373_9_gram32_run0Rows.map Grid.ofRows
private theorem box30373_9_gram32_run0_eq : (box30373_9_gram30_right.bind (run row30373Orientation.signs 32 0x74a27492921042a74297a2b6728591a474a27492ba72a972a17274324231b78031507120821092b7b297b097a2b6728582534392b07242314390ba80b780718031803250815092108210b297b0977285328597839853805370534091a081825091508150315021509530)) = box30373_9_gram32_run0 := by decide +kernel

private def box30373_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram32_run0.bind (run row30373Orientation.signs 21 0x74a27492921042a74297a2b6728591a474a27492ba72a972a17274324231b78031507120821092b7b297))).map Grid.toRows)
private def box30373_9_gram32_run32 : Option (Grid 12) := box30373_9_gram32_run32Rows.map Grid.ofRows
private theorem box30373_9_gram32_run32_eq : (box30373_9_gram32_run0.bind (run row30373Orientation.signs 21 0x74a27492921042a74297a2b6728591a474a27492ba72a972a17274324231b78031507120821092b7b297)) = box30373_9_gram32_run32 := by decide +kernel

private theorem box30373_9_gram32_run : box30373_9_gram30_right.bind (run row30373Orientation.signs 53 0x74a27492921042a74297a2b6728591a474a27492ba72a972a17274324231b78031507120821092b7b297b097a2b6728582534392b07242314390ba80b780718031803250815092108210b297b0977285328597839853805370534091a081825091508150315021509530) = box30373_9_gram32_run32 :=
  run_from_eq row30373Orientation.signs 32 21 0x74a27492921042a74297a2b6728591a474a27492ba72a972a17274324231b78031507120821092b7b297b097a2b6728582534392b07242314390ba80b780718031803250815092108210b297b0977285328597839853805370534091a081825091508150315021509530 box30373_9_gram32_run0_eq (box30373_9_gram32_run32_eq)

def box30373_9_gram32 : Tree 12 := .close 53 0x74a27492921042a74297a2b6728591a474a27492ba72a972a17274324231b78031507120821092b7b297b097a2b6728582534392b07242314390ba80b780718031803250815092108210b297b0977285328597839853805370534091a081825091508150315021509530
private theorem box30373_9_gram32_checked : box30373_9_gram32.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box30373_9_gram32_run (by decide +kernel)

def box30373_9_gram30 : Tree 12 := .split 7 0x328542107085a194809391509530 0 5 (114685688005686) box30373_9_gram31 box30373_9_gram32
private theorem box30373_9_gram30_checked : box30373_9_gram30.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box30373_9_gram30_run box30373_9_gram30_left_eq box30373_9_gram30_right_eq box30373_9_gram31_checked box30373_9_gram32_checked

def box30373_9_gram26 : Tree 12 := .split 16 0x9180915292b7b297728582533280825081509210821098538053315021509530 0 9 (144836903587085) box30373_9_gram27 box30373_9_gram30
private theorem box30373_9_gram26_checked : box30373_9_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box30373_9_gram26_run box30373_9_gram26_left_eq box30373_9_gram26_right_eq box30373_9_gram27_checked box30373_9_gram30_checked

private def box30373_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram25_right.bind (run row30373Orientation.signs 32 0xba62a281a180ba70a870b297a2b68175a194ba72a972b072a072a081b78071809270215092b7b297b097a2b672858175a1949783b072ba80b780b072a072a081b78071809270827091507120821072858175a19450939853b0727180825091502150953071208210b297b097a276769580937093509397839853905370539152925021509530))).map Grid.toRows)
private def box30373_9_gram33_run0 : Option (Grid 12) := box30373_9_gram33_run0Rows.map Grid.ofRows
private theorem box30373_9_gram33_run0_eq : (box30373_9_gram25_right.bind (run row30373Orientation.signs 32 0xba62a281a180ba70a870b297a2b68175a194ba72a972b072a072a081b78071809270215092b7b297b097a2b672858175a1949783b072ba80b780b072a072a081b78071809270827091507120821072858175a19450939853b0727180825091502150953071208210b297b097a276769580937093509397839853905370539152925021509530)) = box30373_9_gram33_run0 := by decide +kernel

private def box30373_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram33_run0.bind (run row30373Orientation.signs 32 0xba62a281a180ba70a870b297a2b68175a194ba72a972b072a072a081b78071809270215092b7b297b097a2b672858175a1949783b072ba80b780b072a072a081b78071809270))).map Grid.toRows)
private def box30373_9_gram33_run32 : Option (Grid 12) := box30373_9_gram33_run32Rows.map Grid.ofRows
private theorem box30373_9_gram33_run32_eq : (box30373_9_gram33_run0.bind (run row30373Orientation.signs 32 0xba62a281a180ba70a870b297a2b68175a194ba72a972b072a072a081b78071809270215092b7b297b097a2b672858175a1949783b072ba80b780b072a072a081b78071809270)) = box30373_9_gram33_run32 := by decide +kernel

private def box30373_9_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram33_run32.bind (run row30373Orientation.signs 3 0xba62a281a180))).map Grid.toRows)
private def box30373_9_gram33_run64 : Option (Grid 12) := box30373_9_gram33_run64Rows.map Grid.ofRows
private theorem box30373_9_gram33_run64_eq : (box30373_9_gram33_run32.bind (run row30373Orientation.signs 3 0xba62a281a180)) = box30373_9_gram33_run64 := by decide +kernel

private theorem box30373_9_gram33_run : box30373_9_gram25_right.bind (run row30373Orientation.signs 67 0xba62a281a180ba70a870b297a2b68175a194ba72a972b072a072a081b78071809270215092b7b297b097a2b672858175a1949783b072ba80b780b072a072a081b78071809270827091507120821072858175a19450939853b0727180825091502150953071208210b297b097a276769580937093509397839853905370539152925021509530) = box30373_9_gram33_run64 :=
  run_from_eq row30373Orientation.signs 32 35 0xba62a281a180ba70a870b297a2b68175a194ba72a972b072a072a081b78071809270215092b7b297b097a2b672858175a1949783b072ba80b780b072a072a081b78071809270827091507120821072858175a19450939853b0727180825091502150953071208210b297b097a276769580937093509397839853905370539152925021509530 box30373_9_gram33_run0_eq (run_from_eq row30373Orientation.signs 32 3 0xba62a281a180ba70a870b297a2b68175a194ba72a972b072a072a081b78071809270215092b7b297b097a2b672858175a1949783b072ba80b780b072a072a081b78071809270 box30373_9_gram33_run32_eq (box30373_9_gram33_run64_eq))

def box30373_9_gram33 : Tree 12 := .close 67 0xba62a281a180ba70a870b297a2b68175a194ba72a972b072a072a081b78071809270215092b7b297b097a2b672858175a1949783b072ba80b780b072a072a081b78071809270827091507120821072858175a19450939853b0727180825091502150953071208210b297b097a276769580937093509397839853905370539152925021509530
private theorem box30373_9_gram33_checked : box30373_9_gram33.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box30373_9_gram33_run (by decide +kernel)

def box30373_9_gram25 : Tree 12 := .split 9 0x8093509398709270953092b7509395309230 0 5 (125755201216436) box30373_9_gram26 box30373_9_gram33
theorem box30373_9_gram25_checked : box30373_9_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box30373_9_gram25_run box30373_9_gram25_left_eq box30373_9_gram25_right_eq box30373_9_gram26_checked box30373_9_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
