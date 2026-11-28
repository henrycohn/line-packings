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
private def box30373_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram8_right.bind (run row30373Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box30373_7_gram24_run0 : Option (Grid 12) := box30373_7_gram24_run0Rows.map Grid.ofRows
private theorem box30373_7_gram24_run0_eq : (box30373_7_gram8_right.bind (run row30373Orientation.signs 2 0x32707053)) = box30373_7_gram24_run0 := by decide +kernel

private theorem box30373_7_gram24_run : box30373_7_gram8_right.bind (run row30373Orientation.signs 2 0x32707053) = box30373_7_gram24_run0 :=
  box30373_7_gram24_run0_eq

private def box30373_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram24_run0 0 0 0 9 (164288144777968) false).map Grid.toRows)
private def box30373_7_gram24_left : Option (Grid 12) := box30373_7_gram24_leftRows.map Grid.ofRows
private theorem box30373_7_gram24_left_eq : splitChild? row30373Orientation.signs box30373_7_gram24_run0 0 0 0 9 (164288144777968) false = box30373_7_gram24_left := by decide +kernel

private def box30373_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram24_run0 0 0 0 9 (164288144777968) true).map Grid.toRows)
private def box30373_7_gram24_right : Option (Grid 12) := box30373_7_gram24_rightRows.map Grid.ofRows
private theorem box30373_7_gram24_right_eq : splitChild? row30373Orientation.signs box30373_7_gram24_run0 0 0 0 9 (164288144777968) true = box30373_7_gram24_right := by decide +kernel

private def box30373_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram24_left.bind (run row30373Orientation.signs 7 0x92b7809350939583987092709230))).map Grid.toRows)
private def box30373_7_gram25_run0 : Option (Grid 12) := box30373_7_gram25_run0Rows.map Grid.ofRows
private theorem box30373_7_gram25_run0_eq : (box30373_7_gram24_left.bind (run row30373Orientation.signs 7 0x92b7809350939583987092709230)) = box30373_7_gram25_run0 := by decide +kernel

private theorem box30373_7_gram25_run : box30373_7_gram24_left.bind (run row30373Orientation.signs 7 0x92b7809350939583987092709230) = box30373_7_gram25_run0 :=
  box30373_7_gram25_run0_eq

private def box30373_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram25_run0 0 0 0 5 (127250614626495) false).map Grid.toRows)
private def box30373_7_gram25_left : Option (Grid 12) := box30373_7_gram25_leftRows.map Grid.ofRows
private theorem box30373_7_gram25_left_eq : splitChild? row30373Orientation.signs box30373_7_gram25_run0 0 0 0 5 (127250614626495) false = box30373_7_gram25_left := by decide +kernel

private def box30373_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram25_run0 0 0 0 5 (127250614626495) true).map Grid.toRows)
private def box30373_7_gram25_right : Option (Grid 12) := box30373_7_gram25_rightRows.map Grid.ofRows
private theorem box30373_7_gram25_right_eq : splitChild? row30373Orientation.signs box30373_7_gram25_run0 0 0 0 5 (127250614626495) true = box30373_7_gram25_right := by decide +kernel

private def box30373_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram25_left.bind (run row30373Orientation.signs 22 0x72858253b0729180b2977285328582539172328071808250815092108210b097708598538053315021509530))).map Grid.toRows)
private def box30373_7_gram26_run0 : Option (Grid 12) := box30373_7_gram26_run0Rows.map Grid.ofRows
private theorem box30373_7_gram26_run0_eq : (box30373_7_gram25_left.bind (run row30373Orientation.signs 22 0x72858253b0729180b2977285328582539172328071808250815092108210b097708598538053315021509530)) = box30373_7_gram26_run0 := by decide +kernel

private theorem box30373_7_gram26_run : box30373_7_gram25_left.bind (run row30373Orientation.signs 22 0x72858253b0729180b2977285328582539172328071808250815092108210b097708598538053315021509530) = box30373_7_gram26_run0 :=
  box30373_7_gram26_run0_eq

private def box30373_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram26_run0 0 0 0 9 (143060531969964) false).map Grid.toRows)
private def box30373_7_gram26_left : Option (Grid 12) := box30373_7_gram26_leftRows.map Grid.ofRows
private theorem box30373_7_gram26_left_eq : splitChild? row30373Orientation.signs box30373_7_gram26_run0 0 0 0 9 (143060531969964) false = box30373_7_gram26_left := by decide +kernel

private def box30373_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram26_run0 0 0 0 9 (143060531969964) true).map Grid.toRows)
private def box30373_7_gram26_right : Option (Grid 12) := box30373_7_gram26_rightRows.map Grid.ofRows
private theorem box30373_7_gram26_right_eq : splitChild? row30373Orientation.signs box30373_7_gram26_run0 0 0 0 9 (143060531969964) true = box30373_7_gram26_right := by decide +kernel

private def box30373_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram26_left.bind (run row30373Orientation.signs 32 0x714374a243a271a27492a372a34232a1a231423143213190a180921031a892b742a721a7a2b691a4a19474924392a972a372a172a072ba62a942ba80b780a97092b742a7b297b097a2b6b072a072a0814231ba80b780712092b7b297b097a2b67285a1948253a972b072a0723152ba80b7803250b297b097a2b672858253b07274904390ba80b7807180327092b7b297728582537053b072a081425140515490b780327082508150921092b7b297b097a19480937093978398534091915095309210))).map Grid.toRows)
private def box30373_7_gram27_run0 : Option (Grid 12) := box30373_7_gram27_run0Rows.map Grid.ofRows
private theorem box30373_7_gram27_run0_eq : (box30373_7_gram26_left.bind (run row30373Orientation.signs 32 0x714374a243a271a27492a372a34232a1a231423143213190a180921031a892b742a721a7a2b691a4a19474924392a972a372a172a072ba62a942ba80b780a97092b742a7b297b097a2b6b072a072a0814231ba80b780712092b7b297b097a2b67285a1948253a972b072a0723152ba80b7803250b297b097a2b672858253b07274904390ba80b7807180327092b7b297728582537053b072a081425140515490b780327082508150921092b7b297b097a19480937093978398534091915095309210)) = box30373_7_gram27_run0 := by decide +kernel

private def box30373_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram27_run0.bind (run row30373Orientation.signs 32 0x714374a243a271a27492a372a34232a1a231423143213190a180921031a892b742a721a7a2b691a4a19474924392a972a372a172a072ba62a942ba80b780a97092b742a7b297b097a2b6b072a072a0814231ba80b780712092b7b297b097a2b67285a1948253a972b072a0723152ba80b7803250b297b097a2b672858253b0727490))).map Grid.toRows)
private def box30373_7_gram27_run32 : Option (Grid 12) := box30373_7_gram27_run32Rows.map Grid.ofRows
private theorem box30373_7_gram27_run32_eq : (box30373_7_gram27_run0.bind (run row30373Orientation.signs 32 0x714374a243a271a27492a372a34232a1a231423143213190a180921031a892b742a721a7a2b691a4a19474924392a972a372a172a072ba62a942ba80b780a97092b742a7b297b097a2b6b072a072a0814231ba80b780712092b7b297b097a2b67285a1948253a972b072a0723152ba80b7803250b297b097a2b672858253b0727490)) = box30373_7_gram27_run32 := by decide +kernel

private def box30373_7_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram27_run32.bind (run row30373Orientation.signs 32 0x714374a243a271a27492a372a34232a1a231423143213190a180921031a892b742a721a7a2b691a4a19474924392a972a372a172a072ba62a942ba80b780a97092b7))).map Grid.toRows)
private def box30373_7_gram27_run64 : Option (Grid 12) := box30373_7_gram27_run64Rows.map Grid.ofRows
private theorem box30373_7_gram27_run64_eq : (box30373_7_gram27_run32.bind (run row30373Orientation.signs 32 0x714374a243a271a27492a372a34232a1a231423143213190a180921031a892b742a721a7a2b691a4a19474924392a972a372a172a072ba62a942ba80b780a97092b7)) = box30373_7_gram27_run64 := by decide +kernel

private def box30373_7_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram27_run64.bind (run row30373Orientation.signs 1 0x7143))).map Grid.toRows)
private def box30373_7_gram27_run96 : Option (Grid 12) := box30373_7_gram27_run96Rows.map Grid.ofRows
private theorem box30373_7_gram27_run96_eq : (box30373_7_gram27_run64.bind (run row30373Orientation.signs 1 0x7143)) = box30373_7_gram27_run96 := by decide +kernel

private theorem box30373_7_gram27_run : box30373_7_gram26_left.bind (run row30373Orientation.signs 97 0x714374a243a271a27492a372a34232a1a231423143213190a180921031a892b742a721a7a2b691a4a19474924392a972a372a172a072ba62a942ba80b780a97092b742a7b297b097a2b6b072a072a0814231ba80b780712092b7b297b097a2b67285a1948253a972b072a0723152ba80b7803250b297b097a2b672858253b07274904390ba80b7807180327092b7b297728582537053b072a081425140515490b780327082508150921092b7b297b097a19480937093978398534091915095309210) = box30373_7_gram27_run96 :=
  run_from_eq row30373Orientation.signs 32 65 0x714374a243a271a27492a372a34232a1a231423143213190a180921031a892b742a721a7a2b691a4a19474924392a972a372a172a072ba62a942ba80b780a97092b742a7b297b097a2b6b072a072a0814231ba80b780712092b7b297b097a2b67285a1948253a972b072a0723152ba80b7803250b297b097a2b672858253b07274904390ba80b7807180327092b7b297728582537053b072a081425140515490b780327082508150921092b7b297b097a19480937093978398534091915095309210 box30373_7_gram27_run0_eq (run_from_eq row30373Orientation.signs 32 33 0x714374a243a271a27492a372a34232a1a231423143213190a180921031a892b742a721a7a2b691a4a19474924392a972a372a172a072ba62a942ba80b780a97092b742a7b297b097a2b6b072a072a0814231ba80b780712092b7b297b097a2b67285a1948253a972b072a0723152ba80b7803250b297b097a2b672858253b0727490 box30373_7_gram27_run32_eq (run_from_eq row30373Orientation.signs 32 1 0x714374a243a271a27492a372a34232a1a231423143213190a180921031a892b742a721a7a2b691a4a19474924392a972a372a172a072ba62a942ba80b780a97092b7 box30373_7_gram27_run64_eq (box30373_7_gram27_run96_eq)))

def box30373_7_gram27 : Tree 12 := .close 97 0x714374a243a271a27492a372a34232a1a231423143213190a180921031a892b742a721a7a2b691a4a19474924392a972a372a172a072ba62a942ba80b780a97092b742a7b297b097a2b6b072a072a0814231ba80b780712092b7b297b097a2b67285a1948253a972b072a0723152ba80b7803250b297b097a2b672858253b07274904390ba80b7807180327092b7b297728582537053b072a081425140515490b780327082508150921092b7b297b097a19480937093978398534091915095309210
private theorem box30373_7_gram27_checked : box30373_7_gram27.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram27_run (by decide +kernel)

private def box30373_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram26_right.bind (run row30373Orientation.signs 32 0x31a2a37232a1a231a3213190a2b691a4a19431a2a972a372a941ba80a180a2b6a194a972a072ba80a2b6a081ba80a194a972a072a2b6b072ba8092b7a072a2b672858253ba803285b072a08182508150b297b0977085a1948093978398539150953095109210))).map Grid.toRows)
private def box30373_7_gram28_run0 : Option (Grid 12) := box30373_7_gram28_run0Rows.map Grid.ofRows
private theorem box30373_7_gram28_run0_eq : (box30373_7_gram26_right.bind (run row30373Orientation.signs 32 0x31a2a37232a1a231a3213190a2b691a4a19431a2a972a372a941ba80a180a2b6a194a972a072ba80a2b6a081ba80a194a972a072a2b6b072ba8092b7a072a2b672858253ba803285b072a08182508150b297b0977085a1948093978398539150953095109210)) = box30373_7_gram28_run0 := by decide +kernel

private def box30373_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram28_run0.bind (run row30373Orientation.signs 19 0x31a2a37232a1a231a3213190a2b691a4a19431a2a972a372a941ba80a180a2b6a194a972a072))).map Grid.toRows)
private def box30373_7_gram28_run32 : Option (Grid 12) := box30373_7_gram28_run32Rows.map Grid.ofRows
private theorem box30373_7_gram28_run32_eq : (box30373_7_gram28_run0.bind (run row30373Orientation.signs 19 0x31a2a37232a1a231a3213190a2b691a4a19431a2a972a372a941ba80a180a2b6a194a972a072)) = box30373_7_gram28_run32 := by decide +kernel

private theorem box30373_7_gram28_run : box30373_7_gram26_right.bind (run row30373Orientation.signs 51 0x31a2a37232a1a231a3213190a2b691a4a19431a2a972a372a941ba80a180a2b6a194a972a072ba80a2b6a081ba80a194a972a072a2b6b072ba8092b7a072a2b672858253ba803285b072a08182508150b297b0977085a1948093978398539150953095109210) = box30373_7_gram28_run32 :=
  run_from_eq row30373Orientation.signs 32 19 0x31a2a37232a1a231a3213190a2b691a4a19431a2a972a372a941ba80a180a2b6a194a972a072ba80a2b6a081ba80a194a972a072a2b6b072ba8092b7a072a2b672858253ba803285b072a08182508150b297b0977085a1948093978398539150953095109210 box30373_7_gram28_run0_eq (box30373_7_gram28_run32_eq)

def box30373_7_gram28 : Tree 12 := .close 51 0x31a2a37232a1a231a3213190a2b691a4a19431a2a972a372a941ba80a180a2b6a194a972a072ba80a2b6a081ba80a194a972a072a2b6b072ba8092b7a072a2b672858253ba803285b072a08182508150b297b0977085a1948093978398539150953095109210
private theorem box30373_7_gram28_checked : box30373_7_gram28.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box30373_7_gram28_run (by decide +kernel)

def box30373_7_gram26 : Tree 12 := .split 22 0x72858253b0729180b2977285328582539172328071808250815092108210b097708598538053315021509530 0 9 (143060531969964) box30373_7_gram27 box30373_7_gram28
private theorem box30373_7_gram26_checked : box30373_7_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box30373_7_gram26_run box30373_7_gram26_left_eq box30373_7_gram26_right_eq box30373_7_gram27_checked box30373_7_gram28_checked

private def box30373_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram25_right.bind (run row30373Orientation.signs 32 0xa194a972a17271809270712092b7a2b672858175ba80b7808270b072a072a081b78071808210b297a276769572858175a194b0727180927082709150215071208210b297b0978093709350939783985390537053915221509530))).map Grid.toRows)
private def box30373_7_gram29_run0 : Option (Grid 12) := box30373_7_gram29_run0Rows.map Grid.ofRows
private theorem box30373_7_gram29_run0_eq : (box30373_7_gram25_right.bind (run row30373Orientation.signs 32 0xa194a972a17271809270712092b7a2b672858175ba80b7808270b072a072a081b78071808210b297a276769572858175a194b0727180927082709150215071208210b297b0978093709350939783985390537053915221509530)) = box30373_7_gram29_run0 := by decide +kernel

private def box30373_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram29_run0.bind (run row30373Orientation.signs 13 0xa194a972a17271809270712092b7a2b672858175ba80b7808270))).map Grid.toRows)
private def box30373_7_gram29_run32 : Option (Grid 12) := box30373_7_gram29_run32Rows.map Grid.ofRows
private theorem box30373_7_gram29_run32_eq : (box30373_7_gram29_run0.bind (run row30373Orientation.signs 13 0xa194a972a17271809270712092b7a2b672858175ba80b7808270)) = box30373_7_gram29_run32 := by decide +kernel

private theorem box30373_7_gram29_run : box30373_7_gram25_right.bind (run row30373Orientation.signs 45 0xa194a972a17271809270712092b7a2b672858175ba80b7808270b072a072a081b78071808210b297a276769572858175a194b0727180927082709150215071208210b297b0978093709350939783985390537053915221509530) = box30373_7_gram29_run32 :=
  run_from_eq row30373Orientation.signs 32 13 0xa194a972a17271809270712092b7a2b672858175ba80b7808270b072a072a081b78071808210b297a276769572858175a194b0727180927082709150215071208210b297b0978093709350939783985390537053915221509530 box30373_7_gram29_run0_eq (box30373_7_gram29_run32_eq)

def box30373_7_gram29 : Tree 12 := .close 45 0xa194a972a17271809270712092b7a2b672858175ba80b7808270b072a072a081b78071808210b297a276769572858175a194b0727180927082709150215071208210b297b0978093709350939783985390537053915221509530
private theorem box30373_7_gram29_checked : box30373_7_gram29.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box30373_7_gram29_run (by decide +kernel)

def box30373_7_gram25 : Tree 12 := .split 7 0x92b7809350939583987092709230 0 5 (127250614626495) box30373_7_gram26 box30373_7_gram29
private theorem box30373_7_gram25_checked : box30373_7_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box30373_7_gram25_run box30373_7_gram25_left_eq box30373_7_gram25_right_eq box30373_7_gram26_checked box30373_7_gram29_checked

private def box30373_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram24_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
private def box30373_7_gram30_run0 : Option (Grid 12) := box30373_7_gram30_run0Rows.map Grid.ofRows
private theorem box30373_7_gram30_run0_eq : (box30373_7_gram24_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_7_gram30_run0 := by decide +kernel

private theorem box30373_7_gram30_run : box30373_7_gram24_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_7_gram30_run0 :=
  box30373_7_gram30_run0_eq

private def box30373_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram30_run0 0 0 0 5 (140931060739703) false).map Grid.toRows)
private def box30373_7_gram30_left : Option (Grid 12) := box30373_7_gram30_leftRows.map Grid.ofRows
private theorem box30373_7_gram30_left_eq : splitChild? row30373Orientation.signs box30373_7_gram30_run0 0 0 0 5 (140931060739703) false = box30373_7_gram30_left := by decide +kernel

private def box30373_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram30_run0 0 0 0 5 (140931060739703) true).map Grid.toRows)
private def box30373_7_gram30_right : Option (Grid 12) := box30373_7_gram30_rightRows.map Grid.ofRows
private theorem box30373_7_gram30_right_eq : splitChild? row30373Orientation.signs box30373_7_gram30_run0 0 0 0 5 (140931060739703) true = box30373_7_gram30_right := by decide +kernel

private def box30373_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram30_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_7_gram31_run0 : Option (Grid 12) := box30373_7_gram31_run0Rows.map Grid.ofRows
private theorem box30373_7_gram31_run0_eq : (box30373_7_gram30_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_7_gram31_run0 := by decide +kernel

private theorem box30373_7_gram31_run : box30373_7_gram30_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_7_gram31_run0 :=
  box30373_7_gram31_run0_eq

private def box30373_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram31_run0 0 0 0 9 (185515757585972) false).map Grid.toRows)
private def box30373_7_gram31_left : Option (Grid 12) := box30373_7_gram31_leftRows.map Grid.ofRows
private theorem box30373_7_gram31_left_eq : splitChild? row30373Orientation.signs box30373_7_gram31_run0 0 0 0 9 (185515757585972) false = box30373_7_gram31_left := by decide +kernel

private def box30373_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram31_run0 0 0 0 9 (185515757585972) true).map Grid.toRows)
private def box30373_7_gram31_right : Option (Grid 12) := box30373_7_gram31_rightRows.map Grid.ofRows
private theorem box30373_7_gram31_right_eq : splitChild? row30373Orientation.signs box30373_7_gram31_run0 0 0 0 9 (185515757585972) true = box30373_7_gram31_right := by decide +kernel

private def box30373_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram31_left.bind (run row30373Orientation.signs 9 0x92b780939583985371533190987095109210))).map Grid.toRows)
private def box30373_7_gram32_run0 : Option (Grid 12) := box30373_7_gram32_run0Rows.map Grid.ofRows
private theorem box30373_7_gram32_run0_eq : (box30373_7_gram31_left.bind (run row30373Orientation.signs 9 0x92b780939583985371533190987095109210)) = box30373_7_gram32_run0 := by decide +kernel

private theorem box30373_7_gram32_run : box30373_7_gram31_left.bind (run row30373Orientation.signs 9 0x92b780939583985371533190987095109210) = box30373_7_gram32_run0 :=
  box30373_7_gram32_run0_eq

private def box30373_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram32_run0 0 0 0 5 (122456948214657) false).map Grid.toRows)
private def box30373_7_gram32_left : Option (Grid 12) := box30373_7_gram32_leftRows.map Grid.ofRows
private theorem box30373_7_gram32_left_eq : splitChild? row30373Orientation.signs box30373_7_gram32_run0 0 0 0 5 (122456948214657) false = box30373_7_gram32_left := by decide +kernel

private def box30373_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram32_run0 0 0 0 5 (122456948214657) true).map Grid.toRows)
private def box30373_7_gram32_right : Option (Grid 12) := box30373_7_gram32_rightRows.map Grid.ofRows
private theorem box30373_7_gram32_right_eq : splitChild? row30373Orientation.signs box30373_7_gram32_run0 0 0 0 5 (122456948214657) true = box30373_7_gram32_right := by decide +kernel

private def box30373_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram32_left.bind (run row30373Orientation.signs 32 0x904343a24392a372a34243914081a2719130321084b942a7a2b6a194815371537492ba72a972b4314231b780b18092703150b397b297b197b097a2b6728582534392315242314390ba80b780b180718092703250b398b297b0979783985370534091a0813190b78032803180825091508150951092108210b0977085a194809397839853915242519250215095309510))).map Grid.toRows)
private def box30373_7_gram33_run0 : Option (Grid 12) := box30373_7_gram33_run0Rows.map Grid.ofRows
private theorem box30373_7_gram33_run0_eq : (box30373_7_gram32_left.bind (run row30373Orientation.signs 32 0x904343a24392a372a34243914081a2719130321084b942a7a2b6a194815371537492ba72a972b4314231b780b18092703150b397b297b197b097a2b6728582534392315242314390ba80b780b180718092703250b398b297b0979783985370534091a0813190b78032803180825091508150951092108210b0977085a194809397839853915242519250215095309510)) = box30373_7_gram33_run0 := by decide +kernel

private def box30373_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram33_run0.bind (run row30373Orientation.signs 32 0x904343a24392a372a34243914081a2719130321084b942a7a2b6a194815371537492ba72a972b4314231b780b18092703150b397b297b197b097a2b6728582534392315242314390ba80b780b1807180))).map Grid.toRows)
private def box30373_7_gram33_run32 : Option (Grid 12) := box30373_7_gram33_run32Rows.map Grid.ofRows
private theorem box30373_7_gram33_run32_eq : (box30373_7_gram33_run0.bind (run row30373Orientation.signs 32 0x904343a24392a372a34243914081a2719130321084b942a7a2b6a194815371537492ba72a972b4314231b780b18092703150b397b297b197b097a2b6728582534392315242314390ba80b780b1807180)) = box30373_7_gram33_run32 := by decide +kernel

private def box30373_7_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram33_run32.bind (run row30373Orientation.signs 8 0x904343a24392a372a34243914081a271))).map Grid.toRows)
private def box30373_7_gram33_run64 : Option (Grid 12) := box30373_7_gram33_run64Rows.map Grid.ofRows
private theorem box30373_7_gram33_run64_eq : (box30373_7_gram33_run32.bind (run row30373Orientation.signs 8 0x904343a24392a372a34243914081a271)) = box30373_7_gram33_run64 := by decide +kernel

private theorem box30373_7_gram33_run : box30373_7_gram32_left.bind (run row30373Orientation.signs 72 0x904343a24392a372a34243914081a2719130321084b942a7a2b6a194815371537492ba72a972b4314231b780b18092703150b397b297b197b097a2b6728582534392315242314390ba80b780b180718092703250b398b297b0979783985370534091a0813190b78032803180825091508150951092108210b0977085a194809397839853915242519250215095309510) = box30373_7_gram33_run64 :=
  run_from_eq row30373Orientation.signs 32 40 0x904343a24392a372a34243914081a2719130321084b942a7a2b6a194815371537492ba72a972b4314231b780b18092703150b397b297b197b097a2b6728582534392315242314390ba80b780b180718092703250b398b297b0979783985370534091a0813190b78032803180825091508150951092108210b0977085a194809397839853915242519250215095309510 box30373_7_gram33_run0_eq (run_from_eq row30373Orientation.signs 32 8 0x904343a24392a372a34243914081a2719130321084b942a7a2b6a194815371537492ba72a972b4314231b780b18092703150b397b297b197b097a2b6728582534392315242314390ba80b780b1807180 box30373_7_gram33_run32_eq (box30373_7_gram33_run64_eq))

def box30373_7_gram33 : Tree 12 := .close 72 0x904343a24392a372a34243914081a2719130321084b942a7a2b6a194815371537492ba72a972b4314231b780b18092703150b397b297b197b097a2b6728582534392315242314390ba80b780b180718092703250b398b297b0979783985370534091a0813190b78032803180825091508150951092108210b0977085a194809397839853915242519250215095309510
private theorem box30373_7_gram33_checked : box30373_7_gram33.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram33_run (by decide +kernel)

private def box30373_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram32_right.bind (run row30373Orientation.signs 32 0xa2b67285a194a972a072ba80827092b7b297b097a2b67285a072ba80b780827092b7b097a2b67285a072ba80b7808270a2b67285a072ba808270b097a2b6a072ba80b780b097a2b67285a072ba80b7808270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80b780a9708270b297b0977285a081b78082709210b097a0977285a19497839853b780827091509510b0977285978398539172b7808270712095108210b0979783985370539172925021509510))).map Grid.toRows)
private def box30373_7_gram34_run0 : Option (Grid 12) := box30373_7_gram34_run0Rows.map Grid.ofRows
private theorem box30373_7_gram34_run0_eq : (box30373_7_gram32_right.bind (run row30373Orientation.signs 32 0xa2b67285a194a972a072ba80827092b7b297b097a2b67285a072ba80b780827092b7b097a2b67285a072ba80b7808270a2b67285a072ba808270b097a2b6a072ba80b780b097a2b67285a072ba80b7808270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80b780a9708270b297b0977285a081b78082709210b097a0977285a19497839853b780827091509510b0977285978398539172b7808270712095108210b0979783985370539172925021509510)) = box30373_7_gram34_run0 := by decide +kernel

private def box30373_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram34_run0.bind (run row30373Orientation.signs 32 0xa2b67285a194a972a072ba80827092b7b297b097a2b67285a072ba80b780827092b7b097a2b67285a072ba80b7808270a2b67285a072ba808270b097a2b6a072ba80b780b097a2b67285a072ba80b7808270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80b780a9708270b297b0977285))).map Grid.toRows)
private def box30373_7_gram34_run32 : Option (Grid 12) := box30373_7_gram34_run32Rows.map Grid.ofRows
private theorem box30373_7_gram34_run32_eq : (box30373_7_gram34_run0.bind (run row30373Orientation.signs 32 0xa2b67285a194a972a072ba80827092b7b297b097a2b67285a072ba80b780827092b7b097a2b67285a072ba80b7808270a2b67285a072ba808270b097a2b6a072ba80b780b097a2b67285a072ba80b7808270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80b780a9708270b297b0977285)) = box30373_7_gram34_run32 := by decide +kernel

private def box30373_7_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram34_run32.bind (run row30373Orientation.signs 28 0xa2b67285a194a972a072ba80827092b7b297b097a2b67285a072ba80b780827092b7b097a2b67285a072ba80b7808270a2b67285a072ba80))).map Grid.toRows)
private def box30373_7_gram34_run64 : Option (Grid 12) := box30373_7_gram34_run64Rows.map Grid.ofRows
private theorem box30373_7_gram34_run64_eq : (box30373_7_gram34_run32.bind (run row30373Orientation.signs 28 0xa2b67285a194a972a072ba80827092b7b297b097a2b67285a072ba80b780827092b7b097a2b67285a072ba80b7808270a2b67285a072ba80)) = box30373_7_gram34_run64 := by decide +kernel

private theorem box30373_7_gram34_run : box30373_7_gram32_right.bind (run row30373Orientation.signs 92 0xa2b67285a194a972a072ba80827092b7b297b097a2b67285a072ba80b780827092b7b097a2b67285a072ba80b7808270a2b67285a072ba808270b097a2b6a072ba80b780b097a2b67285a072ba80b7808270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80b780a9708270b297b0977285a081b78082709210b097a0977285a19497839853b780827091509510b0977285978398539172b7808270712095108210b0979783985370539172925021509510) = box30373_7_gram34_run64 :=
  run_from_eq row30373Orientation.signs 32 60 0xa2b67285a194a972a072ba80827092b7b297b097a2b67285a072ba80b780827092b7b097a2b67285a072ba80b7808270a2b67285a072ba808270b097a2b6a072ba80b780b097a2b67285a072ba80b7808270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80b780a9708270b297b0977285a081b78082709210b097a0977285a19497839853b780827091509510b0977285978398539172b7808270712095108210b0979783985370539172925021509510 box30373_7_gram34_run0_eq (run_from_eq row30373Orientation.signs 32 28 0xa2b67285a194a972a072ba80827092b7b297b097a2b67285a072ba80b780827092b7b097a2b67285a072ba80b7808270a2b67285a072ba808270b097a2b6a072ba80b780b097a2b67285a072ba80b7808270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80b780a9708270b297b0977285 box30373_7_gram34_run32_eq (box30373_7_gram34_run64_eq))

private def box30373_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram34_run64 0 0 0 9 (174901951181970) false).map Grid.toRows)
private def box30373_7_gram34_left : Option (Grid 12) := box30373_7_gram34_leftRows.map Grid.ofRows
private theorem box30373_7_gram34_left_eq : splitChild? row30373Orientation.signs box30373_7_gram34_run64 0 0 0 9 (174901951181970) false = box30373_7_gram34_left := by decide +kernel

private def box30373_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram34_run64 0 0 0 9 (174901951181970) true).map Grid.toRows)
private def box30373_7_gram34_right : Option (Grid 12) := box30373_7_gram34_rightRows.map Grid.ofRows
private theorem box30373_7_gram34_right_eq : splitChild? row30373Orientation.signs box30373_7_gram34_run64 0 0 0 9 (174901951181970) true = box30373_7_gram34_right := by decide +kernel

private def box30373_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram34_left.bind (run row30373Orientation.signs 23 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180b297b097a2b6a1948093709397839853a972ba8095109210))).map Grid.toRows)
private def box30373_7_gram35_run0 : Option (Grid 12) := box30373_7_gram35_run0Rows.map Grid.ofRows
private theorem box30373_7_gram35_run0_eq : (box30373_7_gram34_left.bind (run row30373Orientation.signs 23 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180b297b097a2b6a1948093709397839853a972ba8095109210)) = box30373_7_gram35_run0 := by decide +kernel

private theorem box30373_7_gram35_run : box30373_7_gram34_left.bind (run row30373Orientation.signs 23 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180b297b097a2b6a1948093709397839853a972ba8095109210) = box30373_7_gram35_run0 :=
  box30373_7_gram35_run0_eq

def box30373_7_gram35 : Tree 12 := .close 23 0x521021a8a2b6b2a6a194a972ba6282a1a281ba80a180b297b097a2b6a1948093709397839853a972ba8095109210
private theorem box30373_7_gram35_checked : box30373_7_gram35.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram35_run (by decide +kernel)

private def box30373_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram34_right.bind (run row30373Orientation.signs 32 0xb276728576a282a1a281b780a12021a8b297b097a2b67285a194a182a972a072ba6282a1a281a081ba80b780a180a97092108210b297b097a2b67285a194809397839853a972a072a081ba80a180a9708270915095109210))).map Grid.toRows)
private def box30373_7_gram36_run0 : Option (Grid 12) := box30373_7_gram36_run0Rows.map Grid.ofRows
private theorem box30373_7_gram36_run0_eq : (box30373_7_gram34_right.bind (run row30373Orientation.signs 32 0xb276728576a282a1a281b780a12021a8b297b097a2b67285a194a182a972a072ba6282a1a281a081ba80b780a180a97092108210b297b097a2b67285a194809397839853a972a072a081ba80a180a9708270915095109210)) = box30373_7_gram36_run0 := by decide +kernel

private def box30373_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram36_run0.bind (run row30373Orientation.signs 12 0xb276728576a282a1a281b780a12021a8b297b097a2b67285))).map Grid.toRows)
private def box30373_7_gram36_run32 : Option (Grid 12) := box30373_7_gram36_run32Rows.map Grid.ofRows
private theorem box30373_7_gram36_run32_eq : (box30373_7_gram36_run0.bind (run row30373Orientation.signs 12 0xb276728576a282a1a281b780a12021a8b297b097a2b67285)) = box30373_7_gram36_run32 := by decide +kernel

private theorem box30373_7_gram36_run : box30373_7_gram34_right.bind (run row30373Orientation.signs 44 0xb276728576a282a1a281b780a12021a8b297b097a2b67285a194a182a972a072ba6282a1a281a081ba80b780a180a97092108210b297b097a2b67285a194809397839853a972a072a081ba80a180a9708270915095109210) = box30373_7_gram36_run32 :=
  run_from_eq row30373Orientation.signs 32 12 0xb276728576a282a1a281b780a12021a8b297b097a2b67285a194a182a972a072ba6282a1a281a081ba80b780a180a97092108210b297b097a2b67285a194809397839853a972a072a081ba80a180a9708270915095109210 box30373_7_gram36_run0_eq (box30373_7_gram36_run32_eq)

def box30373_7_gram36 : Tree 12 := .close 44 0xb276728576a282a1a281b780a12021a8b297b097a2b67285a194a182a972a072ba6282a1a281a081ba80b780a180a97092108210b297b097a2b67285a194809397839853a972a072a081ba80a180a9708270915095109210
private theorem box30373_7_gram36_checked : box30373_7_gram36.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box30373_7_gram36_run (by decide +kernel)

def box30373_7_gram34 : Tree 12 := .split 92 0xa2b67285a194a972a072ba80827092b7b297b097a2b67285a072ba80b780827092b7b097a2b67285a072ba80b7808270a2b67285a072ba808270b097a2b6a072ba80b780b097a2b67285a072ba80b7808270b097a2b67285a072a081ba80b7808270b097a2b67285a194ba80b780a9708270b297b0977285a081b78082709210b097a0977285a19497839853b780827091509510b0977285978398539172b7808270712095108210b0979783985370539172925021509510 0 9 (174901951181970) box30373_7_gram35 box30373_7_gram36
private theorem box30373_7_gram34_checked : box30373_7_gram34.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box30373_7_gram34_run box30373_7_gram34_left_eq box30373_7_gram34_right_eq box30373_7_gram35_checked box30373_7_gram36_checked

def box30373_7_gram32 : Tree 12 := .split 9 0x92b780939583985371533190987095109210 0 5 (122456948214657) box30373_7_gram33 box30373_7_gram34
private theorem box30373_7_gram32_checked : box30373_7_gram32.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box30373_7_gram32_run box30373_7_gram32_left_eq box30373_7_gram32_right_eq box30373_7_gram33_checked box30373_7_gram34_checked

private def box30373_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram31_right.bind (run row30373Orientation.signs 1 0x9210))).map Grid.toRows)
private def box30373_7_gram37_run0 : Option (Grid 12) := box30373_7_gram37_run0Rows.map Grid.ofRows
private theorem box30373_7_gram37_run0_eq : (box30373_7_gram31_right.bind (run row30373Orientation.signs 1 0x9210)) = box30373_7_gram37_run0 := by decide +kernel

private theorem box30373_7_gram37_run : box30373_7_gram31_right.bind (run row30373Orientation.signs 1 0x9210) = box30373_7_gram37_run0 :=
  box30373_7_gram37_run0_eq

private def box30373_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram37_run0 0 0 0 5 (122456948214657) false).map Grid.toRows)
private def box30373_7_gram37_left : Option (Grid 12) := box30373_7_gram37_leftRows.map Grid.ofRows
private theorem box30373_7_gram37_left_eq : splitChild? row30373Orientation.signs box30373_7_gram37_run0 0 0 0 5 (122456948214657) false = box30373_7_gram37_left := by decide +kernel

private def box30373_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram37_run0 0 0 0 5 (122456948214657) true).map Grid.toRows)
private def box30373_7_gram37_right : Option (Grid 12) := box30373_7_gram37_rightRows.map Grid.ofRows
private theorem box30373_7_gram37_right_eq : splitChild? row30373Orientation.signs box30373_7_gram37_run0 0 0 0 5 (122456948214657) true = box30373_7_gram37_right := by decide +kernel

private def box30373_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram37_left.bind (run row30373Orientation.signs 8 0x90519150951091529250215095309510))).map Grid.toRows)
private def box30373_7_gram38_run0 : Option (Grid 12) := box30373_7_gram38_run0Rows.map Grid.ofRows
private theorem box30373_7_gram38_run0_eq : (box30373_7_gram37_left.bind (run row30373Orientation.signs 8 0x90519150951091529250215095309510)) = box30373_7_gram38_run0 := by decide +kernel

private theorem box30373_7_gram38_run : box30373_7_gram37_left.bind (run row30373Orientation.signs 8 0x90519150951091529250215095309510) = box30373_7_gram38_run0 :=
  box30373_7_gram38_run0_eq

def box30373_7_gram38 : Tree 12 := .close 8 0x90519150951091529250215095309510
private theorem box30373_7_gram38_checked : box30373_7_gram38.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram38_run (by decide +kernel)

private def box30373_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram37_right.bind (run row30373Orientation.signs 7 0x9583987091303120705332502150))).map Grid.toRows)
private def box30373_7_gram39_run0 : Option (Grid 12) := box30373_7_gram39_run0Rows.map Grid.ofRows
private theorem box30373_7_gram39_run0_eq : (box30373_7_gram37_right.bind (run row30373Orientation.signs 7 0x9583987091303120705332502150)) = box30373_7_gram39_run0 := by decide +kernel

private theorem box30373_7_gram39_run : box30373_7_gram37_right.bind (run row30373Orientation.signs 7 0x9583987091303120705332502150) = box30373_7_gram39_run0 :=
  box30373_7_gram39_run0_eq

private def box30373_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram39_run0 0 0 0 9 (196129563989974) false).map Grid.toRows)
private def box30373_7_gram39_left : Option (Grid 12) := box30373_7_gram39_leftRows.map Grid.ofRows
private theorem box30373_7_gram39_left_eq : splitChild? row30373Orientation.signs box30373_7_gram39_run0 0 0 0 9 (196129563989974) false = box30373_7_gram39_left := by decide +kernel

private def box30373_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram39_run0 0 0 0 9 (196129563989974) true).map Grid.toRows)
private def box30373_7_gram39_right : Option (Grid 12) := box30373_7_gram39_rightRows.map Grid.ofRows
private theorem box30373_7_gram39_right_eq : splitChild? row30373Orientation.signs box30373_7_gram39_run0 0 0 0 9 (196129563989974) true = box30373_7_gram39_right := by decide +kernel

private def box30373_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram39_left.bind (run row30373Orientation.signs 32 0x71a2a1727120a2b6b2a67285a194a972ba6282a1a281a180ba70a2b6a194a972a072ba80b097a2b6a072ba80b780a2b6a072ba80b097a2b6a081ba80b780b297b097a194a972a081b780718092108210b097a097a276a19480939783985391509510))).map Grid.toRows)
private def box30373_7_gram40_run0 : Option (Grid 12) := box30373_7_gram40_run0Rows.map Grid.ofRows
private theorem box30373_7_gram40_run0_eq : (box30373_7_gram39_left.bind (run row30373Orientation.signs 32 0x71a2a1727120a2b6b2a67285a194a972ba6282a1a281a180ba70a2b6a194a972a072ba80b097a2b6a072ba80b780a2b6a072ba80b097a2b6a081ba80b780b297b097a194a972a081b780718092108210b097a097a276a19480939783985391509510)) = box30373_7_gram40_run0 := by decide +kernel

private def box30373_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram40_run0.bind (run row30373Orientation.signs 17 0x71a2a1727120a2b6b2a67285a194a972ba6282a1a281a180ba70a2b6a194a972a072))).map Grid.toRows)
private def box30373_7_gram40_run32 : Option (Grid 12) := box30373_7_gram40_run32Rows.map Grid.ofRows
private theorem box30373_7_gram40_run32_eq : (box30373_7_gram40_run0.bind (run row30373Orientation.signs 17 0x71a2a1727120a2b6b2a67285a194a972ba6282a1a281a180ba70a2b6a194a972a072)) = box30373_7_gram40_run32 := by decide +kernel

private theorem box30373_7_gram40_run : box30373_7_gram39_left.bind (run row30373Orientation.signs 49 0x71a2a1727120a2b6b2a67285a194a972ba6282a1a281a180ba70a2b6a194a972a072ba80b097a2b6a072ba80b780a2b6a072ba80b097a2b6a081ba80b780b297b097a194a972a081b780718092108210b097a097a276a19480939783985391509510) = box30373_7_gram40_run32 :=
  run_from_eq row30373Orientation.signs 32 17 0x71a2a1727120a2b6b2a67285a194a972ba6282a1a281a180ba70a2b6a194a972a072ba80b097a2b6a072ba80b780a2b6a072ba80b097a2b6a081ba80b780b297b097a194a972a081b780718092108210b097a097a276a19480939783985391509510 box30373_7_gram40_run0_eq (box30373_7_gram40_run32_eq)

def box30373_7_gram40 : Tree 12 := .close 49 0x71a2a1727120a2b6b2a67285a194a972ba6282a1a281a180ba70a2b6a194a972a072ba80b097a2b6a072ba80b780a2b6a072ba80b097a2b6a081ba80b780b297b097a194a972a081b780718092108210b097a097a276a19480939783985391509510
private theorem box30373_7_gram40_checked : box30373_7_gram40.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram40_run (by decide +kernel)

private def box30373_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram39_right.bind (run row30373Orientation.signs 14 0xb780b097a972809397839853a08195109210a1943190915091309510))).map Grid.toRows)
private def box30373_7_gram41_run0 : Option (Grid 12) := box30373_7_gram41_run0Rows.map Grid.ofRows
private theorem box30373_7_gram41_run0_eq : (box30373_7_gram39_right.bind (run row30373Orientation.signs 14 0xb780b097a972809397839853a08195109210a1943190915091309510)) = box30373_7_gram41_run0 := by decide +kernel

private theorem box30373_7_gram41_run : box30373_7_gram39_right.bind (run row30373Orientation.signs 14 0xb780b097a972809397839853a08195109210a1943190915091309510) = box30373_7_gram41_run0 :=
  box30373_7_gram41_run0_eq

private def box30373_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram41_run0 0 0 0 5 (131694004477180) false).map Grid.toRows)
private def box30373_7_gram41_left : Option (Grid 12) := box30373_7_gram41_leftRows.map Grid.ofRows
private theorem box30373_7_gram41_left_eq : splitChild? row30373Orientation.signs box30373_7_gram41_run0 0 0 0 5 (131694004477180) false = box30373_7_gram41_left := by decide +kernel

private def box30373_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram41_run0 0 0 0 5 (131694004477180) true).map Grid.toRows)
private def box30373_7_gram41_right : Option (Grid 12) := box30373_7_gram41_rightRows.map Grid.ofRows
private theorem box30373_7_gram41_right_eq : splitChild? row30373Orientation.signs box30373_7_gram41_run0 0 0 0 5 (131694004477180) true = box30373_7_gram41_right := by decide +kernel

private def box30373_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram41_left.bind (run row30373Orientation.signs 32 0x715371a231a2a182a37282a132a1a281a321a120a397a2b6a194a972a072ba70a2b6a072ba80ba70a2b6a072ba80b097a2b6a072a081ba80b780b297b097a2b67295a194a972a081ba80b780718071203120921082103210b297b097a097a19480937093978398533250915021509510))).map Grid.toRows)
private def box30373_7_gram42_run0 : Option (Grid 12) := box30373_7_gram42_run0Rows.map Grid.ofRows
private theorem box30373_7_gram42_run0_eq : (box30373_7_gram41_left.bind (run row30373Orientation.signs 32 0x715371a231a2a182a37282a132a1a281a321a120a397a2b6a194a972a072ba70a2b6a072ba80ba70a2b6a072ba80b097a2b6a072a081ba80b780b297b097a2b67295a194a972a081ba80b780718071203120921082103210b297b097a097a19480937093978398533250915021509510)) = box30373_7_gram42_run0 := by decide +kernel

private def box30373_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram42_run0.bind (run row30373Orientation.signs 24 0x715371a231a2a182a37282a132a1a281a321a120a397a2b6a194a972a072ba70a2b6a072ba80ba70a2b6a072ba80b097))).map Grid.toRows)
private def box30373_7_gram42_run32 : Option (Grid 12) := box30373_7_gram42_run32Rows.map Grid.ofRows
private theorem box30373_7_gram42_run32_eq : (box30373_7_gram42_run0.bind (run row30373Orientation.signs 24 0x715371a231a2a182a37282a132a1a281a321a120a397a2b6a194a972a072ba70a2b6a072ba80ba70a2b6a072ba80b097)) = box30373_7_gram42_run32 := by decide +kernel

private theorem box30373_7_gram42_run : box30373_7_gram41_left.bind (run row30373Orientation.signs 56 0x715371a231a2a182a37282a132a1a281a321a120a397a2b6a194a972a072ba70a2b6a072ba80ba70a2b6a072ba80b097a2b6a072a081ba80b780b297b097a2b67295a194a972a081ba80b780718071203120921082103210b297b097a097a19480937093978398533250915021509510) = box30373_7_gram42_run32 :=
  run_from_eq row30373Orientation.signs 32 24 0x715371a231a2a182a37282a132a1a281a321a120a397a2b6a194a972a072ba70a2b6a072ba80ba70a2b6a072ba80b097a2b6a072a081ba80b780b297b097a2b67295a194a972a081ba80b780718071203120921082103210b297b097a097a19480937093978398533250915021509510 box30373_7_gram42_run0_eq (box30373_7_gram42_run32_eq)

def box30373_7_gram42 : Tree 12 := .close 56 0x715371a231a2a182a37282a132a1a281a321a120a397a2b6a194a972a072ba70a2b6a072ba80ba70a2b6a072ba80b097a2b6a072a081ba80b780b297b097a2b67295a194a972a081ba80b780718071203120921082103210b297b097a097a19480937093978398533250915021509510
private theorem box30373_7_gram42_checked : box30373_7_gram42.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram42_run (by decide +kernel)

private def box30373_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram41_right.bind (run row30373Orientation.signs 32 0xa194a972a172a132a381a2819210a2b672858175a19482537153a972ba80913071203120921082103210a397b297b097a09780939783985380537053325021509510))).map Grid.toRows)
private def box30373_7_gram43_run0 : Option (Grid 12) := box30373_7_gram43_run0Rows.map Grid.ofRows
private theorem box30373_7_gram43_run0_eq : (box30373_7_gram41_right.bind (run row30373Orientation.signs 32 0xa194a972a172a132a381a2819210a2b672858175a19482537153a972ba80913071203120921082103210a397b297b097a09780939783985380537053325021509510)) = box30373_7_gram43_run0 := by decide +kernel

private def box30373_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram43_run0.bind (run row30373Orientation.signs 1 0xa194))).map Grid.toRows)
private def box30373_7_gram43_run32 : Option (Grid 12) := box30373_7_gram43_run32Rows.map Grid.ofRows
private theorem box30373_7_gram43_run32_eq : (box30373_7_gram43_run0.bind (run row30373Orientation.signs 1 0xa194)) = box30373_7_gram43_run32 := by decide +kernel

private theorem box30373_7_gram43_run : box30373_7_gram41_right.bind (run row30373Orientation.signs 33 0xa194a972a172a132a381a2819210a2b672858175a19482537153a972ba80913071203120921082103210a397b297b097a09780939783985380537053325021509510) = box30373_7_gram43_run32 :=
  run_from_eq row30373Orientation.signs 32 1 0xa194a972a172a132a381a2819210a2b672858175a19482537153a972ba80913071203120921082103210a397b297b097a09780939783985380537053325021509510 box30373_7_gram43_run0_eq (box30373_7_gram43_run32_eq)

def box30373_7_gram43 : Tree 12 := .close 33 0xa194a972a172a132a381a2819210a2b672858175a19482537153a972ba80913071203120921082103210a397b297b097a09780939783985380537053325021509510
private theorem box30373_7_gram43_checked : box30373_7_gram43.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box30373_7_gram43_run (by decide +kernel)

def box30373_7_gram41 : Tree 12 := .split 14 0xb780b097a972809397839853a08195109210a1943190915091309510 0 5 (131694004477180) box30373_7_gram42 box30373_7_gram43
private theorem box30373_7_gram41_checked : box30373_7_gram41.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box30373_7_gram41_run box30373_7_gram41_left_eq box30373_7_gram41_right_eq box30373_7_gram42_checked box30373_7_gram43_checked

def box30373_7_gram39 : Tree 12 := .split 7 0x9583987091303120705332502150 0 9 (196129563989974) box30373_7_gram40 box30373_7_gram41
private theorem box30373_7_gram39_checked : box30373_7_gram39.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box30373_7_gram39_run box30373_7_gram39_left_eq box30373_7_gram39_right_eq box30373_7_gram40_checked box30373_7_gram41_checked

def box30373_7_gram37 : Tree 12 := .split 1 0x9210 0 5 (122456948214657) box30373_7_gram38 box30373_7_gram39
private theorem box30373_7_gram37_checked : box30373_7_gram37.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box30373_7_gram37_run box30373_7_gram37_left_eq box30373_7_gram37_right_eq box30373_7_gram38_checked box30373_7_gram39_checked

def box30373_7_gram31 : Tree 12 := .split 1 0x2150 0 9 (185515757585972) box30373_7_gram32 box30373_7_gram37
private theorem box30373_7_gram31_checked : box30373_7_gram31.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box30373_7_gram31_run box30373_7_gram31_left_eq box30373_7_gram31_right_eq box30373_7_gram32_checked box30373_7_gram37_checked

private def box30373_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram30_right.bind (run row30373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30373_7_gram44_run0 : Option (Grid 12) := box30373_7_gram44_run0Rows.map Grid.ofRows
private theorem box30373_7_gram44_run0_eq : (box30373_7_gram30_right.bind (run row30373Orientation.signs 1 0x5130)) = box30373_7_gram44_run0 := by decide +kernel

private theorem box30373_7_gram44_run : box30373_7_gram30_right.bind (run row30373Orientation.signs 1 0x5130) = box30373_7_gram44_run0 :=
  box30373_7_gram44_run0_eq

def box30373_7_gram44 : Tree 12 := .close 1 0x5130
private theorem box30373_7_gram44_checked : box30373_7_gram44.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box30373_7_gram44_run (by decide +kernel)

def box30373_7_gram30 : Tree 12 := .split 1 0x9130 0 5 (140931060739703) box30373_7_gram31 box30373_7_gram44
private theorem box30373_7_gram30_checked : box30373_7_gram30.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box30373_7_gram30_run box30373_7_gram30_left_eq box30373_7_gram30_right_eq box30373_7_gram31_checked box30373_7_gram44_checked

def box30373_7_gram24 : Tree 12 := .split 2 0x32707053 0 9 (164288144777968) box30373_7_gram25 box30373_7_gram30
theorem box30373_7_gram24_checked : box30373_7_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box30373_7_gram24_run box30373_7_gram24_left_eq box30373_7_gram24_right_eq box30373_7_gram25_checked box30373_7_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
