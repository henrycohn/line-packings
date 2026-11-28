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
private def box30373_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram28_left.bind (run row30373Orientation.signs 10 0x80935093953092b7b59750939583987092709230))).map Grid.toRows)
private def box30373_10_gram29_run0 : Option (Grid 12) := box30373_10_gram29_run0Rows.map Grid.ofRows
private theorem box30373_10_gram29_run0_eq : (box30373_10_gram28_left.bind (run row30373Orientation.signs 10 0x80935093953092b7b59750939583987092709230)) = box30373_10_gram29_run0 := by decide +kernel

private theorem box30373_10_gram29_run : box30373_10_gram28_left.bind (run row30373Orientation.signs 10 0x80935093953092b7b59750939583987092709230) = box30373_10_gram29_run0 :=
  box30373_10_gram29_run0_eq

private def box30373_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram29_run0 0 0 0 5 (124996247278844) false).map Grid.toRows)
private def box30373_10_gram29_left : Option (Grid 12) := box30373_10_gram29_leftRows.map Grid.ofRows
private theorem box30373_10_gram29_left_eq : splitChild? row30373Orientation.signs box30373_10_gram29_run0 0 0 0 5 (124996247278844) false = box30373_10_gram29_left := by decide +kernel

private def box30373_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram29_run0 0 0 0 5 (124996247278844) true).map Grid.toRows)
private def box30373_10_gram29_right : Option (Grid 12) := box30373_10_gram29_rightRows.map Grid.ofRows
private theorem box30373_10_gram29_right_eq : splitChild? row30373Orientation.signs box30373_10_gram29_run0 0 0 0 5 (124996247278844) true = box30373_10_gram29_right := by decide +kernel

private def box30373_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram29_left.bind (run row30373Orientation.signs 9 0xb152b2977285318081509210821080532150))).map Grid.toRows)
private def box30373_10_gram30_run0 : Option (Grid 12) := box30373_10_gram30_run0Rows.map Grid.ofRows
private theorem box30373_10_gram30_run0_eq : (box30373_10_gram29_left.bind (run row30373Orientation.signs 9 0xb152b2977285318081509210821080532150)) = box30373_10_gram30_run0 := by decide +kernel

private theorem box30373_10_gram30_run : box30373_10_gram29_left.bind (run row30373Orientation.signs 9 0xb152b2977285318081509210821080532150) = box30373_10_gram30_run0 :=
  box30373_10_gram30_run0_eq

private def box30373_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram30_run0 0 0 0 9 (145737903259607) false).map Grid.toRows)
private def box30373_10_gram30_left : Option (Grid 12) := box30373_10_gram30_leftRows.map Grid.ofRows
private theorem box30373_10_gram30_left_eq : splitChild? row30373Orientation.signs box30373_10_gram30_run0 0 0 0 9 (145737903259607) false = box30373_10_gram30_left := by decide +kernel

private def box30373_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram30_run0 0 0 0 9 (145737903259607) true).map Grid.toRows)
private def box30373_10_gram30_right : Option (Grid 12) := box30373_10_gram30_rightRows.map Grid.ofRows
private theorem box30373_10_gram30_right_eq : splitChild? row30373Orientation.signs box30373_10_gram30_run0 0 0 0 9 (145737903259607) true = box30373_10_gram30_right := by decide +kernel

private def box30373_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram30_left.bind (run row30373Orientation.signs 32 0x92b7b097b072b780b297b097b072b78092b7b297b097b072b780b29772858253b07243909270327092b7b297b09772858253705342514051549032708250a194809370939783985340913190915095309210))).map Grid.toRows)
private def box30373_10_gram31_run0 : Option (Grid 12) := box30373_10_gram31_run0Rows.map Grid.ofRows
private theorem box30373_10_gram31_run0_eq : (box30373_10_gram30_left.bind (run row30373Orientation.signs 32 0x92b7b097b072b780b297b097b072b78092b7b297b097b072b780b29772858253b07243909270327092b7b297b09772858253705342514051549032708250a194809370939783985340913190915095309210)) = box30373_10_gram31_run0 := by decide +kernel

private def box30373_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram31_run0.bind (run row30373Orientation.signs 9 0x92b7b097b072b780b297b097b072b78092b7))).map Grid.toRows)
private def box30373_10_gram31_run32 : Option (Grid 12) := box30373_10_gram31_run32Rows.map Grid.ofRows
private theorem box30373_10_gram31_run32_eq : (box30373_10_gram31_run0.bind (run row30373Orientation.signs 9 0x92b7b097b072b780b297b097b072b78092b7)) = box30373_10_gram31_run32 := by decide +kernel

private theorem box30373_10_gram31_run : box30373_10_gram30_left.bind (run row30373Orientation.signs 41 0x92b7b097b072b780b297b097b072b78092b7b297b097b072b780b29772858253b07243909270327092b7b297b09772858253705342514051549032708250a194809370939783985340913190915095309210) = box30373_10_gram31_run32 :=
  run_from_eq row30373Orientation.signs 32 9 0x92b7b097b072b780b297b097b072b78092b7b297b097b072b780b29772858253b07243909270327092b7b297b09772858253705342514051549032708250a194809370939783985340913190915095309210 box30373_10_gram31_run0_eq (box30373_10_gram31_run32_eq)

private def box30373_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram31_run32 0 0 0 5 (114212246176118) false).map Grid.toRows)
private def box30373_10_gram31_left : Option (Grid 12) := box30373_10_gram31_leftRows.map Grid.ofRows
private theorem box30373_10_gram31_left_eq : splitChild? row30373Orientation.signs box30373_10_gram31_run32 0 0 0 5 (114212246176118) false = box30373_10_gram31_left := by decide +kernel

private def box30373_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram31_run32 0 0 0 5 (114212246176118) true).map Grid.toRows)
private def box30373_10_gram31_right : Option (Grid 12) := box30373_10_gram31_rightRows.map Grid.ofRows
private theorem box30373_10_gram31_right_eq : splitChild? row30373Orientation.signs box30373_10_gram31_run32 0 0 0 5 (114212246176118) true = box30373_10_gram31_right := by decide +kernel

private def box30373_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram31_left.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a6a24374924392a372a342ba81b18092b742a7b097a2b67285a17497839853825374924392b172953274324231ba80b780718092708150321092b772859783985382537153805370534392a081423132508150315021509530))).map Grid.toRows)
private def box30373_10_gram32_run0 : Option (Grid 12) := box30373_10_gram32_run0Rows.map Grid.ofRows
private theorem box30373_10_gram32_run0_eq : (box30373_10_gram31_left.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a6a24374924392a372a342ba81b18092b742a7b097a2b67285a17497839853825374924392b172953274324231ba80b780718092708150321092b772859783985382537153805370534392a081423132508150315021509530)) = box30373_10_gram32_run0 := by decide +kernel

private def box30373_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram32_run0.bind (run row30373Orientation.signs 15 0x42a7a2b6b2a6a24374924392a372a342ba81b18092b742a7b097a2b67285))).map Grid.toRows)
private def box30373_10_gram32_run32 : Option (Grid 12) := box30373_10_gram32_run32Rows.map Grid.ofRows
private theorem box30373_10_gram32_run32_eq : (box30373_10_gram32_run0.bind (run row30373Orientation.signs 15 0x42a7a2b6b2a6a24374924392a372a342ba81b18092b742a7b097a2b67285)) = box30373_10_gram32_run32 := by decide +kernel

private theorem box30373_10_gram32_run : box30373_10_gram31_left.bind (run row30373Orientation.signs 47 0x42a7a2b6b2a6a24374924392a372a342ba81b18092b742a7b097a2b67285a17497839853825374924392b172953274324231ba80b780718092708150321092b772859783985382537153805370534392a081423132508150315021509530) = box30373_10_gram32_run32 :=
  run_from_eq row30373Orientation.signs 32 15 0x42a7a2b6b2a6a24374924392a372a342ba81b18092b742a7b097a2b67285a17497839853825374924392b172953274324231ba80b780718092708150321092b772859783985382537153805370534392a081423132508150315021509530 box30373_10_gram32_run0_eq (box30373_10_gram32_run32_eq)

def box30373_10_gram32 : Tree 12 := .close 47 0x42a7a2b6b2a6a24374924392a372a342ba81b18092b742a7b097a2b67285a17497839853825374924392b172953274324231ba80b780718092708150321092b772859783985382537153805370534392a081423132508150315021509530
private theorem box30373_10_gram32_checked : box30373_10_gram32.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram32_run (by decide +kernel)

private def box30373_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram31_right.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a67285a29482537492a972ba62ba81b18092708210321092b742a7b297b097a2b67285a17471537492b1724231ba80b78071809270815031507120821092b7b297b09772859783985382538053705343923152b052a08142313190b780b5809250325091508150315021509530))).map Grid.toRows)
private def box30373_10_gram33_run0 : Option (Grid 12) := box30373_10_gram33_run0Rows.map Grid.ofRows
private theorem box30373_10_gram33_run0_eq : (box30373_10_gram31_right.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a67285a29482537492a972ba62ba81b18092708210321092b742a7b297b097a2b67285a17471537492b1724231ba80b78071809270815031507120821092b7b297b09772859783985382538053705343923152b052a08142313190b780b5809250325091508150315021509530)) = box30373_10_gram33_run0 := by decide +kernel

private def box30373_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram33_run0.bind (run row30373Orientation.signs 25 0x42a7a2b6b2a67285a29482537492a972ba62ba81b18092708210321092b742a7b297b097a2b67285a17471537492b1724231))).map Grid.toRows)
private def box30373_10_gram33_run32 : Option (Grid 12) := box30373_10_gram33_run32Rows.map Grid.ofRows
private theorem box30373_10_gram33_run32_eq : (box30373_10_gram33_run0.bind (run row30373Orientation.signs 25 0x42a7a2b6b2a67285a29482537492a972ba62ba81b18092708210321092b742a7b297b097a2b67285a17471537492b1724231)) = box30373_10_gram33_run32 := by decide +kernel

private theorem box30373_10_gram33_run : box30373_10_gram31_right.bind (run row30373Orientation.signs 57 0x42a7a2b6b2a67285a29482537492a972ba62ba81b18092708210321092b742a7b297b097a2b67285a17471537492b1724231ba80b78071809270815031507120821092b7b297b09772859783985382538053705343923152b052a08142313190b780b5809250325091508150315021509530) = box30373_10_gram33_run32 :=
  run_from_eq row30373Orientation.signs 32 25 0x42a7a2b6b2a67285a29482537492a972ba62ba81b18092708210321092b742a7b297b097a2b67285a17471537492b1724231ba80b78071809270815031507120821092b7b297b09772859783985382538053705343923152b052a08142313190b780b5809250325091508150315021509530 box30373_10_gram33_run0_eq (box30373_10_gram33_run32_eq)

def box30373_10_gram33 : Tree 12 := .close 57 0x42a7a2b6b2a67285a29482537492a972ba62ba81b18092708210321092b742a7b297b097a2b67285a17471537492b1724231ba80b78071809270815031507120821092b7b297b09772859783985382538053705343923152b052a08142313190b780b5809250325091508150315021509530
private theorem box30373_10_gram33_checked : box30373_10_gram33.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram33_run (by decide +kernel)

def box30373_10_gram31 : Tree 12 := .split 41 0x92b7b097b072b780b297b097b072b78092b7b297b097b072b780b29772858253b07243909270327092b7b297b09772858253705342514051549032708250a194809370939783985340913190915095309210 0 5 (114212246176118) box30373_10_gram32 box30373_10_gram33
private theorem box30373_10_gram31_checked : box30373_10_gram31.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram31_run box30373_10_gram31_left_eq box30373_10_gram31_right_eq box30373_10_gram32_checked box30373_10_gram33_checked

private def box30373_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram30_right.bind (run row30373Orientation.signs 12 0x825342103285a19440918250915070858093918091309210))).map Grid.toRows)
private def box30373_10_gram34_run0 : Option (Grid 12) := box30373_10_gram34_run0Rows.map Grid.ofRows
private theorem box30373_10_gram34_run0_eq : (box30373_10_gram30_right.bind (run row30373Orientation.signs 12 0x825342103285a19440918250915070858093918091309210)) = box30373_10_gram34_run0 := by decide +kernel

private theorem box30373_10_gram34_run : box30373_10_gram30_right.bind (run row30373Orientation.signs 12 0x825342103285a19440918250915070858093918091309210) = box30373_10_gram34_run0 :=
  box30373_10_gram34_run0_eq

private def box30373_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram34_run0 0 0 0 5 (114212246176118) false).map Grid.toRows)
private def box30373_10_gram34_left : Option (Grid 12) := box30373_10_gram34_leftRows.map Grid.ofRows
private theorem box30373_10_gram34_left_eq : splitChild? row30373Orientation.signs box30373_10_gram34_run0 0 0 0 5 (114212246176118) false = box30373_10_gram34_left := by decide +kernel

private def box30373_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram34_run0 0 0 0 5 (114212246176118) true).map Grid.toRows)
private def box30373_10_gram34_right : Option (Grid 12) := box30373_10_gram34_rightRows.map Grid.ofRows
private theorem box30373_10_gram34_right_eq : splitChild? row30373Orientation.signs box30373_10_gram34_run0 0 0 0 5 (114212246176118) true = box30373_10_gram34_right := by decide +kernel

private def box30373_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram34_left.bind (run row30373Orientation.signs 32 0xb2a6a2434392a372a342ba80321092b742a7b297b097a2b674924392a0814231ba80b780815031509210b297b0977285a1948093a98397839853825370534392a0814251549031909250325091508150215095309510))).map Grid.toRows)
private def box30373_10_gram35_run0 : Option (Grid 12) := box30373_10_gram35_run0Rows.map Grid.ofRows
private theorem box30373_10_gram35_run0_eq : (box30373_10_gram34_left.bind (run row30373Orientation.signs 32 0xb2a6a2434392a372a342ba80321092b742a7b297b097a2b674924392a0814231ba80b780815031509210b297b0977285a1948093a98397839853825370534392a0814251549031909250325091508150215095309510)) = box30373_10_gram35_run0 := by decide +kernel

private def box30373_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram35_run0.bind (run row30373Orientation.signs 11 0xb2a6a2434392a372a342ba80321092b742a7b297b097))).map Grid.toRows)
private def box30373_10_gram35_run32 : Option (Grid 12) := box30373_10_gram35_run32Rows.map Grid.ofRows
private theorem box30373_10_gram35_run32_eq : (box30373_10_gram35_run0.bind (run row30373Orientation.signs 11 0xb2a6a2434392a372a342ba80321092b742a7b297b097)) = box30373_10_gram35_run32 := by decide +kernel

private theorem box30373_10_gram35_run : box30373_10_gram34_left.bind (run row30373Orientation.signs 43 0xb2a6a2434392a372a342ba80321092b742a7b297b097a2b674924392a0814231ba80b780815031509210b297b0977285a1948093a98397839853825370534392a0814251549031909250325091508150215095309510) = box30373_10_gram35_run32 :=
  run_from_eq row30373Orientation.signs 32 11 0xb2a6a2434392a372a342ba80321092b742a7b297b097a2b674924392a0814231ba80b780815031509210b297b0977285a1948093a98397839853825370534392a0814251549031909250325091508150215095309510 box30373_10_gram35_run0_eq (box30373_10_gram35_run32_eq)

def box30373_10_gram35 : Tree 12 := .close 43 0xb2a6a2434392a372a342ba80321092b742a7b297b097a2b674924392a0814231ba80b780815031509210b297b0977285a1948093a98397839853825370534392a0814251549031909250325091508150215095309510
private theorem box30373_10_gram35_checked : box30373_10_gram35.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram35_run (by decide +kernel)

private def box30373_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram34_right.bind (run row30373Orientation.signs 32 0xb2a6a294a972ba7092b742a7b297b097a2b672857492b072a072a0814231ba80b7803150821092b7b297b097a2b67285a19482534392b072a08142314390ba80b7803180a9703250815092108210b297b09772853285a1949783985380537053a081825091508150315021509530))).map Grid.toRows)
private def box30373_10_gram36_run0 : Option (Grid 12) := box30373_10_gram36_run0Rows.map Grid.ofRows
private theorem box30373_10_gram36_run0_eq : (box30373_10_gram34_right.bind (run row30373Orientation.signs 32 0xb2a6a294a972ba7092b742a7b297b097a2b672857492b072a072a0814231ba80b7803150821092b7b297b097a2b67285a19482534392b072a08142314390ba80b7803180a9703250815092108210b297b09772853285a1949783985380537053a081825091508150315021509530)) = box30373_10_gram36_run0 := by decide +kernel

private def box30373_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram36_run0.bind (run row30373Orientation.signs 23 0xb2a6a294a972ba7092b742a7b297b097a2b672857492b072a072a0814231ba80b7803150821092b7b297b097a2b6))).map Grid.toRows)
private def box30373_10_gram36_run32 : Option (Grid 12) := box30373_10_gram36_run32Rows.map Grid.ofRows
private theorem box30373_10_gram36_run32_eq : (box30373_10_gram36_run0.bind (run row30373Orientation.signs 23 0xb2a6a294a972ba7092b742a7b297b097a2b672857492b072a072a0814231ba80b7803150821092b7b297b097a2b6)) = box30373_10_gram36_run32 := by decide +kernel

private theorem box30373_10_gram36_run : box30373_10_gram34_right.bind (run row30373Orientation.signs 55 0xb2a6a294a972ba7092b742a7b297b097a2b672857492b072a072a0814231ba80b7803150821092b7b297b097a2b67285a19482534392b072a08142314390ba80b7803180a9703250815092108210b297b09772853285a1949783985380537053a081825091508150315021509530) = box30373_10_gram36_run32 :=
  run_from_eq row30373Orientation.signs 32 23 0xb2a6a294a972ba7092b742a7b297b097a2b672857492b072a072a0814231ba80b7803150821092b7b297b097a2b67285a19482534392b072a08142314390ba80b7803180a9703250815092108210b297b09772853285a1949783985380537053a081825091508150315021509530 box30373_10_gram36_run0_eq (box30373_10_gram36_run32_eq)

def box30373_10_gram36 : Tree 12 := .close 55 0xb2a6a294a972ba7092b742a7b297b097a2b672857492b072a072a0814231ba80b7803150821092b7b297b097a2b67285a19482534392b072a08142314390ba80b7803180a9703250815092108210b297b09772853285a1949783985380537053a081825091508150315021509530
private theorem box30373_10_gram36_checked : box30373_10_gram36.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram36_run (by decide +kernel)

def box30373_10_gram34 : Tree 12 := .split 12 0x825342103285a19440918250915070858093918091309210 0 5 (114212246176118) box30373_10_gram35 box30373_10_gram36
private theorem box30373_10_gram34_checked : box30373_10_gram34.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram34_run box30373_10_gram34_left_eq box30373_10_gram34_right_eq box30373_10_gram35_checked box30373_10_gram36_checked

def box30373_10_gram30 : Tree 12 := .split 9 0xb152b2977285318081509210821080532150 0 9 (145737903259607) box30373_10_gram31 box30373_10_gram34
private theorem box30373_10_gram30_checked : box30373_10_gram30.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram30_run box30373_10_gram30_left_eq box30373_10_gram30_right_eq box30373_10_gram31_checked box30373_10_gram34_checked

private def box30373_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram29_right.bind (run row30373Orientation.signs 32 0xb2a6a281a180ba70a8708210b29772858175a194a972b072a072a081b780718092708270915021507120821092b7b297b097a2b6728581757093509397839853b072ba80b780b072a072a08171809270827072858175a19471808250915081502150953071208210b297b097a276769580937093509397839853905370539152925021509530))).map Grid.toRows)
private def box30373_10_gram37_run0 : Option (Grid 12) := box30373_10_gram37_run0Rows.map Grid.ofRows
private theorem box30373_10_gram37_run0_eq : (box30373_10_gram29_right.bind (run row30373Orientation.signs 32 0xb2a6a281a180ba70a8708210b29772858175a194a972b072a072a081b780718092708270915021507120821092b7b297b097a2b6728581757093509397839853b072ba80b780b072a072a08171809270827072858175a19471808250915081502150953071208210b297b097a276769580937093509397839853905370539152925021509530)) = box30373_10_gram37_run0 := by decide +kernel

private def box30373_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram37_run0.bind (run row30373Orientation.signs 32 0xb2a6a281a180ba70a8708210b29772858175a194a972b072a072a081b780718092708270915021507120821092b7b297b097a2b6728581757093509397839853b072ba80b780))).map Grid.toRows)
private def box30373_10_gram37_run32 : Option (Grid 12) := box30373_10_gram37_run32Rows.map Grid.ofRows
private theorem box30373_10_gram37_run32_eq : (box30373_10_gram37_run0.bind (run row30373Orientation.signs 32 0xb2a6a281a180ba70a8708210b29772858175a194a972b072a072a081b780718092708270915021507120821092b7b297b097a2b6728581757093509397839853b072ba80b780)) = box30373_10_gram37_run32 := by decide +kernel

private def box30373_10_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram37_run32.bind (run row30373Orientation.signs 3 0xb2a6a281a180))).map Grid.toRows)
private def box30373_10_gram37_run64 : Option (Grid 12) := box30373_10_gram37_run64Rows.map Grid.ofRows
private theorem box30373_10_gram37_run64_eq : (box30373_10_gram37_run32.bind (run row30373Orientation.signs 3 0xb2a6a281a180)) = box30373_10_gram37_run64 := by decide +kernel

private theorem box30373_10_gram37_run : box30373_10_gram29_right.bind (run row30373Orientation.signs 67 0xb2a6a281a180ba70a8708210b29772858175a194a972b072a072a081b780718092708270915021507120821092b7b297b097a2b6728581757093509397839853b072ba80b780b072a072a08171809270827072858175a19471808250915081502150953071208210b297b097a276769580937093509397839853905370539152925021509530) = box30373_10_gram37_run64 :=
  run_from_eq row30373Orientation.signs 32 35 0xb2a6a281a180ba70a8708210b29772858175a194a972b072a072a081b780718092708270915021507120821092b7b297b097a2b6728581757093509397839853b072ba80b780b072a072a08171809270827072858175a19471808250915081502150953071208210b297b097a276769580937093509397839853905370539152925021509530 box30373_10_gram37_run0_eq (run_from_eq row30373Orientation.signs 32 3 0xb2a6a281a180ba70a8708210b29772858175a194a972b072a072a081b780718092708270915021507120821092b7b297b097a2b6728581757093509397839853b072ba80b780 box30373_10_gram37_run32_eq (box30373_10_gram37_run64_eq))

def box30373_10_gram37 : Tree 12 := .close 67 0xb2a6a281a180ba70a8708210b29772858175a194a972b072a072a081b780718092708270915021507120821092b7b297b097a2b6728581757093509397839853b072ba80b780b072a072a08171809270827072858175a19471808250915081502150953071208210b297b097a276769580937093509397839853905370539152925021509530
private theorem box30373_10_gram37_checked : box30373_10_gram37.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram37_run (by decide +kernel)

def box30373_10_gram29 : Tree 12 := .split 10 0x80935093953092b7b59750939583987092709230 0 5 (124996247278844) box30373_10_gram30 box30373_10_gram37
theorem box30373_10_gram29_checked : box30373_10_gram29.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram29_run box30373_10_gram29_left_eq box30373_10_gram29_right_eq box30373_10_gram30_checked box30373_10_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
