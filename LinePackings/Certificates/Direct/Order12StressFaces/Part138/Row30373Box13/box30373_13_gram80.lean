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
private def box30373_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram79_left.bind (run row30373Orientation.signs 21 0x4093b780b097b172a0814390b78071809210b297b197b097a19480939783985391509510915295109210))).map Grid.toRows)
private def box30373_13_gram80_run0 : Option (Grid 12) := box30373_13_gram80_run0Rows.map Grid.ofRows
private theorem box30373_13_gram80_run0_eq : (box30373_13_gram79_left.bind (run row30373Orientation.signs 21 0x4093b780b097b172a0814390b78071809210b297b197b097a19480939783985391509510915295109210)) = box30373_13_gram80_run0 := by decide +kernel

private theorem box30373_13_gram80_run : box30373_13_gram79_left.bind (run row30373Orientation.signs 21 0x4093b780b097b172a0814390b78071809210b297b197b097a19480939783985391509510915295109210) = box30373_13_gram80_run0 :=
  box30373_13_gram80_run0_eq

private def box30373_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram80_run0 0 0 0 5 (126886712420066) false).map Grid.toRows)
private def box30373_13_gram80_left : Option (Grid 12) := box30373_13_gram80_leftRows.map Grid.ofRows
private theorem box30373_13_gram80_left_eq : splitChild? row30373Orientation.signs box30373_13_gram80_run0 0 0 0 5 (126886712420066) false = box30373_13_gram80_left := by decide +kernel

private def box30373_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram80_run0 0 0 0 5 (126886712420066) true).map Grid.toRows)
private def box30373_13_gram80_right : Option (Grid 12) := box30373_13_gram80_rightRows.map Grid.ofRows
private theorem box30373_13_gram80_right_eq : splitChild? row30373Orientation.signs box30373_13_gram80_run0 0 0 0 5 (126886712420066) true = box30373_13_gram80_right := by decide +kernel

private def box30373_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram80_left.bind (run row30373Orientation.signs 5 0xa9724390325021504210))).map Grid.toRows)
private def box30373_13_gram81_run0 : Option (Grid 12) := box30373_13_gram81_run0Rows.map Grid.ofRows
private theorem box30373_13_gram81_run0_eq : (box30373_13_gram80_left.bind (run row30373Orientation.signs 5 0xa9724390325021504210)) = box30373_13_gram81_run0 := by decide +kernel

private theorem box30373_13_gram81_run : box30373_13_gram80_left.bind (run row30373Orientation.signs 5 0xa9724390325021504210) = box30373_13_gram81_run0 :=
  box30373_13_gram81_run0_eq

private def box30373_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram81_run0 0 0 0 9 (193843864985225) false).map Grid.toRows)
private def box30373_13_gram81_left : Option (Grid 12) := box30373_13_gram81_leftRows.map Grid.ofRows
private theorem box30373_13_gram81_left_eq : splitChild? row30373Orientation.signs box30373_13_gram81_run0 0 0 0 9 (193843864985225) false = box30373_13_gram81_left := by decide +kernel

private def box30373_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram81_run0 0 0 0 9 (193843864985225) true).map Grid.toRows)
private def box30373_13_gram81_right : Option (Grid 12) := box30373_13_gram81_rightRows.map Grid.ofRows
private theorem box30373_13_gram81_right_eq : splitChild? row30373Orientation.signs box30373_13_gram81_run0 0 0 0 9 (193843864985225) true = box30373_13_gram81_right := by decide +kernel

private def box30373_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram81_left.bind (run row30373Orientation.signs 32 0xb0974392a0924231b780b097a2b6ba80b780ba70b297b097a081b78054108210b398b097a097a194809340939783985381534392409142313190915095109210))).map Grid.toRows)
private def box30373_13_gram82_run0 : Option (Grid 12) := box30373_13_gram82_run0Rows.map Grid.ofRows
private theorem box30373_13_gram82_run0_eq : (box30373_13_gram81_left.bind (run row30373Orientation.signs 32 0xb0974392a0924231b780b097a2b6ba80b780ba70b297b097a081b78054108210b398b097a097a194809340939783985381534392409142313190915095109210)) = box30373_13_gram82_run0 := by decide +kernel

private theorem box30373_13_gram82_run : box30373_13_gram81_left.bind (run row30373Orientation.signs 32 0xb0974392a0924231b780b097a2b6ba80b780ba70b297b097a081b78054108210b398b097a097a194809340939783985381534392409142313190915095109210) = box30373_13_gram82_run0 :=
  box30373_13_gram82_run0_eq

private def box30373_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram82_run0 0 0 0 5 (122879933314405) false).map Grid.toRows)
private def box30373_13_gram82_left : Option (Grid 12) := box30373_13_gram82_leftRows.map Grid.ofRows
private theorem box30373_13_gram82_left_eq : splitChild? row30373Orientation.signs box30373_13_gram82_run0 0 0 0 5 (122879933314405) false = box30373_13_gram82_left := by decide +kernel

private def box30373_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram82_run0 0 0 0 5 (122879933314405) true).map Grid.toRows)
private def box30373_13_gram82_right : Option (Grid 12) := box30373_13_gram82_rightRows.map Grid.ofRows
private theorem box30373_13_gram82_right_eq : splitChild? row30373Orientation.signs box30373_13_gram82_run0 0 0 0 5 (122879933314405) true = box30373_13_gram82_right := by decide +kernel

private def box30373_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram82_left.bind (run row30373Orientation.signs 32 0xa97497a274a27492a972a942423142a7a2b6728543924231ba70821074b9b0974392b472a072a0814231b780825081509210b297b097a2b67285a19480939783985374534392a942543142313190ba80ba7082503250915021509510))).map Grid.toRows)
private def box30373_13_gram83_run0 : Option (Grid 12) := box30373_13_gram83_run0Rows.map Grid.ofRows
private theorem box30373_13_gram83_run0_eq : (box30373_13_gram82_left.bind (run row30373Orientation.signs 32 0xa97497a274a27492a972a942423142a7a2b6728543924231ba70821074b9b0974392b472a072a0814231b780825081509210b297b097a2b67285a19480939783985374534392a942543142313190ba80ba7082503250915021509510)) = box30373_13_gram83_run0 := by decide +kernel

private def box30373_13_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram83_run0.bind (run row30373Orientation.signs 14 0xa97497a274a27492a972a942423142a7a2b6728543924231ba708210))).map Grid.toRows)
private def box30373_13_gram83_run32 : Option (Grid 12) := box30373_13_gram83_run32Rows.map Grid.ofRows
private theorem box30373_13_gram83_run32_eq : (box30373_13_gram83_run0.bind (run row30373Orientation.signs 14 0xa97497a274a27492a972a942423142a7a2b6728543924231ba708210)) = box30373_13_gram83_run32 := by decide +kernel

private theorem box30373_13_gram83_run : box30373_13_gram82_left.bind (run row30373Orientation.signs 46 0xa97497a274a27492a972a942423142a7a2b6728543924231ba70821074b9b0974392b472a072a0814231b780825081509210b297b097a2b67285a19480939783985374534392a942543142313190ba80ba7082503250915021509510) = box30373_13_gram83_run32 :=
  run_from_eq row30373Orientation.signs 32 14 0xa97497a274a27492a972a942423142a7a2b6728543924231ba70821074b9b0974392b472a072a0814231b780825081509210b297b097a2b67285a19480939783985374534392a942543142313190ba80ba7082503250915021509510 box30373_13_gram83_run0_eq (box30373_13_gram83_run32_eq)

def box30373_13_gram83 : Tree 12 := .close 46 0xa97497a274a27492a972a942423142a7a2b6728543924231ba70821074b9b0974392b472a072a0814231b780825081509210b297b097a2b67285a19480939783985374534392a942543142313190ba80ba7082503250915021509510
private theorem box30373_13_gram83_checked : box30373_13_gram83.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram83_run (by decide +kernel)

private def box30373_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram82_right.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a6a27474a24231ba7074b9b097a2b672854392a0724231ba80b780b480ba7031209210821084b9b297b097a097a2b6728580934093978398538453705384a2849243924091a081b43154314231ba80b1808250325091508150315021509510))).map Grid.toRows)
private def box30373_13_gram84_run0 : Option (Grid 12) := box30373_13_gram84_run0Rows.map Grid.ofRows
private theorem box30373_13_gram84_run0_eq : (box30373_13_gram82_right.bind (run row30373Orientation.signs 32 0x42a7a2b6b2a6a27474a24231ba7074b9b097a2b672854392a0724231ba80b780b480ba7031209210821084b9b297b097a097a2b6728580934093978398538453705384a2849243924091a081b43154314231ba80b1808250325091508150315021509510)) = box30373_13_gram84_run0 := by decide +kernel

private def box30373_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram84_run0.bind (run row30373Orientation.signs 18 0x42a7a2b6b2a6a27474a24231ba7074b9b097a2b672854392a0724231ba80b780b480ba70))).map Grid.toRows)
private def box30373_13_gram84_run32 : Option (Grid 12) := box30373_13_gram84_run32Rows.map Grid.ofRows
private theorem box30373_13_gram84_run32_eq : (box30373_13_gram84_run0.bind (run row30373Orientation.signs 18 0x42a7a2b6b2a6a27474a24231ba7074b9b097a2b672854392a0724231ba80b780b480ba70)) = box30373_13_gram84_run32 := by decide +kernel

private theorem box30373_13_gram84_run : box30373_13_gram82_right.bind (run row30373Orientation.signs 50 0x42a7a2b6b2a6a27474a24231ba7074b9b097a2b672854392a0724231ba80b780b480ba7031209210821084b9b297b097a097a2b6728580934093978398538453705384a2849243924091a081b43154314231ba80b1808250325091508150315021509510) = box30373_13_gram84_run32 :=
  run_from_eq row30373Orientation.signs 32 18 0x42a7a2b6b2a6a27474a24231ba7074b9b097a2b672854392a0724231ba80b780b480ba7031209210821084b9b297b097a097a2b6728580934093978398538453705384a2849243924091a081b43154314231ba80b1808250325091508150315021509510 box30373_13_gram84_run0_eq (box30373_13_gram84_run32_eq)

def box30373_13_gram84 : Tree 12 := .close 50 0x42a7a2b6b2a6a27474a24231ba7074b9b097a2b672854392a0724231ba80b780b480ba7031209210821084b9b297b097a097a2b6728580934093978398538453705384a2849243924091a081b43154314231ba80b1808250325091508150315021509510
private theorem box30373_13_gram84_checked : box30373_13_gram84.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram84_run (by decide +kernel)

def box30373_13_gram82 : Tree 12 := .split 32 0xb0974392a0924231b780b097a2b6ba80b780ba70b297b097a081b78054108210b398b097a097a194809340939783985381534392409142313190915095109210 0 5 (122879933314405) box30373_13_gram83 box30373_13_gram84
private theorem box30373_13_gram82_checked : box30373_13_gram82.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram81_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram82_run box30373_13_gram82_left_eq box30373_13_gram82_right_eq box30373_13_gram83_checked box30373_13_gram84_checked

private def box30373_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram81_right.bind (run row30373Orientation.signs 30 0x84757453439254314231b780b097439242314392a972a0814231b7805410b297b0977295a19480934093978398534392409142313190915095109210))).map Grid.toRows)
private def box30373_13_gram85_run0 : Option (Grid 12) := box30373_13_gram85_run0Rows.map Grid.ofRows
private theorem box30373_13_gram85_run0_eq : (box30373_13_gram81_right.bind (run row30373Orientation.signs 30 0x84757453439254314231b780b097439242314392a972a0814231b7805410b297b0977295a19480934093978398534392409142313190915095109210)) = box30373_13_gram85_run0 := by decide +kernel

private theorem box30373_13_gram85_run : box30373_13_gram81_right.bind (run row30373Orientation.signs 30 0x84757453439254314231b780b097439242314392a972a0814231b7805410b297b0977295a19480934093978398534392409142313190915095109210) = box30373_13_gram85_run0 :=
  box30373_13_gram85_run0_eq

private def box30373_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram85_run0 0 0 0 5 (122879933314405) false).map Grid.toRows)
private def box30373_13_gram85_left : Option (Grid 12) := box30373_13_gram85_leftRows.map Grid.ofRows
private theorem box30373_13_gram85_left_eq : splitChild? row30373Orientation.signs box30373_13_gram85_run0 0 0 0 5 (122879933314405) false = box30373_13_gram85_left := by decide +kernel

private def box30373_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram85_run0 0 0 0 5 (122879933314405) true).map Grid.toRows)
private def box30373_13_gram85_right : Option (Grid 12) := box30373_13_gram85_rightRows.map Grid.ofRows
private theorem box30373_13_gram85_right_eq : splitChild? row30373Orientation.signs box30373_13_gram85_run0 0 0 0 5 (122879933314405) true = box30373_13_gram85_right := by decide +kernel

private def box30373_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram85_left.bind (run row30373Orientation.signs 32 0x421042a74097a2b6b2a6a274409397a274a274924392a94240814231ba7042a7b297a297a2b672854392a072a942a0814231b780ba70821074b942a7b297b097a2b6817571534392a0724231ba80b780b480ba7071203120321084b974b9b297b097a2b672854392a0814231ba80b780b480ba7082508150b2109210821084b9b297b097a09772954095a194809340939783985384534392b472a08154314231b180325091508150315021509510))).map Grid.toRows)
private def box30373_13_gram86_run0 : Option (Grid 12) := box30373_13_gram86_run0Rows.map Grid.ofRows
private theorem box30373_13_gram86_run0_eq : (box30373_13_gram85_left.bind (run row30373Orientation.signs 32 0x421042a74097a2b6b2a6a274409397a274a274924392a94240814231ba7042a7b297a297a2b672854392a072a942a0814231b780ba70821074b942a7b297b097a2b6817571534392a0724231ba80b780b480ba7071203120321084b974b9b297b097a2b672854392a0814231ba80b780b480ba7082508150b2109210821084b9b297b097a09772954095a194809340939783985384534392b472a08154314231b180325091508150315021509510)) = box30373_13_gram86_run0 := by decide +kernel

private def box30373_13_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram86_run0.bind (run row30373Orientation.signs 32 0x421042a74097a2b6b2a6a274409397a274a274924392a94240814231ba7042a7b297a297a2b672854392a072a942a0814231b780ba70821074b942a7b297b097a2b6817571534392a0724231ba80b780b480ba7071203120321084b974b9b297b097a2b672854392a0814231ba80))).map Grid.toRows)
private def box30373_13_gram86_run32 : Option (Grid 12) := box30373_13_gram86_run32Rows.map Grid.ofRows
private theorem box30373_13_gram86_run32_eq : (box30373_13_gram86_run0.bind (run row30373Orientation.signs 32 0x421042a74097a2b6b2a6a274409397a274a274924392a94240814231ba7042a7b297a297a2b672854392a072a942a0814231b780ba70821074b942a7b297b097a2b6817571534392a0724231ba80b780b480ba7071203120321084b974b9b297b097a2b672854392a0814231ba80)) = box30373_13_gram86_run32 := by decide +kernel

private def box30373_13_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram86_run32.bind (run row30373Orientation.signs 23 0x421042a74097a2b6b2a6a274409397a274a274924392a94240814231ba7042a7b297a297a2b672854392a072a942))).map Grid.toRows)
private def box30373_13_gram86_run64 : Option (Grid 12) := box30373_13_gram86_run64Rows.map Grid.ofRows
private theorem box30373_13_gram86_run64_eq : (box30373_13_gram86_run32.bind (run row30373Orientation.signs 23 0x421042a74097a2b6b2a6a274409397a274a274924392a94240814231ba7042a7b297a297a2b672854392a072a942)) = box30373_13_gram86_run64 := by decide +kernel

private theorem box30373_13_gram86_run : box30373_13_gram85_left.bind (run row30373Orientation.signs 87 0x421042a74097a2b6b2a6a274409397a274a274924392a94240814231ba7042a7b297a297a2b672854392a072a942a0814231b780ba70821074b942a7b297b097a2b6817571534392a0724231ba80b780b480ba7071203120321084b974b9b297b097a2b672854392a0814231ba80b780b480ba7082508150b2109210821084b9b297b097a09772954095a194809340939783985384534392b472a08154314231b180325091508150315021509510) = box30373_13_gram86_run64 :=
  run_from_eq row30373Orientation.signs 32 55 0x421042a74097a2b6b2a6a274409397a274a274924392a94240814231ba7042a7b297a297a2b672854392a072a942a0814231b780ba70821074b942a7b297b097a2b6817571534392a0724231ba80b780b480ba7071203120321084b974b9b297b097a2b672854392a0814231ba80b780b480ba7082508150b2109210821084b9b297b097a09772954095a194809340939783985384534392b472a08154314231b180325091508150315021509510 box30373_13_gram86_run0_eq (run_from_eq row30373Orientation.signs 32 23 0x421042a74097a2b6b2a6a274409397a274a274924392a94240814231ba7042a7b297a297a2b672854392a072a942a0814231b780ba70821074b942a7b297b097a2b6817571534392a0724231ba80b780b480ba7071203120321084b974b9b297b097a2b672854392a0814231ba80 box30373_13_gram86_run32_eq (box30373_13_gram86_run64_eq))

def box30373_13_gram86 : Tree 12 := .close 87 0x421042a74097a2b6b2a6a274409397a274a274924392a94240814231ba7042a7b297a297a2b672854392a072a942a0814231b780ba70821074b942a7b297b097a2b6817571534392a0724231ba80b780b480ba7071203120321084b974b9b297b097a2b672854392a0814231ba80b780b480ba7082508150b2109210821084b9b297b097a09772954095a194809340939783985384534392b472a08154314231b180325091508150315021509510
private theorem box30373_13_gram86_checked : box30373_13_gram86.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram85_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram86_run (by decide +kernel)

private def box30373_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram85_right.bind (run row30373Orientation.signs 32 0x742142a7a2b6b2a6a27474a24231ba7074b9b297b097a2b67285825371534392a0814231b780b480ba707120312092108210321084b9b297b097a09772954095a19480939783985384538153805370534392b472423132509150315021509510))).map Grid.toRows)
private def box30373_13_gram87_run0 : Option (Grid 12) := box30373_13_gram87_run0Rows.map Grid.ofRows
private theorem box30373_13_gram87_run0_eq : (box30373_13_gram85_right.bind (run row30373Orientation.signs 32 0x742142a7a2b6b2a6a27474a24231ba7074b9b297b097a2b67285825371534392a0814231b780b480ba707120312092108210321084b9b297b097a09772954095a19480939783985384538153805370534392b472423132509150315021509510)) = box30373_13_gram87_run0 := by decide +kernel

private def box30373_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram87_run0.bind (run row30373Orientation.signs 16 0x742142a7a2b6b2a6a27474a24231ba7074b9b297b097a2b67285825371534392))).map Grid.toRows)
private def box30373_13_gram87_run32 : Option (Grid 12) := box30373_13_gram87_run32Rows.map Grid.ofRows
private theorem box30373_13_gram87_run32_eq : (box30373_13_gram87_run0.bind (run row30373Orientation.signs 16 0x742142a7a2b6b2a6a27474a24231ba7074b9b297b097a2b67285825371534392)) = box30373_13_gram87_run32 := by decide +kernel

private theorem box30373_13_gram87_run : box30373_13_gram85_right.bind (run row30373Orientation.signs 48 0x742142a7a2b6b2a6a27474a24231ba7074b9b297b097a2b67285825371534392a0814231b780b480ba707120312092108210321084b9b297b097a09772954095a19480939783985384538153805370534392b472423132509150315021509510) = box30373_13_gram87_run32 :=
  run_from_eq row30373Orientation.signs 32 16 0x742142a7a2b6b2a6a27474a24231ba7074b9b297b097a2b67285825371534392a0814231b780b480ba707120312092108210321084b9b297b097a09772954095a19480939783985384538153805370534392b472423132509150315021509510 box30373_13_gram87_run0_eq (box30373_13_gram87_run32_eq)

def box30373_13_gram87 : Tree 12 := .close 48 0x742142a7a2b6b2a6a27474a24231ba7074b9b297b097a2b67285825371534392a0814231b780b480ba707120312092108210321084b9b297b097a09772954095a19480939783985384538153805370534392b472423132509150315021509510
private theorem box30373_13_gram87_checked : box30373_13_gram87.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram87_run (by decide +kernel)

def box30373_13_gram85 : Tree 12 := .split 30 0x84757453439254314231b780b097439242314392a972a0814231b7805410b297b0977295a19480934093978398534392409142313190915095109210 0 5 (122879933314405) box30373_13_gram86 box30373_13_gram87
private theorem box30373_13_gram85_checked : box30373_13_gram85.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram81_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram85_run box30373_13_gram85_left_eq box30373_13_gram85_right_eq box30373_13_gram86_checked box30373_13_gram87_checked

def box30373_13_gram81 : Tree 12 := .split 5 0xa9724390325021504210 0 9 (193843864985225) box30373_13_gram82 box30373_13_gram85
private theorem box30373_13_gram81_checked : box30373_13_gram81.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram80_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram81_run box30373_13_gram81_left_eq box30373_13_gram81_right_eq box30373_13_gram82_checked box30373_13_gram85_checked

private def box30373_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram80_right.bind (run row30373Orientation.signs 32 0x74a2423174b942a7a2b6728574924392b4314231b780b180ba70b27092108210b398b397b097a09772858175978398538253715380537053439242314390325091503150215095304210))).map Grid.toRows)
private def box30373_13_gram88_run0 : Option (Grid 12) := box30373_13_gram88_run0Rows.map Grid.ofRows
private theorem box30373_13_gram88_run0_eq : (box30373_13_gram80_right.bind (run row30373Orientation.signs 32 0x74a2423174b942a7a2b6728574924392b4314231b780b180ba70b27092108210b398b397b097a09772858175978398538253715380537053439242314390325091503150215095304210)) = box30373_13_gram88_run0 := by decide +kernel

private def box30373_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram88_run0.bind (run row30373Orientation.signs 5 0x74a2423174b942a7a2b6))).map Grid.toRows)
private def box30373_13_gram88_run32 : Option (Grid 12) := box30373_13_gram88_run32Rows.map Grid.ofRows
private theorem box30373_13_gram88_run32_eq : (box30373_13_gram88_run0.bind (run row30373Orientation.signs 5 0x74a2423174b942a7a2b6)) = box30373_13_gram88_run32 := by decide +kernel

private theorem box30373_13_gram88_run : box30373_13_gram80_right.bind (run row30373Orientation.signs 37 0x74a2423174b942a7a2b6728574924392b4314231b780b180ba70b27092108210b398b397b097a09772858175978398538253715380537053439242314390325091503150215095304210) = box30373_13_gram88_run32 :=
  run_from_eq row30373Orientation.signs 32 5 0x74a2423174b942a7a2b6728574924392b4314231b780b180ba70b27092108210b398b397b097a09772858175978398538253715380537053439242314390325091503150215095304210 box30373_13_gram88_run0_eq (box30373_13_gram88_run32_eq)

def box30373_13_gram88 : Tree 12 := .close 37 0x74a2423174b942a7a2b6728574924392b4314231b780b180ba70b27092108210b398b397b097a09772858175978398538253715380537053439242314390325091503150215095304210
private theorem box30373_13_gram88_checked : box30373_13_gram88.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram88_run (by decide +kernel)

def box30373_13_gram80 : Tree 12 := .split 21 0x4093b780b097b172a0814390b78071809210b297b197b097a19480939783985391509510915295109210 0 5 (126886712420066) box30373_13_gram81 box30373_13_gram88
theorem box30373_13_gram80_checked : box30373_13_gram80.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram80_run box30373_13_gram80_left_eq box30373_13_gram80_right_eq box30373_13_gram81_checked box30373_13_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
