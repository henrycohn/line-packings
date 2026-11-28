module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.Bounds

/-! # Gram checks for row 30373 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram63_left.bind (run row30373Orientation.signs 4 0x8093958398709210))).map Grid.toRows)
private def box30373_14_gram64_run0 : Option (Grid 12) := box30373_14_gram64_run0Rows.map Grid.ofRows
private theorem box30373_14_gram64_run0_eq : (box30373_14_gram63_left.bind (run row30373Orientation.signs 4 0x8093958398709210)) = box30373_14_gram64_run0 := by decide +kernel

private theorem box30373_14_gram64_run : box30373_14_gram63_left.bind (run row30373Orientation.signs 4 0x8093958398709210) = box30373_14_gram64_run0 :=
  box30373_14_gram64_run0_eq

private def box30373_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram64_run0 0 0 0 5 (118253603185251) false).map Grid.toRows)
private def box30373_14_gram64_left : Option (Grid 12) := box30373_14_gram64_leftRows.map Grid.ofRows
private theorem box30373_14_gram64_left_eq : splitChild? row30373Orientation.signs box30373_14_gram64_run0 0 0 0 5 (118253603185251) false = box30373_14_gram64_left := by decide +kernel

private def box30373_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram64_run0 0 0 0 5 (118253603185251) true).map Grid.toRows)
private def box30373_14_gram64_right : Option (Grid 12) := box30373_14_gram64_rightRows.map Grid.ofRows
private theorem box30373_14_gram64_right_eq : splitChild? row30373Orientation.signs box30373_14_gram64_run0 0 0 0 5 (118253603185251) true = box30373_14_gram64_right := by decide +kernel

private def box30373_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram64_left.bind (run row30373Orientation.signs 32 0xb780b097a081b780b097a1944392a9729270a2767285825331524231b7803250b0974390b78032704210b09776957285b19497839853705340913180915081509510921082107085805391529250315021509530))).map Grid.toRows)
private def box30373_14_gram65_run0 : Option (Grid 12) := box30373_14_gram65_run0Rows.map Grid.ofRows
private theorem box30373_14_gram65_run0_eq : (box30373_14_gram64_left.bind (run row30373Orientation.signs 32 0xb780b097a081b780b097a1944392a9729270a2767285825331524231b7803250b0974390b78032704210b09776957285b19497839853705340913180915081509510921082107085805391529250315021509530)) = box30373_14_gram65_run0 := by decide +kernel

private def box30373_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram65_run0.bind (run row30373Orientation.signs 10 0xb780b097a081b780b097a1944392a9729270a276))).map Grid.toRows)
private def box30373_14_gram65_run32 : Option (Grid 12) := box30373_14_gram65_run32Rows.map Grid.ofRows
private theorem box30373_14_gram65_run32_eq : (box30373_14_gram65_run0.bind (run row30373Orientation.signs 10 0xb780b097a081b780b097a1944392a9729270a276)) = box30373_14_gram65_run32 := by decide +kernel

private theorem box30373_14_gram65_run : box30373_14_gram64_left.bind (run row30373Orientation.signs 42 0xb780b097a081b780b097a1944392a9729270a2767285825331524231b7803250b0974390b78032704210b09776957285b19497839853705340913180915081509510921082107085805391529250315021509530) = box30373_14_gram65_run32 :=
  run_from_eq row30373Orientation.signs 32 10 0xb780b097a081b780b097a1944392a9729270a2767285825331524231b7803250b0974390b78032704210b09776957285b19497839853705340913180915081509510921082107085805391529250315021509530 box30373_14_gram65_run0_eq (box30373_14_gram65_run32_eq)

private def box30373_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram65_run32 0 0 0 9 (179381679714806) false).map Grid.toRows)
private def box30373_14_gram65_left : Option (Grid 12) := box30373_14_gram65_leftRows.map Grid.ofRows
private theorem box30373_14_gram65_left_eq : splitChild? row30373Orientation.signs box30373_14_gram65_run32 0 0 0 9 (179381679714806) false = box30373_14_gram65_left := by decide +kernel

private def box30373_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram65_run32 0 0 0 9 (179381679714806) true).map Grid.toRows)
private def box30373_14_gram65_right : Option (Grid 12) := box30373_14_gram65_rightRows.map Grid.ofRows
private theorem box30373_14_gram65_right_eq : splitChild? row30373Orientation.signs box30373_14_gram65_run32 0 0 0 9 (179381679714806) true = box30373_14_gram65_right := by decide +kernel

private def box30373_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram65_left.bind (run row30373Orientation.signs 32 0xa97497a274a27492a972a94242a7a2b67492ba80ba7042a7b097a2b6a072a081ba80b780ba7074b9b097a2b6a194a972a072a081b4314231ba80b780b397b097a2b6a1944392a972a072a0814231ba80b780b180b097a2b6a194a972ba80b78092708150b398b297b097a0978093978398533190953095109210))).map Grid.toRows)
private def box30373_14_gram66_run0 : Option (Grid 12) := box30373_14_gram66_run0Rows.map Grid.ofRows
private theorem box30373_14_gram66_run0_eq : (box30373_14_gram65_left.bind (run row30373Orientation.signs 32 0xa97497a274a27492a972a94242a7a2b67492ba80ba7042a7b097a2b6a072a081ba80b780ba7074b9b097a2b6a194a972a072a081b4314231ba80b780b397b097a2b6a1944392a972a072a0814231ba80b780b180b097a2b6a194a972ba80b78092708150b398b297b097a0978093978398533190953095109210)) = box30373_14_gram66_run0 := by decide +kernel

private def box30373_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram66_run0.bind (run row30373Orientation.signs 29 0xa97497a274a27492a972a94242a7a2b67492ba80ba7042a7b097a2b6a072a081ba80b780ba7074b9b097a2b6a194a972a072a081b4314231ba80))).map Grid.toRows)
private def box30373_14_gram66_run32 : Option (Grid 12) := box30373_14_gram66_run32Rows.map Grid.ofRows
private theorem box30373_14_gram66_run32_eq : (box30373_14_gram66_run0.bind (run row30373Orientation.signs 29 0xa97497a274a27492a972a94242a7a2b67492ba80ba7042a7b097a2b6a072a081ba80b780ba7074b9b097a2b6a194a972a072a081b4314231ba80)) = box30373_14_gram66_run32 := by decide +kernel

private theorem box30373_14_gram66_run : box30373_14_gram65_left.bind (run row30373Orientation.signs 61 0xa97497a274a27492a972a94242a7a2b67492ba80ba7042a7b097a2b6a072a081ba80b780ba7074b9b097a2b6a194a972a072a081b4314231ba80b780b397b097a2b6a1944392a972a072a0814231ba80b780b180b097a2b6a194a972ba80b78092708150b398b297b097a0978093978398533190953095109210) = box30373_14_gram66_run32 :=
  run_from_eq row30373Orientation.signs 32 29 0xa97497a274a27492a972a94242a7a2b67492ba80ba7042a7b097a2b6a072a081ba80b780ba7074b9b097a2b6a194a972a072a081b4314231ba80b780b397b097a2b6a1944392a972a072a0814231ba80b780b180b097a2b6a194a972ba80b78092708150b398b297b097a0978093978398533190953095109210 box30373_14_gram66_run0_eq (box30373_14_gram66_run32_eq)

def box30373_14_gram66 : Tree 12 := .close 61 0xa97497a274a27492a972a94242a7a2b67492ba80ba7042a7b097a2b6a072a081ba80b780ba7074b9b097a2b6a194a972a072a081b4314231ba80b780b397b097a2b6a1944392a972a072a0814231ba80b780b180b097a2b6a194a972ba80b78092708150b398b297b097a0978093978398533190953095109210
private theorem box30373_14_gram66_checked : box30373_14_gram66.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram66_run (by decide +kernel)

private def box30373_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram65_right.bind (run row30373Orientation.signs 32 0x927474a2749242a7a2b6ba80ba7074b9b297b097a0848453a07240815431b780b480541084b9b097a2b64392b43184314231ba80b780b180927081508410b398b397b297b097a09784938093409397839853439240914231319092709150953095109210))).map Grid.toRows)
private def box30373_14_gram67_run0 : Option (Grid 12) := box30373_14_gram67_run0Rows.map Grid.ofRows
private theorem box30373_14_gram67_run0_eq : (box30373_14_gram65_right.bind (run row30373Orientation.signs 32 0x927474a2749242a7a2b6ba80ba7074b9b297b097a0848453a07240815431b780b480541084b9b097a2b64392b43184314231ba80b780b180927081508410b398b397b297b097a09784938093409397839853439240914231319092709150953095109210)) = box30373_14_gram67_run0 := by decide +kernel

private def box30373_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram67_run0.bind (run row30373Orientation.signs 18 0x927474a2749242a7a2b6ba80ba7074b9b297b097a0848453a07240815431b780b4805410))).map Grid.toRows)
private def box30373_14_gram67_run32 : Option (Grid 12) := box30373_14_gram67_run32Rows.map Grid.ofRows
private theorem box30373_14_gram67_run32_eq : (box30373_14_gram67_run0.bind (run row30373Orientation.signs 18 0x927474a2749242a7a2b6ba80ba7074b9b297b097a0848453a07240815431b780b4805410)) = box30373_14_gram67_run32 := by decide +kernel

private theorem box30373_14_gram67_run : box30373_14_gram65_right.bind (run row30373Orientation.signs 50 0x927474a2749242a7a2b6ba80ba7074b9b297b097a0848453a07240815431b780b480541084b9b097a2b64392b43184314231ba80b780b180927081508410b398b397b297b097a09784938093409397839853439240914231319092709150953095109210) = box30373_14_gram67_run32 :=
  run_from_eq row30373Orientation.signs 32 18 0x927474a2749242a7a2b6ba80ba7074b9b297b097a0848453a07240815431b780b480541084b9b097a2b64392b43184314231ba80b780b180927081508410b398b397b297b097a09784938093409397839853439240914231319092709150953095109210 box30373_14_gram67_run0_eq (box30373_14_gram67_run32_eq)

def box30373_14_gram67 : Tree 12 := .close 50 0x927474a2749242a7a2b6ba80ba7074b9b297b097a0848453a07240815431b780b480541084b9b097a2b64392b43184314231ba80b780b180927081508410b398b397b297b097a09784938093409397839853439240914231319092709150953095109210
private theorem box30373_14_gram67_checked : box30373_14_gram67.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram67_run (by decide +kernel)

def box30373_14_gram65 : Tree 12 := .split 42 0xb780b097a081b780b097a1944392a9729270a2767285825331524231b7803250b0974390b78032704210b09776957285b19497839853705340913180915081509510921082107085805391529250315021509530 0 9 (179381679714806) box30373_14_gram66 box30373_14_gram67
private theorem box30373_14_gram65_checked : box30373_14_gram65.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram64_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram65_run box30373_14_gram65_left_eq box30373_14_gram65_right_eq box30373_14_gram66_checked box30373_14_gram67_checked

private def box30373_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram64_right.bind (run row30373Orientation.signs 7 0x9172927082707120921070532150))).map Grid.toRows)
private def box30373_14_gram68_run0 : Option (Grid 12) := box30373_14_gram68_run0Rows.map Grid.ofRows
private theorem box30373_14_gram68_run0_eq : (box30373_14_gram64_right.bind (run row30373Orientation.signs 7 0x9172927082707120921070532150)) = box30373_14_gram68_run0 := by decide +kernel

private theorem box30373_14_gram68_run : box30373_14_gram64_right.bind (run row30373Orientation.signs 7 0x9172927082707120921070532150) = box30373_14_gram68_run0 :=
  box30373_14_gram68_run0_eq

private def box30373_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram68_run0 0 0 0 9 (179381679714806) false).map Grid.toRows)
private def box30373_14_gram68_left : Option (Grid 12) := box30373_14_gram68_leftRows.map Grid.ofRows
private theorem box30373_14_gram68_left_eq : splitChild? row30373Orientation.signs box30373_14_gram68_run0 0 0 0 9 (179381679714806) false = box30373_14_gram68_left := by decide +kernel

private def box30373_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram68_run0 0 0 0 9 (179381679714806) true).map Grid.toRows)
private def box30373_14_gram68_right : Option (Grid 12) := box30373_14_gram68_rightRows.map Grid.ofRows
private theorem box30373_14_gram68_right_eq : splitChild? row30373Orientation.signs box30373_14_gram68_run0 0 0 0 9 (179381679714806) true = box30373_14_gram68_right := by decide +kernel

private def box30373_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram68_left.bind (run row30373Orientation.signs 24 0xa2b64390ba80b297b097b780b097a972a081b780921082104210b097a097a276a1948093709397839853409191509530))).map Grid.toRows)
private def box30373_14_gram69_run0 : Option (Grid 12) := box30373_14_gram69_run0Rows.map Grid.ofRows
private theorem box30373_14_gram69_run0_eq : (box30373_14_gram68_left.bind (run row30373Orientation.signs 24 0xa2b64390ba80b297b097b780b097a972a081b780921082104210b097a097a276a1948093709397839853409191509530)) = box30373_14_gram69_run0 := by decide +kernel

private theorem box30373_14_gram69_run : box30373_14_gram68_left.bind (run row30373Orientation.signs 24 0xa2b64390ba80b297b097b780b097a972a081b780921082104210b097a097a276a1948093709397839853409191509530) = box30373_14_gram69_run0 :=
  box30373_14_gram69_run0_eq

private def box30373_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram69_run0 0 0 0 5 (126057493010595) false).map Grid.toRows)
private def box30373_14_gram69_left : Option (Grid 12) := box30373_14_gram69_leftRows.map Grid.ofRows
private theorem box30373_14_gram69_left_eq : splitChild? row30373Orientation.signs box30373_14_gram69_run0 0 0 0 5 (126057493010595) false = box30373_14_gram69_left := by decide +kernel

private def box30373_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram69_run0 0 0 0 5 (126057493010595) true).map Grid.toRows)
private def box30373_14_gram69_right : Option (Grid 12) := box30373_14_gram69_rightRows.map Grid.ofRows
private theorem box30373_14_gram69_right_eq : splitChild? row30373Orientation.signs box30373_14_gram69_run0 0 0 0 5 (126057493010595) true = box30373_14_gram69_right := by decide +kernel

private def box30373_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram69_left.bind (run row30373Orientation.signs 32 0xa972a94292a142a1a281a921a120921042a7a2b691a4a1947492a972a172a072a942a081ba70a12042a7a2b6a1947492a972a0724231ba70b097a2b64392a0724231ba80ba707120a2b6a072ba80b780b097a2b67285a072a081ba80b7808250815092108210b097a09772853285a1948093709397839853a0813190825091508150315021509530))).map Grid.toRows)
private def box30373_14_gram70_run0 : Option (Grid 12) := box30373_14_gram70_run0Rows.map Grid.ofRows
private theorem box30373_14_gram70_run0_eq : (box30373_14_gram69_left.bind (run row30373Orientation.signs 32 0xa972a94292a142a1a281a921a120921042a7a2b691a4a1947492a972a172a072a942a081ba70a12042a7a2b6a1947492a972a0724231ba70b097a2b64392a0724231ba80ba707120a2b6a072ba80b780b097a2b67285a072a081ba80b7808250815092108210b097a09772853285a1948093709397839853a0813190825091508150315021509530)) = box30373_14_gram70_run0 := by decide +kernel

private def box30373_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram70_run0.bind (run row30373Orientation.signs 32 0xa972a94292a142a1a281a921a120921042a7a2b691a4a1947492a972a172a072a942a081ba70a12042a7a2b6a1947492a972a0724231ba70b097a2b64392a0724231ba80ba707120))).map Grid.toRows)
private def box30373_14_gram70_run32 : Option (Grid 12) := box30373_14_gram70_run32Rows.map Grid.ofRows
private theorem box30373_14_gram70_run32_eq : (box30373_14_gram70_run0.bind (run row30373Orientation.signs 32 0xa972a94292a142a1a281a921a120921042a7a2b691a4a1947492a972a172a072a942a081ba70a12042a7a2b6a1947492a972a0724231ba70b097a2b64392a0724231ba80ba707120)) = box30373_14_gram70_run32 := by decide +kernel

private def box30373_14_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram70_run32.bind (run row30373Orientation.signs 4 0xa972a94292a142a1))).map Grid.toRows)
private def box30373_14_gram70_run64 : Option (Grid 12) := box30373_14_gram70_run64Rows.map Grid.ofRows
private theorem box30373_14_gram70_run64_eq : (box30373_14_gram70_run32.bind (run row30373Orientation.signs 4 0xa972a94292a142a1)) = box30373_14_gram70_run64 := by decide +kernel

private theorem box30373_14_gram70_run : box30373_14_gram69_left.bind (run row30373Orientation.signs 68 0xa972a94292a142a1a281a921a120921042a7a2b691a4a1947492a972a172a072a942a081ba70a12042a7a2b6a1947492a972a0724231ba70b097a2b64392a0724231ba80ba707120a2b6a072ba80b780b097a2b67285a072a081ba80b7808250815092108210b097a09772853285a1948093709397839853a0813190825091508150315021509530) = box30373_14_gram70_run64 :=
  run_from_eq row30373Orientation.signs 32 36 0xa972a94292a142a1a281a921a120921042a7a2b691a4a1947492a972a172a072a942a081ba70a12042a7a2b6a1947492a972a0724231ba70b097a2b64392a0724231ba80ba707120a2b6a072ba80b780b097a2b67285a072a081ba80b7808250815092108210b097a09772853285a1948093709397839853a0813190825091508150315021509530 box30373_14_gram70_run0_eq (run_from_eq row30373Orientation.signs 32 4 0xa972a94292a142a1a281a921a120921042a7a2b691a4a1947492a972a172a072a942a081ba70a12042a7a2b6a1947492a972a0724231ba70b097a2b64392a0724231ba80ba707120 box30373_14_gram70_run32_eq (box30373_14_gram70_run64_eq))

def box30373_14_gram70 : Tree 12 := .close 68 0xa972a94292a142a1a281a921a120921042a7a2b691a4a1947492a972a172a072a942a081ba70a12042a7a2b6a1947492a972a0724231ba70b097a2b64392a0724231ba80ba707120a2b6a072ba80b780b097a2b67285a072a081ba80b7808250815092108210b097a09772853285a1948093709397839853a0813190825091508150315021509530
private theorem box30373_14_gram70_checked : box30373_14_gram70.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram69_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram70_run (by decide +kernel)

private def box30373_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram69_right.bind (run row30373Orientation.signs 19 0x42a7a2b6728574924231ba709270b097a0979753825372537053439242313250315021509530))).map Grid.toRows)
private def box30373_14_gram71_run0 : Option (Grid 12) := box30373_14_gram71_run0Rows.map Grid.ofRows
private theorem box30373_14_gram71_run0_eq : (box30373_14_gram69_right.bind (run row30373Orientation.signs 19 0x42a7a2b6728574924231ba709270b097a0979753825372537053439242313250315021509530)) = box30373_14_gram71_run0 := by decide +kernel

private theorem box30373_14_gram71_run : box30373_14_gram69_right.bind (run row30373Orientation.signs 19 0x42a7a2b6728574924231ba709270b097a0979753825372537053439242313250315021509530) = box30373_14_gram71_run0 :=
  box30373_14_gram71_run0_eq

def box30373_14_gram71 : Tree 12 := .close 19 0x42a7a2b6728574924231ba709270b097a0979753825372537053439242313250315021509530
private theorem box30373_14_gram71_checked : box30373_14_gram71.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram71_run (by decide +kernel)

def box30373_14_gram69 : Tree 12 := .split 24 0xa2b64390ba80b297b097b780b097a972a081b780921082104210b097a097a276a1948093709397839853409191509530 0 5 (126057493010595) box30373_14_gram70 box30373_14_gram71
private theorem box30373_14_gram69_checked : box30373_14_gram69.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram68_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram69_run box30373_14_gram69_left_eq box30373_14_gram69_right_eq box30373_14_gram70_checked box30373_14_gram71_checked

private def box30373_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram68_right.bind (run row30373Orientation.signs 11 0xa9724390b7804210b097a27640939783985395109210))).map Grid.toRows)
private def box30373_14_gram72_run0 : Option (Grid 12) := box30373_14_gram72_run0Rows.map Grid.ofRows
private theorem box30373_14_gram72_run0_eq : (box30373_14_gram68_right.bind (run row30373Orientation.signs 11 0xa9724390b7804210b097a27640939783985395109210)) = box30373_14_gram72_run0 := by decide +kernel

private theorem box30373_14_gram72_run : box30373_14_gram68_right.bind (run row30373Orientation.signs 11 0xa9724390b7804210b097a27640939783985395109210) = box30373_14_gram72_run0 :=
  box30373_14_gram72_run0_eq

private def box30373_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram72_run0 0 0 0 5 (126057493010595) false).map Grid.toRows)
private def box30373_14_gram72_left : Option (Grid 12) := box30373_14_gram72_leftRows.map Grid.ofRows
private theorem box30373_14_gram72_left_eq : splitChild? row30373Orientation.signs box30373_14_gram72_run0 0 0 0 5 (126057493010595) false = box30373_14_gram72_left := by decide +kernel

private def box30373_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram72_run0 0 0 0 5 (126057493010595) true).map Grid.toRows)
private def box30373_14_gram72_right : Option (Grid 12) := box30373_14_gram72_rightRows.map Grid.ofRows
private theorem box30373_14_gram72_right_eq : splitChild? row30373Orientation.signs box30373_14_gram72_run0 0 0 0 5 (126057493010595) true = box30373_14_gram72_right := by decide +kernel

private def box30373_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram72_left.bind (run row30373Orientation.signs 15 0xb780b097b780b097a081b780b097a1949783985332509150815021509510))).map Grid.toRows)
private def box30373_14_gram73_run0 : Option (Grid 12) := box30373_14_gram73_run0Rows.map Grid.ofRows
private theorem box30373_14_gram73_run0_eq : (box30373_14_gram72_left.bind (run row30373Orientation.signs 15 0xb780b097b780b097a081b780b097a1949783985332509150815021509510)) = box30373_14_gram73_run0 := by decide +kernel

private theorem box30373_14_gram73_run : box30373_14_gram72_left.bind (run row30373Orientation.signs 15 0xb780b097b780b097a081b780b097a1949783985332509150815021509510) = box30373_14_gram73_run0 :=
  box30373_14_gram73_run0_eq

private def box30373_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram73_run0 0 0 0 9 (184372970052756) false).map Grid.toRows)
private def box30373_14_gram73_left : Option (Grid 12) := box30373_14_gram73_leftRows.map Grid.ofRows
private theorem box30373_14_gram73_left_eq : splitChild? row30373Orientation.signs box30373_14_gram73_run0 0 0 0 9 (184372970052756) false = box30373_14_gram73_left := by decide +kernel

private def box30373_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram73_run0 0 0 0 9 (184372970052756) true).map Grid.toRows)
private def box30373_14_gram73_right : Option (Grid 12) := box30373_14_gram73_rightRows.map Grid.ofRows
private theorem box30373_14_gram73_right_eq : splitChild? row30373Orientation.signs box30373_14_gram73_run0 0 0 0 9 (184372970052756) true = box30373_14_gram73_right := by decide +kernel

private def box30373_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram73_left.bind (run row30373Orientation.signs 32 0xa97292a1a921a2b6b2a691a4a194a972a942a281ba70a120a2b6a194a972a0724231ba70a2b64392a0724231b780ba70b097a2b67285a072ba80b780ba708210b097a2b67285a081ba80b780ba70825081508210b297b097a097a194809397839853a9723190915095109210))).map Grid.toRows)
private def box30373_14_gram74_run0 : Option (Grid 12) := box30373_14_gram74_run0Rows.map Grid.ofRows
private theorem box30373_14_gram74_run0_eq : (box30373_14_gram73_left.bind (run row30373Orientation.signs 32 0xa97292a1a921a2b6b2a691a4a194a972a942a281ba70a120a2b6a194a972a0724231ba70a2b64392a0724231b780ba70b097a2b67285a072ba80b780ba708210b097a2b67285a081ba80b780ba70825081508210b297b097a097a194809397839853a9723190915095109210)) = box30373_14_gram74_run0 := by decide +kernel

private def box30373_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram74_run0.bind (run row30373Orientation.signs 22 0xa97292a1a921a2b6b2a691a4a194a972a942a281ba70a120a2b6a194a972a0724231ba70a2b64392a0724231))).map Grid.toRows)
private def box30373_14_gram74_run32 : Option (Grid 12) := box30373_14_gram74_run32Rows.map Grid.ofRows
private theorem box30373_14_gram74_run32_eq : (box30373_14_gram74_run0.bind (run row30373Orientation.signs 22 0xa97292a1a921a2b6b2a691a4a194a972a942a281ba70a120a2b6a194a972a0724231ba70a2b64392a0724231)) = box30373_14_gram74_run32 := by decide +kernel

private theorem box30373_14_gram74_run : box30373_14_gram73_left.bind (run row30373Orientation.signs 54 0xa97292a1a921a2b6b2a691a4a194a972a942a281ba70a120a2b6a194a972a0724231ba70a2b64392a0724231b780ba70b097a2b67285a072ba80b780ba708210b097a2b67285a081ba80b780ba70825081508210b297b097a097a194809397839853a9723190915095109210) = box30373_14_gram74_run32 :=
  run_from_eq row30373Orientation.signs 32 22 0xa97292a1a921a2b6b2a691a4a194a972a942a281ba70a120a2b6a194a972a0724231ba70a2b64392a0724231b780ba70b097a2b67285a072ba80b780ba708210b097a2b67285a081ba80b780ba70825081508210b297b097a097a194809397839853a9723190915095109210 box30373_14_gram74_run0_eq (box30373_14_gram74_run32_eq)

def box30373_14_gram74 : Tree 12 := .close 54 0xa97292a1a921a2b6b2a691a4a194a972a942a281ba70a120a2b6a194a972a0724231ba70a2b64392a0724231b780ba70b097a2b67285a072ba80b780ba708210b097a2b67285a081ba80b780ba70825081508210b297b097a097a194809397839853a9723190915095109210
private theorem box30373_14_gram74_checked : box30373_14_gram74.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram74_run (by decide +kernel)

private def box30373_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram73_right.bind (run row30373Orientation.signs 32 0xa792a94292a1a921a120921042a74297a2b691a4a19474a2a972a072a942a0814231ba70a12074b9a2b6a1944392a972b472a072ba70b097a2b674a2a0724231b780ba70b297b097a2b674924392a0724231ba80b780ba70b097a2b672854392a0724231ba80b780ba708210b097a2b672854392a0814231ba80b780ba708250815092108210b297b097a097a1948093978398534392a97242313190915095109210))).map Grid.toRows)
private def box30373_14_gram75_run0 : Option (Grid 12) := box30373_14_gram75_run0Rows.map Grid.ofRows
private theorem box30373_14_gram75_run0_eq : (box30373_14_gram73_right.bind (run row30373Orientation.signs 32 0xa792a94292a1a921a120921042a74297a2b691a4a19474a2a972a072a942a0814231ba70a12074b9a2b6a1944392a972b472a072ba70b097a2b674a2a0724231b780ba70b297b097a2b674924392a0724231ba80b780ba70b097a2b672854392a0724231ba80b780ba708210b097a2b672854392a0814231ba80b780ba708250815092108210b297b097a097a1948093978398534392a97242313190915095109210)) = box30373_14_gram75_run0 := by decide +kernel

private def box30373_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram75_run0.bind (run row30373Orientation.signs 32 0xa792a94292a1a921a120921042a74297a2b691a4a19474a2a972a072a942a0814231ba70a12074b9a2b6a1944392a972b472a072ba70b097a2b674a2a0724231b780ba70b297b097a2b674924392a0724231ba80b780ba70b097a2b672854392a072))).map Grid.toRows)
private def box30373_14_gram75_run32 : Option (Grid 12) := box30373_14_gram75_run32Rows.map Grid.ofRows
private theorem box30373_14_gram75_run32_eq : (box30373_14_gram75_run0.bind (run row30373Orientation.signs 32 0xa792a94292a1a921a120921042a74297a2b691a4a19474a2a972a072a942a0814231ba70a12074b9a2b6a1944392a972b472a072ba70b097a2b674a2a0724231b780ba70b297b097a2b674924392a0724231ba80b780ba70b097a2b672854392a072)) = box30373_14_gram75_run32 := by decide +kernel

private def box30373_14_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram75_run32.bind (run row30373Orientation.signs 17 0xa792a94292a1a921a120921042a74297a2b691a4a19474a2a972a072a942a0814231))).map Grid.toRows)
private def box30373_14_gram75_run64 : Option (Grid 12) := box30373_14_gram75_run64Rows.map Grid.ofRows
private theorem box30373_14_gram75_run64_eq : (box30373_14_gram75_run32.bind (run row30373Orientation.signs 17 0xa792a94292a1a921a120921042a74297a2b691a4a19474a2a972a072a942a0814231)) = box30373_14_gram75_run64 := by decide +kernel

private theorem box30373_14_gram75_run : box30373_14_gram73_right.bind (run row30373Orientation.signs 81 0xa792a94292a1a921a120921042a74297a2b691a4a19474a2a972a072a942a0814231ba70a12074b9a2b6a1944392a972b472a072ba70b097a2b674a2a0724231b780ba70b297b097a2b674924392a0724231ba80b780ba70b097a2b672854392a0724231ba80b780ba708210b097a2b672854392a0814231ba80b780ba708250815092108210b297b097a097a1948093978398534392a97242313190915095109210) = box30373_14_gram75_run64 :=
  run_from_eq row30373Orientation.signs 32 49 0xa792a94292a1a921a120921042a74297a2b691a4a19474a2a972a072a942a0814231ba70a12074b9a2b6a1944392a972b472a072ba70b097a2b674a2a0724231b780ba70b297b097a2b674924392a0724231ba80b780ba70b097a2b672854392a0724231ba80b780ba708210b097a2b672854392a0814231ba80b780ba708250815092108210b297b097a097a1948093978398534392a97242313190915095109210 box30373_14_gram75_run0_eq (run_from_eq row30373Orientation.signs 32 17 0xa792a94292a1a921a120921042a74297a2b691a4a19474a2a972a072a942a0814231ba70a12074b9a2b6a1944392a972b472a072ba70b097a2b674a2a0724231b780ba70b297b097a2b674924392a0724231ba80b780ba70b097a2b672854392a072 box30373_14_gram75_run32_eq (box30373_14_gram75_run64_eq))

def box30373_14_gram75 : Tree 12 := .close 81 0xa792a94292a1a921a120921042a74297a2b691a4a19474a2a972a072a942a0814231ba70a12074b9a2b6a1944392a972b472a072ba70b097a2b674a2a0724231b780ba70b297b097a2b674924392a0724231ba80b780ba70b097a2b672854392a0724231ba80b780ba708210b097a2b672854392a0814231ba80b780ba708250815092108210b297b097a097a1948093978398534392a97242313190915095109210
private theorem box30373_14_gram75_checked : box30373_14_gram75.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram75_run (by decide +kernel)

def box30373_14_gram73 : Tree 12 := .split 15 0xb780b097b780b097a081b780b097a1949783985332509150815021509510 0 9 (184372970052756) box30373_14_gram74 box30373_14_gram75
private theorem box30373_14_gram73_checked : box30373_14_gram73.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram73_run box30373_14_gram73_left_eq box30373_14_gram73_right_eq box30373_14_gram74_checked box30373_14_gram75_checked

private def box30373_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram72_right.bind (run row30373Orientation.signs 21 0x432142a7a2b6749243924231ba70b2709270b097a0977285975382537053439242313250315021509530))).map Grid.toRows)
private def box30373_14_gram76_run0 : Option (Grid 12) := box30373_14_gram76_run0Rows.map Grid.ofRows
private theorem box30373_14_gram76_run0_eq : (box30373_14_gram72_right.bind (run row30373Orientation.signs 21 0x432142a7a2b6749243924231ba70b2709270b097a0977285975382537053439242313250315021509530)) = box30373_14_gram76_run0 := by decide +kernel

private theorem box30373_14_gram76_run : box30373_14_gram72_right.bind (run row30373Orientation.signs 21 0x432142a7a2b6749243924231ba70b2709270b097a0977285975382537053439242313250315021509530) = box30373_14_gram76_run0 :=
  box30373_14_gram76_run0_eq

def box30373_14_gram76 : Tree 12 := .close 21 0x432142a7a2b6749243924231ba70b2709270b097a0977285975382537053439242313250315021509530
private theorem box30373_14_gram76_checked : box30373_14_gram76.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram72_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram76_run (by decide +kernel)

def box30373_14_gram72 : Tree 12 := .split 11 0xa9724390b7804210b097a27640939783985395109210 0 5 (126057493010595) box30373_14_gram73 box30373_14_gram76
private theorem box30373_14_gram72_checked : box30373_14_gram72.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram68_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram72_run box30373_14_gram72_left_eq box30373_14_gram72_right_eq box30373_14_gram73_checked box30373_14_gram76_checked

def box30373_14_gram68 : Tree 12 := .split 7 0x9172927082707120921070532150 0 9 (179381679714806) box30373_14_gram69 box30373_14_gram72
private theorem box30373_14_gram68_checked : box30373_14_gram68.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram64_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram68_run box30373_14_gram68_left_eq box30373_14_gram68_right_eq box30373_14_gram69_checked box30373_14_gram72_checked

def box30373_14_gram64 : Tree 12 := .split 4 0x8093958398709210 0 5 (118253603185251) box30373_14_gram65 box30373_14_gram68
theorem box30373_14_gram64_checked : box30373_14_gram64.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram64_run box30373_14_gram64_left_eq box30373_14_gram64_right_eq box30373_14_gram65_checked box30373_14_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
