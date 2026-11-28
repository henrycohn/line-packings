module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.Bounds

/-! # Gram checks for row 30373 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram51_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
private def box30373_12_gram61_run0 : Option (Grid 12) := box30373_12_gram61_run0Rows.map Grid.ofRows
private theorem box30373_12_gram61_run0_eq : (box30373_12_gram51_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_12_gram61_run0 := by decide +kernel

private theorem box30373_12_gram61_run : box30373_12_gram51_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_12_gram61_run0 :=
  box30373_12_gram61_run0_eq

private def box30373_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram61_run0 0 0 0 5 (119486143036555) false).map Grid.toRows)
private def box30373_12_gram61_left : Option (Grid 12) := box30373_12_gram61_leftRows.map Grid.ofRows
private theorem box30373_12_gram61_left_eq : splitChild? row30373Orientation.signs box30373_12_gram61_run0 0 0 0 5 (119486143036555) false = box30373_12_gram61_left := by decide +kernel

private def box30373_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram61_run0 0 0 0 5 (119486143036555) true).map Grid.toRows)
private def box30373_12_gram61_right : Option (Grid 12) := box30373_12_gram61_rightRows.map Grid.ofRows
private theorem box30373_12_gram61_right_eq : splitChild? row30373Orientation.signs box30373_12_gram61_run0 0 0 0 5 (119486143036555) true = box30373_12_gram61_right := by decide +kernel

private def box30373_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram61_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_12_gram62_run0 : Option (Grid 12) := box30373_12_gram62_run0Rows.map Grid.ofRows
private theorem box30373_12_gram62_run0_eq : (box30373_12_gram61_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_12_gram62_run0 := by decide +kernel

private theorem box30373_12_gram62_run : box30373_12_gram61_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_12_gram62_run0 :=
  box30373_12_gram62_run0_eq

private def box30373_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram62_run0 0 0 0 9 (198419941935094) false).map Grid.toRows)
private def box30373_12_gram62_left : Option (Grid 12) := box30373_12_gram62_leftRows.map Grid.ofRows
private theorem box30373_12_gram62_left_eq : splitChild? row30373Orientation.signs box30373_12_gram62_run0 0 0 0 9 (198419941935094) false = box30373_12_gram62_left := by decide +kernel

private def box30373_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram62_run0 0 0 0 9 (198419941935094) true).map Grid.toRows)
private def box30373_12_gram62_right : Option (Grid 12) := box30373_12_gram62_rightRows.map Grid.ofRows
private theorem box30373_12_gram62_right_eq : splitChild? row30373Orientation.signs box30373_12_gram62_run0 0 0 0 9 (198419941935094) true = box30373_12_gram62_right := by decide +kernel

private def box30373_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram62_left.bind (run row30373Orientation.signs 7 0x9530951090535091915095309510))).map Grid.toRows)
private def box30373_12_gram63_run0 : Option (Grid 12) := box30373_12_gram63_run0Rows.map Grid.ofRows
private theorem box30373_12_gram63_run0_eq : (box30373_12_gram62_left.bind (run row30373Orientation.signs 7 0x9530951090535091915095309510)) = box30373_12_gram63_run0 := by decide +kernel

private theorem box30373_12_gram63_run : box30373_12_gram62_left.bind (run row30373Orientation.signs 7 0x9530951090535091915095309510) = box30373_12_gram63_run0 :=
  box30373_12_gram63_run0_eq

def box30373_12_gram63 : Tree 12 := .close 7 0x9530951090535091915095309510
private theorem box30373_12_gram63_checked : box30373_12_gram63.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram63_run (by decide +kernel)

private def box30373_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram62_right.bind (run row30373Orientation.signs 5 0x91529210987091309510))).map Grid.toRows)
private def box30373_12_gram64_run0 : Option (Grid 12) := box30373_12_gram64_run0Rows.map Grid.ofRows
private theorem box30373_12_gram64_run0_eq : (box30373_12_gram62_right.bind (run row30373Orientation.signs 5 0x91529210987091309510)) = box30373_12_gram64_run0 := by decide +kernel

private theorem box30373_12_gram64_run : box30373_12_gram62_right.bind (run row30373Orientation.signs 5 0x91529210987091309510) = box30373_12_gram64_run0 :=
  box30373_12_gram64_run0_eq

private def box30373_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram64_run0 0 0 0 5 (111264660672513) false).map Grid.toRows)
private def box30373_12_gram64_left : Option (Grid 12) := box30373_12_gram64_leftRows.map Grid.ofRows
private theorem box30373_12_gram64_left_eq : splitChild? row30373Orientation.signs box30373_12_gram64_run0 0 0 0 5 (111264660672513) false = box30373_12_gram64_left := by decide +kernel

private def box30373_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram64_run0 0 0 0 5 (111264660672513) true).map Grid.toRows)
private def box30373_12_gram64_right : Option (Grid 12) := box30373_12_gram64_rightRows.map Grid.ofRows
private theorem box30373_12_gram64_right_eq : splitChild? row30373Orientation.signs box30373_12_gram64_run0 0 0 0 5 (111264660672513) true = box30373_12_gram64_right := by decide +kernel

private def box30373_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram64_left.bind (run row30373Orientation.signs 2 0x95309510))).map Grid.toRows)
private def box30373_12_gram65_run0 : Option (Grid 12) := box30373_12_gram65_run0Rows.map Grid.ofRows
private theorem box30373_12_gram65_run0_eq : (box30373_12_gram64_left.bind (run row30373Orientation.signs 2 0x95309510)) = box30373_12_gram65_run0 := by decide +kernel

private theorem box30373_12_gram65_run : box30373_12_gram64_left.bind (run row30373Orientation.signs 2 0x95309510) = box30373_12_gram65_run0 :=
  box30373_12_gram65_run0_eq

def box30373_12_gram65 : Tree 12 := .close 2 0x95309510
private theorem box30373_12_gram65_checked : box30373_12_gram65.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram64_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram65_run (by decide +kernel)

private def box30373_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram64_right.bind (run row30373Orientation.signs 32 0xb2a6a295a574a95454b3749243924291b431543142314390b580ba70a970a570b2703250b15091503150215031209210b798b398b597a597b197b097a097729532954095809370935093985397539053a59240919150215095309510))).map Grid.toRows)
private def box30373_12_gram66_run0 : Option (Grid 12) := box30373_12_gram66_run0Rows.map Grid.ofRows
private theorem box30373_12_gram66_run0_eq : (box30373_12_gram64_right.bind (run row30373Orientation.signs 32 0xb2a6a295a574a95454b3749243924291b431543142314390b580ba70a970a570b2703250b15091503150215031209210b798b398b597a597b197b097a097729532954095809370935093985397539053a59240919150215095309510)) = box30373_12_gram66_run0 := by decide +kernel

private def box30373_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram66_run0.bind (run row30373Orientation.signs 14 0xb2a6a295a574a95454b3749243924291b431543142314390b580ba70))).map Grid.toRows)
private def box30373_12_gram66_run32 : Option (Grid 12) := box30373_12_gram66_run32Rows.map Grid.ofRows
private theorem box30373_12_gram66_run32_eq : (box30373_12_gram66_run0.bind (run row30373Orientation.signs 14 0xb2a6a295a574a95454b3749243924291b431543142314390b580ba70)) = box30373_12_gram66_run32 := by decide +kernel

private theorem box30373_12_gram66_run : box30373_12_gram64_right.bind (run row30373Orientation.signs 46 0xb2a6a295a574a95454b3749243924291b431543142314390b580ba70a970a570b2703250b15091503150215031209210b798b398b597a597b197b097a097729532954095809370935093985397539053a59240919150215095309510) = box30373_12_gram66_run32 :=
  run_from_eq row30373Orientation.signs 32 14 0xb2a6a295a574a95454b3749243924291b431543142314390b580ba70a970a570b2703250b15091503150215031209210b798b398b597a597b197b097a097729532954095809370935093985397539053a59240919150215095309510 box30373_12_gram66_run0_eq (box30373_12_gram66_run32_eq)

def box30373_12_gram66 : Tree 12 := .close 46 0xb2a6a295a574a95454b3749243924291b431543142314390b580ba70a970a570b2703250b15091503150215031209210b798b398b597a597b197b097a097729532954095809370935093985397539053a59240919150215095309510
private theorem box30373_12_gram66_checked : box30373_12_gram66.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram66_run (by decide +kernel)

def box30373_12_gram64 : Tree 12 := .split 5 0x91529210987091309510 0 5 (111264660672513) box30373_12_gram65 box30373_12_gram66
private theorem box30373_12_gram64_checked : box30373_12_gram64.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram64_run box30373_12_gram64_left_eq box30373_12_gram64_right_eq box30373_12_gram65_checked box30373_12_gram66_checked

def box30373_12_gram62 : Tree 12 := .split 1 0x2150 0 9 (198419941935094) box30373_12_gram63 box30373_12_gram64
private theorem box30373_12_gram62_checked : box30373_12_gram62.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram62_run box30373_12_gram62_left_eq box30373_12_gram62_right_eq box30373_12_gram63_checked box30373_12_gram64_checked

private def box30373_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram61_right.bind (run row30373Orientation.signs 6 0x958398707120705340512150))).map Grid.toRows)
private def box30373_12_gram67_run0 : Option (Grid 12) := box30373_12_gram67_run0Rows.map Grid.ofRows
private theorem box30373_12_gram67_run0_eq : (box30373_12_gram61_right.bind (run row30373Orientation.signs 6 0x958398707120705340512150)) = box30373_12_gram67_run0 := by decide +kernel

private theorem box30373_12_gram67_run : box30373_12_gram61_right.bind (run row30373Orientation.signs 6 0x958398707120705340512150) = box30373_12_gram67_run0 :=
  box30373_12_gram67_run0_eq

private def box30373_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram67_run0 0 0 0 9 (198419941935094) false).map Grid.toRows)
private def box30373_12_gram67_left : Option (Grid 12) := box30373_12_gram67_leftRows.map Grid.ofRows
private theorem box30373_12_gram67_left_eq : splitChild? row30373Orientation.signs box30373_12_gram67_run0 0 0 0 9 (198419941935094) false = box30373_12_gram67_left := by decide +kernel

private def box30373_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram67_run0 0 0 0 9 (198419941935094) true).map Grid.toRows)
private def box30373_12_gram67_right : Option (Grid 12) := box30373_12_gram67_rightRows.map Grid.ofRows
private theorem box30373_12_gram67_right_eq : splitChild? row30373Orientation.signs box30373_12_gram67_run0 0 0 0 9 (198419941935094) true = box30373_12_gram67_right := by decide +kernel

private def box30373_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram67_left.bind (run row30373Orientation.signs 23 0xb780b0974093a972b172a0814390b78071809210b297b197b097a194827091508093409397839853915295109210))).map Grid.toRows)
private def box30373_12_gram68_run0 : Option (Grid 12) := box30373_12_gram68_run0Rows.map Grid.ofRows
private theorem box30373_12_gram68_run0_eq : (box30373_12_gram67_left.bind (run row30373Orientation.signs 23 0xb780b0974093a972b172a0814390b78071809210b297b197b097a194827091508093409397839853915295109210)) = box30373_12_gram68_run0 := by decide +kernel

private theorem box30373_12_gram68_run : box30373_12_gram67_left.bind (run row30373Orientation.signs 23 0xb780b0974093a972b172a0814390b78071809210b297b197b097a194827091508093409397839853915295109210) = box30373_12_gram68_run0 :=
  box30373_12_gram68_run0_eq

private def box30373_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram68_run0 0 0 0 5 (127707625400597) false).map Grid.toRows)
private def box30373_12_gram68_left : Option (Grid 12) := box30373_12_gram68_leftRows.map Grid.ofRows
private theorem box30373_12_gram68_left_eq : splitChild? row30373Orientation.signs box30373_12_gram68_run0 0 0 0 5 (127707625400597) false = box30373_12_gram68_left := by decide +kernel

private def box30373_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram68_run0 0 0 0 5 (127707625400597) true).map Grid.toRows)
private def box30373_12_gram68_right : Option (Grid 12) := box30373_12_gram68_rightRows.map Grid.ofRows
private theorem box30373_12_gram68_right_eq : splitChild? row30373Orientation.signs box30373_12_gram68_run0 0 0 0 5 (127707625400597) true = box30373_12_gram68_right := by decide +kernel

private def box30373_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram68_left.bind (run row30373Orientation.signs 16 0xa972b780b097a081b78092104210b097a1948093978398533250915021509510))).map Grid.toRows)
private def box30373_12_gram69_run0 : Option (Grid 12) := box30373_12_gram69_run0Rows.map Grid.ofRows
private theorem box30373_12_gram69_run0_eq : (box30373_12_gram68_left.bind (run row30373Orientation.signs 16 0xa972b780b097a081b78092104210b097a1948093978398533250915021509510)) = box30373_12_gram69_run0 := by decide +kernel

private theorem box30373_12_gram69_run : box30373_12_gram68_left.bind (run row30373Orientation.signs 16 0xa972b780b097a081b78092104210b097a1948093978398533250915021509510) = box30373_12_gram69_run0 :=
  box30373_12_gram69_run0_eq

private def box30373_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram69_run0 0 0 0 9 (193334637938321) false).map Grid.toRows)
private def box30373_12_gram69_left : Option (Grid 12) := box30373_12_gram69_leftRows.map Grid.ofRows
private theorem box30373_12_gram69_left_eq : splitChild? row30373Orientation.signs box30373_12_gram69_run0 0 0 0 9 (193334637938321) false = box30373_12_gram69_left := by decide +kernel

private def box30373_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram69_run0 0 0 0 9 (193334637938321) true).map Grid.toRows)
private def box30373_12_gram69_right : Option (Grid 12) := box30373_12_gram69_rightRows.map Grid.ofRows
private theorem box30373_12_gram69_right_eq : splitChild? row30373Orientation.signs box30373_12_gram69_run0 0 0 0 9 (193334637938321) true = box30373_12_gram69_right := by decide +kernel

private def box30373_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram69_left.bind (run row30373Orientation.signs 32 0x715371a231a2a37232a1a281a32171903190a120a2b691a4a194a972a372a172a072ba70a120a2b6a072ba70b097a2b6a072ba80b780ba707120b097a2b67285a081ba80b780ba70825082103210b297b097a097a19480939783985381533190915095109210))).map Grid.toRows)
private def box30373_12_gram70_run0 : Option (Grid 12) := box30373_12_gram70_run0Rows.map Grid.ofRows
private theorem box30373_12_gram70_run0_eq : (box30373_12_gram69_left.bind (run row30373Orientation.signs 32 0x715371a231a2a37232a1a281a32171903190a120a2b691a4a194a972a372a172a072ba70a120a2b6a072ba70b097a2b6a072ba80b780ba707120b097a2b67285a081ba80b780ba70825082103210b297b097a097a19480939783985381533190915095109210)) = box30373_12_gram70_run0 := by decide +kernel

private def box30373_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram70_run0.bind (run row30373Orientation.signs 19 0x715371a231a2a37232a1a281a32171903190a120a2b691a4a194a972a372a172a072ba70a120))).map Grid.toRows)
private def box30373_12_gram70_run32 : Option (Grid 12) := box30373_12_gram70_run32Rows.map Grid.ofRows
private theorem box30373_12_gram70_run32_eq : (box30373_12_gram70_run0.bind (run row30373Orientation.signs 19 0x715371a231a2a37232a1a281a32171903190a120a2b691a4a194a972a372a172a072ba70a120)) = box30373_12_gram70_run32 := by decide +kernel

private theorem box30373_12_gram70_run : box30373_12_gram69_left.bind (run row30373Orientation.signs 51 0x715371a231a2a37232a1a281a32171903190a120a2b691a4a194a972a372a172a072ba70a120a2b6a072ba70b097a2b6a072ba80b780ba707120b097a2b67285a081ba80b780ba70825082103210b297b097a097a19480939783985381533190915095109210) = box30373_12_gram70_run32 :=
  run_from_eq row30373Orientation.signs 32 19 0x715371a231a2a37232a1a281a32171903190a120a2b691a4a194a972a372a172a072ba70a120a2b6a072ba70b097a2b6a072ba80b780ba707120b097a2b67285a081ba80b780ba70825082103210b297b097a097a19480939783985381533190915095109210 box30373_12_gram70_run0_eq (box30373_12_gram70_run32_eq)

def box30373_12_gram70 : Tree 12 := .close 51 0x715371a231a2a37232a1a281a32171903190a120a2b691a4a194a972a372a172a072ba70a120a2b6a072ba70b097a2b6a072ba80b780ba707120b097a2b67285a081ba80b780ba70825082103210b297b097a097a19480939783985381533190915095109210
private theorem box30373_12_gram70_checked : box30373_12_gram70.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram70_run (by decide +kernel)

private def box30373_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram69_right.bind (run row30373Orientation.signs 32 0x5241423154213190915095a754a742a7a2b6729595a4a57474a2a59254924392a972a9425431ba7074b942a7a2b64392a0724231b480ba7084b974b9a2b64392a0724231b780b480ba7084b9a2b640954093845384a2a072a081b431b180ba70b097a2b64392a192a072a94254314231ba70a2b6847574534392a07254314231ba80b780ba70b397b097a2b64392a0724231ba80b780ba70a2b64392a0724231ba80ba70b097a2b6a092ba80b780ba70b097a2b6a081ba80b780ba7054108210b398b297b097a0977295a194809340939783985381534392409142313190915095109210))).map Grid.toRows)
private def box30373_12_gram71_run0 : Option (Grid 12) := box30373_12_gram71_run0Rows.map Grid.ofRows
private theorem box30373_12_gram71_run0_eq : (box30373_12_gram69_right.bind (run row30373Orientation.signs 32 0x5241423154213190915095a754a742a7a2b6729595a4a57474a2a59254924392a972a9425431ba7074b942a7a2b64392a0724231b480ba7084b974b9a2b64392a0724231b780b480ba7084b9a2b640954093845384a2a072a081b431b180ba70b097a2b64392a192a072a94254314231ba70a2b6847574534392a07254314231ba80b780ba70b397b097a2b64392a0724231ba80b780ba70a2b64392a0724231ba80ba70b097a2b6a092ba80b780ba70b097a2b6a081ba80b780ba7054108210b398b297b097a0977295a194809340939783985381534392409142313190915095109210)) = box30373_12_gram71_run0 := by decide +kernel

private def box30373_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram71_run0.bind (run row30373Orientation.signs 32 0x5241423154213190915095a754a742a7a2b6729595a4a57474a2a59254924392a972a9425431ba7074b942a7a2b64392a0724231b480ba7084b974b9a2b64392a0724231b780b480ba7084b9a2b640954093845384a2a072a081b431b180ba70b097a2b64392a192a072a94254314231ba70a2b6847574534392a07254314231ba80b780ba70b397b097a2b64392a0724231ba80b780ba70a2b64392a0724231ba80ba70))).map Grid.toRows)
private def box30373_12_gram71_run32 : Option (Grid 12) := box30373_12_gram71_run32Rows.map Grid.ofRows
private theorem box30373_12_gram71_run32_eq : (box30373_12_gram71_run0.bind (run row30373Orientation.signs 32 0x5241423154213190915095a754a742a7a2b6729595a4a57474a2a59254924392a972a9425431ba7074b942a7a2b64392a0724231b480ba7084b974b9a2b64392a0724231b780b480ba7084b9a2b640954093845384a2a072a081b431b180ba70b097a2b64392a192a072a94254314231ba70a2b6847574534392a07254314231ba80b780ba70b397b097a2b64392a0724231ba80b780ba70a2b64392a0724231ba80ba70)) = box30373_12_gram71_run32 := by decide +kernel

private def box30373_12_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram71_run32.bind (run row30373Orientation.signs 32 0x5241423154213190915095a754a742a7a2b6729595a4a57474a2a59254924392a972a9425431ba7074b942a7a2b64392a0724231b480ba7084b974b9a2b64392a0724231b780b480ba7084b9a2b640954093845384a2a072a081b431b180ba70b097a2b6))).map Grid.toRows)
private def box30373_12_gram71_run64 : Option (Grid 12) := box30373_12_gram71_run64Rows.map Grid.ofRows
private theorem box30373_12_gram71_run64_eq : (box30373_12_gram71_run32.bind (run row30373Orientation.signs 32 0x5241423154213190915095a754a742a7a2b6729595a4a57474a2a59254924392a972a9425431ba7074b942a7a2b64392a0724231b480ba7084b974b9a2b64392a0724231b780b480ba7084b9a2b640954093845384a2a072a081b431b180ba70b097a2b6)) = box30373_12_gram71_run64 := by decide +kernel

private def box30373_12_gram71_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram71_run64.bind (run row30373Orientation.signs 18 0x5241423154213190915095a754a742a7a2b6729595a4a57474a2a59254924392a972a942))).map Grid.toRows)
private def box30373_12_gram71_run96 : Option (Grid 12) := box30373_12_gram71_run96Rows.map Grid.ofRows
private theorem box30373_12_gram71_run96_eq : (box30373_12_gram71_run64.bind (run row30373Orientation.signs 18 0x5241423154213190915095a754a742a7a2b6729595a4a57474a2a59254924392a972a942)) = box30373_12_gram71_run96 := by decide +kernel

private theorem box30373_12_gram71_run : box30373_12_gram69_right.bind (run row30373Orientation.signs 114 0x5241423154213190915095a754a742a7a2b6729595a4a57474a2a59254924392a972a9425431ba7074b942a7a2b64392a0724231b480ba7084b974b9a2b64392a0724231b780b480ba7084b9a2b640954093845384a2a072a081b431b180ba70b097a2b64392a192a072a94254314231ba70a2b6847574534392a07254314231ba80b780ba70b397b097a2b64392a0724231ba80b780ba70a2b64392a0724231ba80ba70b097a2b6a092ba80b780ba70b097a2b6a081ba80b780ba7054108210b398b297b097a0977295a194809340939783985381534392409142313190915095109210) = box30373_12_gram71_run96 :=
  run_from_eq row30373Orientation.signs 32 82 0x5241423154213190915095a754a742a7a2b6729595a4a57474a2a59254924392a972a9425431ba7074b942a7a2b64392a0724231b480ba7084b974b9a2b64392a0724231b780b480ba7084b9a2b640954093845384a2a072a081b431b180ba70b097a2b64392a192a072a94254314231ba70a2b6847574534392a07254314231ba80b780ba70b397b097a2b64392a0724231ba80b780ba70a2b64392a0724231ba80ba70b097a2b6a092ba80b780ba70b097a2b6a081ba80b780ba7054108210b398b297b097a0977295a194809340939783985381534392409142313190915095109210 box30373_12_gram71_run0_eq (run_from_eq row30373Orientation.signs 32 50 0x5241423154213190915095a754a742a7a2b6729595a4a57474a2a59254924392a972a9425431ba7074b942a7a2b64392a0724231b480ba7084b974b9a2b64392a0724231b780b480ba7084b9a2b640954093845384a2a072a081b431b180ba70b097a2b64392a192a072a94254314231ba70a2b6847574534392a07254314231ba80b780ba70b397b097a2b64392a0724231ba80b780ba70a2b64392a0724231ba80ba70 box30373_12_gram71_run32_eq (run_from_eq row30373Orientation.signs 32 18 0x5241423154213190915095a754a742a7a2b6729595a4a57474a2a59254924392a972a9425431ba7074b942a7a2b64392a0724231b480ba7084b974b9a2b64392a0724231b780b480ba7084b9a2b640954093845384a2a072a081b431b180ba70b097a2b6 box30373_12_gram71_run64_eq (box30373_12_gram71_run96_eq)))

def box30373_12_gram71 : Tree 12 := .close 114 0x5241423154213190915095a754a742a7a2b6729595a4a57474a2a59254924392a972a9425431ba7074b942a7a2b64392a0724231b480ba7084b974b9a2b64392a0724231b780b480ba7084b9a2b640954093845384a2a072a081b431b180ba70b097a2b64392a192a072a94254314231ba70a2b6847574534392a07254314231ba80b780ba70b397b097a2b64392a0724231ba80b780ba70a2b64392a0724231ba80ba70b097a2b6a092ba80b780ba70b097a2b6a081ba80b780ba7054108210b398b297b097a0977295a194809340939783985381534392409142313190915095109210
private theorem box30373_12_gram71_checked : box30373_12_gram71.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram71_run (by decide +kernel)

def box30373_12_gram69 : Tree 12 := .split 16 0xa972b780b097a081b78092104210b097a1948093978398533250915021509510 0 9 (193334637938321) box30373_12_gram70 box30373_12_gram71
private theorem box30373_12_gram69_checked : box30373_12_gram69.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram69_run box30373_12_gram69_left_eq box30373_12_gram69_right_eq box30373_12_gram70_checked box30373_12_gram71_checked

private def box30373_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram68_right.bind (run row30373Orientation.signs 32 0x91a4917474a2a972a1724231921074b9a2b672854392b4314231ba80b780b180ba709130712092108210b398b397b297b097a09772858175978398538253715380537053439242314390325091503150215095304210))).map Grid.toRows)
private def box30373_12_gram72_run0 : Option (Grid 12) := box30373_12_gram72_run0Rows.map Grid.ofRows
private theorem box30373_12_gram72_run0_eq : (box30373_12_gram68_right.bind (run row30373Orientation.signs 32 0x91a4917474a2a972a1724231921074b9a2b672854392b4314231ba80b780b180ba709130712092108210b398b397b297b097a09772858175978398538253715380537053439242314390325091503150215095304210)) = box30373_12_gram72_run0 := by decide +kernel

private def box30373_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram72_run0.bind (run row30373Orientation.signs 11 0x91a4917474a2a972a1724231921074b9a2b672854392))).map Grid.toRows)
private def box30373_12_gram72_run32 : Option (Grid 12) := box30373_12_gram72_run32Rows.map Grid.ofRows
private theorem box30373_12_gram72_run32_eq : (box30373_12_gram72_run0.bind (run row30373Orientation.signs 11 0x91a4917474a2a972a1724231921074b9a2b672854392)) = box30373_12_gram72_run32 := by decide +kernel

private theorem box30373_12_gram72_run : box30373_12_gram68_right.bind (run row30373Orientation.signs 43 0x91a4917474a2a972a1724231921074b9a2b672854392b4314231ba80b780b180ba709130712092108210b398b397b297b097a09772858175978398538253715380537053439242314390325091503150215095304210) = box30373_12_gram72_run32 :=
  run_from_eq row30373Orientation.signs 32 11 0x91a4917474a2a972a1724231921074b9a2b672854392b4314231ba80b780b180ba709130712092108210b398b397b297b097a09772858175978398538253715380537053439242314390325091503150215095304210 box30373_12_gram72_run0_eq (box30373_12_gram72_run32_eq)

def box30373_12_gram72 : Tree 12 := .close 43 0x91a4917474a2a972a1724231921074b9a2b672854392b4314231ba80b780b180ba709130712092108210b398b397b297b097a09772858175978398538253715380537053439242314390325091503150215095304210
private theorem box30373_12_gram72_checked : box30373_12_gram72.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram72_run (by decide +kernel)

def box30373_12_gram68 : Tree 12 := .split 23 0xb780b0974093a972b172a0814390b78071809210b297b197b097a194827091508093409397839853915295109210 0 5 (127707625400597) box30373_12_gram69 box30373_12_gram72
private theorem box30373_12_gram68_checked : box30373_12_gram68.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram68_run box30373_12_gram68_left_eq box30373_12_gram68_right_eq box30373_12_gram69_checked box30373_12_gram72_checked

private def box30373_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram67_right.bind (run row30373Orientation.signs 11 0x40939172439092104093917243909210409391729210))).map Grid.toRows)
private def box30373_12_gram73_run0 : Option (Grid 12) := box30373_12_gram73_run0Rows.map Grid.ofRows
private theorem box30373_12_gram73_run0_eq : (box30373_12_gram67_right.bind (run row30373Orientation.signs 11 0x40939172439092104093917243909210409391729210)) = box30373_12_gram73_run0 := by decide +kernel

private theorem box30373_12_gram73_run : box30373_12_gram67_right.bind (run row30373Orientation.signs 11 0x40939172439092104093917243909210409391729210) = box30373_12_gram73_run0 :=
  box30373_12_gram73_run0_eq

private def box30373_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram73_run0 0 0 0 5 (127707625400597) false).map Grid.toRows)
private def box30373_12_gram73_left : Option (Grid 12) := box30373_12_gram73_leftRows.map Grid.ofRows
private theorem box30373_12_gram73_left_eq : splitChild? row30373Orientation.signs box30373_12_gram73_run0 0 0 0 5 (127707625400597) false = box30373_12_gram73_left := by decide +kernel

private def box30373_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram73_run0 0 0 0 5 (127707625400597) true).map Grid.toRows)
private def box30373_12_gram73_right : Option (Grid 12) := box30373_12_gram73_rightRows.map Grid.ofRows
private theorem box30373_12_gram73_right_eq : splitChild? row30373Orientation.signs box30373_12_gram73_run0 0 0 0 5 (127707625400597) true = box30373_12_gram73_right := by decide +kernel

private def box30373_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram73_left.bind (run row30373Orientation.signs 31 0x43955431b7805410409374924392a97242314392b1724231439031209510921042103210b297b197b0978093409397839853439031903250915021509510))).map Grid.toRows)
private def box30373_12_gram74_run0 : Option (Grid 12) := box30373_12_gram74_run0Rows.map Grid.ofRows
private theorem box30373_12_gram74_run0_eq : (box30373_12_gram73_left.bind (run row30373Orientation.signs 31 0x43955431b7805410409374924392a97242314392b1724231439031209510921042103210b297b197b0978093409397839853439031903250915021509510)) = box30373_12_gram74_run0 := by decide +kernel

private theorem box30373_12_gram74_run : box30373_12_gram73_left.bind (run row30373Orientation.signs 31 0x43955431b7805410409374924392a97242314392b1724231439031209510921042103210b297b197b0978093409397839853439031903250915021509510) = box30373_12_gram74_run0 :=
  box30373_12_gram74_run0_eq

private def box30373_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram74_run0 0 0 0 9 (203505245931867) false).map Grid.toRows)
private def box30373_12_gram74_left : Option (Grid 12) := box30373_12_gram74_leftRows.map Grid.ofRows
private theorem box30373_12_gram74_left_eq : splitChild? row30373Orientation.signs box30373_12_gram74_run0 0 0 0 9 (203505245931867) false = box30373_12_gram74_left := by decide +kernel

private def box30373_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram74_run0 0 0 0 9 (203505245931867) true).map Grid.toRows)
private def box30373_12_gram74_right : Option (Grid 12) := box30373_12_gram74_rightRows.map Grid.ofRows
private theorem box30373_12_gram74_right_eq : splitChild? row30373Orientation.signs box30373_12_gram74_run0 0 0 0 9 (203505245931867) true = box30373_12_gram74_right := by decide +kernel

private def box30373_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram74_left.bind (run row30373Orientation.signs 32 0xa2b674b9b297ba80b780b480ba70b097439540958453a0815431b78084b9b0978153b431b780b1803120b0974395729584755431b78092103210b398b397b097a0974395a194809397839853745381534392b472543142313190915095109210))).map Grid.toRows)
private def box30373_12_gram75_run0 : Option (Grid 12) := box30373_12_gram75_run0Rows.map Grid.ofRows
private theorem box30373_12_gram75_run0_eq : (box30373_12_gram74_left.bind (run row30373Orientation.signs 32 0xa2b674b9b297ba80b780b480ba70b097439540958453a0815431b78084b9b0978153b431b780b1803120b0974395729584755431b78092103210b398b397b097a0974395a194809397839853745381534392b472543142313190915095109210)) = box30373_12_gram75_run0 := by decide +kernel

private def box30373_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram75_run0.bind (run row30373Orientation.signs 16 0xa2b674b9b297ba80b780b480ba70b097439540958453a0815431b78084b9b097))).map Grid.toRows)
private def box30373_12_gram75_run32 : Option (Grid 12) := box30373_12_gram75_run32Rows.map Grid.ofRows
private theorem box30373_12_gram75_run32_eq : (box30373_12_gram75_run0.bind (run row30373Orientation.signs 16 0xa2b674b9b297ba80b780b480ba70b097439540958453a0815431b78084b9b097)) = box30373_12_gram75_run32 := by decide +kernel

private theorem box30373_12_gram75_run : box30373_12_gram74_left.bind (run row30373Orientation.signs 48 0xa2b674b9b297ba80b780b480ba70b097439540958453a0815431b78084b9b0978153b431b780b1803120b0974395729584755431b78092103210b398b397b097a0974395a194809397839853745381534392b472543142313190915095109210) = box30373_12_gram75_run32 :=
  run_from_eq row30373Orientation.signs 32 16 0xa2b674b9b297ba80b780b480ba70b097439540958453a0815431b78084b9b0978153b431b780b1803120b0974395729584755431b78092103210b398b397b097a0974395a194809397839853745381534392b472543142313190915095109210 box30373_12_gram75_run0_eq (box30373_12_gram75_run32_eq)

private def box30373_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram75_run32 0 0 0 5 (123596884218576) false).map Grid.toRows)
private def box30373_12_gram75_left : Option (Grid 12) := box30373_12_gram75_leftRows.map Grid.ofRows
private theorem box30373_12_gram75_left_eq : splitChild? row30373Orientation.signs box30373_12_gram75_run32 0 0 0 5 (123596884218576) false = box30373_12_gram75_left := by decide +kernel

private def box30373_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram75_run32 0 0 0 5 (123596884218576) true).map Grid.toRows)
private def box30373_12_gram75_right : Option (Grid 12) := box30373_12_gram75_rightRows.map Grid.ofRows
private theorem box30373_12_gram75_right_eq : splitChild? row30373Orientation.signs box30373_12_gram75_run32 0 0 0 5 (123596884218576) true = box30373_12_gram75_right := by decide +kernel

private def box30373_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram75_left.bind (run row30373Orientation.signs 28 0xa594a57474a2a592a972a9425431423131503120921042a7a2974395729532959753a9425431423131909250325091503150215095309510))).map Grid.toRows)
private def box30373_12_gram76_run0 : Option (Grid 12) := box30373_12_gram76_run0Rows.map Grid.ofRows
private theorem box30373_12_gram76_run0_eq : (box30373_12_gram75_left.bind (run row30373Orientation.signs 28 0xa594a57474a2a592a972a9425431423131503120921042a7a2974395729532959753a9425431423131909250325091503150215095309510)) = box30373_12_gram76_run0 := by decide +kernel

private theorem box30373_12_gram76_run : box30373_12_gram75_left.bind (run row30373Orientation.signs 28 0xa594a57474a2a592a972a9425431423131503120921042a7a2974395729532959753a9425431423131909250325091503150215095309510) = box30373_12_gram76_run0 :=
  box30373_12_gram76_run0_eq

def box30373_12_gram76 : Tree 12 := .close 28 0xa594a57474a2a592a972a9425431423131503120921042a7a2974395729532959753a9425431423131909250325091503150215095309510
private theorem box30373_12_gram76_checked : box30373_12_gram76.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram76_run (by decide +kernel)

private def box30373_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram75_right.bind (run row30373Orientation.signs 28 0x42a7a2b6b2a6a27474a274b942a7ba97b297a2b672858253a9424231b780ba70312092108210b097a0978053705343924231325031502150))).map Grid.toRows)
private def box30373_12_gram77_run0 : Option (Grid 12) := box30373_12_gram77_run0Rows.map Grid.ofRows
private theorem box30373_12_gram77_run0_eq : (box30373_12_gram75_right.bind (run row30373Orientation.signs 28 0x42a7a2b6b2a6a27474a274b942a7ba97b297a2b672858253a9424231b780ba70312092108210b097a0978053705343924231325031502150)) = box30373_12_gram77_run0 := by decide +kernel

private theorem box30373_12_gram77_run : box30373_12_gram75_right.bind (run row30373Orientation.signs 28 0x42a7a2b6b2a6a27474a274b942a7ba97b297a2b672858253a9424231b780ba70312092108210b097a0978053705343924231325031502150) = box30373_12_gram77_run0 :=
  box30373_12_gram77_run0_eq

def box30373_12_gram77 : Tree 12 := .close 28 0x42a7a2b6b2a6a27474a274b942a7ba97b297a2b672858253a9424231b780ba70312092108210b097a0978053705343924231325031502150
private theorem box30373_12_gram77_checked : box30373_12_gram77.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram77_run (by decide +kernel)

def box30373_12_gram75 : Tree 12 := .split 48 0xa2b674b9b297ba80b780b480ba70b097439540958453a0815431b78084b9b0978153b431b780b1803120b0974395729584755431b78092103210b398b397b097a0974395a194809397839853745381534392b472543142313190915095109210 0 5 (123596884218576) box30373_12_gram76 box30373_12_gram77
private theorem box30373_12_gram75_checked : box30373_12_gram75.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram74_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram75_run box30373_12_gram75_left_eq box30373_12_gram75_right_eq box30373_12_gram76_checked box30373_12_gram77_checked

private def box30373_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram74_right.bind (run row30373Orientation.signs 32 0xa2b6a1844093845354314390ba804093a0814390b097a18440934081b78084b974b9b297b097639543957285b780b480b1806120821084b9b0974095817584537153b4726372543142317190b7807120312092103210a397b097a097439572958475809397839853745354313190915095109210))).map Grid.toRows)
private def box30373_12_gram78_run0 : Option (Grid 12) := box30373_12_gram78_run0Rows.map Grid.ofRows
private theorem box30373_12_gram78_run0_eq : (box30373_12_gram74_right.bind (run row30373Orientation.signs 32 0xa2b6a1844093845354314390ba804093a0814390b097a18440934081b78084b974b9b297b097639543957285b780b480b1806120821084b9b0974095817584537153b4726372543142317190b7807120312092103210a397b097a097439572958475809397839853745354313190915095109210)) = box30373_12_gram78_run0 := by decide +kernel

private def box30373_12_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram78_run0.bind (run row30373Orientation.signs 26 0xa2b6a1844093845354314390ba804093a0814390b097a18440934081b78084b974b9b297b097639543957285b780b480b1806120))).map Grid.toRows)
private def box30373_12_gram78_run32 : Option (Grid 12) := box30373_12_gram78_run32Rows.map Grid.ofRows
private theorem box30373_12_gram78_run32_eq : (box30373_12_gram78_run0.bind (run row30373Orientation.signs 26 0xa2b6a1844093845354314390ba804093a0814390b097a18440934081b78084b974b9b297b097639543957285b780b480b1806120)) = box30373_12_gram78_run32 := by decide +kernel

private theorem box30373_12_gram78_run : box30373_12_gram74_right.bind (run row30373Orientation.signs 58 0xa2b6a1844093845354314390ba804093a0814390b097a18440934081b78084b974b9b297b097639543957285b780b480b1806120821084b9b0974095817584537153b4726372543142317190b7807120312092103210a397b097a097439572958475809397839853745354313190915095109210) = box30373_12_gram78_run32 :=
  run_from_eq row30373Orientation.signs 32 26 0xa2b6a1844093845354314390ba804093a0814390b097a18440934081b78084b974b9b297b097639543957285b780b480b1806120821084b9b0974095817584537153b4726372543142317190b7807120312092103210a397b097a097439572958475809397839853745354313190915095109210 box30373_12_gram78_run0_eq (box30373_12_gram78_run32_eq)

private def box30373_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram78_run32 0 0 0 5 (123596884218576) false).map Grid.toRows)
private def box30373_12_gram78_left : Option (Grid 12) := box30373_12_gram78_leftRows.map Grid.ofRows
private theorem box30373_12_gram78_left_eq : splitChild? row30373Orientation.signs box30373_12_gram78_run32 0 0 0 5 (123596884218576) false = box30373_12_gram78_left := by decide +kernel

private def box30373_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram78_run32 0 0 0 5 (123596884218576) true).map Grid.toRows)
private def box30373_12_gram78_right : Option (Grid 12) := box30373_12_gram78_rightRows.map Grid.ofRows
private theorem box30373_12_gram78_right_eq : splitChild? row30373Orientation.signs box30373_12_gram78_run32 0 0 0 5 (123596884218576) true = box30373_12_gram78_right := by decide +kernel

private def box30373_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram78_left.bind (run row30373Orientation.signs 32 0xba6565a4b584ba74a5747483548374a2a59265826482ba62a94286b14381843154314231b780b580b4803120b21092108210321084b942a7ba97b597a297b0974395729591758175b194a9548093709397835483a5739853845371539143a592a9426132a38143813251543142314390b4803250315021509530))).map Grid.toRows)
private def box30373_12_gram79_run0 : Option (Grid 12) := box30373_12_gram79_run0Rows.map Grid.ofRows
private theorem box30373_12_gram79_run0_eq : (box30373_12_gram78_left.bind (run row30373Orientation.signs 32 0xba6565a4b584ba74a5747483548374a2a59265826482ba62a94286b14381843154314231b780b580b4803120b21092108210321084b942a7ba97b597a297b0974395729591758175b194a9548093709397835483a5739853845371539143a592a9426132a38143813251543142314390b4803250315021509530)) = box30373_12_gram79_run0 := by decide +kernel

private def box30373_12_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram79_run0.bind (run row30373Orientation.signs 29 0xba6565a4b584ba74a5747483548374a2a59265826482ba62a94286b14381843154314231b780b580b4803120b21092108210321084b942a7ba97))).map Grid.toRows)
private def box30373_12_gram79_run32 : Option (Grid 12) := box30373_12_gram79_run32Rows.map Grid.ofRows
private theorem box30373_12_gram79_run32_eq : (box30373_12_gram79_run0.bind (run row30373Orientation.signs 29 0xba6565a4b584ba74a5747483548374a2a59265826482ba62a94286b14381843154314231b780b580b4803120b21092108210321084b942a7ba97)) = box30373_12_gram79_run32 := by decide +kernel

private theorem box30373_12_gram79_run : box30373_12_gram78_left.bind (run row30373Orientation.signs 61 0xba6565a4b584ba74a5747483548374a2a59265826482ba62a94286b14381843154314231b780b580b4803120b21092108210321084b942a7ba97b597a297b0974395729591758175b194a9548093709397835483a5739853845371539143a592a9426132a38143813251543142314390b4803250315021509530) = box30373_12_gram79_run32 :=
  run_from_eq row30373Orientation.signs 32 29 0xba6565a4b584ba74a5747483548374a2a59265826482ba62a94286b14381843154314231b780b580b4803120b21092108210321084b942a7ba97b597a297b0974395729591758175b194a9548093709397835483a5739853845371539143a592a9426132a38143813251543142314390b4803250315021509530 box30373_12_gram79_run0_eq (box30373_12_gram79_run32_eq)

def box30373_12_gram79 : Tree 12 := .close 61 0xba6565a4b584ba74a5747483548374a2a59265826482ba62a94286b14381843154314231b780b580b4803120b21092108210321084b942a7ba97b597a297b0974395729591758175b194a9548093709397835483a5739853845371539143a592a9426132a38143813251543142314390b4803250315021509530
private theorem box30373_12_gram79_checked : box30373_12_gram79.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram78_left = true :=
  Tree.checkToFrom_close_eq box30373_12_gram79_run (by decide +kernel)

private def box30373_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram78_right.bind (run row30373Orientation.signs 32 0x409390434392408142314321921042a7a2b67285817582537153ba80712031208210321074b9b297b097a0977285809397839853825380537053325021509510))).map Grid.toRows)
private def box30373_12_gram80_run0 : Option (Grid 12) := box30373_12_gram80_run0Rows.map Grid.ofRows
private theorem box30373_12_gram80_run0_eq : (box30373_12_gram78_right.bind (run row30373Orientation.signs 32 0x409390434392408142314321921042a7a2b67285817582537153ba80712031208210321074b9b297b097a0977285809397839853825380537053325021509510)) = box30373_12_gram80_run0 := by decide +kernel

private theorem box30373_12_gram80_run : box30373_12_gram78_right.bind (run row30373Orientation.signs 32 0x409390434392408142314321921042a7a2b67285817582537153ba80712031208210321074b9b297b097a0977285809397839853825380537053325021509510) = box30373_12_gram80_run0 :=
  box30373_12_gram80_run0_eq

def box30373_12_gram80 : Tree 12 := .close 32 0x409390434392408142314321921042a7a2b67285817582537153ba80712031208210321074b9b297b097a0977285809397839853825380537053325021509510
private theorem box30373_12_gram80_checked : box30373_12_gram80.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram80_run (by decide +kernel)

def box30373_12_gram78 : Tree 12 := .split 58 0xa2b6a1844093845354314390ba804093a0814390b097a18440934081b78084b974b9b297b097639543957285b780b480b1806120821084b9b0974095817584537153b4726372543142317190b7807120312092103210a397b097a097439572958475809397839853745354313190915095109210 0 5 (123596884218576) box30373_12_gram79 box30373_12_gram80
private theorem box30373_12_gram78_checked : box30373_12_gram78.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram74_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram78_run box30373_12_gram78_left_eq box30373_12_gram78_right_eq box30373_12_gram79_checked box30373_12_gram80_checked

def box30373_12_gram74 : Tree 12 := .split 31 0x43955431b7805410409374924392a97242314392b1724231439031209510921042103210b297b197b0978093409397839853439031903250915021509510 0 9 (203505245931867) box30373_12_gram75 box30373_12_gram78
private theorem box30373_12_gram74_checked : box30373_12_gram74.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram74_run box30373_12_gram74_left_eq box30373_12_gram74_right_eq box30373_12_gram75_checked box30373_12_gram78_checked

private def box30373_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram73_right.bind (run row30373Orientation.signs 32 0x42a7a2b64231ba7074b9b297b097a09772859783985382534392b4727432a0814231b780951092108210b297b097a1949783985372538153805370534392a972423143903250915031502150953092104210))).map Grid.toRows)
private def box30373_12_gram81_run0 : Option (Grid 12) := box30373_12_gram81_run0Rows.map Grid.ofRows
private theorem box30373_12_gram81_run0_eq : (box30373_12_gram73_right.bind (run row30373Orientation.signs 32 0x42a7a2b64231ba7074b9b297b097a09772859783985382534392b4727432a0814231b780951092108210b297b097a1949783985372538153805370534392a972423143903250915031502150953092104210)) = box30373_12_gram81_run0 := by decide +kernel

private def box30373_12_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram81_run0.bind (run row30373Orientation.signs 9 0x42a7a2b64231ba7074b9b297b097a0977285))).map Grid.toRows)
private def box30373_12_gram81_run32 : Option (Grid 12) := box30373_12_gram81_run32Rows.map Grid.ofRows
private theorem box30373_12_gram81_run32_eq : (box30373_12_gram81_run0.bind (run row30373Orientation.signs 9 0x42a7a2b64231ba7074b9b297b097a0977285)) = box30373_12_gram81_run32 := by decide +kernel

private theorem box30373_12_gram81_run : box30373_12_gram73_right.bind (run row30373Orientation.signs 41 0x42a7a2b64231ba7074b9b297b097a09772859783985382534392b4727432a0814231b780951092108210b297b097a1949783985372538153805370534392a972423143903250915031502150953092104210) = box30373_12_gram81_run32 :=
  run_from_eq row30373Orientation.signs 32 9 0x42a7a2b64231ba7074b9b297b097a09772859783985382534392b4727432a0814231b780951092108210b297b097a1949783985372538153805370534392a972423143903250915031502150953092104210 box30373_12_gram81_run0_eq (box30373_12_gram81_run32_eq)

def box30373_12_gram81 : Tree 12 := .close 41 0x42a7a2b64231ba7074b9b297b097a09772859783985382534392b4727432a0814231b780951092108210b297b097a1949783985372538153805370534392a972423143903250915031502150953092104210
private theorem box30373_12_gram81_checked : box30373_12_gram81.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram73_right = true :=
  Tree.checkToFrom_close_eq box30373_12_gram81_run (by decide +kernel)

def box30373_12_gram73 : Tree 12 := .split 11 0x40939172439092104093917243909210409391729210 0 5 (127707625400597) box30373_12_gram74 box30373_12_gram81
private theorem box30373_12_gram73_checked : box30373_12_gram73.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram73_run box30373_12_gram73_left_eq box30373_12_gram73_right_eq box30373_12_gram74_checked box30373_12_gram81_checked

def box30373_12_gram67 : Tree 12 := .split 6 0x958398707120705340512150 0 9 (198419941935094) box30373_12_gram68 box30373_12_gram73
private theorem box30373_12_gram67_checked : box30373_12_gram67.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram67_run box30373_12_gram67_left_eq box30373_12_gram67_right_eq box30373_12_gram68_checked box30373_12_gram73_checked

def box30373_12_gram61 : Tree 12 := .split 1 0x9130 0 5 (119486143036555) box30373_12_gram62 box30373_12_gram67
theorem box30373_12_gram61_checked : box30373_12_gram61.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram61_run box30373_12_gram61_left_eq box30373_12_gram61_right_eq box30373_12_gram62_checked box30373_12_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
