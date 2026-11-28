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
private def box30373_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram57_left.bind (run row30373Orientation.signs 4 0x8093958398709210))).map Grid.toRows)
private def box30373_13_gram58_run0 : Option (Grid 12) := box30373_13_gram58_run0Rows.map Grid.ofRows
private theorem box30373_13_gram58_run0_eq : (box30373_13_gram57_left.bind (run row30373Orientation.signs 4 0x8093958398709210)) = box30373_13_gram58_run0 := by decide +kernel

private theorem box30373_13_gram58_run : box30373_13_gram57_left.bind (run row30373Orientation.signs 4 0x8093958398709210) = box30373_13_gram58_run0 :=
  box30373_13_gram58_run0_eq

private def box30373_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram58_run0 0 0 0 5 (118873154208745) false).map Grid.toRows)
private def box30373_13_gram58_left : Option (Grid 12) := box30373_13_gram58_leftRows.map Grid.ofRows
private theorem box30373_13_gram58_left_eq : splitChild? row30373Orientation.signs box30373_13_gram58_run0 0 0 0 5 (118873154208745) false = box30373_13_gram58_left := by decide +kernel

private def box30373_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram58_run0 0 0 0 5 (118873154208745) true).map Grid.toRows)
private def box30373_13_gram58_right : Option (Grid 12) := box30373_13_gram58_rightRows.map Grid.ofRows
private theorem box30373_13_gram58_right_eq : splitChild? row30373Orientation.signs box30373_13_gram58_run0 0 0 0 5 (118873154208745) true = box30373_13_gram58_right := by decide +kernel

private def box30373_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram58_left.bind (run row30373Orientation.signs 32 0xb397b0974392a0814231b780b398b0977285a19482534392a97254324231b7803210b097a276769243924231b78092703150b0977285825331524390b78032503285978398537053b172b15240913190b58071808250915081509510921082104210b597b297b097708597839853805391529250215095309510))).map Grid.toRows)
private def box30373_13_gram59_run0 : Option (Grid 12) := box30373_13_gram59_run0Rows.map Grid.ofRows
private theorem box30373_13_gram59_run0_eq : (box30373_13_gram58_left.bind (run row30373Orientation.signs 32 0xb397b0974392a0814231b780b398b0977285a19482534392a97254324231b7803210b097a276769243924231b78092703150b0977285825331524390b78032503285978398537053b172b15240913190b58071808250915081509510921082104210b597b297b097708597839853805391529250215095309510)) = box30373_13_gram59_run0 := by decide +kernel

private def box30373_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram59_run0.bind (run row30373Orientation.signs 29 0xb397b0974392a0814231b780b398b0977285a19482534392a97254324231b7803210b097a276769243924231b78092703150b097728582533152))).map Grid.toRows)
private def box30373_13_gram59_run32 : Option (Grid 12) := box30373_13_gram59_run32Rows.map Grid.ofRows
private theorem box30373_13_gram59_run32_eq : (box30373_13_gram59_run0.bind (run row30373Orientation.signs 29 0xb397b0974392a0814231b780b398b0977285a19482534392a97254324231b7803210b097a276769243924231b78092703150b097728582533152)) = box30373_13_gram59_run32 := by decide +kernel

private theorem box30373_13_gram59_run : box30373_13_gram58_left.bind (run row30373Orientation.signs 61 0xb397b0974392a0814231b780b398b0977285a19482534392a97254324231b7803210b097a276769243924231b78092703150b0977285825331524390b78032503285978398537053b172b15240913190b58071808250915081509510921082104210b597b297b097708597839853805391529250215095309510) = box30373_13_gram59_run32 :=
  run_from_eq row30373Orientation.signs 32 29 0xb397b0974392a0814231b780b398b0977285a19482534392a97254324231b7803210b097a276769243924231b78092703150b0977285825331524390b78032503285978398537053b172b15240913190b58071808250915081509510921082104210b597b297b097708597839853805391529250215095309510 box30373_13_gram59_run0_eq (box30373_13_gram59_run32_eq)

private def box30373_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram59_run32 0 0 0 9 (178727744134877) false).map Grid.toRows)
private def box30373_13_gram59_left : Option (Grid 12) := box30373_13_gram59_leftRows.map Grid.ofRows
private theorem box30373_13_gram59_left_eq : splitChild? row30373Orientation.signs box30373_13_gram59_run32 0 0 0 9 (178727744134877) false = box30373_13_gram59_left := by decide +kernel

private def box30373_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram59_run32 0 0 0 9 (178727744134877) true).map Grid.toRows)
private def box30373_13_gram59_right : Option (Grid 12) := box30373_13_gram59_rightRows.map Grid.ofRows
private theorem box30373_13_gram59_right_eq : splitChild? row30373Orientation.signs box30373_13_gram59_run32 0 0 0 9 (178727744134877) true = box30373_13_gram59_right := by decide +kernel

private def box30373_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram59_left.bind (run row30373Orientation.signs 32 0x74a2749242a7a2b6ba8074b9b097a084a072b780b48084b9b097a2b684534392b431843154314231ba80b780b18084109210b398b397b297b09780934093978398538153849243925432409142313190b7809530913095109210))).map Grid.toRows)
private def box30373_13_gram60_run0 : Option (Grid 12) := box30373_13_gram60_run0Rows.map Grid.ofRows
private theorem box30373_13_gram60_run0_eq : (box30373_13_gram59_left.bind (run row30373Orientation.signs 32 0x74a2749242a7a2b6ba8074b9b097a084a072b780b48084b9b097a2b684534392b431843154314231ba80b780b18084109210b398b397b297b09780934093978398538153849243925432409142313190b7809530913095109210)) = box30373_13_gram60_run0 := by decide +kernel

private def box30373_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram60_run0.bind (run row30373Orientation.signs 13 0x74a2749242a7a2b6ba8074b9b097a084a072b780b48084b9b097))).map Grid.toRows)
private def box30373_13_gram60_run32 : Option (Grid 12) := box30373_13_gram60_run32Rows.map Grid.ofRows
private theorem box30373_13_gram60_run32_eq : (box30373_13_gram60_run0.bind (run row30373Orientation.signs 13 0x74a2749242a7a2b6ba8074b9b097a084a072b780b48084b9b097)) = box30373_13_gram60_run32 := by decide +kernel

private theorem box30373_13_gram60_run : box30373_13_gram59_left.bind (run row30373Orientation.signs 45 0x74a2749242a7a2b6ba8074b9b097a084a072b780b48084b9b097a2b684534392b431843154314231ba80b780b18084109210b398b397b297b09780934093978398538153849243925432409142313190b7809530913095109210) = box30373_13_gram60_run32 :=
  run_from_eq row30373Orientation.signs 32 13 0x74a2749242a7a2b6ba8074b9b097a084a072b780b48084b9b097a2b684534392b431843154314231ba80b780b18084109210b398b397b297b09780934093978398538153849243925432409142313190b7809530913095109210 box30373_13_gram60_run0_eq (box30373_13_gram60_run32_eq)

def box30373_13_gram60 : Tree 12 := .close 45 0x74a2749242a7a2b6ba8074b9b097a084a072b780b48084b9b097a2b684534392b431843154314231ba80b780b18084109210b398b397b297b09780934093978398538153849243925432409142313190b7809530913095109210
private theorem box30373_13_gram60_checked : box30373_13_gram60.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram60_run (by decide +kernel)

private def box30373_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram59_right.bind (run row30373Orientation.signs 32 0xa97474a27492a972a94242a7a2b6ba94a972ba80b48084b974b9b297b097a2b6a0844093978398538453439242315490ba80b7809270b4509510921084b9b297b097a097a08484938093409397839853b453849243914091543142313190b780b58092709530913095109210))).map Grid.toRows)
private def box30373_13_gram61_run0 : Option (Grid 12) := box30373_13_gram61_run0Rows.map Grid.ofRows
private theorem box30373_13_gram61_run0_eq : (box30373_13_gram59_right.bind (run row30373Orientation.signs 32 0xa97474a27492a972a94242a7a2b6ba94a972ba80b48084b974b9b297b097a2b6a0844093978398538453439242315490ba80b7809270b4509510921084b9b297b097a097a08484938093409397839853b453849243914091543142313190b780b58092709530913095109210)) = box30373_13_gram61_run0 := by decide +kernel

private def box30373_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram61_run0.bind (run row30373Orientation.signs 22 0xa97474a27492a972a94242a7a2b6ba94a972ba80b48084b974b9b297b097a2b6a08440939783985384534392))).map Grid.toRows)
private def box30373_13_gram61_run32 : Option (Grid 12) := box30373_13_gram61_run32Rows.map Grid.ofRows
private theorem box30373_13_gram61_run32_eq : (box30373_13_gram61_run0.bind (run row30373Orientation.signs 22 0xa97474a27492a972a94242a7a2b6ba94a972ba80b48084b974b9b297b097a2b6a08440939783985384534392)) = box30373_13_gram61_run32 := by decide +kernel

private theorem box30373_13_gram61_run : box30373_13_gram59_right.bind (run row30373Orientation.signs 54 0xa97474a27492a972a94242a7a2b6ba94a972ba80b48084b974b9b297b097a2b6a0844093978398538453439242315490ba80b7809270b4509510921084b9b297b097a097a08484938093409397839853b453849243914091543142313190b780b58092709530913095109210) = box30373_13_gram61_run32 :=
  run_from_eq row30373Orientation.signs 32 22 0xa97474a27492a972a94242a7a2b6ba94a972ba80b48084b974b9b297b097a2b6a0844093978398538453439242315490ba80b7809270b4509510921084b9b297b097a097a08484938093409397839853b453849243914091543142313190b780b58092709530913095109210 box30373_13_gram61_run0_eq (box30373_13_gram61_run32_eq)

def box30373_13_gram61 : Tree 12 := .close 54 0xa97474a27492a972a94242a7a2b6ba94a972ba80b48084b974b9b297b097a2b6a0844093978398538453439242315490ba80b7809270b4509510921084b9b297b097a097a08484938093409397839853b453849243914091543142313190b780b58092709530913095109210
private theorem box30373_13_gram61_checked : box30373_13_gram61.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram61_run (by decide +kernel)

def box30373_13_gram59 : Tree 12 := .split 61 0xb397b0974392a0814231b780b398b0977285a19482534392a97254324231b7803210b097a276769243924231b78092703150b0977285825331524390b78032503285978398537053b172b15240913190b58071808250915081509510921082104210b597b297b097708597839853805391529250215095309510 0 9 (178727744134877) box30373_13_gram60 box30373_13_gram61
private theorem box30373_13_gram59_checked : box30373_13_gram59.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram59_run box30373_13_gram59_left_eq box30373_13_gram59_right_eq box30373_13_gram60_checked box30373_13_gram61_checked

private def box30373_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram58_right.bind (run row30373Orientation.signs 12 0xa97291729210a27676959172827071207053405121509530))).map Grid.toRows)
private def box30373_13_gram62_run0 : Option (Grid 12) := box30373_13_gram62_run0Rows.map Grid.ofRows
private theorem box30373_13_gram62_run0_eq : (box30373_13_gram58_right.bind (run row30373Orientation.signs 12 0xa97291729210a27676959172827071207053405121509530)) = box30373_13_gram62_run0 := by decide +kernel

private theorem box30373_13_gram62_run : box30373_13_gram58_right.bind (run row30373Orientation.signs 12 0xa97291729210a27676959172827071207053405121509530) = box30373_13_gram62_run0 :=
  box30373_13_gram62_run0_eq

private def box30373_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram62_run0 0 0 0 9 (178727744134877) false).map Grid.toRows)
private def box30373_13_gram62_left : Option (Grid 12) := box30373_13_gram62_leftRows.map Grid.ofRows
private theorem box30373_13_gram62_left_eq : splitChild? row30373Orientation.signs box30373_13_gram62_run0 0 0 0 9 (178727744134877) false = box30373_13_gram62_left := by decide +kernel

private def box30373_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram62_run0 0 0 0 9 (178727744134877) true).map Grid.toRows)
private def box30373_13_gram62_right : Option (Grid 12) := box30373_13_gram62_rightRows.map Grid.ofRows
private theorem box30373_13_gram62_right_eq : splitChild? row30373Orientation.signs box30373_13_gram62_run0 0 0 0 9 (178727744134877) true = box30373_13_gram62_right := by decide +kernel

private def box30373_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram62_left.bind (run row30373Orientation.signs 32 0xa2b6a072a081ba70a2b6a194a972a072b780ba70b097a2b6a072ba70a2b6a072ba80a2b6a072ba80b780a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b67285ba80b7808250b297b097b7808270b0977285a081b78092108210b097a097a194809370939783985391509530))).map Grid.toRows)
private def box30373_13_gram63_run0 : Option (Grid 12) := box30373_13_gram63_run0Rows.map Grid.ofRows
private theorem box30373_13_gram63_run0_eq : (box30373_13_gram62_left.bind (run row30373Orientation.signs 32 0xa2b6a072a081ba70a2b6a194a972a072b780ba70b097a2b6a072ba70a2b6a072ba80a2b6a072ba80b780a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b67285ba80b7808250b297b097b7808270b0977285a081b78092108210b097a097a194809370939783985391509530)) = box30373_13_gram63_run0 := by decide +kernel

private def box30373_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram63_run0.bind (run row30373Orientation.signs 23 0xa2b6a072a081ba70a2b6a194a972a072b780ba70b097a2b6a072ba70a2b6a072ba80a2b6a072ba80b780a2b6a072))).map Grid.toRows)
private def box30373_13_gram63_run32 : Option (Grid 12) := box30373_13_gram63_run32Rows.map Grid.ofRows
private theorem box30373_13_gram63_run32_eq : (box30373_13_gram63_run0.bind (run row30373Orientation.signs 23 0xa2b6a072a081ba70a2b6a194a972a072b780ba70b097a2b6a072ba70a2b6a072ba80a2b6a072ba80b780a2b6a072)) = box30373_13_gram63_run32 := by decide +kernel

private theorem box30373_13_gram63_run : box30373_13_gram62_left.bind (run row30373Orientation.signs 55 0xa2b6a072a081ba70a2b6a194a972a072b780ba70b097a2b6a072ba70a2b6a072ba80a2b6a072ba80b780a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b67285ba80b7808250b297b097b7808270b0977285a081b78092108210b097a097a194809370939783985391509530) = box30373_13_gram63_run32 :=
  run_from_eq row30373Orientation.signs 32 23 0xa2b6a072a081ba70a2b6a194a972a072b780ba70b097a2b6a072ba70a2b6a072ba80a2b6a072ba80b780a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b67285ba80b7808250b297b097b7808270b0977285a081b78092108210b097a097a194809370939783985391509530 box30373_13_gram63_run0_eq (box30373_13_gram63_run32_eq)

private def box30373_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram63_run32 0 0 0 5 (126886712420066) false).map Grid.toRows)
private def box30373_13_gram63_left : Option (Grid 12) := box30373_13_gram63_leftRows.map Grid.ofRows
private theorem box30373_13_gram63_left_eq : splitChild? row30373Orientation.signs box30373_13_gram63_run32 0 0 0 5 (126886712420066) false = box30373_13_gram63_left := by decide +kernel

private def box30373_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram63_run32 0 0 0 5 (126886712420066) true).map Grid.toRows)
private def box30373_13_gram63_right : Option (Grid 12) := box30373_13_gram63_rightRows.map Grid.ofRows
private theorem box30373_13_gram63_right_eq : splitChild? row30373Orientation.signs box30373_13_gram63_run32 0 0 0 5 (126886712420066) true = box30373_13_gram63_right := by decide +kernel

private def box30373_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram63_left.bind (run row30373Orientation.signs 18 0x71a2a28171808150a1207120a2b67285a19480939853a972ba70a9708250915021509530))).map Grid.toRows)
private def box30373_13_gram64_run0 : Option (Grid 12) := box30373_13_gram64_run0Rows.map Grid.ofRows
private theorem box30373_13_gram64_run0_eq : (box30373_13_gram63_left.bind (run row30373Orientation.signs 18 0x71a2a28171808150a1207120a2b67285a19480939853a972ba70a9708250915021509530)) = box30373_13_gram64_run0 := by decide +kernel

private theorem box30373_13_gram64_run : box30373_13_gram63_left.bind (run row30373Orientation.signs 18 0x71a2a28171808150a1207120a2b67285a19480939853a972ba70a9708250915021509530) = box30373_13_gram64_run0 :=
  box30373_13_gram64_run0_eq

def box30373_13_gram64 : Tree 12 := .close 18 0x71a2a28171808150a1207120a2b67285a19480939853a972ba70a9708250915021509530
private theorem box30373_13_gram64_checked : box30373_13_gram64.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram64_run (by decide +kernel)

private def box30373_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram63_right.bind (run row30373Orientation.signs 14 0x21a77285a19482537153a9727180925032509150315021509530a120))).map Grid.toRows)
private def box30373_13_gram65_run0 : Option (Grid 12) := box30373_13_gram65_run0Rows.map Grid.ofRows
private theorem box30373_13_gram65_run0_eq : (box30373_13_gram63_right.bind (run row30373Orientation.signs 14 0x21a77285a19482537153a9727180925032509150315021509530a120)) = box30373_13_gram65_run0 := by decide +kernel

private theorem box30373_13_gram65_run : box30373_13_gram63_right.bind (run row30373Orientation.signs 14 0x21a77285a19482537153a9727180925032509150315021509530a120) = box30373_13_gram65_run0 :=
  box30373_13_gram65_run0_eq

def box30373_13_gram65 : Tree 12 := .close 14 0x21a77285a19482537153a9727180925032509150315021509530a120
private theorem box30373_13_gram65_checked : box30373_13_gram65.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram65_run (by decide +kernel)

def box30373_13_gram63 : Tree 12 := .split 55 0xa2b6a072a081ba70a2b6a194a972a072b780ba70b097a2b6a072ba70a2b6a072ba80a2b6a072ba80b780a2b6a072ba80a2b6a072ba80a2b6a072ba80b097a2b67285ba80b7808250b297b097b7808270b0977285a081b78092108210b097a097a194809370939783985391509530 0 5 (126886712420066) box30373_13_gram64 box30373_13_gram65
private theorem box30373_13_gram63_checked : box30373_13_gram63.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram63_run box30373_13_gram63_left_eq box30373_13_gram63_right_eq box30373_13_gram64_checked box30373_13_gram65_checked

private def box30373_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram62_right.bind (run row30373Orientation.signs 24 0xa9724390b780b097b780b09740934390b780b0974093a0814390b78092104210b097a194409397839853439091509510))).map Grid.toRows)
private def box30373_13_gram66_run0 : Option (Grid 12) := box30373_13_gram66_run0Rows.map Grid.ofRows
private theorem box30373_13_gram66_run0_eq : (box30373_13_gram62_right.bind (run row30373Orientation.signs 24 0xa9724390b780b097b780b09740934390b780b0974093a0814390b78092104210b097a194409397839853439091509510)) = box30373_13_gram66_run0 := by decide +kernel

private theorem box30373_13_gram66_run : box30373_13_gram62_right.bind (run row30373Orientation.signs 24 0xa9724390b780b097b780b09740934390b780b0974093a0814390b78092104210b097a194409397839853439091509510) = box30373_13_gram66_run0 :=
  box30373_13_gram66_run0_eq

private def box30373_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram66_run0 0 0 0 5 (126886712420066) false).map Grid.toRows)
private def box30373_13_gram66_left : Option (Grid 12) := box30373_13_gram66_leftRows.map Grid.ofRows
private theorem box30373_13_gram66_left_eq : splitChild? row30373Orientation.signs box30373_13_gram66_run0 0 0 0 5 (126886712420066) false = box30373_13_gram66_left := by decide +kernel

private def box30373_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram66_run0 0 0 0 5 (126886712420066) true).map Grid.toRows)
private def box30373_13_gram66_right : Option (Grid 12) := box30373_13_gram66_rightRows.map Grid.ofRows
private theorem box30373_13_gram66_right_eq : splitChild? row30373Orientation.signs box30373_13_gram66_run0 0 0 0 5 (126886712420066) true = box30373_13_gram66_right := by decide +kernel

private def box30373_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram66_left.bind (run row30373Orientation.signs 32 0x91a4a194a972a072a120a2b6ba70a072a2b6ba70a072a2b6ba80ba70a072a2b6ba80ba70a072b097a2b67285a081ba80b78071208210b297b097a194a972a081b7808250815092108210b097a097a194809397839853915021509510))).map Grid.toRows)
private def box30373_13_gram67_run0 : Option (Grid 12) := box30373_13_gram67_run0Rows.map Grid.ofRows
private theorem box30373_13_gram67_run0_eq : (box30373_13_gram66_left.bind (run row30373Orientation.signs 32 0x91a4a194a972a072a120a2b6ba70a072a2b6ba70a072a2b6ba80ba70a072a2b6ba80ba70a072b097a2b67285a081ba80b78071208210b297b097a194a972a081b7808250815092108210b097a097a194809397839853915021509510)) = box30373_13_gram67_run0 := by decide +kernel

private def box30373_13_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram67_run0.bind (run row30373Orientation.signs 14 0x91a4a194a972a072a120a2b6ba70a072a2b6ba70a072a2b6ba80ba70))).map Grid.toRows)
private def box30373_13_gram67_run32 : Option (Grid 12) := box30373_13_gram67_run32Rows.map Grid.ofRows
private theorem box30373_13_gram67_run32_eq : (box30373_13_gram67_run0.bind (run row30373Orientation.signs 14 0x91a4a194a972a072a120a2b6ba70a072a2b6ba70a072a2b6ba80ba70)) = box30373_13_gram67_run32 := by decide +kernel

private theorem box30373_13_gram67_run : box30373_13_gram66_left.bind (run row30373Orientation.signs 46 0x91a4a194a972a072a120a2b6ba70a072a2b6ba70a072a2b6ba80ba70a072a2b6ba80ba70a072b097a2b67285a081ba80b78071208210b297b097a194a972a081b7808250815092108210b097a097a194809397839853915021509510) = box30373_13_gram67_run32 :=
  run_from_eq row30373Orientation.signs 32 14 0x91a4a194a972a072a120a2b6ba70a072a2b6ba70a072a2b6ba80ba70a072a2b6ba80ba70a072b097a2b67285a081ba80b78071208210b297b097a194a972a081b7808250815092108210b097a097a194809397839853915021509510 box30373_13_gram67_run0_eq (box30373_13_gram67_run32_eq)

private def box30373_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram67_run32 0 0 0 9 (183766451084993) false).map Grid.toRows)
private def box30373_13_gram67_left : Option (Grid 12) := box30373_13_gram67_leftRows.map Grid.ofRows
private theorem box30373_13_gram67_left_eq : splitChild? row30373Orientation.signs box30373_13_gram67_run32 0 0 0 9 (183766451084993) false = box30373_13_gram67_left := by decide +kernel

private def box30373_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram67_run32 0 0 0 9 (183766451084993) true).map Grid.toRows)
private def box30373_13_gram67_right : Option (Grid 12) := box30373_13_gram67_rightRows.map Grid.ofRows
private theorem box30373_13_gram67_right_eq : splitChild? row30373Orientation.signs box30373_13_gram67_run32 0 0 0 9 (183766451084993) true = box30373_13_gram67_right := by decide +kernel

private def box30373_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram67_left.bind (run row30373Orientation.signs 6 0x715371a2a28171903190a120))).map Grid.toRows)
private def box30373_13_gram68_run0 : Option (Grid 12) := box30373_13_gram68_run0Rows.map Grid.ofRows
private theorem box30373_13_gram68_run0_eq : (box30373_13_gram67_left.bind (run row30373Orientation.signs 6 0x715371a2a28171903190a120)) = box30373_13_gram68_run0 := by decide +kernel

private theorem box30373_13_gram68_run : box30373_13_gram67_left.bind (run row30373Orientation.signs 6 0x715371a2a28171903190a120) = box30373_13_gram68_run0 :=
  box30373_13_gram68_run0_eq

def box30373_13_gram68 : Tree 12 := .close 6 0x715371a2a28171903190a120
private theorem box30373_13_gram68_checked : box30373_13_gram68.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram68_run (by decide +kernel)

private def box30373_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram67_right.bind (run row30373Orientation.signs 6 0x715371a2a28171903190a120))).map Grid.toRows)
private def box30373_13_gram69_run0 : Option (Grid 12) := box30373_13_gram69_run0Rows.map Grid.ofRows
private theorem box30373_13_gram69_run0_eq : (box30373_13_gram67_right.bind (run row30373Orientation.signs 6 0x715371a2a28171903190a120)) = box30373_13_gram69_run0 := by decide +kernel

private theorem box30373_13_gram69_run : box30373_13_gram67_right.bind (run row30373Orientation.signs 6 0x715371a2a28171903190a120) = box30373_13_gram69_run0 :=
  box30373_13_gram69_run0_eq

def box30373_13_gram69 : Tree 12 := .close 6 0x715371a2a28171903190a120
private theorem box30373_13_gram69_checked : box30373_13_gram69.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram69_run (by decide +kernel)

def box30373_13_gram67 : Tree 12 := .split 46 0x91a4a194a972a072a120a2b6ba70a072a2b6ba70a072a2b6ba80ba70a072a2b6ba80ba70a072b097a2b67285a081ba80b78071208210b297b097a194a972a081b7808250815092108210b097a097a194809397839853915021509510 0 9 (183766451084993) box30373_13_gram68 box30373_13_gram69
private theorem box30373_13_gram67_checked : box30373_13_gram67.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram67_run box30373_13_gram67_left_eq box30373_13_gram67_right_eq box30373_13_gram68_checked box30373_13_gram69_checked

private def box30373_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram66_right.bind (run row30373Orientation.signs 31 0xa972a94242319270921042a7a2b67285749243924231ba70b2709270913092108210b097a097728597839853825380537053439242313250315021509530))).map Grid.toRows)
private def box30373_13_gram70_run0 : Option (Grid 12) := box30373_13_gram70_run0Rows.map Grid.ofRows
private theorem box30373_13_gram70_run0_eq : (box30373_13_gram66_right.bind (run row30373Orientation.signs 31 0xa972a94242319270921042a7a2b67285749243924231ba70b2709270913092108210b097a097728597839853825380537053439242313250315021509530)) = box30373_13_gram70_run0 := by decide +kernel

private theorem box30373_13_gram70_run : box30373_13_gram66_right.bind (run row30373Orientation.signs 31 0xa972a94242319270921042a7a2b67285749243924231ba70b2709270913092108210b097a097728597839853825380537053439242313250315021509530) = box30373_13_gram70_run0 :=
  box30373_13_gram70_run0_eq

def box30373_13_gram70 : Tree 12 := .close 31 0xa972a94242319270921042a7a2b67285749243924231ba70b2709270913092108210b097a097728597839853825380537053439242313250315021509530
private theorem box30373_13_gram70_checked : box30373_13_gram70.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram70_run (by decide +kernel)

def box30373_13_gram66 : Tree 12 := .split 24 0xa9724390b780b097b780b09740934390b780b0974093a0814390b78092104210b097a194409397839853439091509510 0 5 (126886712420066) box30373_13_gram67 box30373_13_gram70
private theorem box30373_13_gram66_checked : box30373_13_gram66.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram62_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram66_run box30373_13_gram66_left_eq box30373_13_gram66_right_eq box30373_13_gram67_checked box30373_13_gram70_checked

def box30373_13_gram62 : Tree 12 := .split 12 0xa97291729210a27676959172827071207053405121509530 0 9 (178727744134877) box30373_13_gram63 box30373_13_gram66
private theorem box30373_13_gram62_checked : box30373_13_gram62.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram62_run box30373_13_gram62_left_eq box30373_13_gram62_right_eq box30373_13_gram63_checked box30373_13_gram66_checked

def box30373_13_gram58 : Tree 12 := .split 4 0x8093958398709210 0 5 (118873154208745) box30373_13_gram59 box30373_13_gram62
theorem box30373_13_gram58_checked : box30373_13_gram58.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram58_run box30373_13_gram58_left_eq box30373_13_gram58_right_eq box30373_13_gram59_checked box30373_13_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
