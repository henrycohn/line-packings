module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21113 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21113_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21113Pattern row21113Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box21113_7_start : Option (Grid 12) := box21113_7_startRows.map Grid.ofRows
private theorem box21113_7_start_eq : (some (angleStart row21113Pattern row21113Cuts (208221114021707, 208590549928640))) = box21113_7_start := by decide +kernel

private def box21113_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_start.bind (run row21113Orientation.signs 3 0x614054206310))).map Grid.toRows)
private def box21113_7_gram0_run0 : Option (Grid 12) := box21113_7_gram0_run0Rows.map Grid.ofRows
private theorem box21113_7_gram0_run0_eq : (box21113_7_start.bind (run row21113Orientation.signs 3 0x614054206310)) = box21113_7_gram0_run0 := by decide +kernel

private theorem box21113_7_gram0_run : box21113_7_start.bind (run row21113Orientation.signs 3 0x614054206310) = box21113_7_gram0_run0 :=
  box21113_7_gram0_run0_eq

private def box21113_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_7_gram0_run0 0 0 1 2 (85844178208069) false).map Grid.toRows)
private def box21113_7_gram0_left : Option (Grid 12) := box21113_7_gram0_leftRows.map Grid.ofRows
private theorem box21113_7_gram0_left_eq : splitChild? row21113Orientation.signs box21113_7_gram0_run0 0 0 1 2 (85844178208069) false = box21113_7_gram0_left := by decide +kernel

private def box21113_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_7_gram0_run0 0 0 1 2 (85844178208069) true).map Grid.toRows)
private def box21113_7_gram0_right : Option (Grid 12) := box21113_7_gram0_rightRows.map Grid.ofRows
private theorem box21113_7_gram0_right_eq : splitChild? row21113Orientation.signs box21113_7_gram0_run0 0 0 1 2 (85844178208069) true = box21113_7_gram0_right := by decide +kernel

private def box21113_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram0_left.bind (run row21113Orientation.signs 32 0x21b5b1a54253a1526052b26153216140a2b521b565436052b261b251532163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b565436052b261b2515321502163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b5654360a2b261a05153215021634061405410a2b521b560a2a162b261b251a05150216140a2b5215360a2a152b251a0515321a2b52153a162b261b251325153215021))).map Grid.toRows)
private def box21113_7_gram1_run0 : Option (Grid 12) := box21113_7_gram1_run0Rows.map Grid.ofRows
private theorem box21113_7_gram1_run0_eq : (box21113_7_gram0_left.bind (run row21113Orientation.signs 32 0x21b5b1a54253a1526052b26153216140a2b521b565436052b261b251532163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b565436052b261b2515321502163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b5654360a2b261a05153215021634061405410a2b521b560a2a162b261b251a05150216140a2b5215360a2a152b251a0515321a2b52153a162b261b251325153215021)) = box21113_7_gram1_run0 := by decide +kernel

private def box21113_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram1_run0.bind (run row21113Orientation.signs 32 0x21b5b1a54253a1526052b26153216140a2b521b565436052b261b251532163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b565436052b261b2515321502163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b56543))).map Grid.toRows)
private def box21113_7_gram1_run32 : Option (Grid 12) := box21113_7_gram1_run32Rows.map Grid.ofRows
private theorem box21113_7_gram1_run32_eq : (box21113_7_gram1_run0.bind (run row21113Orientation.signs 32 0x21b5b1a54253a1526052b26153216140a2b521b565436052b261b251532163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b565436052b261b2515321502163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b56543)) = box21113_7_gram1_run32 := by decide +kernel

private def box21113_7_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram1_run32.bind (run row21113Orientation.signs 22 0x21b5b1a54253a1526052b26153216140a2b521b565436052b261b251532163406140541021b5b1a56543a152))).map Grid.toRows)
private def box21113_7_gram1_run64 : Option (Grid 12) := box21113_7_gram1_run64Rows.map Grid.ofRows
private theorem box21113_7_gram1_run64_eq : (box21113_7_gram1_run32.bind (run row21113Orientation.signs 22 0x21b5b1a54253a1526052b26153216140a2b521b565436052b261b251532163406140541021b5b1a56543a152)) = box21113_7_gram1_run64 := by decide +kernel

private theorem box21113_7_gram1_run : box21113_7_gram0_left.bind (run row21113Orientation.signs 86 0x21b5b1a54253a1526052b26153216140a2b521b565436052b261b251532163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b565436052b261b2515321502163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b5654360a2b261a05153215021634061405410a2b521b560a2a162b261b251a05150216140a2b5215360a2a152b251a0515321a2b52153a162b261b251325153215021) = box21113_7_gram1_run64 :=
  run_from_eq row21113Orientation.signs 32 54 0x21b5b1a54253a1526052b26153216140a2b521b565436052b261b251532163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b565436052b261b2515321502163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b5654360a2b261a05153215021634061405410a2b521b560a2a162b261b251a05150216140a2b5215360a2a152b251a0515321a2b52153a162b261b251325153215021 box21113_7_gram1_run0_eq (run_from_eq row21113Orientation.signs 32 22 0x21b5b1a54253a1526052b26153216140a2b521b565436052b261b251532163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b565436052b261b2515321502163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b56543 box21113_7_gram1_run32_eq (box21113_7_gram1_run64_eq))

private def box21113_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_7_gram1_run64 0 0 1 2 (73475927559495) false).map Grid.toRows)
private def box21113_7_gram1_left : Option (Grid 12) := box21113_7_gram1_leftRows.map Grid.ofRows
private theorem box21113_7_gram1_left_eq : splitChild? row21113Orientation.signs box21113_7_gram1_run64 0 0 1 2 (73475927559495) false = box21113_7_gram1_left := by decide +kernel

private def box21113_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_7_gram1_run64 0 0 1 2 (73475927559495) true).map Grid.toRows)
private def box21113_7_gram1_right : Option (Grid 12) := box21113_7_gram1_rightRows.map Grid.ofRows
private theorem box21113_7_gram1_right_eq : splitChild? row21113Orientation.signs box21113_7_gram1_run64 0 0 1 2 (73475927559495) true = box21113_7_gram1_right := by decide +kernel

private def box21113_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram1_left.bind (run row21113Orientation.signs 32 0xb143b382b462b261b451b25154314231b321532161403210829721b5985495a392a38453a253a3b2b352b15260526542b261b2513251543142316521a321532161403210))).map Grid.toRows)
private def box21113_7_gram2_run0 : Option (Grid 12) := box21113_7_gram2_run0Rows.map Grid.ofRows
private theorem box21113_7_gram2_run0_eq : (box21113_7_gram1_left.bind (run row21113Orientation.signs 32 0xb143b382b462b261b451b25154314231b321532161403210829721b5985495a392a38453a253a3b2b352b15260526542b261b2513251543142316521a321532161403210)) = box21113_7_gram2_run0 := by decide +kernel

private def box21113_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram2_run0.bind (run row21113Orientation.signs 2 0xb143b382))).map Grid.toRows)
private def box21113_7_gram2_run32 : Option (Grid 12) := box21113_7_gram2_run32Rows.map Grid.ofRows
private theorem box21113_7_gram2_run32_eq : (box21113_7_gram2_run0.bind (run row21113Orientation.signs 2 0xb143b382)) = box21113_7_gram2_run32 := by decide +kernel

private theorem box21113_7_gram2_run : box21113_7_gram1_left.bind (run row21113Orientation.signs 34 0xb143b382b462b261b451b25154314231b321532161403210829721b5985495a392a38453a253a3b2b352b15260526542b261b2513251543142316521a321532161403210) = box21113_7_gram2_run32 :=
  run_from_eq row21113Orientation.signs 32 2 0xb143b382b462b261b451b25154314231b321532161403210829721b5985495a392a38453a253a3b2b352b15260526542b261b2513251543142316521a321532161403210 box21113_7_gram2_run0_eq (box21113_7_gram2_run32_eq)

def box21113_7_gram2 : Tree 12 := .close 34 0xb143b382b462b261b451b25154314231b321532161403210829721b5985495a392a38453a253a3b2b352b15260526542b261b2513251543142316521a321532161403210
private theorem box21113_7_gram2_checked : box21113_7_gram2.checkToFrom row21113Orientation.signs (fun _ => false) box21113_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box21113_7_gram2_run (by decide +kernel)

private def box21113_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram1_right.bind (run row21113Orientation.signs 29 0x7054a2b59354735495a3a3b2b352b1526052b261b2516521614074a96543a4626052a73263407385654363a26052543142316521a32153213210))).map Grid.toRows)
private def box21113_7_gram3_run0 : Option (Grid 12) := box21113_7_gram3_run0Rows.map Grid.ofRows
private theorem box21113_7_gram3_run0_eq : (box21113_7_gram1_right.bind (run row21113Orientation.signs 29 0x7054a2b59354735495a3a3b2b352b1526052b261b2516521614074a96543a4626052a73263407385654363a26052543142316521a32153213210)) = box21113_7_gram3_run0 := by decide +kernel

private theorem box21113_7_gram3_run : box21113_7_gram1_right.bind (run row21113Orientation.signs 29 0x7054a2b59354735495a3a3b2b352b1526052b261b2516521614074a96543a4626052a73263407385654363a26052543142316521a32153213210) = box21113_7_gram3_run0 :=
  box21113_7_gram3_run0_eq

private def box21113_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_7_gram3_run0 0 0 1 2 (79660052883782) false).map Grid.toRows)
private def box21113_7_gram3_left : Option (Grid 12) := box21113_7_gram3_leftRows.map Grid.ofRows
private theorem box21113_7_gram3_left_eq : splitChild? row21113Orientation.signs box21113_7_gram3_run0 0 0 1 2 (79660052883782) false = box21113_7_gram3_left := by decide +kernel

private def box21113_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_7_gram3_run0 0 0 1 2 (79660052883782) true).map Grid.toRows)
private def box21113_7_gram3_right : Option (Grid 12) := box21113_7_gram3_rightRows.map Grid.ofRows
private theorem box21113_7_gram3_right_eq : splitChild? row21113Orientation.signs box21113_7_gram3_run0 0 0 1 2 (79660052883782) true = box21113_7_gram3_right := by decide +kernel

private def box21113_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram3_left.bind (run row21113Orientation.signs 32 0x21b88297985495a392a38453a3b2b3528132b261b25161408297a2b585b49854935495a392a38453a3b2b462b352b1526052b261b251543142316521a321532161403210))).map Grid.toRows)
private def box21113_7_gram4_run0 : Option (Grid 12) := box21113_7_gram4_run0Rows.map Grid.ofRows
private theorem box21113_7_gram4_run0_eq : (box21113_7_gram3_left.bind (run row21113Orientation.signs 32 0x21b88297985495a392a38453a3b2b3528132b261b25161408297a2b585b49854935495a392a38453a3b2b462b352b1526052b261b251543142316521a321532161403210)) = box21113_7_gram4_run0 := by decide +kernel

private def box21113_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram4_run0.bind (run row21113Orientation.signs 2 0x21b88297))).map Grid.toRows)
private def box21113_7_gram4_run32 : Option (Grid 12) := box21113_7_gram4_run32Rows.map Grid.ofRows
private theorem box21113_7_gram4_run32_eq : (box21113_7_gram4_run0.bind (run row21113Orientation.signs 2 0x21b88297)) = box21113_7_gram4_run32 := by decide +kernel

private theorem box21113_7_gram4_run : box21113_7_gram3_left.bind (run row21113Orientation.signs 34 0x21b88297985495a392a38453a3b2b3528132b261b25161408297a2b585b49854935495a392a38453a3b2b462b352b1526052b261b251543142316521a321532161403210) = box21113_7_gram4_run32 :=
  run_from_eq row21113Orientation.signs 32 2 0x21b88297985495a392a38453a3b2b3528132b261b25161408297a2b585b49854935495a392a38453a3b2b462b352b1526052b261b251543142316521a321532161403210 box21113_7_gram4_run0_eq (box21113_7_gram4_run32_eq)

def box21113_7_gram4 : Tree 12 := .close 34 0x21b88297985495a392a38453a3b2b3528132b261b25161408297a2b585b49854935495a392a38453a3b2b462b352b1526052b261b251543142316521a321532161403210
private theorem box21113_7_gram4_checked : box21113_7_gram4.checkToFrom row21113Orientation.signs (fun _ => false) box21113_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box21113_7_gram4_run (by decide +kernel)

private def box21113_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram3_right.bind (run row21113Orientation.signs 32 0x8176617474538132713286b176b1b7818671764073407140614074a98297a4b5985495a392a3a3b260527042a7328132b2616521b4606140541074a98297a2b59854935495a392a384537453a3b2a462b352b052605276426542a7327032b261b251543142316521a3217321532150216140712042103210))).map Grid.toRows)
private def box21113_7_gram5_run0 : Option (Grid 12) := box21113_7_gram5_run0Rows.map Grid.ofRows
private theorem box21113_7_gram5_run0_eq : (box21113_7_gram3_right.bind (run row21113Orientation.signs 32 0x8176617474538132713286b176b1b7818671764073407140614074a98297a4b5985495a392a3a3b260527042a7328132b2616521b4606140541074a98297a2b59854935495a392a384537453a3b2a462b352b052605276426542a7327032b261b251543142316521a3217321532150216140712042103210)) = box21113_7_gram5_run0 := by decide +kernel

private def box21113_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram5_run0.bind (run row21113Orientation.signs 28 0x8176617474538132713286b176b1b7818671764073407140614074a98297a4b5985495a392a3a3b260527042a7328132b2616521b4606140))).map Grid.toRows)
private def box21113_7_gram5_run32 : Option (Grid 12) := box21113_7_gram5_run32Rows.map Grid.ofRows
private theorem box21113_7_gram5_run32_eq : (box21113_7_gram5_run0.bind (run row21113Orientation.signs 28 0x8176617474538132713286b176b1b7818671764073407140614074a98297a4b5985495a392a3a3b260527042a7328132b2616521b4606140)) = box21113_7_gram5_run32 := by decide +kernel

private theorem box21113_7_gram5_run : box21113_7_gram3_right.bind (run row21113Orientation.signs 60 0x8176617474538132713286b176b1b7818671764073407140614074a98297a4b5985495a392a3a3b260527042a7328132b2616521b4606140541074a98297a2b59854935495a392a384537453a3b2a462b352b052605276426542a7327032b261b251543142316521a3217321532150216140712042103210) = box21113_7_gram5_run32 :=
  run_from_eq row21113Orientation.signs 32 28 0x8176617474538132713286b176b1b7818671764073407140614074a98297a4b5985495a392a3a3b260527042a7328132b2616521b4606140541074a98297a2b59854935495a392a384537453a3b2a462b352b052605276426542a7327032b261b251543142316521a3217321532150216140712042103210 box21113_7_gram5_run0_eq (box21113_7_gram5_run32_eq)

def box21113_7_gram5 : Tree 12 := .close 60 0x8176617474538132713286b176b1b7818671764073407140614074a98297a4b5985495a392a3a3b260527042a7328132b2616521b4606140541074a98297a2b59854935495a392a384537453a3b2a462b352b052605276426542a7327032b261b251543142316521a3217321532150216140712042103210
private theorem box21113_7_gram5_checked : box21113_7_gram5.checkToFrom row21113Orientation.signs (fun _ => false) box21113_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box21113_7_gram5_run (by decide +kernel)

def box21113_7_gram3 : Tree 12 := .split 29 0x7054a2b59354735495a3a3b2b352b1526052b261b2516521614074a96543a4626052a73263407385654363a26052543142316521a32153213210 1 2 (79660052883782) box21113_7_gram4 box21113_7_gram5
private theorem box21113_7_gram3_checked : box21113_7_gram3.checkToFrom row21113Orientation.signs (fun _ => false) box21113_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box21113_7_gram3_run box21113_7_gram3_left_eq box21113_7_gram3_right_eq box21113_7_gram4_checked box21113_7_gram5_checked

def box21113_7_gram1 : Tree 12 := .split 86 0x21b5b1a54253a1526052b26153216140a2b521b565436052b261b251532163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b565436052b261b2515321502163406140541021b5b1a56543a1526052b26153215021634061405410a2b521b5654360a2b261a05153215021634061405410a2b521b560a2a162b261b251a05150216140a2b5215360a2a152b251a0515321a2b52153a162b261b251325153215021 1 2 (73475927559495) box21113_7_gram2 box21113_7_gram3
private theorem box21113_7_gram1_checked : box21113_7_gram1.checkToFrom row21113Orientation.signs (fun _ => false) box21113_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box21113_7_gram1_run box21113_7_gram1_left_eq box21113_7_gram1_right_eq box21113_7_gram2_checked box21113_7_gram3_checked

private def box21113_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram0_right.bind (run row21113Orientation.signs 18 0xa3b8a8216540213054103210b3215021213032108253a1627032b2612130321021303210))).map Grid.toRows)
private def box21113_7_gram6_run0 : Option (Grid 12) := box21113_7_gram6_run0Rows.map Grid.ofRows
private theorem box21113_7_gram6_run0_eq : (box21113_7_gram0_right.bind (run row21113Orientation.signs 18 0xa3b8a8216540213054103210b3215021213032108253a1627032b2612130321021303210)) = box21113_7_gram6_run0 := by decide +kernel

private theorem box21113_7_gram6_run : box21113_7_gram0_right.bind (run row21113Orientation.signs 18 0xa3b8a8216540213054103210b3215021213032108253a1627032b2612130321021303210) = box21113_7_gram6_run0 :=
  box21113_7_gram6_run0_eq

private def box21113_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_7_gram6_run0 0 0 1 2 (95883674724398) false).map Grid.toRows)
private def box21113_7_gram6_left : Option (Grid 12) := box21113_7_gram6_leftRows.map Grid.ofRows
private theorem box21113_7_gram6_left_eq : splitChild? row21113Orientation.signs box21113_7_gram6_run0 0 0 1 2 (95883674724398) false = box21113_7_gram6_left := by decide +kernel

private def box21113_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_7_gram6_run0 0 0 1 2 (95883674724398) true).map Grid.toRows)
private def box21113_7_gram6_right : Option (Grid 12) := box21113_7_gram6_rightRows.map Grid.ofRows
private theorem box21113_7_gram6_right_eq : splitChild? row21113Orientation.signs box21113_7_gram6_run0 0 0 1 2 (95883674724398) true = box21113_7_gram6_right := by decide +kernel

private def box21113_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram6_left.bind (run row21113Orientation.signs 32 0x74a9a3b8a6b5a2b5b1a56543a462a1626052a832a732b261b061b2516521b32163406140a3b8a6b5a2b5b1a56543a162b3526052a832b2616521b32163406140a2b560526543b261b251652163406140b052605270326521a32161407385a35474538253a462a16260526542543142316521732153215021712042103210))).map Grid.toRows)
private def box21113_7_gram7_run0 : Option (Grid 12) := box21113_7_gram7_run0Rows.map Grid.ofRows
private theorem box21113_7_gram7_run0_eq : (box21113_7_gram6_left.bind (run row21113Orientation.signs 32 0x74a9a3b8a6b5a2b5b1a56543a462a1626052a832a732b261b061b2516521b32163406140a3b8a6b5a2b5b1a56543a162b3526052a832b2616521b32163406140a2b560526543b261b251652163406140b052605270326521a32161407385a35474538253a462a16260526542543142316521732153215021712042103210)) = box21113_7_gram7_run0 := by decide +kernel

private def box21113_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram7_run0.bind (run row21113Orientation.signs 31 0x74a9a3b8a6b5a2b5b1a56543a462a1626052a832a732b261b061b2516521b32163406140a3b8a6b5a2b5b1a56543a162b3526052a832b2616521b3216340))).map Grid.toRows)
private def box21113_7_gram7_run32 : Option (Grid 12) := box21113_7_gram7_run32Rows.map Grid.ofRows
private theorem box21113_7_gram7_run32_eq : (box21113_7_gram7_run0.bind (run row21113Orientation.signs 31 0x74a9a3b8a6b5a2b5b1a56543a462a1626052a832a732b261b061b2516521b32163406140a3b8a6b5a2b5b1a56543a162b3526052a832b2616521b3216340)) = box21113_7_gram7_run32 := by decide +kernel

private theorem box21113_7_gram7_run : box21113_7_gram6_left.bind (run row21113Orientation.signs 63 0x74a9a3b8a6b5a2b5b1a56543a462a1626052a832a732b261b061b2516521b32163406140a3b8a6b5a2b5b1a56543a162b3526052a832b2616521b32163406140a2b560526543b261b251652163406140b052605270326521a32161407385a35474538253a462a16260526542543142316521732153215021712042103210) = box21113_7_gram7_run32 :=
  run_from_eq row21113Orientation.signs 32 31 0x74a9a3b8a6b5a2b5b1a56543a462a1626052a832a732b261b061b2516521b32163406140a3b8a6b5a2b5b1a56543a162b3526052a832b2616521b32163406140a2b560526543b261b251652163406140b052605270326521a32161407385a35474538253a462a16260526542543142316521732153215021712042103210 box21113_7_gram7_run0_eq (box21113_7_gram7_run32_eq)

private def box21113_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_7_gram7_run32 0 0 1 2 (90863926466233) false).map Grid.toRows)
private def box21113_7_gram7_left : Option (Grid 12) := box21113_7_gram7_leftRows.map Grid.ofRows
private theorem box21113_7_gram7_left_eq : splitChild? row21113Orientation.signs box21113_7_gram7_run32 0 0 1 2 (90863926466233) false = box21113_7_gram7_left := by decide +kernel

private def box21113_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_7_gram7_run32 0 0 1 2 (90863926466233) true).map Grid.toRows)
private def box21113_7_gram7_right : Option (Grid 12) := box21113_7_gram7_rightRows.map Grid.ofRows
private theorem box21113_7_gram7_right_eq : splitChild? row21113Orientation.signs box21113_7_gram7_run32 0 0 1 2 (90863926466233) true = box21113_7_gram7_right := by decide +kernel

private def box21113_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram7_left.bind (run row21113Orientation.signs 22 0x724074a9a4b57042a732b4605410a2b5a3b2b352b0526052b261b25142316521a32173215321502171203210))).map Grid.toRows)
private def box21113_7_gram8_run0 : Option (Grid 12) := box21113_7_gram8_run0Rows.map Grid.ofRows
private theorem box21113_7_gram8_run0_eq : (box21113_7_gram7_left.bind (run row21113Orientation.signs 22 0x724074a9a4b57042a732b4605410a2b5a3b2b352b0526052b261b25142316521a32173215321502171203210)) = box21113_7_gram8_run0 := by decide +kernel

private theorem box21113_7_gram8_run : box21113_7_gram7_left.bind (run row21113Orientation.signs 22 0x724074a9a4b57042a732b4605410a2b5a3b2b352b0526052b261b25142316521a32173215321502171203210) = box21113_7_gram8_run0 :=
  box21113_7_gram8_run0_eq

def box21113_7_gram8 : Tree 12 := .close 22 0x724074a9a4b57042a732b4605410a2b5a3b2b352b0526052b261b25142316521a32173215321502171203210
private theorem box21113_7_gram8_checked : box21113_7_gram8.checkToFrom row21113Orientation.signs (fun _ => false) box21113_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box21113_7_gram8_run (by decide +kernel)

private def box21113_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram7_right.bind (run row21113Orientation.signs 32 0xa096a6b596b5b9a590a5a094b974967495749074a054905495a3a3b2a462b352605276427532b781b761b261b2516521b4607640614074207120541074a9a4979076a6b5a2b5b1a5a79496749354b054905495a36543a3b2a462a162b35263526052764265427042a732a432b261b251543142316521a32173215321b0215021b46061407420712042103210))).map Grid.toRows)
private def box21113_7_gram9_run0 : Option (Grid 12) := box21113_7_gram9_run0Rows.map Grid.ofRows
private theorem box21113_7_gram9_run0_eq : (box21113_7_gram7_right.bind (run row21113Orientation.signs 32 0xa096a6b596b5b9a590a5a094b974967495749074a054905495a3a3b2a462b352605276427532b781b761b261b2516521b4607640614074207120541074a9a4979076a6b5a2b5b1a5a79496749354b054905495a36543a3b2a462a162b35263526052764265427042a732a432b261b251543142316521a32173215321b0215021b46061407420712042103210)) = box21113_7_gram9_run0 := by decide +kernel

private def box21113_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram9_run0.bind (run row21113Orientation.signs 32 0xa096a6b596b5b9a590a5a094b974967495749074a054905495a3a3b2a462b352605276427532b781b761b261b2516521b4607640614074207120541074a9a4979076a6b5a2b5b1a5a7949674))).map Grid.toRows)
private def box21113_7_gram9_run32 : Option (Grid 12) := box21113_7_gram9_run32Rows.map Grid.ofRows
private theorem box21113_7_gram9_run32_eq : (box21113_7_gram9_run0.bind (run row21113Orientation.signs 32 0xa096a6b596b5b9a590a5a094b974967495749074a054905495a3a3b2a462b352605276427532b781b761b261b2516521b4607640614074207120541074a9a4979076a6b5a2b5b1a5a7949674)) = box21113_7_gram9_run32 := by decide +kernel

private def box21113_7_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram9_run32.bind (run row21113Orientation.signs 6 0xa096a6b596b5b9a590a5a094))).map Grid.toRows)
private def box21113_7_gram9_run64 : Option (Grid 12) := box21113_7_gram9_run64Rows.map Grid.ofRows
private theorem box21113_7_gram9_run64_eq : (box21113_7_gram9_run32.bind (run row21113Orientation.signs 6 0xa096a6b596b5b9a590a5a094)) = box21113_7_gram9_run64 := by decide +kernel

private theorem box21113_7_gram9_run : box21113_7_gram7_right.bind (run row21113Orientation.signs 70 0xa096a6b596b5b9a590a5a094b974967495749074a054905495a3a3b2a462b352605276427532b781b761b261b2516521b4607640614074207120541074a9a4979076a6b5a2b5b1a5a79496749354b054905495a36543a3b2a462a162b35263526052764265427042a732a432b261b251543142316521a32173215321b0215021b46061407420712042103210) = box21113_7_gram9_run64 :=
  run_from_eq row21113Orientation.signs 32 38 0xa096a6b596b5b9a590a5a094b974967495749074a054905495a3a3b2a462b352605276427532b781b761b261b2516521b4607640614074207120541074a9a4979076a6b5a2b5b1a5a79496749354b054905495a36543a3b2a462a162b35263526052764265427042a732a432b261b251543142316521a32173215321b0215021b46061407420712042103210 box21113_7_gram9_run0_eq (run_from_eq row21113Orientation.signs 32 6 0xa096a6b596b5b9a590a5a094b974967495749074a054905495a3a3b2a462b352605276427532b781b761b261b2516521b4607640614074207120541074a9a4979076a6b5a2b5b1a5a7949674 box21113_7_gram9_run32_eq (box21113_7_gram9_run64_eq))

def box21113_7_gram9 : Tree 12 := .close 70 0xa096a6b596b5b9a590a5a094b974967495749074a054905495a3a3b2a462b352605276427532b781b761b261b2516521b4607640614074207120541074a9a4979076a6b5a2b5b1a5a79496749354b054905495a36543a3b2a462a162b35263526052764265427042a732a432b261b251543142316521a32173215321b0215021b46061407420712042103210
private theorem box21113_7_gram9_checked : box21113_7_gram9.checkToFrom row21113Orientation.signs (fun _ => false) box21113_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box21113_7_gram9_run (by decide +kernel)

def box21113_7_gram7 : Tree 12 := .split 63 0x74a9a3b8a6b5a2b5b1a56543a462a1626052a832a732b261b061b2516521b32163406140a3b8a6b5a2b5b1a56543a162b3526052a832b2616521b32163406140a2b560526543b261b251652163406140b052605270326521a32161407385a35474538253a462a16260526542543142316521732153215021712042103210 1 2 (90863926466233) box21113_7_gram8 box21113_7_gram9
private theorem box21113_7_gram7_checked : box21113_7_gram7.checkToFrom row21113Orientation.signs (fun _ => false) box21113_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box21113_7_gram7_run box21113_7_gram7_left_eq box21113_7_gram7_right_eq box21113_7_gram8_checked box21113_7_gram9_checked

private def box21113_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram6_right.bind (run row21113Orientation.signs 32 0x609790a6a6b596749074a05490546052704276216521a4607640614021307420321074a9a497a6b5a794a4626052a732a051423176216521a32173215021a460614021307420712054104210321074a9a3b8a6b5a2b5b254a462a162b3526052a832a732b261a05142316521b321a321732153215021b460614021307120541042103210a3b8a6b5a2b582536543a162b3526052b261b061a8216521b32153215021634061402130541032108253a162b052605265428132713270328271b261b251423165217421532150212130712042103210))).map Grid.toRows)
private def box21113_7_gram10_run0 : Option (Grid 12) := box21113_7_gram10_run0Rows.map Grid.ofRows
private theorem box21113_7_gram10_run0_eq : (box21113_7_gram6_right.bind (run row21113Orientation.signs 32 0x609790a6a6b596749074a05490546052704276216521a4607640614021307420321074a9a497a6b5a794a4626052a732a051423176216521a32173215021a460614021307420712054104210321074a9a3b8a6b5a2b5b254a462a162b3526052a832a732b261a05142316521b321a321732153215021b460614021307120541042103210a3b8a6b5a2b582536543a162b3526052b261b061a8216521b32153215021634061402130541032108253a162b052605265428132713270328271b261b251423165217421532150212130712042103210)) = box21113_7_gram10_run0 := by decide +kernel

private def box21113_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram10_run0.bind (run row21113Orientation.signs 32 0x609790a6a6b596749074a05490546052704276216521a4607640614021307420321074a9a497a6b5a794a4626052a732a051423176216521a32173215021a460614021307420712054104210321074a9a3b8a6b5a2b5b254a462a162b3526052a832a732b261a05142316521b321a321732153215021b460614021307120541042103210a3b8a6b5a2b582536543a162b3526052))).map Grid.toRows)
private def box21113_7_gram10_run32 : Option (Grid 12) := box21113_7_gram10_run32Rows.map Grid.ofRows
private theorem box21113_7_gram10_run32_eq : (box21113_7_gram10_run0.bind (run row21113Orientation.signs 32 0x609790a6a6b596749074a05490546052704276216521a4607640614021307420321074a9a497a6b5a794a4626052a732a051423176216521a32173215021a460614021307420712054104210321074a9a3b8a6b5a2b5b254a462a162b3526052a832a732b261a05142316521b321a321732153215021b460614021307120541042103210a3b8a6b5a2b582536543a162b3526052)) = box21113_7_gram10_run32 := by decide +kernel

private def box21113_7_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram10_run32.bind (run row21113Orientation.signs 32 0x609790a6a6b596749074a05490546052704276216521a4607640614021307420321074a9a497a6b5a794a4626052a732a051423176216521a32173215021a460614021307420712054104210321074a9a3b8a6b5))).map Grid.toRows)
private def box21113_7_gram10_run64 : Option (Grid 12) := box21113_7_gram10_run64Rows.map Grid.ofRows
private theorem box21113_7_gram10_run64_eq : (box21113_7_gram10_run32.bind (run row21113Orientation.signs 32 0x609790a6a6b596749074a05490546052704276216521a4607640614021307420321074a9a497a6b5a794a4626052a732a051423176216521a32173215021a460614021307420712054104210321074a9a3b8a6b5)) = box21113_7_gram10_run64 := by decide +kernel

private def box21113_7_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_7_gram10_run64.bind (run row21113Orientation.signs 10 0x609790a6a6b596749074a0549054605270427621))).map Grid.toRows)
private def box21113_7_gram10_run96 : Option (Grid 12) := box21113_7_gram10_run96Rows.map Grid.ofRows
private theorem box21113_7_gram10_run96_eq : (box21113_7_gram10_run64.bind (run row21113Orientation.signs 10 0x609790a6a6b596749074a0549054605270427621)) = box21113_7_gram10_run96 := by decide +kernel

private theorem box21113_7_gram10_run : box21113_7_gram6_right.bind (run row21113Orientation.signs 106 0x609790a6a6b596749074a05490546052704276216521a4607640614021307420321074a9a497a6b5a794a4626052a732a051423176216521a32173215021a460614021307420712054104210321074a9a3b8a6b5a2b5b254a462a162b3526052a832a732b261a05142316521b321a321732153215021b460614021307120541042103210a3b8a6b5a2b582536543a162b3526052b261b061a8216521b32153215021634061402130541032108253a162b052605265428132713270328271b261b251423165217421532150212130712042103210) = box21113_7_gram10_run96 :=
  run_from_eq row21113Orientation.signs 32 74 0x609790a6a6b596749074a05490546052704276216521a4607640614021307420321074a9a497a6b5a794a4626052a732a051423176216521a32173215021a460614021307420712054104210321074a9a3b8a6b5a2b5b254a462a162b3526052a832a732b261a05142316521b321a321732153215021b460614021307120541042103210a3b8a6b5a2b582536543a162b3526052b261b061a8216521b32153215021634061402130541032108253a162b052605265428132713270328271b261b251423165217421532150212130712042103210 box21113_7_gram10_run0_eq (run_from_eq row21113Orientation.signs 32 42 0x609790a6a6b596749074a05490546052704276216521a4607640614021307420321074a9a497a6b5a794a4626052a732a051423176216521a32173215021a460614021307420712054104210321074a9a3b8a6b5a2b5b254a462a162b3526052a832a732b261a05142316521b321a321732153215021b460614021307120541042103210a3b8a6b5a2b582536543a162b3526052 box21113_7_gram10_run32_eq (run_from_eq row21113Orientation.signs 32 10 0x609790a6a6b596749074a05490546052704276216521a4607640614021307420321074a9a497a6b5a794a4626052a732a051423176216521a32173215021a460614021307420712054104210321074a9a3b8a6b5 box21113_7_gram10_run64_eq (box21113_7_gram10_run96_eq)))

def box21113_7_gram10 : Tree 12 := .close 106 0x609790a6a6b596749074a05490546052704276216521a4607640614021307420321074a9a497a6b5a794a4626052a732a051423176216521a32173215021a460614021307420712054104210321074a9a3b8a6b5a2b5b254a462a162b3526052a832a732b261a05142316521b321a321732153215021b460614021307120541042103210a3b8a6b5a2b582536543a162b3526052b261b061a8216521b32153215021634061402130541032108253a162b052605265428132713270328271b261b251423165217421532150212130712042103210
private theorem box21113_7_gram10_checked : box21113_7_gram10.checkToFrom row21113Orientation.signs (fun _ => false) box21113_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box21113_7_gram10_run (by decide +kernel)

def box21113_7_gram6 : Tree 12 := .split 18 0xa3b8a8216540213054103210b3215021213032108253a1627032b2612130321021303210 1 2 (95883674724398) box21113_7_gram7 box21113_7_gram10
private theorem box21113_7_gram6_checked : box21113_7_gram6.checkToFrom row21113Orientation.signs (fun _ => false) box21113_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21113_7_gram6_run box21113_7_gram6_left_eq box21113_7_gram6_right_eq box21113_7_gram7_checked box21113_7_gram10_checked

def box21113_7_gram0 : Tree 12 := .split 3 0x614054206310 1 2 (85844178208069) box21113_7_gram1 box21113_7_gram6
private theorem box21113_7_gram0_checked : box21113_7_gram0.checkToFrom row21113Orientation.signs (fun _ => false) box21113_7_start = true :=
  Tree.checkToFrom_split_eq box21113_7_gram0_run box21113_7_gram0_left_eq box21113_7_gram0_right_eq box21113_7_gram1_checked box21113_7_gram6_checked

def box21113_7 : CoherenceTree 12 := .box box21113_7_gram0

theorem box21113_7_checked : box21113_7.withAngles row21113Pattern row21113Orientation.signs row21113Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21113Pattern) (s := row21113Orientation.signs) (cuts := row21113Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21113_7_gram0)
    box21113_7_start_eq box21113_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
