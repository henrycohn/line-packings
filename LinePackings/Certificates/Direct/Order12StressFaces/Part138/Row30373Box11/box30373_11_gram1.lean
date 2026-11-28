module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.Bounds

/-! # Gram checks for row 30373 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram0_left.bind (run row30373Orientation.signs 1 0x7093))).map Grid.toRows)
private def box30373_11_gram1_run0 : Option (Grid 12) := box30373_11_gram1_run0Rows.map Grid.ofRows
private theorem box30373_11_gram1_run0_eq : (box30373_11_gram0_left.bind (run row30373Orientation.signs 1 0x7093)) = box30373_11_gram1_run0 := by decide +kernel

private theorem box30373_11_gram1_run : box30373_11_gram0_left.bind (run row30373Orientation.signs 1 0x7093) = box30373_11_gram1_run0 :=
  box30373_11_gram1_run0_eq

private def box30373_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram1_run0 0 0 0 5 (73713216008891) false).map Grid.toRows)
private def box30373_11_gram1_left : Option (Grid 12) := box30373_11_gram1_leftRows.map Grid.ofRows
private theorem box30373_11_gram1_left_eq : splitChild? row30373Orientation.signs box30373_11_gram1_run0 0 0 0 5 (73713216008891) false = box30373_11_gram1_left := by decide +kernel

private def box30373_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram1_run0 0 0 0 5 (73713216008891) true).map Grid.toRows)
private def box30373_11_gram1_right : Option (Grid 12) := box30373_11_gram1_rightRows.map Grid.ofRows
private theorem box30373_11_gram1_right_eq : splitChild? row30373Orientation.signs box30373_11_gram1_run0 0 0 0 5 (73713216008891) true = box30373_11_gram1_right := by decide +kernel

private def box30373_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram1_left.bind (run row30373Orientation.signs 2 0x72307053))).map Grid.toRows)
private def box30373_11_gram2_run0 : Option (Grid 12) := box30373_11_gram2_run0Rows.map Grid.ofRows
private theorem box30373_11_gram2_run0_eq : (box30373_11_gram1_left.bind (run row30373Orientation.signs 2 0x72307053)) = box30373_11_gram2_run0 := by decide +kernel

private theorem box30373_11_gram2_run : box30373_11_gram1_left.bind (run row30373Orientation.signs 2 0x72307053) = box30373_11_gram2_run0 :=
  box30373_11_gram2_run0_eq

def box30373_11_gram2 : Tree 12 := .close 2 0x72307053
private theorem box30373_11_gram2_checked : box30373_11_gram2.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram2_run (by decide +kernel)

private def box30373_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram1_right.bind (run row30373Orientation.signs 9 0x821092b72150509395839870807390537053))).map Grid.toRows)
private def box30373_11_gram3_run0 : Option (Grid 12) := box30373_11_gram3_run0Rows.map Grid.ofRows
private theorem box30373_11_gram3_run0_eq : (box30373_11_gram1_right.bind (run row30373Orientation.signs 9 0x821092b72150509395839870807390537053)) = box30373_11_gram3_run0 := by decide +kernel

private theorem box30373_11_gram3_run : box30373_11_gram1_right.bind (run row30373Orientation.signs 9 0x821092b72150509395839870807390537053) = box30373_11_gram3_run0 :=
  box30373_11_gram3_run0_eq

private def box30373_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram3_run0 0 0 0 9 (98552528370837) false).map Grid.toRows)
private def box30373_11_gram3_left : Option (Grid 12) := box30373_11_gram3_leftRows.map Grid.ofRows
private theorem box30373_11_gram3_left_eq : splitChild? row30373Orientation.signs box30373_11_gram3_run0 0 0 0 9 (98552528370837) false = box30373_11_gram3_left := by decide +kernel

private def box30373_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram3_run0 0 0 0 9 (98552528370837) true).map Grid.toRows)
private def box30373_11_gram3_right : Option (Grid 12) := box30373_11_gram3_rightRows.map Grid.ofRows
private theorem box30373_11_gram3_right_eq : splitChild? row30373Orientation.signs box30373_11_gram3_run0 0 0 0 9 (98552528370837) true = box30373_11_gram3_right := by decide +kernel

private def box30373_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram3_left.bind (run row30373Orientation.signs 32 0x80b990b8b06298b0b29760b597838073985350926582b06295327032b5809230321092b7b597b297b097728597839853825386b26072b062953292303120321092b7b297728597838073985382536072325031502150953092307230321070935093319091209210))).map Grid.toRows)
private def box30373_11_gram4_run0 : Option (Grid 12) := box30373_11_gram4_run0Rows.map Grid.ofRows
private theorem box30373_11_gram4_run0_eq : (box30373_11_gram3_left.bind (run row30373Orientation.signs 32 0x80b990b8b06298b0b29760b597838073985350926582b06295327032b5809230321092b7b597b297b097728597839853825386b26072b062953292303120321092b7b297728597838073985382536072325031502150953092307230321070935093319091209210)) = box30373_11_gram4_run0 := by decide +kernel

private def box30373_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram4_run0.bind (run row30373Orientation.signs 20 0x80b990b8b06298b0b29760b597838073985350926582b06295327032b5809230321092b7b597b297))).map Grid.toRows)
private def box30373_11_gram4_run32 : Option (Grid 12) := box30373_11_gram4_run32Rows.map Grid.ofRows
private theorem box30373_11_gram4_run32_eq : (box30373_11_gram4_run0.bind (run row30373Orientation.signs 20 0x80b990b8b06298b0b29760b597838073985350926582b06295327032b5809230321092b7b597b297)) = box30373_11_gram4_run32 := by decide +kernel

private theorem box30373_11_gram4_run : box30373_11_gram3_left.bind (run row30373Orientation.signs 52 0x80b990b8b06298b0b29760b597838073985350926582b06295327032b5809230321092b7b597b297b097728597839853825386b26072b062953292303120321092b7b297728597838073985382536072325031502150953092307230321070935093319091209210) = box30373_11_gram4_run32 :=
  run_from_eq row30373Orientation.signs 32 20 0x80b990b8b06298b0b29760b597838073985350926582b06295327032b5809230321092b7b597b297b097728597839853825386b26072b062953292303120321092b7b297728597838073985382536072325031502150953092307230321070935093319091209210 box30373_11_gram4_run0_eq (box30373_11_gram4_run32_eq)

def box30373_11_gram4 : Tree 12 := .close 52 0x80b990b8b06298b0b29760b597838073985350926582b06295327032b5809230321092b7b597b297b097728597839853825386b26072b062953292303120321092b7b297728597838073985382536072325031502150953092307230321070935093319091209210
private theorem box30373_11_gram4_checked : box30373_11_gram4.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram4_run (by decide +kernel)

private def box30373_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram3_right.bind (run row30373Orientation.signs 2 0x91809210))).map Grid.toRows)
private def box30373_11_gram5_run0 : Option (Grid 12) := box30373_11_gram5_run0Rows.map Grid.ofRows
private theorem box30373_11_gram5_run0_eq : (box30373_11_gram3_right.bind (run row30373Orientation.signs 2 0x91809210)) = box30373_11_gram5_run0 := by decide +kernel

private theorem box30373_11_gram5_run : box30373_11_gram3_right.bind (run row30373Orientation.signs 2 0x91809210) = box30373_11_gram5_run0 :=
  box30373_11_gram5_run0_eq

private def box30373_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram5_run0 0 0 0 5 (97706298011218) false).map Grid.toRows)
private def box30373_11_gram5_left : Option (Grid 12) := box30373_11_gram5_leftRows.map Grid.ofRows
private theorem box30373_11_gram5_left_eq : splitChild? row30373Orientation.signs box30373_11_gram5_run0 0 0 0 5 (97706298011218) false = box30373_11_gram5_left := by decide +kernel

private def box30373_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram5_run0 0 0 0 5 (97706298011218) true).map Grid.toRows)
private def box30373_11_gram5_right : Option (Grid 12) := box30373_11_gram5_rightRows.map Grid.ofRows
private theorem box30373_11_gram5_right_eq : splitChild? row30373Orientation.signs box30373_11_gram5_run0 0 0 0 5 (97706298011218) true = box30373_11_gram5_right := by decide +kernel

private def box30373_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram5_left.bind (run row30373Orientation.signs 32 0xb297b097a2b6a194a972a072a081ba80b780a2b6a194a972a072b062ba8092b7b297b097a2b6a072ba80b780a2b6a072b062ba8092b7b297b097a2b660b5a072b062ba80b780713092b7b297b097a2b6b062ba80b78060b5a072b06295327032a081b58081509230b297b09760b57285807382536582b0627032b580321092b7b297b0977285978380739853825386b2b06295327032923091303120321092b7b2976072973231509230312092b7b2977285825331523250321070533190915031502150))).map Grid.toRows)
private def box30373_11_gram6_run0 : Option (Grid 12) := box30373_11_gram6_run0Rows.map Grid.ofRows
private theorem box30373_11_gram6_run0_eq : (box30373_11_gram5_left.bind (run row30373Orientation.signs 32 0xb297b097a2b6a194a972a072a081ba80b780a2b6a194a972a072b062ba8092b7b297b097a2b6a072ba80b780a2b6a072b062ba8092b7b297b097a2b660b5a072b062ba80b780713092b7b297b097a2b6b062ba80b78060b5a072b06295327032a081b58081509230b297b09760b57285807382536582b0627032b580321092b7b297b0977285978380739853825386b2b06295327032923091303120321092b7b2976072973231509230312092b7b2977285825331523250321070533190915031502150)) = box30373_11_gram6_run0 := by decide +kernel

private def box30373_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram6_run0.bind (run row30373Orientation.signs 32 0xb297b097a2b6a194a972a072a081ba80b780a2b6a194a972a072b062ba8092b7b297b097a2b6a072ba80b780a2b6a072b062ba8092b7b297b097a2b660b5a072b062ba80b780713092b7b297b097a2b6b062ba80b78060b5a072b06295327032a081b58081509230b297b09760b57285807382536582b0627032b580321092b7b297b097))).map Grid.toRows)
private def box30373_11_gram6_run32 : Option (Grid 12) := box30373_11_gram6_run32Rows.map Grid.ofRows
private theorem box30373_11_gram6_run32_eq : (box30373_11_gram6_run0.bind (run row30373Orientation.signs 32 0xb297b097a2b6a194a972a072a081ba80b780a2b6a194a972a072b062ba8092b7b297b097a2b6a072ba80b780a2b6a072b062ba8092b7b297b097a2b660b5a072b062ba80b780713092b7b297b097a2b6b062ba80b78060b5a072b06295327032a081b58081509230b297b09760b57285807382536582b0627032b580321092b7b297b097)) = box30373_11_gram6_run32 := by decide +kernel

private def box30373_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram6_run32.bind (run row30373Orientation.signs 32 0xb297b097a2b6a194a972a072a081ba80b780a2b6a194a972a072b062ba8092b7b297b097a2b6a072ba80b780a2b6a072b062ba8092b7b297b097a2b660b5a072b062ba80))).map Grid.toRows)
private def box30373_11_gram6_run64 : Option (Grid 12) := box30373_11_gram6_run64Rows.map Grid.ofRows
private theorem box30373_11_gram6_run64_eq : (box30373_11_gram6_run32.bind (run row30373Orientation.signs 32 0xb297b097a2b6a194a972a072a081ba80b780a2b6a194a972a072b062ba8092b7b297b097a2b6a072ba80b780a2b6a072b062ba8092b7b297b097a2b660b5a072b062ba80)) = box30373_11_gram6_run64 := by decide +kernel

private def box30373_11_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram6_run64.bind (run row30373Orientation.signs 2 0xb297b097))).map Grid.toRows)
private def box30373_11_gram6_run96 : Option (Grid 12) := box30373_11_gram6_run96Rows.map Grid.ofRows
private theorem box30373_11_gram6_run96_eq : (box30373_11_gram6_run64.bind (run row30373Orientation.signs 2 0xb297b097)) = box30373_11_gram6_run96 := by decide +kernel

private theorem box30373_11_gram6_run : box30373_11_gram5_left.bind (run row30373Orientation.signs 98 0xb297b097a2b6a194a972a072a081ba80b780a2b6a194a972a072b062ba8092b7b297b097a2b6a072ba80b780a2b6a072b062ba8092b7b297b097a2b660b5a072b062ba80b780713092b7b297b097a2b6b062ba80b78060b5a072b06295327032a081b58081509230b297b09760b57285807382536582b0627032b580321092b7b297b0977285978380739853825386b2b06295327032923091303120321092b7b2976072973231509230312092b7b2977285825331523250321070533190915031502150) = box30373_11_gram6_run96 :=
  run_from_eq row30373Orientation.signs 32 66 0xb297b097a2b6a194a972a072a081ba80b780a2b6a194a972a072b062ba8092b7b297b097a2b6a072ba80b780a2b6a072b062ba8092b7b297b097a2b660b5a072b062ba80b780713092b7b297b097a2b6b062ba80b78060b5a072b06295327032a081b58081509230b297b09760b57285807382536582b0627032b580321092b7b297b0977285978380739853825386b2b06295327032923091303120321092b7b2976072973231509230312092b7b2977285825331523250321070533190915031502150 box30373_11_gram6_run0_eq (run_from_eq row30373Orientation.signs 32 34 0xb297b097a2b6a194a972a072a081ba80b780a2b6a194a972a072b062ba8092b7b297b097a2b6a072ba80b780a2b6a072b062ba8092b7b297b097a2b660b5a072b062ba80b780713092b7b297b097a2b6b062ba80b78060b5a072b06295327032a081b58081509230b297b09760b57285807382536582b0627032b580321092b7b297b097 box30373_11_gram6_run32_eq (run_from_eq row30373Orientation.signs 32 2 0xb297b097a2b6a194a972a072a081ba80b780a2b6a194a972a072b062ba8092b7b297b097a2b6a072ba80b780a2b6a072b062ba8092b7b297b097a2b660b5a072b062ba80 box30373_11_gram6_run64_eq (box30373_11_gram6_run96_eq)))

private def box30373_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram6_run96 0 0 0 9 (112337948926073) false).map Grid.toRows)
private def box30373_11_gram6_left : Option (Grid 12) := box30373_11_gram6_leftRows.map Grid.ofRows
private theorem box30373_11_gram6_left_eq : splitChild? row30373Orientation.signs box30373_11_gram6_run96 0 0 0 9 (112337948926073) false = box30373_11_gram6_left := by decide +kernel

private def box30373_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram6_run96 0 0 0 9 (112337948926073) true).map Grid.toRows)
private def box30373_11_gram6_right : Option (Grid 12) := box30373_11_gram6_rightRows.map Grid.ofRows
private theorem box30373_11_gram6_right_eq : splitChild? row30373Orientation.signs box30373_11_gram6_run96 0 0 0 9 (112337948926073) true = box30373_11_gram6_right := by decide +kernel

private def box30373_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram6_left.bind (run row30373Orientation.signs 32 0xb76276a1b780612061a861a7a19486b276b260b276a2a972b0629152b297b097a2b697839583ba72ba6298b0b78092b7b097a2b6ba72ba62b062b780b297b097a2b697329532ba8092309130))).map Grid.toRows)
private def box30373_11_gram7_run0 : Option (Grid 12) := box30373_11_gram7_run0Rows.map Grid.ofRows
private theorem box30373_11_gram7_run0_eq : (box30373_11_gram6_left.bind (run row30373Orientation.signs 32 0xb76276a1b780612061a861a7a19486b276b260b276a2a972b0629152b297b097a2b697839583ba72ba6298b0b78092b7b097a2b6ba72ba62b062b780b297b097a2b697329532ba8092309130)) = box30373_11_gram7_run0 := by decide +kernel

private def box30373_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram7_run0.bind (run row30373Orientation.signs 6 0xb76276a1b780612061a861a7))).map Grid.toRows)
private def box30373_11_gram7_run32 : Option (Grid 12) := box30373_11_gram7_run32Rows.map Grid.ofRows
private theorem box30373_11_gram7_run32_eq : (box30373_11_gram7_run0.bind (run row30373Orientation.signs 6 0xb76276a1b780612061a861a7)) = box30373_11_gram7_run32 := by decide +kernel

private theorem box30373_11_gram7_run : box30373_11_gram6_left.bind (run row30373Orientation.signs 38 0xb76276a1b780612061a861a7a19486b276b260b276a2a972b0629152b297b097a2b697839583ba72ba6298b0b78092b7b097a2b6ba72ba62b062b780b297b097a2b697329532ba8092309130) = box30373_11_gram7_run32 :=
  run_from_eq row30373Orientation.signs 32 6 0xb76276a1b780612061a861a7a19486b276b260b276a2a972b0629152b297b097a2b697839583ba72ba6298b0b78092b7b097a2b6ba72ba62b062b780b297b097a2b697329532ba8092309130 box30373_11_gram7_run0_eq (box30373_11_gram7_run32_eq)

def box30373_11_gram7 : Tree 12 := .close 38 0xb76276a1b780612061a861a7a19486b276b260b276a2a972b0629152b297b097a2b697839583ba72ba6298b0b78092b7b097a2b6ba72ba62b062b780b297b097a2b697329532ba8092309130
private theorem box30373_11_gram7_checked : box30373_11_gram7.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram7_run (by decide +kernel)

private def box30373_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram6_right.bind (run row30373Orientation.signs 32 0x72b9b2a6a271ba80a870a19471a2a972a072b062a081b297b097a2b6a194a972ba62ba80b780a97092b7b297b097a2b6a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b780a97092b7b297b097a2b6a194a983a972a372a072ba62b062a081ba80b78092b7b297b097a2b6a194a983a972a372a072b062a081ba80b78092b7b297b097a2b6a194a98397839853a972a372a072b062a081ba80b78095309130))).map Grid.toRows)
private def box30373_11_gram8_run0 : Option (Grid 12) := box30373_11_gram8_run0Rows.map Grid.ofRows
private theorem box30373_11_gram8_run0_eq : (box30373_11_gram6_right.bind (run row30373Orientation.signs 32 0x72b9b2a6a271ba80a870a19471a2a972a072b062a081b297b097a2b6a194a972ba62ba80b780a97092b7b297b097a2b6a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b780a97092b7b297b097a2b6a194a983a972a372a072ba62b062a081ba80b78092b7b297b097a2b6a194a983a972a372a072b062a081ba80b78092b7b297b097a2b6a194a98397839853a972a372a072b062a081ba80b78095309130)) = box30373_11_gram8_run0 := by decide +kernel

private def box30373_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram8_run0.bind (run row30373Orientation.signs 32 0x72b9b2a6a271ba80a870a19471a2a972a072b062a081b297b097a2b6a194a972ba62ba80b780a97092b7b297b097a2b6a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b780a97092b7b297b097a2b6a194a983a972a372a072ba62b062a081))).map Grid.toRows)
private def box30373_11_gram8_run32 : Option (Grid 12) := box30373_11_gram8_run32Rows.map Grid.ofRows
private theorem box30373_11_gram8_run32_eq : (box30373_11_gram8_run0.bind (run row30373Orientation.signs 32 0x72b9b2a6a271ba80a870a19471a2a972a072b062a081b297b097a2b6a194a972ba62ba80b780a97092b7b297b097a2b6a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b780a97092b7b297b097a2b6a194a983a972a372a072ba62b062a081)) = box30373_11_gram8_run32 := by decide +kernel

private def box30373_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram8_run32.bind (run row30373Orientation.signs 22 0x72b9b2a6a271ba80a870a19471a2a972a072b062a081b297b097a2b6a194a972ba62ba80b780a97092b7b297))).map Grid.toRows)
private def box30373_11_gram8_run64 : Option (Grid 12) := box30373_11_gram8_run64Rows.map Grid.ofRows
private theorem box30373_11_gram8_run64_eq : (box30373_11_gram8_run32.bind (run row30373Orientation.signs 22 0x72b9b2a6a271ba80a870a19471a2a972a072b062a081b297b097a2b6a194a972ba62ba80b780a97092b7b297)) = box30373_11_gram8_run64 := by decide +kernel

private theorem box30373_11_gram8_run : box30373_11_gram6_right.bind (run row30373Orientation.signs 86 0x72b9b2a6a271ba80a870a19471a2a972a072b062a081b297b097a2b6a194a972ba62ba80b780a97092b7b297b097a2b6a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b780a97092b7b297b097a2b6a194a983a972a372a072ba62b062a081ba80b78092b7b297b097a2b6a194a983a972a372a072b062a081ba80b78092b7b297b097a2b6a194a98397839853a972a372a072b062a081ba80b78095309130) = box30373_11_gram8_run64 :=
  run_from_eq row30373Orientation.signs 32 54 0x72b9b2a6a271ba80a870a19471a2a972a072b062a081b297b097a2b6a194a972ba62ba80b780a97092b7b297b097a2b6a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b780a97092b7b297b097a2b6a194a983a972a372a072ba62b062a081ba80b78092b7b297b097a2b6a194a983a972a372a072b062a081ba80b78092b7b297b097a2b6a194a98397839853a972a372a072b062a081ba80b78095309130 box30373_11_gram8_run0_eq (run_from_eq row30373Orientation.signs 32 22 0x72b9b2a6a271ba80a870a19471a2a972a072b062a081b297b097a2b6a194a972ba62ba80b780a97092b7b297b097a2b6a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b780a97092b7b297b097a2b6a194a983a972a372a072ba62b062a081 box30373_11_gram8_run32_eq (box30373_11_gram8_run64_eq))

def box30373_11_gram8 : Tree 12 := .close 86 0x72b9b2a6a271ba80a870a19471a2a972a072b062a081b297b097a2b6a194a972ba62ba80b780a97092b7b297b097a2b6a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b780a97092b7b297b097a2b6a194a983a972a372a072ba62b062a081ba80b78092b7b297b097a2b6a194a983a972a372a072b062a081ba80b78092b7b297b097a2b6a194a98397839853a972a372a072b062a081ba80b78095309130
private theorem box30373_11_gram8_checked : box30373_11_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram8_run (by decide +kernel)

def box30373_11_gram6 : Tree 12 := .split 98 0xb297b097a2b6a194a972a072a081ba80b780a2b6a194a972a072b062ba8092b7b297b097a2b6a072ba80b780a2b6a072b062ba8092b7b297b097a2b660b5a072b062ba80b780713092b7b297b097a2b6b062ba80b78060b5a072b06295327032a081b58081509230b297b09760b57285807382536582b0627032b580321092b7b297b0977285978380739853825386b2b06295327032923091303120321092b7b2976072973231509230312092b7b2977285825331523250321070533190915031502150 0 9 (112337948926073) box30373_11_gram7 box30373_11_gram8
private theorem box30373_11_gram6_checked : box30373_11_gram6.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram6_run box30373_11_gram6_left_eq box30373_11_gram6_right_eq box30373_11_gram7_checked box30373_11_gram8_checked

private def box30373_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram5_right.bind (run row30373Orientation.signs 32 0x92b7b297a2b6a194a972a072ba62a081ba80b780a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972b072a072ba62a081ba80b780912092b7a2b6a194a972b072a072ba62ba80b297b097a2b6b072a072ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072ba80b780927092b7b297b0977285a0848253b0728490325092b7b297b0524051549092703270841092b7b29772858253a08140515490718032708250815091308210b597978380739853705340919150315021509530))).map Grid.toRows)
private def box30373_11_gram9_run0 : Option (Grid 12) := box30373_11_gram9_run0Rows.map Grid.ofRows
private theorem box30373_11_gram9_run0_eq : (box30373_11_gram5_right.bind (run row30373Orientation.signs 32 0x92b7b297a2b6a194a972a072ba62a081ba80b780a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972b072a072ba62a081ba80b780912092b7a2b6a194a972b072a072ba62ba80b297b097a2b6b072a072ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072ba80b780927092b7b297b0977285a0848253b0728490325092b7b297b0524051549092703270841092b7b29772858253a08140515490718032708250815091308210b597978380739853705340919150315021509530)) = box30373_11_gram9_run0 := by decide +kernel

private def box30373_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram9_run0.bind (run row30373Orientation.signs 32 0x92b7b297a2b6a194a972a072ba62a081ba80b780a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972b072a072ba62a081ba80b780912092b7a2b6a194a972b072a072ba62ba80b297b097a2b6b072a072ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072ba80b780927092b7b297b0977285a0848253b0728490))).map Grid.toRows)
private def box30373_11_gram9_run32 : Option (Grid 12) := box30373_11_gram9_run32Rows.map Grid.ofRows
private theorem box30373_11_gram9_run32_eq : (box30373_11_gram9_run0.bind (run row30373Orientation.signs 32 0x92b7b297a2b6a194a972a072ba62a081ba80b780a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972b072a072ba62a081ba80b780912092b7a2b6a194a972b072a072ba62ba80b297b097a2b6b072a072ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072ba80b780927092b7b297b0977285a0848253b0728490)) = box30373_11_gram9_run32 := by decide +kernel

private def box30373_11_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram9_run32.bind (run row30373Orientation.signs 32 0x92b7b297a2b6a194a972a072ba62a081ba80b780a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972b072a072ba62a081ba80b780912092b7a2b6a194a972b072a072ba62ba80b297b097a2b6b072a072ba80b7809120))).map Grid.toRows)
private def box30373_11_gram9_run64 : Option (Grid 12) := box30373_11_gram9_run64Rows.map Grid.ofRows
private theorem box30373_11_gram9_run64_eq : (box30373_11_gram9_run32.bind (run row30373Orientation.signs 32 0x92b7b297a2b6a194a972a072ba62a081ba80b780a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972b072a072ba62a081ba80b780912092b7a2b6a194a972b072a072ba62ba80b297b097a2b6b072a072ba80b7809120)) = box30373_11_gram9_run64 := by decide +kernel

private def box30373_11_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram9_run64.bind (run row30373Orientation.signs 14 0x92b7b297a2b6a194a972a072ba62a081ba80b780a2b6a194a972b072))).map Grid.toRows)
private def box30373_11_gram9_run96 : Option (Grid 12) := box30373_11_gram9_run96Rows.map Grid.ofRows
private theorem box30373_11_gram9_run96_eq : (box30373_11_gram9_run64.bind (run row30373Orientation.signs 14 0x92b7b297a2b6a194a972a072ba62a081ba80b780a2b6a194a972b072)) = box30373_11_gram9_run96 := by decide +kernel

private theorem box30373_11_gram9_run : box30373_11_gram5_right.bind (run row30373Orientation.signs 110 0x92b7b297a2b6a194a972a072ba62a081ba80b780a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972b072a072ba62a081ba80b780912092b7a2b6a194a972b072a072ba62ba80b297b097a2b6b072a072ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072ba80b780927092b7b297b0977285a0848253b0728490325092b7b297b0524051549092703270841092b7b29772858253a08140515490718032708250815091308210b597978380739853705340919150315021509530) = box30373_11_gram9_run96 :=
  run_from_eq row30373Orientation.signs 32 78 0x92b7b297a2b6a194a972a072ba62a081ba80b780a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972b072a072ba62a081ba80b780912092b7a2b6a194a972b072a072ba62ba80b297b097a2b6b072a072ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072ba80b780927092b7b297b0977285a0848253b0728490325092b7b297b0524051549092703270841092b7b29772858253a08140515490718032708250815091308210b597978380739853705340919150315021509530 box30373_11_gram9_run0_eq (run_from_eq row30373Orientation.signs 32 46 0x92b7b297a2b6a194a972a072ba62a081ba80b780a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972b072a072ba62a081ba80b780912092b7a2b6a194a972b072a072ba62ba80b297b097a2b6b072a072ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072ba80b780927092b7b297b0977285a0848253b0728490 box30373_11_gram9_run32_eq (run_from_eq row30373Orientation.signs 32 14 0x92b7b297a2b6a194a972a072ba62a081ba80b780a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972b072a072ba62a081ba80b780912092b7a2b6a194a972b072a072ba62ba80b297b097a2b6b072a072ba80b7809120 box30373_11_gram9_run64_eq (box30373_11_gram9_run96_eq)))

private def box30373_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram9_run96 0 0 0 9 (112337948926073) false).map Grid.toRows)
private def box30373_11_gram9_left : Option (Grid 12) := box30373_11_gram9_leftRows.map Grid.ofRows
private theorem box30373_11_gram9_left_eq : splitChild? row30373Orientation.signs box30373_11_gram9_run96 0 0 0 9 (112337948926073) false = box30373_11_gram9_left := by decide +kernel

private def box30373_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_11_gram9_run96 0 0 0 9 (112337948926073) true).map Grid.toRows)
private def box30373_11_gram9_right : Option (Grid 12) := box30373_11_gram9_rightRows.map Grid.ofRows
private theorem box30373_11_gram9_right_eq : splitChild? row30373Orientation.signs box30373_11_gram9_run96 0 0 0 9 (112337948926073) true = box30373_11_gram9_right := by decide +kernel

private def box30373_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram9_left.bind (run row30373Orientation.signs 10 0x109591a450939053a9729152925095309520a120))).map Grid.toRows)
private def box30373_11_gram10_run0 : Option (Grid 12) := box30373_11_gram10_run0Rows.map Grid.ofRows
private theorem box30373_11_gram10_run0_eq : (box30373_11_gram9_left.bind (run row30373Orientation.signs 10 0x109591a450939053a9729152925095309520a120)) = box30373_11_gram10_run0 := by decide +kernel

private theorem box30373_11_gram10_run : box30373_11_gram9_left.bind (run row30373Orientation.signs 10 0x109591a450939053a9729152925095309520a120) = box30373_11_gram10_run0 :=
  box30373_11_gram10_run0_eq

def box30373_11_gram10 : Tree 12 := .close 10 0x109591a450939053a9729152925095309520a120
private theorem box30373_11_gram10_checked : box30373_11_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box30373_11_gram10_run (by decide +kernel)

private def box30373_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_11_gram9_right.bind (run row30373Orientation.signs 14 0xa21021a7a2b6a194715331a2a972a372a072ba62a081ba80a1209120))).map Grid.toRows)
private def box30373_11_gram11_run0 : Option (Grid 12) := box30373_11_gram11_run0Rows.map Grid.ofRows
private theorem box30373_11_gram11_run0_eq : (box30373_11_gram9_right.bind (run row30373Orientation.signs 14 0xa21021a7a2b6a194715331a2a972a372a072ba62a081ba80a1209120)) = box30373_11_gram11_run0 := by decide +kernel

private theorem box30373_11_gram11_run : box30373_11_gram9_right.bind (run row30373Orientation.signs 14 0xa21021a7a2b6a194715331a2a972a372a072ba62a081ba80a1209120) = box30373_11_gram11_run0 :=
  box30373_11_gram11_run0_eq

def box30373_11_gram11 : Tree 12 := .close 14 0xa21021a7a2b6a194715331a2a972a372a072ba62a081ba80a1209120
private theorem box30373_11_gram11_checked : box30373_11_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box30373_11_gram11_run (by decide +kernel)

def box30373_11_gram9 : Tree 12 := .split 110 0x92b7b297a2b6a194a972a072ba62a081ba80b780a2b6a194a972b072a072ba62a081ba80b297b097a2b6a194a972b072a072ba62a081ba80b780912092b7a2b6a194a972b072a072ba62ba80b297b097a2b6b072a072ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072ba80b780927092b7b297b0977285a0848253b0728490325092b7b297b0524051549092703270841092b7b29772858253a08140515490718032708250815091308210b597978380739853705340919150315021509530 0 9 (112337948926073) box30373_11_gram10 box30373_11_gram11
private theorem box30373_11_gram9_checked : box30373_11_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram9_run box30373_11_gram9_left_eq box30373_11_gram9_right_eq box30373_11_gram10_checked box30373_11_gram11_checked

def box30373_11_gram5 : Tree 12 := .split 2 0x91809210 0 5 (97706298011218) box30373_11_gram6 box30373_11_gram9
private theorem box30373_11_gram5_checked : box30373_11_gram5.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram5_run box30373_11_gram5_left_eq box30373_11_gram5_right_eq box30373_11_gram6_checked box30373_11_gram9_checked

def box30373_11_gram3 : Tree 12 := .split 9 0x821092b72150509395839870807390537053 0 9 (98552528370837) box30373_11_gram4 box30373_11_gram5
private theorem box30373_11_gram3_checked : box30373_11_gram3.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram3_run box30373_11_gram3_left_eq box30373_11_gram3_right_eq box30373_11_gram4_checked box30373_11_gram5_checked

def box30373_11_gram1 : Tree 12 := .split 1 0x7093 0 5 (73713216008891) box30373_11_gram2 box30373_11_gram3
theorem box30373_11_gram1_checked : box30373_11_gram1.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram1_run box30373_11_gram1_left_eq box30373_11_gram1_right_eq box30373_11_gram2_checked box30373_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
