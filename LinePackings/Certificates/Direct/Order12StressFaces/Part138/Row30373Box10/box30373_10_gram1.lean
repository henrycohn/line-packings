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
private def box30373_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram0_left.bind (run row30373Orientation.signs 1 0x7093))).map Grid.toRows)
private def box30373_10_gram1_run0 : Option (Grid 12) := box30373_10_gram1_run0Rows.map Grid.ofRows
private theorem box30373_10_gram1_run0_eq : (box30373_10_gram0_left.bind (run row30373Orientation.signs 1 0x7093)) = box30373_10_gram1_run0 := by decide +kernel

private theorem box30373_10_gram1_run : box30373_10_gram0_left.bind (run row30373Orientation.signs 1 0x7093) = box30373_10_gram1_run0 :=
  box30373_10_gram1_run0_eq

private def box30373_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram1_run0 0 0 0 5 (73721806724826) false).map Grid.toRows)
private def box30373_10_gram1_left : Option (Grid 12) := box30373_10_gram1_leftRows.map Grid.ofRows
private theorem box30373_10_gram1_left_eq : splitChild? row30373Orientation.signs box30373_10_gram1_run0 0 0 0 5 (73721806724826) false = box30373_10_gram1_left := by decide +kernel

private def box30373_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram1_run0 0 0 0 5 (73721806724826) true).map Grid.toRows)
private def box30373_10_gram1_right : Option (Grid 12) := box30373_10_gram1_rightRows.map Grid.ofRows
private theorem box30373_10_gram1_right_eq : splitChild? row30373Orientation.signs box30373_10_gram1_run0 0 0 0 5 (73721806724826) true = box30373_10_gram1_right := by decide +kernel

private def box30373_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram1_left.bind (run row30373Orientation.signs 2 0x72307053))).map Grid.toRows)
private def box30373_10_gram2_run0 : Option (Grid 12) := box30373_10_gram2_run0Rows.map Grid.ofRows
private theorem box30373_10_gram2_run0_eq : (box30373_10_gram1_left.bind (run row30373Orientation.signs 2 0x72307053)) = box30373_10_gram2_run0 := by decide +kernel

private theorem box30373_10_gram2_run : box30373_10_gram1_left.bind (run row30373Orientation.signs 2 0x72307053) = box30373_10_gram2_run0 :=
  box30373_10_gram2_run0_eq

def box30373_10_gram2 : Tree 12 := .close 2 0x72307053
private theorem box30373_10_gram2_checked : box30373_10_gram2.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram2_run (by decide +kernel)

private def box30373_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram1_right.bind (run row30373Orientation.signs 9 0x821092b72150509395839870807390537053))).map Grid.toRows)
private def box30373_10_gram3_run0 : Option (Grid 12) := box30373_10_gram3_run0Rows.map Grid.ofRows
private theorem box30373_10_gram3_run0_eq : (box30373_10_gram1_right.bind (run row30373Orientation.signs 9 0x821092b72150509395839870807390537053)) = box30373_10_gram3_run0 := by decide +kernel

private theorem box30373_10_gram3_run : box30373_10_gram1_right.bind (run row30373Orientation.signs 9 0x821092b72150509395839870807390537053) = box30373_10_gram3_run0 :=
  box30373_10_gram3_run0_eq

private def box30373_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram3_run0 0 0 0 9 (97158027636757) false).map Grid.toRows)
private def box30373_10_gram3_left : Option (Grid 12) := box30373_10_gram3_leftRows.map Grid.ofRows
private theorem box30373_10_gram3_left_eq : splitChild? row30373Orientation.signs box30373_10_gram3_run0 0 0 0 9 (97158027636757) false = box30373_10_gram3_left := by decide +kernel

private def box30373_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram3_run0 0 0 0 9 (97158027636757) true).map Grid.toRows)
private def box30373_10_gram3_right : Option (Grid 12) := box30373_10_gram3_rightRows.map Grid.ofRows
private theorem box30373_10_gram3_right_eq : splitChild? row30373Orientation.signs box30373_10_gram3_run0 0 0 0 9 (97158027636757) true = box30373_10_gram3_right := by decide +kernel

private def box30373_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram3_left.bind (run row30373Orientation.signs 32 0xb092b06290529230321092b7b297b097728560859783807398538253705386b265b2b7925092b062953231509230321092b7b597b2975092953292303120321092b7b2977285978398538253325031502150953032105093319091209210))).map Grid.toRows)
private def box30373_10_gram4_run0 : Option (Grid 12) := box30373_10_gram4_run0Rows.map Grid.ofRows
private theorem box30373_10_gram4_run0_eq : (box30373_10_gram3_left.bind (run row30373Orientation.signs 32 0xb092b06290529230321092b7b297b097728560859783807398538253705386b265b2b7925092b062953231509230321092b7b597b2975092953292303120321092b7b2977285978398538253325031502150953032105093319091209210)) = box30373_10_gram4_run0 := by decide +kernel

private def box30373_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram4_run0.bind (run row30373Orientation.signs 15 0xb092b06290529230321092b7b297b0977285608597838073985382537053))).map Grid.toRows)
private def box30373_10_gram4_run32 : Option (Grid 12) := box30373_10_gram4_run32Rows.map Grid.ofRows
private theorem box30373_10_gram4_run32_eq : (box30373_10_gram4_run0.bind (run row30373Orientation.signs 15 0xb092b06290529230321092b7b297b0977285608597838073985382537053)) = box30373_10_gram4_run32 := by decide +kernel

private theorem box30373_10_gram4_run : box30373_10_gram3_left.bind (run row30373Orientation.signs 47 0xb092b06290529230321092b7b297b097728560859783807398538253705386b265b2b7925092b062953231509230321092b7b597b2975092953292303120321092b7b2977285978398538253325031502150953032105093319091209210) = box30373_10_gram4_run32 :=
  run_from_eq row30373Orientation.signs 32 15 0xb092b06290529230321092b7b297b097728560859783807398538253705386b265b2b7925092b062953231509230321092b7b597b2975092953292303120321092b7b2977285978398538253325031502150953032105093319091209210 box30373_10_gram4_run0_eq (box30373_10_gram4_run32_eq)

def box30373_10_gram4 : Tree 12 := .close 47 0xb092b06290529230321092b7b297b097728560859783807398538253705386b265b2b7925092b062953231509230321092b7b597b2975092953292303120321092b7b2977285978398538253325031502150953032105093319091209210
private theorem box30373_10_gram4_checked : box30373_10_gram4.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram4_run (by decide +kernel)

private def box30373_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram3_right.bind (run row30373Orientation.signs 2 0x91809210))).map Grid.toRows)
private def box30373_10_gram5_run0 : Option (Grid 12) := box30373_10_gram5_run0Rows.map Grid.ofRows
private theorem box30373_10_gram5_run0_eq : (box30373_10_gram3_right.bind (run row30373Orientation.signs 2 0x91809210)) = box30373_10_gram5_run0 := by decide +kernel

private theorem box30373_10_gram5_run : box30373_10_gram3_right.bind (run row30373Orientation.signs 2 0x91809210) = box30373_10_gram5_run0 :=
  box30373_10_gram5_run0_eq

private def box30373_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram5_run0 0 0 0 5 (98262952332775) false).map Grid.toRows)
private def box30373_10_gram5_left : Option (Grid 12) := box30373_10_gram5_leftRows.map Grid.ofRows
private theorem box30373_10_gram5_left_eq : splitChild? row30373Orientation.signs box30373_10_gram5_run0 0 0 0 5 (98262952332775) false = box30373_10_gram5_left := by decide +kernel

private def box30373_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram5_run0 0 0 0 5 (98262952332775) true).map Grid.toRows)
private def box30373_10_gram5_right : Option (Grid 12) := box30373_10_gram5_rightRows.map Grid.ofRows
private theorem box30373_10_gram5_right_eq : splitChild? row30373Orientation.signs box30373_10_gram5_run0 0 0 0 5 (98262952332775) true = box30373_10_gram5_right := by decide +kernel

private def box30373_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram5_left.bind (run row30373Orientation.signs 32 0xa2b6a194a972a072ba62a08140515490ba8092b7b297b097a2b6a194a972a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b78092b7b297b097a2b6a194a972a072b062a081ba80b78092b7b297b097a2b660b5a194ba72a972a072b062b7808150713092b7b297b097a2b68073ba80b780a072b0627032a08192b7b297b09760b5728597838073985382536582b06295327032b580815092303120321092b7b297b0977285978380739853825386b2b062953270329230913021303120321092b7b2976072973231509230312092b7b29772858253315232503210705331909250915021509530))).map Grid.toRows)
private def box30373_10_gram6_run0 : Option (Grid 12) := box30373_10_gram6_run0Rows.map Grid.ofRows
private theorem box30373_10_gram6_run0_eq : (box30373_10_gram5_left.bind (run row30373Orientation.signs 32 0xa2b6a194a972a072ba62a08140515490ba8092b7b297b097a2b6a194a972a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b78092b7b297b097a2b6a194a972a072b062a081ba80b78092b7b297b097a2b660b5a194ba72a972a072b062b7808150713092b7b297b097a2b68073ba80b780a072b0627032a08192b7b297b09760b5728597838073985382536582b06295327032b580815092303120321092b7b297b0977285978380739853825386b2b062953270329230913021303120321092b7b2976072973231509230312092b7b29772858253315232503210705331909250915021509530)) = box30373_10_gram6_run0 := by decide +kernel

private def box30373_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram6_run0.bind (run row30373Orientation.signs 32 0xa2b6a194a972a072ba62a08140515490ba8092b7b297b097a2b6a194a972a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b78092b7b297b097a2b6a194a972a072b062a081ba80b78092b7b297b097a2b660b5a194ba72a972a072b062b7808150713092b7b297b097a2b68073ba80b780a072b0627032a08192b7b297b09760b5728597838073985382536582b06295327032b580815092303120321092b7b297b09772859783))).map Grid.toRows)
private def box30373_10_gram6_run32 : Option (Grid 12) := box30373_10_gram6_run32Rows.map Grid.ofRows
private theorem box30373_10_gram6_run32_eq : (box30373_10_gram6_run0.bind (run row30373Orientation.signs 32 0xa2b6a194a972a072ba62a08140515490ba8092b7b297b097a2b6a194a972a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b78092b7b297b097a2b6a194a972a072b062a081ba80b78092b7b297b097a2b660b5a194ba72a972a072b062b7808150713092b7b297b097a2b68073ba80b780a072b0627032a08192b7b297b09760b5728597838073985382536582b06295327032b580815092303120321092b7b297b09772859783)) = box30373_10_gram6_run32 := by decide +kernel

private def box30373_10_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram6_run32.bind (run row30373Orientation.signs 32 0xa2b6a194a972a072ba62a08140515490ba8092b7b297b097a2b6a194a972a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b78092b7b297b097a2b6a194a972a072b062a081ba80b78092b7b297b097a2b660b5a194ba72a972a072b062b7808150713092b7b297))).map Grid.toRows)
private def box30373_10_gram6_run64 : Option (Grid 12) := box30373_10_gram6_run64Rows.map Grid.ofRows
private theorem box30373_10_gram6_run64_eq : (box30373_10_gram6_run32.bind (run row30373Orientation.signs 32 0xa2b6a194a972a072ba62a08140515490ba8092b7b297b097a2b6a194a972a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b78092b7b297b097a2b6a194a972a072b062a081ba80b78092b7b297b097a2b660b5a194ba72a972a072b062b7808150713092b7b297)) = box30373_10_gram6_run64 := by decide +kernel

private def box30373_10_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram6_run64.bind (run row30373Orientation.signs 26 0xa2b6a194a972a072ba62a08140515490ba8092b7b297b097a2b6a194a972a072ba62b062a081ba80b780b297b097a2b6a194a972))).map Grid.toRows)
private def box30373_10_gram6_run96 : Option (Grid 12) := box30373_10_gram6_run96Rows.map Grid.ofRows
private theorem box30373_10_gram6_run96_eq : (box30373_10_gram6_run64.bind (run row30373Orientation.signs 26 0xa2b6a194a972a072ba62a08140515490ba8092b7b297b097a2b6a194a972a072ba62b062a081ba80b780b297b097a2b6a194a972)) = box30373_10_gram6_run96 := by decide +kernel

private theorem box30373_10_gram6_run : box30373_10_gram5_left.bind (run row30373Orientation.signs 122 0xa2b6a194a972a072ba62a08140515490ba8092b7b297b097a2b6a194a972a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b78092b7b297b097a2b6a194a972a072b062a081ba80b78092b7b297b097a2b660b5a194ba72a972a072b062b7808150713092b7b297b097a2b68073ba80b780a072b0627032a08192b7b297b09760b5728597838073985382536582b06295327032b580815092303120321092b7b297b0977285978380739853825386b2b062953270329230913021303120321092b7b2976072973231509230312092b7b29772858253315232503210705331909250915021509530) = box30373_10_gram6_run96 :=
  run_from_eq row30373Orientation.signs 32 90 0xa2b6a194a972a072ba62a08140515490ba8092b7b297b097a2b6a194a972a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b78092b7b297b097a2b6a194a972a072b062a081ba80b78092b7b297b097a2b660b5a194ba72a972a072b062b7808150713092b7b297b097a2b68073ba80b780a072b0627032a08192b7b297b09760b5728597838073985382536582b06295327032b580815092303120321092b7b297b0977285978380739853825386b2b062953270329230913021303120321092b7b2976072973231509230312092b7b29772858253315232503210705331909250915021509530 box30373_10_gram6_run0_eq (run_from_eq row30373Orientation.signs 32 58 0xa2b6a194a972a072ba62a08140515490ba8092b7b297b097a2b6a194a972a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b78092b7b297b097a2b6a194a972a072b062a081ba80b78092b7b297b097a2b660b5a194ba72a972a072b062b7808150713092b7b297b097a2b68073ba80b780a072b0627032a08192b7b297b09760b5728597838073985382536582b06295327032b580815092303120321092b7b297b09772859783 box30373_10_gram6_run32_eq (run_from_eq row30373Orientation.signs 32 26 0xa2b6a194a972a072ba62a08140515490ba8092b7b297b097a2b6a194a972a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b78092b7b297b097a2b6a194a972a072b062a081ba80b78092b7b297b097a2b660b5a194ba72a972a072b062b7808150713092b7b297 box30373_10_gram6_run64_eq (box30373_10_gram6_run96_eq)))

private def box30373_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram6_run96 0 0 0 9 (111095669638987) false).map Grid.toRows)
private def box30373_10_gram6_left : Option (Grid 12) := box30373_10_gram6_leftRows.map Grid.ofRows
private theorem box30373_10_gram6_left_eq : splitChild? row30373Orientation.signs box30373_10_gram6_run96 0 0 0 9 (111095669638987) false = box30373_10_gram6_left := by decide +kernel

private def box30373_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram6_run96 0 0 0 9 (111095669638987) true).map Grid.toRows)
private def box30373_10_gram6_right : Option (Grid 12) := box30373_10_gram6_rightRows.map Grid.ofRows
private theorem box30373_10_gram6_right_eq : splitChild? row30373Orientation.signs box30373_10_gram6_run96 0 0 0 9 (111095669638987) true = box30373_10_gram6_right := by decide +kernel

private def box30373_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram6_left.bind (run row30373Orientation.signs 28 0xb2767285825376b276a2a271b780a180a870321021a7b297b097a2b6a1949783985371a2a972a072ba6297329532a081ba80b78092309130))).map Grid.toRows)
private def box30373_10_gram7_run0 : Option (Grid 12) := box30373_10_gram7_run0Rows.map Grid.ofRows
private theorem box30373_10_gram7_run0_eq : (box30373_10_gram6_left.bind (run row30373Orientation.signs 28 0xb2767285825376b276a2a271b780a180a870321021a7b297b097a2b6a1949783985371a2a972a072ba6297329532a081ba80b78092309130)) = box30373_10_gram7_run0 := by decide +kernel

private theorem box30373_10_gram7_run : box30373_10_gram6_left.bind (run row30373Orientation.signs 28 0xb2767285825376b276a2a271b780a180a870321021a7b297b097a2b6a1949783985371a2a972a072ba6297329532a081ba80b78092309130) = box30373_10_gram7_run0 :=
  box30373_10_gram7_run0_eq

def box30373_10_gram7 : Tree 12 := .close 28 0xb2767285825376b276a2a271b780a180a870321021a7b297b097a2b6a1949783985371a2a972a072ba6297329532a081ba80b78092309130
private theorem box30373_10_gram7_checked : box30373_10_gram7.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box30373_10_gram7_run (by decide +kernel)

private def box30373_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram6_right.bind (run row30373Orientation.signs 19 0xb27676a2a271b780b297b097a2b6a1949783985371a2a972ba62a94242515490ba8095309130))).map Grid.toRows)
private def box30373_10_gram8_run0 : Option (Grid 12) := box30373_10_gram8_run0Rows.map Grid.ofRows
private theorem box30373_10_gram8_run0_eq : (box30373_10_gram6_right.bind (run row30373Orientation.signs 19 0xb27676a2a271b780b297b097a2b6a1949783985371a2a972ba62a94242515490ba8095309130)) = box30373_10_gram8_run0 := by decide +kernel

private theorem box30373_10_gram8_run : box30373_10_gram6_right.bind (run row30373Orientation.signs 19 0xb27676a2a271b780b297b097a2b6a1949783985371a2a972ba62a94242515490ba8095309130) = box30373_10_gram8_run0 :=
  box30373_10_gram8_run0_eq

def box30373_10_gram8 : Tree 12 := .close 19 0xb27676a2a271b780b297b097a2b6a1949783985371a2a972ba62a94242515490ba8095309130
private theorem box30373_10_gram8_checked : box30373_10_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram8_run (by decide +kernel)

def box30373_10_gram6 : Tree 12 := .split 122 0xa2b6a194a972a072ba62a08140515490ba8092b7b297b097a2b6a194a972a072ba62b062a081ba80b780b297b097a2b6a194a972a072ba62b062a081ba80b78092b7b297b097a2b6a194a972a072b062a081ba80b78092b7b297b097a2b660b5a194ba72a972a072b062b7808150713092b7b297b097a2b68073ba80b780a072b0627032a08192b7b297b09760b5728597838073985382536582b06295327032b580815092303120321092b7b297b0977285978380739853825386b2b062953270329230913021303120321092b7b2976072973231509230312092b7b29772858253315232503210705331909250915021509530 0 9 (111095669638987) box30373_10_gram7 box30373_10_gram8
private theorem box30373_10_gram6_checked : box30373_10_gram6.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram6_run box30373_10_gram6_left_eq box30373_10_gram6_right_eq box30373_10_gram7_checked box30373_10_gram8_checked

private def box30373_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram5_right.bind (run row30373Orientation.signs 32 0xa972a94272a142a14231a270a120921092b742a721a7a2b691a4a194715331a27492a972a372a072ba62a081ba80a180b097a2b6a194a972b072a072ba62a081ba80b780912092b7b297b097a2b6a194a972b072a072ba62ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b7809270b297b097a2b67285a0848253b0728490ba80b7803250b297b0977285a0848253b0724251405184905490439092703270841092b7b29772858253a0814051549071803270825081508210b0979783807398537053409192509150315021509530))).map Grid.toRows)
private def box30373_10_gram9_run0 : Option (Grid 12) := box30373_10_gram9_run0Rows.map Grid.ofRows
private theorem box30373_10_gram9_run0_eq : (box30373_10_gram5_right.bind (run row30373Orientation.signs 32 0xa972a94272a142a14231a270a120921092b742a721a7a2b691a4a194715331a27492a972a372a072ba62a081ba80a180b097a2b6a194a972b072a072ba62a081ba80b780912092b7b297b097a2b6a194a972b072a072ba62ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b7809270b297b097a2b67285a0848253b0728490ba80b7803250b297b0977285a0848253b0724251405184905490439092703270841092b7b29772858253a0814051549071803270825081508210b0979783807398537053409192509150315021509530)) = box30373_10_gram9_run0 := by decide +kernel

private def box30373_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram9_run0.bind (run row30373Orientation.signs 32 0xa972a94272a142a14231a270a120921092b742a721a7a2b691a4a194715331a27492a972a372a072ba62a081ba80a180b097a2b6a194a972b072a072ba62a081ba80b780912092b7b297b097a2b6a194a972b072a072ba62ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b7809270b297b097a2b67285a0848253b0728490ba80b7803250b297b0977285a0848253))).map Grid.toRows)
private def box30373_10_gram9_run32 : Option (Grid 12) := box30373_10_gram9_run32Rows.map Grid.ofRows
private theorem box30373_10_gram9_run32_eq : (box30373_10_gram9_run0.bind (run row30373Orientation.signs 32 0xa972a94272a142a14231a270a120921092b742a721a7a2b691a4a194715331a27492a972a372a072ba62a081ba80a180b097a2b6a194a972b072a072ba62a081ba80b780912092b7b297b097a2b6a194a972b072a072ba62ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b7809270b297b097a2b67285a0848253b0728490ba80b7803250b297b0977285a0848253)) = box30373_10_gram9_run32 := by decide +kernel

private def box30373_10_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram9_run32.bind (run row30373Orientation.signs 32 0xa972a94272a142a14231a270a120921092b742a721a7a2b691a4a194715331a27492a972a372a072ba62a081ba80a180b097a2b6a194a972b072a072ba62a081ba80b780912092b7b297b097a2b6a194a972b072a072ba62ba80b780912092b7))).map Grid.toRows)
private def box30373_10_gram9_run64 : Option (Grid 12) := box30373_10_gram9_run64Rows.map Grid.ofRows
private theorem box30373_10_gram9_run64_eq : (box30373_10_gram9_run32.bind (run row30373Orientation.signs 32 0xa972a94272a142a14231a270a120921092b742a721a7a2b691a4a194715331a27492a972a372a072ba62a081ba80a180b097a2b6a194a972b072a072ba62a081ba80b780912092b7b297b097a2b6a194a972b072a072ba62ba80b780912092b7)) = box30373_10_gram9_run64 := by decide +kernel

private def box30373_10_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram9_run64.bind (run row30373Orientation.signs 16 0xa972a94272a142a14231a270a120921092b742a721a7a2b691a4a194715331a2))).map Grid.toRows)
private def box30373_10_gram9_run96 : Option (Grid 12) := box30373_10_gram9_run96Rows.map Grid.ofRows
private theorem box30373_10_gram9_run96_eq : (box30373_10_gram9_run64.bind (run row30373Orientation.signs 16 0xa972a94272a142a14231a270a120921092b742a721a7a2b691a4a194715331a2)) = box30373_10_gram9_run96 := by decide +kernel

private theorem box30373_10_gram9_run : box30373_10_gram5_right.bind (run row30373Orientation.signs 112 0xa972a94272a142a14231a270a120921092b742a721a7a2b691a4a194715331a27492a972a372a072ba62a081ba80a180b097a2b6a194a972b072a072ba62a081ba80b780912092b7b297b097a2b6a194a972b072a072ba62ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b7809270b297b097a2b67285a0848253b0728490ba80b7803250b297b0977285a0848253b0724251405184905490439092703270841092b7b29772858253a0814051549071803270825081508210b0979783807398537053409192509150315021509530) = box30373_10_gram9_run96 :=
  run_from_eq row30373Orientation.signs 32 80 0xa972a94272a142a14231a270a120921092b742a721a7a2b691a4a194715331a27492a972a372a072ba62a081ba80a180b097a2b6a194a972b072a072ba62a081ba80b780912092b7b297b097a2b6a194a972b072a072ba62ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b7809270b297b097a2b67285a0848253b0728490ba80b7803250b297b0977285a0848253b0724251405184905490439092703270841092b7b29772858253a0814051549071803270825081508210b0979783807398537053409192509150315021509530 box30373_10_gram9_run0_eq (run_from_eq row30373Orientation.signs 32 48 0xa972a94272a142a14231a270a120921092b742a721a7a2b691a4a194715331a27492a972a372a072ba62a081ba80a180b097a2b6a194a972b072a072ba62a081ba80b780912092b7b297b097a2b6a194a972b072a072ba62ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b7809270b297b097a2b67285a0848253b0728490ba80b7803250b297b0977285a0848253 box30373_10_gram9_run32_eq (run_from_eq row30373Orientation.signs 32 16 0xa972a94272a142a14231a270a120921092b742a721a7a2b691a4a194715331a27492a972a372a072ba62a081ba80a180b097a2b6a194a972b072a072ba62a081ba80b780912092b7b297b097a2b6a194a972b072a072ba62ba80b780912092b7 box30373_10_gram9_run64_eq (box30373_10_gram9_run96_eq)))

def box30373_10_gram9 : Tree 12 := .close 112 0xa972a94272a142a14231a270a120921092b742a721a7a2b691a4a194715331a27492a972a372a072ba62a081ba80a180b097a2b6a194a972b072a072ba62a081ba80b780912092b7b297b097a2b6a194a972b072a072ba62ba80b780912092b7b297b097a2b6b072a072ba80b78092b7b297b097a2b6b072a072ba80b7809270b297b097a2b67285a0848253b0728490ba80b7803250b297b0977285a0848253b0724251405184905490439092703270841092b7b29772858253a0814051549071803270825081508210b0979783807398537053409192509150315021509530
private theorem box30373_10_gram9_checked : box30373_10_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box30373_10_gram9_run (by decide +kernel)

def box30373_10_gram5 : Tree 12 := .split 2 0x91809210 0 5 (98262952332775) box30373_10_gram6 box30373_10_gram9
private theorem box30373_10_gram5_checked : box30373_10_gram5.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram5_run box30373_10_gram5_left_eq box30373_10_gram5_right_eq box30373_10_gram6_checked box30373_10_gram9_checked

def box30373_10_gram3 : Tree 12 := .split 9 0x821092b72150509395839870807390537053 0 9 (97158027636757) box30373_10_gram4 box30373_10_gram5
private theorem box30373_10_gram3_checked : box30373_10_gram3.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram3_run box30373_10_gram3_left_eq box30373_10_gram3_right_eq box30373_10_gram4_checked box30373_10_gram5_checked

def box30373_10_gram1 : Tree 12 := .split 1 0x7093 0 5 (73721806724826) box30373_10_gram2 box30373_10_gram3
theorem box30373_10_gram1_checked : box30373_10_gram1.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30373_10_gram1_run box30373_10_gram1_left_eq box30373_10_gram1_right_eq box30373_10_gram2_checked box30373_10_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
