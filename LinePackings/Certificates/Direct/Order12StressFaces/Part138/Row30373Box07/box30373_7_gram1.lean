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
private def box30373_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram0_left.bind (run row30373Orientation.signs 1 0x7093))).map Grid.toRows)
private def box30373_7_gram1_run0 : Option (Grid 12) := box30373_7_gram1_run0Rows.map Grid.ofRows
private theorem box30373_7_gram1_run0_eq : (box30373_7_gram0_left.bind (run row30373Orientation.signs 1 0x7093)) = box30373_7_gram1_run0 := by decide +kernel

private theorem box30373_7_gram1_run : box30373_7_gram0_left.bind (run row30373Orientation.signs 1 0x7093) = box30373_7_gram1_run0 :=
  box30373_7_gram1_run0_eq

private def box30373_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram1_run0 0 0 0 5 (73740209361967) false).map Grid.toRows)
private def box30373_7_gram1_left : Option (Grid 12) := box30373_7_gram1_leftRows.map Grid.ofRows
private theorem box30373_7_gram1_left_eq : splitChild? row30373Orientation.signs box30373_7_gram1_run0 0 0 0 5 (73740209361967) false = box30373_7_gram1_left := by decide +kernel

private def box30373_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram1_run0 0 0 0 5 (73740209361967) true).map Grid.toRows)
private def box30373_7_gram1_right : Option (Grid 12) := box30373_7_gram1_rightRows.map Grid.ofRows
private theorem box30373_7_gram1_right_eq : splitChild? row30373Orientation.signs box30373_7_gram1_run0 0 0 0 5 (73740209361967) true = box30373_7_gram1_right := by decide +kernel

private def box30373_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram1_left.bind (run row30373Orientation.signs 2 0x72307053))).map Grid.toRows)
private def box30373_7_gram2_run0 : Option (Grid 12) := box30373_7_gram2_run0Rows.map Grid.ofRows
private theorem box30373_7_gram2_run0_eq : (box30373_7_gram1_left.bind (run row30373Orientation.signs 2 0x72307053)) = box30373_7_gram2_run0 := by decide +kernel

private theorem box30373_7_gram2_run : box30373_7_gram1_left.bind (run row30373Orientation.signs 2 0x72307053) = box30373_7_gram2_run0 :=
  box30373_7_gram2_run0_eq

def box30373_7_gram2 : Tree 12 := .close 2 0x72307053
private theorem box30373_7_gram2_checked : box30373_7_gram2.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram2_run (by decide +kernel)

private def box30373_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram1_right.bind (run row30373Orientation.signs 8 0x92b79180215050939870807390537053))).map Grid.toRows)
private def box30373_7_gram3_run0 : Option (Grid 12) := box30373_7_gram3_run0Rows.map Grid.ofRows
private theorem box30373_7_gram3_run0_eq : (box30373_7_gram1_right.bind (run row30373Orientation.signs 8 0x92b79180215050939870807390537053)) = box30373_7_gram3_run0 := by decide +kernel

private theorem box30373_7_gram3_run : box30373_7_gram1_right.bind (run row30373Orientation.signs 8 0x92b79180215050939870807390537053) = box30373_7_gram3_run0 :=
  box30373_7_gram3_run0_eq

private def box30373_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram3_run0 0 0 0 9 (93056909866322) false).map Grid.toRows)
private def box30373_7_gram3_left : Option (Grid 12) := box30373_7_gram3_leftRows.map Grid.ofRows
private theorem box30373_7_gram3_left_eq : splitChild? row30373Orientation.signs box30373_7_gram3_run0 0 0 0 9 (93056909866322) false = box30373_7_gram3_left := by decide +kernel

private def box30373_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram3_run0 0 0 0 9 (93056909866322) true).map Grid.toRows)
private def box30373_7_gram3_right : Option (Grid 12) := box30373_7_gram3_rightRows.map Grid.ofRows
private theorem box30373_7_gram3_right_eq : splitChild? row30373Orientation.signs box30373_7_gram3_run0 0 0 0 9 (93056909866322) true = box30373_7_gram3_right := by decide +kernel

private def box30373_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram3_left.bind (run row30373Orientation.signs 26 0x72b9728597839853825397b2b79292309520321092b7b29772859783985382533250315021508210321050933190953091209210))).map Grid.toRows)
private def box30373_7_gram4_run0 : Option (Grid 12) := box30373_7_gram4_run0Rows.map Grid.ofRows
private theorem box30373_7_gram4_run0_eq : (box30373_7_gram3_left.bind (run row30373Orientation.signs 26 0x72b9728597839853825397b2b79292309520321092b7b29772859783985382533250315021508210321050933190953091209210)) = box30373_7_gram4_run0 := by decide +kernel

private theorem box30373_7_gram4_run : box30373_7_gram3_left.bind (run row30373Orientation.signs 26 0x72b9728597839853825397b2b79292309520321092b7b29772859783985382533250315021508210321050933190953091209210) = box30373_7_gram4_run0 :=
  box30373_7_gram4_run0_eq

def box30373_7_gram4 : Tree 12 := .close 26 0x72b9728597839853825397b2b79292309520321092b7b29772859783985382533250315021508210321050933190953091209210
private theorem box30373_7_gram4_checked : box30373_7_gram4.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram4_run (by decide +kernel)

private def box30373_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram3_right.bind (run row30373Orientation.signs 2 0xb2979210))).map Grid.toRows)
private def box30373_7_gram5_run0 : Option (Grid 12) := box30373_7_gram5_run0Rows.map Grid.ofRows
private theorem box30373_7_gram5_run0_eq : (box30373_7_gram3_right.bind (run row30373Orientation.signs 2 0xb2979210)) = box30373_7_gram5_run0 := by decide +kernel

private theorem box30373_7_gram5_run : box30373_7_gram3_right.bind (run row30373Orientation.signs 2 0xb2979210) = box30373_7_gram5_run0 :=
  box30373_7_gram5_run0_eq

private def box30373_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram5_run0 0 0 0 5 (99916298988842) false).map Grid.toRows)
private def box30373_7_gram5_left : Option (Grid 12) := box30373_7_gram5_leftRows.map Grid.ofRows
private theorem box30373_7_gram5_left_eq : splitChild? row30373Orientation.signs box30373_7_gram5_run0 0 0 0 5 (99916298988842) false = box30373_7_gram5_left := by decide +kernel

private def box30373_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_7_gram5_run0 0 0 0 5 (99916298988842) true).map Grid.toRows)
private def box30373_7_gram5_right : Option (Grid 12) := box30373_7_gram5_rightRows.map Grid.ofRows
private theorem box30373_7_gram5_right_eq : splitChild? row30373Orientation.signs box30373_7_gram5_run0 0 0 0 5 (99916298988842) true = box30373_7_gram5_right := by decide +kernel

private def box30373_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram5_left.bind (run row30373Orientation.signs 32 0xb27676a1b780718081507130612061a861a7b297b09760b5a19497838073985386b276a26582a972b06295327032b780b5807180923092b7b297b097a2b660b57285978380739853825386b276b2b06295327032ba80b780321092b7b297b09760b57285a084978380739853825365b2b06295327032a081405184905490b580845081509230913021303210b297b097978380739853b0726072b062953270324051549031509230312092b7b29772858253607231524051549032508210321070534051549031909250915021509530))).map Grid.toRows)
private def box30373_7_gram6_run0 : Option (Grid 12) := box30373_7_gram6_run0Rows.map Grid.ofRows
private theorem box30373_7_gram6_run0_eq : (box30373_7_gram5_left.bind (run row30373Orientation.signs 32 0xb27676a1b780718081507130612061a861a7b297b09760b5a19497838073985386b276a26582a972b06295327032b780b5807180923092b7b297b097a2b660b57285978380739853825386b276b2b06295327032ba80b780321092b7b297b09760b57285a084978380739853825365b2b06295327032a081405184905490b580845081509230913021303210b297b097978380739853b0726072b062953270324051549031509230312092b7b29772858253607231524051549032508210321070534051549031909250915021509530)) = box30373_7_gram6_run0 := by decide +kernel

private def box30373_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram6_run0.bind (run row30373Orientation.signs 32 0xb27676a1b780718081507130612061a861a7b297b09760b5a19497838073985386b276a26582a972b06295327032b780b5807180923092b7b297b097a2b660b57285978380739853825386b276b2b06295327032ba80b780321092b7b297b09760b57285a084978380739853825365b2b06295327032a081405184905490b580845081509230913021303210b297b097))).map Grid.toRows)
private def box30373_7_gram6_run32 : Option (Grid 12) := box30373_7_gram6_run32Rows.map Grid.ofRows
private theorem box30373_7_gram6_run32_eq : (box30373_7_gram6_run0.bind (run row30373Orientation.signs 32 0xb27676a1b780718081507130612061a861a7b297b09760b5a19497838073985386b276a26582a972b06295327032b780b5807180923092b7b297b097a2b660b57285978380739853825386b276b2b06295327032ba80b780321092b7b297b09760b57285a084978380739853825365b2b06295327032a081405184905490b580845081509230913021303210b297b097)) = box30373_7_gram6_run32 := by decide +kernel

private def box30373_7_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram6_run32.bind (run row30373Orientation.signs 32 0xb27676a1b780718081507130612061a861a7b297b09760b5a19497838073985386b276a26582a972b06295327032b780b5807180923092b7b297b097a2b660b57285978380739853825386b276b2b062))).map Grid.toRows)
private def box30373_7_gram6_run64 : Option (Grid 12) := box30373_7_gram6_run64Rows.map Grid.ofRows
private theorem box30373_7_gram6_run64_eq : (box30373_7_gram6_run32.bind (run row30373Orientation.signs 32 0xb27676a1b780718081507130612061a861a7b297b09760b5a19497838073985386b276a26582a972b06295327032b780b5807180923092b7b297b097a2b660b57285978380739853825386b276b2b062)) = box30373_7_gram6_run64 := by decide +kernel

private def box30373_7_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram6_run64.bind (run row30373Orientation.signs 8 0xb27676a1b780718081507130612061a8))).map Grid.toRows)
private def box30373_7_gram6_run96 : Option (Grid 12) := box30373_7_gram6_run96Rows.map Grid.ofRows
private theorem box30373_7_gram6_run96_eq : (box30373_7_gram6_run64.bind (run row30373Orientation.signs 8 0xb27676a1b780718081507130612061a8)) = box30373_7_gram6_run96 := by decide +kernel

private theorem box30373_7_gram6_run : box30373_7_gram5_left.bind (run row30373Orientation.signs 104 0xb27676a1b780718081507130612061a861a7b297b09760b5a19497838073985386b276a26582a972b06295327032b780b5807180923092b7b297b097a2b660b57285978380739853825386b276b2b06295327032ba80b780321092b7b297b09760b57285a084978380739853825365b2b06295327032a081405184905490b580845081509230913021303210b297b097978380739853b0726072b062953270324051549031509230312092b7b29772858253607231524051549032508210321070534051549031909250915021509530) = box30373_7_gram6_run96 :=
  run_from_eq row30373Orientation.signs 32 72 0xb27676a1b780718081507130612061a861a7b297b09760b5a19497838073985386b276a26582a972b06295327032b780b5807180923092b7b297b097a2b660b57285978380739853825386b276b2b06295327032ba80b780321092b7b297b09760b57285a084978380739853825365b2b06295327032a081405184905490b580845081509230913021303210b297b097978380739853b0726072b062953270324051549031509230312092b7b29772858253607231524051549032508210321070534051549031909250915021509530 box30373_7_gram6_run0_eq (run_from_eq row30373Orientation.signs 32 40 0xb27676a1b780718081507130612061a861a7b297b09760b5a19497838073985386b276a26582a972b06295327032b780b5807180923092b7b297b097a2b660b57285978380739853825386b276b2b06295327032ba80b780321092b7b297b09760b57285a084978380739853825365b2b06295327032a081405184905490b580845081509230913021303210b297b097 box30373_7_gram6_run32_eq (run_from_eq row30373Orientation.signs 32 8 0xb27676a1b780718081507130612061a861a7b297b09760b5a19497838073985386b276a26582a972b06295327032b780b5807180923092b7b297b097a2b660b57285978380739853825386b276b2b062 box30373_7_gram6_run64_eq (box30373_7_gram6_run96_eq)))

def box30373_7_gram6 : Tree 12 := .close 104 0xb27676a1b780718081507130612061a861a7b297b09760b5a19497838073985386b276a26582a972b06295327032b780b5807180923092b7b297b097a2b660b57285978380739853825386b276b2b06295327032ba80b780321092b7b297b09760b57285a084978380739853825365b2b06295327032a081405184905490b580845081509230913021303210b297b097978380739853b0726072b062953270324051549031509230312092b7b29772858253607231524051549032508210321070534051549031909250915021509530
private theorem box30373_7_gram6_checked : box30373_7_gram6.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box30373_7_gram6_run (by decide +kernel)

private def box30373_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram5_right.bind (run row30373Orientation.signs 32 0x81a6a186a194a9729152a94286b1b180a97092708150215095309520b120612092b742a7b297b097a2b660b5728570935093978398538253805386b265b27490ba80b780b580325021509530b520952092b7b297b0977285a0847093509397839853825340514231849054904390b780b580b1809270325095208410321092b7b29772858253b152b052a08142514051549032903190b5803270825081509120821092b7b597b297b0979783807398537053b0526052409192509150315021509530))).map Grid.toRows)
private def box30373_7_gram7_run0 : Option (Grid 12) := box30373_7_gram7_run0Rows.map Grid.ofRows
private theorem box30373_7_gram7_run0_eq : (box30373_7_gram5_right.bind (run row30373Orientation.signs 32 0x81a6a186a194a9729152a94286b1b180a97092708150215095309520b120612092b742a7b297b097a2b660b5728570935093978398538253805386b265b27490ba80b780b580325021509530b520952092b7b297b0977285a0847093509397839853825340514231849054904390b780b580b1809270325095208410321092b7b29772858253b152b052a08142514051549032903190b5803270825081509120821092b7b597b297b0979783807398537053b0526052409192509150315021509530)) = box30373_7_gram7_run0 := by decide +kernel

private def box30373_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram7_run0.bind (run row30373Orientation.signs 32 0x81a6a186a194a9729152a94286b1b180a97092708150215095309520b120612092b742a7b297b097a2b660b5728570935093978398538253805386b265b27490ba80b780b580325021509530b520952092b7b297b0977285a0847093509397839853825340514231849054904390b780b580b1809270325095208410321092b7b297))).map Grid.toRows)
private def box30373_7_gram7_run32 : Option (Grid 12) := box30373_7_gram7_run32Rows.map Grid.ofRows
private theorem box30373_7_gram7_run32_eq : (box30373_7_gram7_run0.bind (run row30373Orientation.signs 32 0x81a6a186a194a9729152a94286b1b180a97092708150215095309520b120612092b742a7b297b097a2b660b5728570935093978398538253805386b265b27490ba80b780b580325021509530b520952092b7b297b0977285a0847093509397839853825340514231849054904390b780b580b1809270325095208410321092b7b297)) = box30373_7_gram7_run32 := by decide +kernel

private def box30373_7_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram7_run32.bind (run row30373Orientation.signs 32 0x81a6a186a194a9729152a94286b1b180a97092708150215095309520b120612092b742a7b297b097a2b660b5728570935093978398538253805386b265b27490ba80))).map Grid.toRows)
private def box30373_7_gram7_run64 : Option (Grid 12) := box30373_7_gram7_run64Rows.map Grid.ofRows
private theorem box30373_7_gram7_run64_eq : (box30373_7_gram7_run32.bind (run row30373Orientation.signs 32 0x81a6a186a194a9729152a94286b1b180a97092708150215095309520b120612092b742a7b297b097a2b660b5728570935093978398538253805386b265b27490ba80)) = box30373_7_gram7_run64 := by decide +kernel

private def box30373_7_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_7_gram7_run64.bind (run row30373Orientation.signs 1 0x81a6))).map Grid.toRows)
private def box30373_7_gram7_run96 : Option (Grid 12) := box30373_7_gram7_run96Rows.map Grid.ofRows
private theorem box30373_7_gram7_run96_eq : (box30373_7_gram7_run64.bind (run row30373Orientation.signs 1 0x81a6)) = box30373_7_gram7_run96 := by decide +kernel

private theorem box30373_7_gram7_run : box30373_7_gram5_right.bind (run row30373Orientation.signs 97 0x81a6a186a194a9729152a94286b1b180a97092708150215095309520b120612092b742a7b297b097a2b660b5728570935093978398538253805386b265b27490ba80b780b580325021509530b520952092b7b297b0977285a0847093509397839853825340514231849054904390b780b580b1809270325095208410321092b7b29772858253b152b052a08142514051549032903190b5803270825081509120821092b7b597b297b0979783807398537053b0526052409192509150315021509530) = box30373_7_gram7_run96 :=
  run_from_eq row30373Orientation.signs 32 65 0x81a6a186a194a9729152a94286b1b180a97092708150215095309520b120612092b742a7b297b097a2b660b5728570935093978398538253805386b265b27490ba80b780b580325021509530b520952092b7b297b0977285a0847093509397839853825340514231849054904390b780b580b1809270325095208410321092b7b29772858253b152b052a08142514051549032903190b5803270825081509120821092b7b597b297b0979783807398537053b0526052409192509150315021509530 box30373_7_gram7_run0_eq (run_from_eq row30373Orientation.signs 32 33 0x81a6a186a194a9729152a94286b1b180a97092708150215095309520b120612092b742a7b297b097a2b660b5728570935093978398538253805386b265b27490ba80b780b580325021509530b520952092b7b297b0977285a0847093509397839853825340514231849054904390b780b580b1809270325095208410321092b7b297 box30373_7_gram7_run32_eq (run_from_eq row30373Orientation.signs 32 1 0x81a6a186a194a9729152a94286b1b180a97092708150215095309520b120612092b742a7b297b097a2b660b5728570935093978398538253805386b265b27490ba80 box30373_7_gram7_run64_eq (box30373_7_gram7_run96_eq)))

def box30373_7_gram7 : Tree 12 := .close 97 0x81a6a186a194a9729152a94286b1b180a97092708150215095309520b120612092b742a7b297b097a2b660b5728570935093978398538253805386b265b27490ba80b780b580325021509530b520952092b7b297b0977285a0847093509397839853825340514231849054904390b780b580b1809270325095208410321092b7b29772858253b152b052a08142514051549032903190b5803270825081509120821092b7b597b297b0979783807398537053b0526052409192509150315021509530
private theorem box30373_7_gram7_checked : box30373_7_gram7.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box30373_7_gram7_run (by decide +kernel)

def box30373_7_gram5 : Tree 12 := .split 2 0xb2979210 0 5 (99916298988842) box30373_7_gram6 box30373_7_gram7
private theorem box30373_7_gram5_checked : box30373_7_gram5.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box30373_7_gram5_run box30373_7_gram5_left_eq box30373_7_gram5_right_eq box30373_7_gram6_checked box30373_7_gram7_checked

def box30373_7_gram3 : Tree 12 := .split 8 0x92b79180215050939870807390537053 0 9 (93056909866322) box30373_7_gram4 box30373_7_gram5
private theorem box30373_7_gram3_checked : box30373_7_gram3.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30373_7_gram3_run box30373_7_gram3_left_eq box30373_7_gram3_right_eq box30373_7_gram4_checked box30373_7_gram5_checked

def box30373_7_gram1 : Tree 12 := .split 1 0x7093 0 5 (73740209361967) box30373_7_gram2 box30373_7_gram3
theorem box30373_7_gram1_checked : box30373_7_gram1.checkToFrom row30373Orientation.signs (fun _ => false) box30373_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30373_7_gram1_run box30373_7_gram1_left_eq box30373_7_gram1_right_eq box30373_7_gram2_checked box30373_7_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
