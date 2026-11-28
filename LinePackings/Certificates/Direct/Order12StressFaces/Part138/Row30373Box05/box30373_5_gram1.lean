module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box05.Bounds

/-! # Gram checks for row 30373 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_5_gram0_left.bind (run row30373Orientation.signs 1 0x7093))).map Grid.toRows)
private def box30373_5_gram1_run0 : Option (Grid 12) := box30373_5_gram1_run0Rows.map Grid.ofRows
private theorem box30373_5_gram1_run0_eq : (box30373_5_gram0_left.bind (run row30373Orientation.signs 1 0x7093)) = box30373_5_gram1_run0 := by decide +kernel

private theorem box30373_5_gram1_run : box30373_5_gram0_left.bind (run row30373Orientation.signs 1 0x7093) = box30373_5_gram1_run0 :=
  box30373_5_gram1_run0_eq

private def box30373_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_5_gram1_run0 0 0 0 5 (73746497589073) false).map Grid.toRows)
private def box30373_5_gram1_left : Option (Grid 12) := box30373_5_gram1_leftRows.map Grid.ofRows
private theorem box30373_5_gram1_left_eq : splitChild? row30373Orientation.signs box30373_5_gram1_run0 0 0 0 5 (73746497589073) false = box30373_5_gram1_left := by decide +kernel

private def box30373_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_5_gram1_run0 0 0 0 5 (73746497589073) true).map Grid.toRows)
private def box30373_5_gram1_right : Option (Grid 12) := box30373_5_gram1_rightRows.map Grid.ofRows
private theorem box30373_5_gram1_right_eq : splitChild? row30373Orientation.signs box30373_5_gram1_run0 0 0 0 5 (73746497589073) true = box30373_5_gram1_right := by decide +kernel

private def box30373_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_5_gram1_left.bind (run row30373Orientation.signs 2 0x72307053))).map Grid.toRows)
private def box30373_5_gram2_run0 : Option (Grid 12) := box30373_5_gram2_run0Rows.map Grid.ofRows
private theorem box30373_5_gram2_run0_eq : (box30373_5_gram1_left.bind (run row30373Orientation.signs 2 0x72307053)) = box30373_5_gram2_run0 := by decide +kernel

private theorem box30373_5_gram2_run : box30373_5_gram1_left.bind (run row30373Orientation.signs 2 0x72307053) = box30373_5_gram2_run0 :=
  box30373_5_gram2_run0_eq

def box30373_5_gram2 : Tree 12 := .close 2 0x72307053
private theorem box30373_5_gram2_checked : box30373_5_gram2.checkToFrom row30373Orientation.signs (fun _ => false) box30373_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30373_5_gram2_run (by decide +kernel)

private def box30373_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_5_gram1_right.bind (run row30373Orientation.signs 11 0x92b7b297215092305093918098703270807390537053))).map Grid.toRows)
private def box30373_5_gram3_run0 : Option (Grid 12) := box30373_5_gram3_run0Rows.map Grid.ofRows
private theorem box30373_5_gram3_run0_eq : (box30373_5_gram1_right.bind (run row30373Orientation.signs 11 0x92b7b297215092305093918098703270807390537053)) = box30373_5_gram3_run0 := by decide +kernel

private theorem box30373_5_gram3_run : box30373_5_gram1_right.bind (run row30373Orientation.signs 11 0x92b7b297215092305093918098703270807390537053) = box30373_5_gram3_run0 :=
  box30373_5_gram3_run0_eq

private def box30373_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_5_gram3_run0 0 0 0 9 (90387229256468) false).map Grid.toRows)
private def box30373_5_gram3_left : Option (Grid 12) := box30373_5_gram3_leftRows.map Grid.ofRows
private theorem box30373_5_gram3_left_eq : splitChild? row30373Orientation.signs box30373_5_gram3_run0 0 0 0 9 (90387229256468) false = box30373_5_gram3_left := by decide +kernel

private def box30373_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_5_gram3_run0 0 0 0 9 (90387229256468) true).map Grid.toRows)
private def box30373_5_gram3_right : Option (Grid 12) := box30373_5_gram3_rightRows.map Grid.ofRows
private theorem box30373_5_gram3_right_eq : splitChild? row30373Orientation.signs box30373_5_gram3_run0 0 0 0 9 (90387229256468) true = box30373_5_gram3_right := by decide +kernel

private def box30373_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_5_gram3_left.bind (run row30373Orientation.signs 22 0x9230321092b7b29772859783985382533250315021509530923095208210321092b7b2975093319095209120))).map Grid.toRows)
private def box30373_5_gram4_run0 : Option (Grid 12) := box30373_5_gram4_run0Rows.map Grid.ofRows
private theorem box30373_5_gram4_run0_eq : (box30373_5_gram3_left.bind (run row30373Orientation.signs 22 0x9230321092b7b29772859783985382533250315021509530923095208210321092b7b2975093319095209120)) = box30373_5_gram4_run0 := by decide +kernel

private theorem box30373_5_gram4_run : box30373_5_gram3_left.bind (run row30373Orientation.signs 22 0x9230321092b7b29772859783985382533250315021509530923095208210321092b7b2975093319095209120) = box30373_5_gram4_run0 :=
  box30373_5_gram4_run0_eq

def box30373_5_gram4 : Tree 12 := .close 22 0x9230321092b7b29772859783985382533250315021509530923095208210321092b7b2975093319095209120
private theorem box30373_5_gram4_checked : box30373_5_gram4.checkToFrom row30373Orientation.signs (fun _ => false) box30373_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box30373_5_gram4_run (by decide +kernel)

private def box30373_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_5_gram3_right.bind (run row30373Orientation.signs 2 0x40919120))).map Grid.toRows)
private def box30373_5_gram5_run0 : Option (Grid 12) := box30373_5_gram5_run0Rows.map Grid.ofRows
private theorem box30373_5_gram5_run0_eq : (box30373_5_gram3_right.bind (run row30373Orientation.signs 2 0x40919120)) = box30373_5_gram5_run0 := by decide +kernel

private theorem box30373_5_gram5_run : box30373_5_gram3_right.bind (run row30373Orientation.signs 2 0x40919120) = box30373_5_gram5_run0 :=
  box30373_5_gram5_run0_eq

private def box30373_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_5_gram5_run0 0 0 0 5 (101004909595155) false).map Grid.toRows)
private def box30373_5_gram5_left : Option (Grid 12) := box30373_5_gram5_leftRows.map Grid.ofRows
private theorem box30373_5_gram5_left_eq : splitChild? row30373Orientation.signs box30373_5_gram5_run0 0 0 0 5 (101004909595155) false = box30373_5_gram5_left := by decide +kernel

private def box30373_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_5_gram5_run0 0 0 0 5 (101004909595155) true).map Grid.toRows)
private def box30373_5_gram5_right : Option (Grid 12) := box30373_5_gram5_rightRows.map Grid.ofRows
private theorem box30373_5_gram5_right_eq : splitChild? row30373Orientation.signs box30373_5_gram5_run0 0 0 0 5 (101004909595155) true = box30373_5_gram5_right := by decide +kernel

private def box30373_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_5_gram5_left.bind (run row30373Orientation.signs 32 0xb2a6a294ba72a97242515490b78092b7b297b097a2b672859783807398538253b06295327032ba809230321092b7b297b0977285a0849783807398538253b0726072b06295327032405184905490845092302130321092b7b297728582536072405184905490325031509230312082103210807398537053405154903190915021509530))).map Grid.toRows)
private def box30373_5_gram6_run0 : Option (Grid 12) := box30373_5_gram6_run0Rows.map Grid.ofRows
private theorem box30373_5_gram6_run0_eq : (box30373_5_gram5_left.bind (run row30373Orientation.signs 32 0xb2a6a294ba72a97242515490b78092b7b297b097a2b672859783807398538253b06295327032ba809230321092b7b297b0977285a0849783807398538253b0726072b06295327032405184905490845092302130321092b7b297728582536072405184905490325031509230312082103210807398537053405154903190915021509530)) = box30373_5_gram6_run0 := by decide +kernel

private def box30373_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_5_gram6_run0.bind (run row30373Orientation.signs 32 0xb2a6a294ba72a97242515490b78092b7b297b097a2b672859783807398538253b06295327032ba809230321092b7b297b0977285a0849783807398538253b0726072b062))).map Grid.toRows)
private def box30373_5_gram6_run32 : Option (Grid 12) := box30373_5_gram6_run32Rows.map Grid.ofRows
private theorem box30373_5_gram6_run32_eq : (box30373_5_gram6_run0.bind (run row30373Orientation.signs 32 0xb2a6a294ba72a97242515490b78092b7b297b097a2b672859783807398538253b06295327032ba809230321092b7b297b0977285a0849783807398538253b0726072b062)) = box30373_5_gram6_run32 := by decide +kernel

private def box30373_5_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_5_gram6_run32.bind (run row30373Orientation.signs 2 0xb2a6a294))).map Grid.toRows)
private def box30373_5_gram6_run64 : Option (Grid 12) := box30373_5_gram6_run64Rows.map Grid.ofRows
private theorem box30373_5_gram6_run64_eq : (box30373_5_gram6_run32.bind (run row30373Orientation.signs 2 0xb2a6a294)) = box30373_5_gram6_run64 := by decide +kernel

private theorem box30373_5_gram6_run : box30373_5_gram5_left.bind (run row30373Orientation.signs 66 0xb2a6a294ba72a97242515490b78092b7b297b097a2b672859783807398538253b06295327032ba809230321092b7b297b0977285a0849783807398538253b0726072b06295327032405184905490845092302130321092b7b297728582536072405184905490325031509230312082103210807398537053405154903190915021509530) = box30373_5_gram6_run64 :=
  run_from_eq row30373Orientation.signs 32 34 0xb2a6a294ba72a97242515490b78092b7b297b097a2b672859783807398538253b06295327032ba809230321092b7b297b0977285a0849783807398538253b0726072b06295327032405184905490845092302130321092b7b297728582536072405184905490325031509230312082103210807398537053405154903190915021509530 box30373_5_gram6_run0_eq (run_from_eq row30373Orientation.signs 32 2 0xb2a6a294ba72a97242515490b78092b7b297b097a2b672859783807398538253b06295327032ba809230321092b7b297b0977285a0849783807398538253b0726072b062 box30373_5_gram6_run32_eq (box30373_5_gram6_run64_eq))

def box30373_5_gram6 : Tree 12 := .close 66 0xb2a6a294ba72a97242515490b78092b7b297b097a2b672859783807398538253b06295327032ba809230321092b7b297b0977285a0849783807398538253b0726072b06295327032405184905490845092302130321092b7b297728582536072405184905490325031509230312082103210807398537053405154903190915021509530
private theorem box30373_5_gram6_checked : box30373_5_gram6.checkToFrom row30373Orientation.signs (fun _ => false) box30373_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box30373_5_gram6_run (by decide +kernel)

private def box30373_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_5_gram5_right.bind (run row30373Orientation.signs 32 0xa972a94242319250315021509530952092b742a7a2b65093978398537490ba80b780952092b77285a084978398538253b05242514051849054904390b5803250952084108210321092b7b597b297b09750939783807398537053b05240515490319092509150215095309520))).map Grid.toRows)
private def box30373_5_gram7_run0 : Option (Grid 12) := box30373_5_gram7_run0Rows.map Grid.ofRows
private theorem box30373_5_gram7_run0_eq : (box30373_5_gram5_right.bind (run row30373Orientation.signs 32 0xa972a94242319250315021509530952092b742a7a2b65093978398537490ba80b780952092b77285a084978398538253b05242514051849054904390b5803250952084108210321092b7b597b297b09750939783807398537053b05240515490319092509150215095309520)) = box30373_5_gram7_run0 := by decide +kernel

private def box30373_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_5_gram7_run0.bind (run row30373Orientation.signs 22 0xa972a94242319250315021509530952092b742a7a2b65093978398537490ba80b780952092b77285a0849783))).map Grid.toRows)
private def box30373_5_gram7_run32 : Option (Grid 12) := box30373_5_gram7_run32Rows.map Grid.ofRows
private theorem box30373_5_gram7_run32_eq : (box30373_5_gram7_run0.bind (run row30373Orientation.signs 22 0xa972a94242319250315021509530952092b742a7a2b65093978398537490ba80b780952092b77285a0849783)) = box30373_5_gram7_run32 := by decide +kernel

private theorem box30373_5_gram7_run : box30373_5_gram5_right.bind (run row30373Orientation.signs 54 0xa972a94242319250315021509530952092b742a7a2b65093978398537490ba80b780952092b77285a084978398538253b05242514051849054904390b5803250952084108210321092b7b597b297b09750939783807398537053b05240515490319092509150215095309520) = box30373_5_gram7_run32 :=
  run_from_eq row30373Orientation.signs 32 22 0xa972a94242319250315021509530952092b742a7a2b65093978398537490ba80b780952092b77285a084978398538253b05242514051849054904390b5803250952084108210321092b7b597b297b09750939783807398537053b05240515490319092509150215095309520 box30373_5_gram7_run0_eq (box30373_5_gram7_run32_eq)

def box30373_5_gram7 : Tree 12 := .close 54 0xa972a94242319250315021509530952092b742a7a2b65093978398537490ba80b780952092b77285a084978398538253b05242514051849054904390b5803250952084108210321092b7b597b297b09750939783807398537053b05240515490319092509150215095309520
private theorem box30373_5_gram7_checked : box30373_5_gram7.checkToFrom row30373Orientation.signs (fun _ => false) box30373_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box30373_5_gram7_run (by decide +kernel)

def box30373_5_gram5 : Tree 12 := .split 2 0x40919120 0 5 (101004909595155) box30373_5_gram6 box30373_5_gram7
private theorem box30373_5_gram5_checked : box30373_5_gram5.checkToFrom row30373Orientation.signs (fun _ => false) box30373_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box30373_5_gram5_run box30373_5_gram5_left_eq box30373_5_gram5_right_eq box30373_5_gram6_checked box30373_5_gram7_checked

def box30373_5_gram3 : Tree 12 := .split 11 0x92b7b297215092305093918098703270807390537053 0 9 (90387229256468) box30373_5_gram4 box30373_5_gram5
private theorem box30373_5_gram3_checked : box30373_5_gram3.checkToFrom row30373Orientation.signs (fun _ => false) box30373_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30373_5_gram3_run box30373_5_gram3_left_eq box30373_5_gram3_right_eq box30373_5_gram4_checked box30373_5_gram5_checked

def box30373_5_gram1 : Tree 12 := .split 1 0x7093 0 5 (73746497589073) box30373_5_gram2 box30373_5_gram3
theorem box30373_5_gram1_checked : box30373_5_gram1.checkToFrom row30373Orientation.signs (fun _ => false) box30373_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30373_5_gram1_run box30373_5_gram1_left_eq box30373_5_gram1_right_eq box30373_5_gram2_checked box30373_5_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
