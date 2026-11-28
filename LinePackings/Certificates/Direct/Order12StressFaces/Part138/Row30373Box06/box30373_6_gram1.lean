module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box06.Bounds

/-! # Gram checks for row 30373 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram0_left.bind (run row30373Orientation.signs 1 0x7093))).map Grid.toRows)
private def box30373_6_gram1_run0 : Option (Grid 12) := box30373_6_gram1_run0Rows.map Grid.ofRows
private theorem box30373_6_gram1_run0_eq : (box30373_6_gram0_left.bind (run row30373Orientation.signs 1 0x7093)) = box30373_6_gram1_run0 := by decide +kernel

private theorem box30373_6_gram1_run : box30373_6_gram0_left.bind (run row30373Orientation.signs 1 0x7093) = box30373_6_gram1_run0 :=
  box30373_6_gram1_run0_eq

private def box30373_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram1_run0 0 0 0 5 (73743942560780) false).map Grid.toRows)
private def box30373_6_gram1_left : Option (Grid 12) := box30373_6_gram1_leftRows.map Grid.ofRows
private theorem box30373_6_gram1_left_eq : splitChild? row30373Orientation.signs box30373_6_gram1_run0 0 0 0 5 (73743942560780) false = box30373_6_gram1_left := by decide +kernel

private def box30373_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram1_run0 0 0 0 5 (73743942560780) true).map Grid.toRows)
private def box30373_6_gram1_right : Option (Grid 12) := box30373_6_gram1_rightRows.map Grid.ofRows
private theorem box30373_6_gram1_right_eq : splitChild? row30373Orientation.signs box30373_6_gram1_run0 0 0 0 5 (73743942560780) true = box30373_6_gram1_right := by decide +kernel

private def box30373_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram1_left.bind (run row30373Orientation.signs 2 0x72307053))).map Grid.toRows)
private def box30373_6_gram2_run0 : Option (Grid 12) := box30373_6_gram2_run0Rows.map Grid.ofRows
private theorem box30373_6_gram2_run0_eq : (box30373_6_gram1_left.bind (run row30373Orientation.signs 2 0x72307053)) = box30373_6_gram2_run0 := by decide +kernel

private theorem box30373_6_gram2_run : box30373_6_gram1_left.bind (run row30373Orientation.signs 2 0x72307053) = box30373_6_gram2_run0 :=
  box30373_6_gram2_run0_eq

def box30373_6_gram2 : Tree 12 := .close 2 0x72307053
private theorem box30373_6_gram2_checked : box30373_6_gram2.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box30373_6_gram2_run (by decide +kernel)

private def box30373_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram1_right.bind (run row30373Orientation.signs 8 0x92b72150509395839180987090537053))).map Grid.toRows)
private def box30373_6_gram3_run0 : Option (Grid 12) := box30373_6_gram3_run0Rows.map Grid.ofRows
private theorem box30373_6_gram3_run0_eq : (box30373_6_gram1_right.bind (run row30373Orientation.signs 8 0x92b72150509395839180987090537053)) = box30373_6_gram3_run0 := by decide +kernel

private theorem box30373_6_gram3_run : box30373_6_gram1_right.bind (run row30373Orientation.signs 8 0x92b72150509395839180987090537053) = box30373_6_gram3_run0 :=
  box30373_6_gram3_run0_eq

private def box30373_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram3_run0 0 0 0 9 (91715893482533) false).map Grid.toRows)
private def box30373_6_gram3_left : Option (Grid 12) := box30373_6_gram3_leftRows.map Grid.ofRows
private theorem box30373_6_gram3_left_eq : splitChild? row30373Orientation.signs box30373_6_gram3_run0 0 0 0 9 (91715893482533) false = box30373_6_gram3_left := by decide +kernel

private def box30373_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram3_run0 0 0 0 9 (91715893482533) true).map Grid.toRows)
private def box30373_6_gram3_right : Option (Grid 12) := box30373_6_gram3_rightRows.map Grid.ofRows
private theorem box30373_6_gram3_right_eq : splitChild? row30373Orientation.signs box30373_6_gram3_run0 0 0 0 9 (91715893482533) true = box30373_6_gram3_right := by decide +kernel

private def box30373_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram3_left.bind (run row30373Orientation.signs 22 0xb7929230321092b7b29772859783985382533250315021509530923082103210509380733190952091209210))).map Grid.toRows)
private def box30373_6_gram4_run0 : Option (Grid 12) := box30373_6_gram4_run0Rows.map Grid.ofRows
private theorem box30373_6_gram4_run0_eq : (box30373_6_gram3_left.bind (run row30373Orientation.signs 22 0xb7929230321092b7b29772859783985382533250315021509530923082103210509380733190952091209210)) = box30373_6_gram4_run0 := by decide +kernel

private theorem box30373_6_gram4_run : box30373_6_gram3_left.bind (run row30373Orientation.signs 22 0xb7929230321092b7b29772859783985382533250315021509530923082103210509380733190952091209210) = box30373_6_gram4_run0 :=
  box30373_6_gram4_run0_eq

def box30373_6_gram4 : Tree 12 := .close 22 0xb7929230321092b7b29772859783985382533250315021509530923082103210509380733190952091209210
private theorem box30373_6_gram4_checked : box30373_6_gram4.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box30373_6_gram4_run (by decide +kernel)

private def box30373_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram3_right.bind (run row30373Orientation.signs 2 0xb2979210))).map Grid.toRows)
private def box30373_6_gram5_run0 : Option (Grid 12) := box30373_6_gram5_run0Rows.map Grid.ofRows
private theorem box30373_6_gram5_run0_eq : (box30373_6_gram3_right.bind (run row30373Orientation.signs 2 0xb2979210)) = box30373_6_gram5_run0 := by decide +kernel

private theorem box30373_6_gram5_run : box30373_6_gram3_right.bind (run row30373Orientation.signs 2 0xb2979210) = box30373_6_gram5_run0 :=
  box30373_6_gram5_run0_eq

private def box30373_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram5_run0 0 0 0 5 (100461953882323) false).map Grid.toRows)
private def box30373_6_gram5_left : Option (Grid 12) := box30373_6_gram5_leftRows.map Grid.ofRows
private theorem box30373_6_gram5_left_eq : splitChild? row30373Orientation.signs box30373_6_gram5_run0 0 0 0 5 (100461953882323) false = box30373_6_gram5_left := by decide +kernel

private def box30373_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_6_gram5_run0 0 0 0 5 (100461953882323) true).map Grid.toRows)
private def box30373_6_gram5_right : Option (Grid 12) := box30373_6_gram5_rightRows.map Grid.ofRows
private theorem box30373_6_gram5_right_eq : splitChild? row30373Orientation.signs box30373_6_gram5_run0 0 0 0 5 (100461953882323) true = box30373_6_gram5_right := by decide +kernel

private def box30373_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram5_left.bind (run row30373Orientation.signs 32 0xb76276a1b780718081507130612061a861a7b297b097a194978380735073985386b276b260b276a2a972b062915295327032b780718092b7b297b097a2b660b57285978380739853825365b2b06295327032ba80b5809230321092b7b297b097a084b0726072b06297327032405184905490923021303210b29772858453825343926072a08142514051549043903250815031509230312082103210807398537053405154903190915021509530))).map Grid.toRows)
private def box30373_6_gram6_run0 : Option (Grid 12) := box30373_6_gram6_run0Rows.map Grid.ofRows
private theorem box30373_6_gram6_run0_eq : (box30373_6_gram5_left.bind (run row30373Orientation.signs 32 0xb76276a1b780718081507130612061a861a7b297b097a194978380735073985386b276b260b276a2a972b062915295327032b780718092b7b297b097a2b660b57285978380739853825365b2b06295327032ba80b5809230321092b7b297b097a084b0726072b06297327032405184905490923021303210b29772858453825343926072a08142514051549043903250815031509230312082103210807398537053405154903190915021509530)) = box30373_6_gram6_run0 := by decide +kernel

private def box30373_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram6_run0.bind (run row30373Orientation.signs 32 0xb76276a1b780718081507130612061a861a7b297b097a194978380735073985386b276b260b276a2a972b062915295327032b780718092b7b297b097a2b660b57285978380739853825365b2b06295327032ba80b5809230321092b7b297b097a084b0726072b062973270324051))).map Grid.toRows)
private def box30373_6_gram6_run32 : Option (Grid 12) := box30373_6_gram6_run32Rows.map Grid.ofRows
private theorem box30373_6_gram6_run32_eq : (box30373_6_gram6_run0.bind (run row30373Orientation.signs 32 0xb76276a1b780718081507130612061a861a7b297b097a194978380735073985386b276b260b276a2a972b062915295327032b780718092b7b297b097a2b660b57285978380739853825365b2b06295327032ba80b5809230321092b7b297b097a084b0726072b062973270324051)) = box30373_6_gram6_run32 := by decide +kernel

private def box30373_6_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram6_run32.bind (run row30373Orientation.signs 23 0xb76276a1b780718081507130612061a861a7b297b097a194978380735073985386b276b260b276a2a972b0629152))).map Grid.toRows)
private def box30373_6_gram6_run64 : Option (Grid 12) := box30373_6_gram6_run64Rows.map Grid.ofRows
private theorem box30373_6_gram6_run64_eq : (box30373_6_gram6_run32.bind (run row30373Orientation.signs 23 0xb76276a1b780718081507130612061a861a7b297b097a194978380735073985386b276b260b276a2a972b0629152)) = box30373_6_gram6_run64 := by decide +kernel

private theorem box30373_6_gram6_run : box30373_6_gram5_left.bind (run row30373Orientation.signs 87 0xb76276a1b780718081507130612061a861a7b297b097a194978380735073985386b276b260b276a2a972b062915295327032b780718092b7b297b097a2b660b57285978380739853825365b2b06295327032ba80b5809230321092b7b297b097a084b0726072b06297327032405184905490923021303210b29772858453825343926072a08142514051549043903250815031509230312082103210807398537053405154903190915021509530) = box30373_6_gram6_run64 :=
  run_from_eq row30373Orientation.signs 32 55 0xb76276a1b780718081507130612061a861a7b297b097a194978380735073985386b276b260b276a2a972b062915295327032b780718092b7b297b097a2b660b57285978380739853825365b2b06295327032ba80b5809230321092b7b297b097a084b0726072b06297327032405184905490923021303210b29772858453825343926072a08142514051549043903250815031509230312082103210807398537053405154903190915021509530 box30373_6_gram6_run0_eq (run_from_eq row30373Orientation.signs 32 23 0xb76276a1b780718081507130612061a861a7b297b097a194978380735073985386b276b260b276a2a972b062915295327032b780718092b7b297b097a2b660b57285978380739853825365b2b06295327032ba80b5809230321092b7b297b097a084b0726072b062973270324051 box30373_6_gram6_run32_eq (box30373_6_gram6_run64_eq))

def box30373_6_gram6 : Tree 12 := .close 87 0xb76276a1b780718081507130612061a861a7b297b097a194978380735073985386b276b260b276a2a972b062915295327032b780718092b7b297b097a2b660b57285978380739853825365b2b06295327032ba80b5809230321092b7b297b097a084b0726072b06297327032405184905490923021303210b29772858453825343926072a08142514051549043903250815031509230312082103210807398537053405154903190915021509530
private theorem box30373_6_gram6_checked : box30373_6_gram6.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box30373_6_gram6_run (by decide +kernel)

private def box30373_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram5_right.bind (run row30373Orientation.signs 32 0xa372a34242314321a27032503150215042a7a2b67285a08450938253ba81a0814051849074905490b180325081509520b12092b7b297b0977285a18470935093978398538253b172b07290524051849054904390b78032508150215095309520841092b77285a19450938253b152b0524051549032903190b580718032709520821092b7b597b297b0979783807398537053b0524091925091509530))).map Grid.toRows)
private def box30373_6_gram7_run0 : Option (Grid 12) := box30373_6_gram7_run0Rows.map Grid.ofRows
private theorem box30373_6_gram7_run0_eq : (box30373_6_gram5_right.bind (run row30373Orientation.signs 32 0xa372a34242314321a27032503150215042a7a2b67285a08450938253ba81a0814051849074905490b180325081509520b12092b7b297b0977285a18470935093978398538253b172b07290524051849054904390b78032508150215095309520841092b77285a19450938253b152b0524051549032903190b580718032709520821092b7b597b297b0979783807398537053b0524091925091509530)) = box30373_6_gram7_run0 := by decide +kernel

private def box30373_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram7_run0.bind (run row30373Orientation.signs 32 0xa372a34242314321a27032503150215042a7a2b67285a08450938253ba81a0814051849074905490b180325081509520b12092b7b297b0977285a18470935093978398538253b172b07290524051849054904390b780325081502150))).map Grid.toRows)
private def box30373_6_gram7_run32 : Option (Grid 12) := box30373_6_gram7_run32Rows.map Grid.ofRows
private theorem box30373_6_gram7_run32_eq : (box30373_6_gram7_run0.bind (run row30373Orientation.signs 32 0xa372a34242314321a27032503150215042a7a2b67285a08450938253ba81a0814051849074905490b180325081509520b12092b7b297b0977285a18470935093978398538253b172b07290524051849054904390b780325081502150)) = box30373_6_gram7_run32 := by decide +kernel

private def box30373_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_6_gram7_run32.bind (run row30373Orientation.signs 14 0xa372a34242314321a27032503150215042a7a2b67285a08450938253))).map Grid.toRows)
private def box30373_6_gram7_run64 : Option (Grid 12) := box30373_6_gram7_run64Rows.map Grid.ofRows
private theorem box30373_6_gram7_run64_eq : (box30373_6_gram7_run32.bind (run row30373Orientation.signs 14 0xa372a34242314321a27032503150215042a7a2b67285a08450938253)) = box30373_6_gram7_run64 := by decide +kernel

private theorem box30373_6_gram7_run : box30373_6_gram5_right.bind (run row30373Orientation.signs 78 0xa372a34242314321a27032503150215042a7a2b67285a08450938253ba81a0814051849074905490b180325081509520b12092b7b297b0977285a18470935093978398538253b172b07290524051849054904390b78032508150215095309520841092b77285a19450938253b152b0524051549032903190b580718032709520821092b7b597b297b0979783807398537053b0524091925091509530) = box30373_6_gram7_run64 :=
  run_from_eq row30373Orientation.signs 32 46 0xa372a34242314321a27032503150215042a7a2b67285a08450938253ba81a0814051849074905490b180325081509520b12092b7b297b0977285a18470935093978398538253b172b07290524051849054904390b78032508150215095309520841092b77285a19450938253b152b0524051549032903190b580718032709520821092b7b597b297b0979783807398537053b0524091925091509530 box30373_6_gram7_run0_eq (run_from_eq row30373Orientation.signs 32 14 0xa372a34242314321a27032503150215042a7a2b67285a08450938253ba81a0814051849074905490b180325081509520b12092b7b297b0977285a18470935093978398538253b172b07290524051849054904390b780325081502150 box30373_6_gram7_run32_eq (box30373_6_gram7_run64_eq))

def box30373_6_gram7 : Tree 12 := .close 78 0xa372a34242314321a27032503150215042a7a2b67285a08450938253ba81a0814051849074905490b180325081509520b12092b7b297b0977285a18470935093978398538253b172b07290524051849054904390b78032508150215095309520841092b77285a19450938253b152b0524051549032903190b580718032709520821092b7b597b297b0979783807398537053b0524091925091509530
private theorem box30373_6_gram7_checked : box30373_6_gram7.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box30373_6_gram7_run (by decide +kernel)

def box30373_6_gram5 : Tree 12 := .split 2 0xb2979210 0 5 (100461953882323) box30373_6_gram6 box30373_6_gram7
private theorem box30373_6_gram5_checked : box30373_6_gram5.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box30373_6_gram5_run box30373_6_gram5_left_eq box30373_6_gram5_right_eq box30373_6_gram6_checked box30373_6_gram7_checked

def box30373_6_gram3 : Tree 12 := .split 8 0x92b72150509395839180987090537053 0 9 (91715893482533) box30373_6_gram4 box30373_6_gram5
private theorem box30373_6_gram3_checked : box30373_6_gram3.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30373_6_gram3_run box30373_6_gram3_left_eq box30373_6_gram3_right_eq box30373_6_gram4_checked box30373_6_gram5_checked

def box30373_6_gram1 : Tree 12 := .split 1 0x7093 0 5 (73743942560780) box30373_6_gram2 box30373_6_gram3
theorem box30373_6_gram1_checked : box30373_6_gram1.checkToFrom row30373Orientation.signs (fun _ => false) box30373_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30373_6_gram1_run box30373_6_gram1_left_eq box30373_6_gram1_right_eq box30373_6_gram2_checked box30373_6_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
