module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27519 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27519_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27519Pattern row27519Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27519_7_start : Option (Grid 12) := box27519_7_startRows.map Grid.ofRows
private theorem box27519_7_start_eq : (some (angleStart row27519Pattern row27519Cuts (206373934487043, 206743370393976))) = box27519_7_start := by decide +kernel

private def box27519_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_start.bind (run row27519Orientation.signs 14 0xa7847184917484a1548185a4a1847184a67484a1a184b85384a1a185))).map Grid.toRows)
private def box27519_7_gram0_run0 : Option (Grid 12) := box27519_7_gram0_run0Rows.map Grid.ofRows
private theorem box27519_7_gram0_run0_eq : (box27519_7_start.bind (run row27519Orientation.signs 14 0xa7847184917484a1548185a4a1847184a67484a1a184b85384a1a185)) = box27519_7_gram0_run0 := by decide +kernel

private theorem box27519_7_gram0_run : box27519_7_start.bind (run row27519Orientation.signs 14 0xa7847184917484a1548185a4a1847184a67484a1a184b85384a1a185) = box27519_7_gram0_run0 :=
  box27519_7_gram0_run0_eq

private def box27519_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_7_gram0_run0 0 0 5 9 (-99475672058845) false).map Grid.toRows)
private def box27519_7_gram0_left : Option (Grid 12) := box27519_7_gram0_leftRows.map Grid.ofRows
private theorem box27519_7_gram0_left_eq : splitChild? row27519Orientation.signs box27519_7_gram0_run0 0 0 5 9 (-99475672058845) false = box27519_7_gram0_left := by decide +kernel

private def box27519_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_7_gram0_run0 0 0 5 9 (-99475672058845) true).map Grid.toRows)
private def box27519_7_gram0_right : Option (Grid 12) := box27519_7_gram0_rightRows.map Grid.ofRows
private theorem box27519_7_gram0_right_eq : splitChild? row27519Orientation.signs box27519_7_gram0_run0 0 0 5 9 (-99475672058845) true = box27519_7_gram0_right := by decide +kernel

private def box27519_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram0_left.bind (run row27519Orientation.signs 6 0x6094a7819671439571949153))).map Grid.toRows)
private def box27519_7_gram1_run0 : Option (Grid 12) := box27519_7_gram1_run0Rows.map Grid.ofRows
private theorem box27519_7_gram1_run0_eq : (box27519_7_gram0_left.bind (run row27519Orientation.signs 6 0x6094a7819671439571949153)) = box27519_7_gram1_run0 := by decide +kernel

private theorem box27519_7_gram1_run : box27519_7_gram0_left.bind (run row27519Orientation.signs 6 0x6094a7819671439571949153) = box27519_7_gram1_run0 :=
  box27519_7_gram1_run0_eq

private def box27519_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_7_gram1_run0 0 0 1 9 (105013114972240) false).map Grid.toRows)
private def box27519_7_gram1_left : Option (Grid 12) := box27519_7_gram1_leftRows.map Grid.ofRows
private theorem box27519_7_gram1_left_eq : splitChild? row27519Orientation.signs box27519_7_gram1_run0 0 0 1 9 (105013114972240) false = box27519_7_gram1_left := by decide +kernel

private def box27519_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_7_gram1_run0 0 0 1 9 (105013114972240) true).map Grid.toRows)
private def box27519_7_gram1_right : Option (Grid 12) := box27519_7_gram1_rightRows.map Grid.ofRows
private theorem box27519_7_gram1_right_eq : splitChild? row27519Orientation.signs box27519_7_gram1_run0 0 0 1 9 (105013114972240) true = box27519_7_gram1_right := by decide +kernel

private def box27519_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram1_left.bind (run row27519Orientation.signs 14 0x97107062769171907620609460727062769170919671903160212160))).map Grid.toRows)
private def box27519_7_gram2_run0 : Option (Grid 12) := box27519_7_gram2_run0Rows.map Grid.ofRows
private theorem box27519_7_gram2_run0_eq : (box27519_7_gram1_left.bind (run row27519Orientation.signs 14 0x97107062769171907620609460727062769170919671903160212160)) = box27519_7_gram2_run0 := by decide +kernel

private theorem box27519_7_gram2_run : box27519_7_gram1_left.bind (run row27519Orientation.signs 14 0x97107062769171907620609460727062769170919671903160212160) = box27519_7_gram2_run0 :=
  box27519_7_gram2_run0_eq

def box27519_7_gram2 : Tree 12 := .close 14 0x97107062769171907620609460727062769170919671903160212160
private theorem box27519_7_gram2_checked : box27519_7_gram2.checkToFrom row27519Orientation.signs (fun _ => false) box27519_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27519_7_gram2_run (by decide +kernel)

private def box27519_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram1_right.bind (run row27519Orientation.signs 32 0x95b2b2615261923121306120321092b632656394609465b352b39672635276a1b281b26152619231923021306120321092b66394609465b36372b28196718271b26173907190327021303210706276a1a7617190327021606094a78471847062a6b1b8a176a184a1403160212160a6b9b8a5ba95b195a195639460944351854140319510521065b9549143915091967190319510))).map Grid.toRows)
private def box27519_7_gram3_run0 : Option (Grid 12) := box27519_7_gram3_run0Rows.map Grid.ofRows
private theorem box27519_7_gram3_run0_eq : (box27519_7_gram1_right.bind (run row27519Orientation.signs 32 0x95b2b2615261923121306120321092b632656394609465b352b39672635276a1b281b26152619231923021306120321092b66394609465b36372b28196718271b26173907190327021303210706276a1a7617190327021606094a78471847062a6b1b8a176a184a1403160212160a6b9b8a5ba95b195a195639460944351854140319510521065b9549143915091967190319510)) = box27519_7_gram3_run0 := by decide +kernel

private def box27519_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram3_run0.bind (run row27519Orientation.signs 32 0x95b2b2615261923121306120321092b632656394609465b352b39672635276a1b281b26152619231923021306120321092b66394609465b36372b28196718271b26173907190327021303210706276a1a7617190))).map Grid.toRows)
private def box27519_7_gram3_run32 : Option (Grid 12) := box27519_7_gram3_run32Rows.map Grid.ofRows
private theorem box27519_7_gram3_run32_eq : (box27519_7_gram3_run0.bind (run row27519Orientation.signs 32 0x95b2b2615261923121306120321092b632656394609465b352b39672635276a1b281b26152619231923021306120321092b66394609465b36372b28196718271b26173907190327021303210706276a1a7617190)) = box27519_7_gram3_run32 := by decide +kernel

private def box27519_7_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram3_run32.bind (run row27519Orientation.signs 10 0x95b2b2615261923121306120321092b632656394))).map Grid.toRows)
private def box27519_7_gram3_run64 : Option (Grid 12) := box27519_7_gram3_run64Rows.map Grid.ofRows
private theorem box27519_7_gram3_run64_eq : (box27519_7_gram3_run32.bind (run row27519Orientation.signs 10 0x95b2b2615261923121306120321092b632656394)) = box27519_7_gram3_run64 := by decide +kernel

private theorem box27519_7_gram3_run : box27519_7_gram1_right.bind (run row27519Orientation.signs 74 0x95b2b2615261923121306120321092b632656394609465b352b39672635276a1b281b26152619231923021306120321092b66394609465b36372b28196718271b26173907190327021303210706276a1a7617190327021606094a78471847062a6b1b8a176a184a1403160212160a6b9b8a5ba95b195a195639460944351854140319510521065b9549143915091967190319510) = box27519_7_gram3_run64 :=
  run_from_eq row27519Orientation.signs 32 42 0x95b2b2615261923121306120321092b632656394609465b352b39672635276a1b281b26152619231923021306120321092b66394609465b36372b28196718271b26173907190327021303210706276a1a7617190327021606094a78471847062a6b1b8a176a184a1403160212160a6b9b8a5ba95b195a195639460944351854140319510521065b9549143915091967190319510 box27519_7_gram3_run0_eq (run_from_eq row27519Orientation.signs 32 10 0x95b2b2615261923121306120321092b632656394609465b352b39672635276a1b281b26152619231923021306120321092b66394609465b36372b28196718271b26173907190327021303210706276a1a7617190 box27519_7_gram3_run32_eq (box27519_7_gram3_run64_eq))

def box27519_7_gram3 : Tree 12 := .close 74 0x95b2b2615261923121306120321092b632656394609465b352b39672635276a1b281b26152619231923021306120321092b66394609465b36372b28196718271b26173907190327021303210706276a1a7617190327021606094a78471847062a6b1b8a176a184a1403160212160a6b9b8a5ba95b195a195639460944351854140319510521065b9549143915091967190319510
private theorem box27519_7_gram3_checked : box27519_7_gram3.checkToFrom row27519Orientation.signs (fun _ => false) box27519_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27519_7_gram3_run (by decide +kernel)

def box27519_7_gram1 : Tree 12 := .split 6 0x6094a7819671439571949153 1 9 (105013114972240) box27519_7_gram2 box27519_7_gram3
private theorem box27519_7_gram1_checked : box27519_7_gram1.checkToFrom row27519Orientation.signs (fun _ => false) box27519_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27519_7_gram1_run box27519_7_gram1_left_eq box27519_7_gram1_right_eq box27519_7_gram2_checked box27519_7_gram3_checked

private theorem box27519_7_gram4_run : box27519_7_gram0_right.bind (run row27519Orientation.signs 0 0x0) = box27519_7_gram0_right :=
  run_from_zero row27519Orientation.signs 0 box27519_7_gram0_right

private def box27519_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_7_gram0_right 0 0 1 9 (134509907180655) false).map Grid.toRows)
private def box27519_7_gram4_left : Option (Grid 12) := box27519_7_gram4_leftRows.map Grid.ofRows
private theorem box27519_7_gram4_left_eq : splitChild? row27519Orientation.signs box27519_7_gram0_right 0 0 1 9 (134509907180655) false = box27519_7_gram4_left := by decide +kernel

private def box27519_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_7_gram0_right 0 0 1 9 (134509907180655) true).map Grid.toRows)
private def box27519_7_gram4_right : Option (Grid 12) := box27519_7_gram4_rightRows.map Grid.ofRows
private theorem box27519_7_gram4_right_eq : splitChild? row27519Orientation.signs box27519_7_gram0_right 0 0 1 9 (134509907180655) true = box27519_7_gram4_right := by decide +kernel

private def box27519_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram4_left.bind (run row27519Orientation.signs 3 0x609496717194))).map Grid.toRows)
private def box27519_7_gram5_run0 : Option (Grid 12) := box27519_7_gram5_run0Rows.map Grid.ofRows
private theorem box27519_7_gram5_run0_eq : (box27519_7_gram4_left.bind (run row27519Orientation.signs 3 0x609496717194)) = box27519_7_gram5_run0 := by decide +kernel

private theorem box27519_7_gram5_run : box27519_7_gram4_left.bind (run row27519Orientation.signs 3 0x609496717194) = box27519_7_gram5_run0 :=
  box27519_7_gram5_run0_eq

private def box27519_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_7_gram5_run0 0 0 5 9 (-60311136765813) false).map Grid.toRows)
private def box27519_7_gram5_left : Option (Grid 12) := box27519_7_gram5_leftRows.map Grid.ofRows
private theorem box27519_7_gram5_left_eq : splitChild? row27519Orientation.signs box27519_7_gram5_run0 0 0 5 9 (-60311136765813) false = box27519_7_gram5_left := by decide +kernel

private def box27519_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_7_gram5_run0 0 0 5 9 (-60311136765813) true).map Grid.toRows)
private def box27519_7_gram5_right : Option (Grid 12) := box27519_7_gram5_rightRows.map Grid.ofRows
private theorem box27519_7_gram5_right_eq : splitChild? row27519Orientation.signs box27519_7_gram5_run0 0 0 5 9 (-60311136765813) true = box27519_7_gram5_right := by decide +kernel

private def box27519_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram5_left.bind (run row27519Orientation.signs 2 0x65b9ba95))).map Grid.toRows)
private def box27519_7_gram6_run0 : Option (Grid 12) := box27519_7_gram6_run0Rows.map Grid.ofRows
private theorem box27519_7_gram6_run0_eq : (box27519_7_gram5_left.bind (run row27519Orientation.signs 2 0x65b9ba95)) = box27519_7_gram6_run0 := by decide +kernel

private theorem box27519_7_gram6_run : box27519_7_gram5_left.bind (run row27519Orientation.signs 2 0x65b9ba95) = box27519_7_gram6_run0 :=
  box27519_7_gram6_run0_eq

private def box27519_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_7_gram6_run0 0 0 1 9 (98393175573994) false).map Grid.toRows)
private def box27519_7_gram6_left : Option (Grid 12) := box27519_7_gram6_leftRows.map Grid.ofRows
private theorem box27519_7_gram6_left_eq : splitChild? row27519Orientation.signs box27519_7_gram6_run0 0 0 1 9 (98393175573994) false = box27519_7_gram6_left := by decide +kernel

private def box27519_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_7_gram6_run0 0 0 1 9 (98393175573994) true).map Grid.toRows)
private def box27519_7_gram6_right : Option (Grid 12) := box27519_7_gram6_rightRows.map Grid.ofRows
private theorem box27519_7_gram6_right_eq : splitChild? row27519Orientation.signs box27519_7_gram6_run0 0 0 1 9 (98393175573994) true = box27519_7_gram6_right := by decide +kernel

private def box27519_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram6_left.bind (run row27519Orientation.signs 9 0x946096406094906460727691709196719031))).map Grid.toRows)
private def box27519_7_gram7_run0 : Option (Grid 12) := box27519_7_gram7_run0Rows.map Grid.ofRows
private theorem box27519_7_gram7_run0_eq : (box27519_7_gram6_left.bind (run row27519Orientation.signs 9 0x946096406094906460727691709196719031)) = box27519_7_gram7_run0 := by decide +kernel

private theorem box27519_7_gram7_run : box27519_7_gram6_left.bind (run row27519Orientation.signs 9 0x946096406094906460727691709196719031) = box27519_7_gram7_run0 :=
  box27519_7_gram7_run0_eq

def box27519_7_gram7 : Tree 12 := .close 9 0x946096406094906460727691709196719031
private theorem box27519_7_gram7_checked : box27519_7_gram7.checkToFrom row27519Orientation.signs (fun _ => false) box27519_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27519_7_gram7_run (by decide +kernel)

private def box27519_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram6_right.bind (run row27519Orientation.signs 32 0xa186a16586a46194817465b38672637286a176a184a1a681a7615361826196318621762163217190974021303210a6b9a165817465b36372706286a17691a681963186216321719032709740213061203210a6b9639460948672637270627691a6719671827186417341719032702130612032106094706296714031719032702160a6b9609470627691439196719031))).map Grid.toRows)
private def box27519_7_gram8_run0 : Option (Grid 12) := box27519_7_gram8_run0Rows.map Grid.ofRows
private theorem box27519_7_gram8_run0_eq : (box27519_7_gram6_right.bind (run row27519Orientation.signs 32 0xa186a16586a46194817465b38672637286a176a184a1a681a7615361826196318621762163217190974021303210a6b9a165817465b36372706286a17691a681963186216321719032709740213061203210a6b9639460948672637270627691a6719671827186417341719032702130612032106094706296714031719032702160a6b9609470627691439196719031)) = box27519_7_gram8_run0 := by decide +kernel

private def box27519_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram8_run0.bind (run row27519Orientation.signs 32 0xa186a16586a46194817465b38672637286a176a184a1a681a7615361826196318621762163217190974021303210a6b9a165817465b36372706286a17691a68196318621632171903270974021306120))).map Grid.toRows)
private def box27519_7_gram8_run32 : Option (Grid 12) := box27519_7_gram8_run32Rows.map Grid.ofRows
private theorem box27519_7_gram8_run32_eq : (box27519_7_gram8_run0.bind (run row27519Orientation.signs 32 0xa186a16586a46194817465b38672637286a176a184a1a681a7615361826196318621762163217190974021303210a6b9a165817465b36372706286a17691a68196318621632171903270974021306120)) = box27519_7_gram8_run32 := by decide +kernel

private def box27519_7_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram8_run32.bind (run row27519Orientation.signs 8 0xa186a16586a46194817465b386726372))).map Grid.toRows)
private def box27519_7_gram8_run64 : Option (Grid 12) := box27519_7_gram8_run64Rows.map Grid.ofRows
private theorem box27519_7_gram8_run64_eq : (box27519_7_gram8_run32.bind (run row27519Orientation.signs 8 0xa186a16586a46194817465b386726372)) = box27519_7_gram8_run64 := by decide +kernel

private theorem box27519_7_gram8_run : box27519_7_gram6_right.bind (run row27519Orientation.signs 72 0xa186a16586a46194817465b38672637286a176a184a1a681a7615361826196318621762163217190974021303210a6b9a165817465b36372706286a17691a681963186216321719032709740213061203210a6b9639460948672637270627691a6719671827186417341719032702130612032106094706296714031719032702160a6b9609470627691439196719031) = box27519_7_gram8_run64 :=
  run_from_eq row27519Orientation.signs 32 40 0xa186a16586a46194817465b38672637286a176a184a1a681a7615361826196318621762163217190974021303210a6b9a165817465b36372706286a17691a681963186216321719032709740213061203210a6b9639460948672637270627691a6719671827186417341719032702130612032106094706296714031719032702160a6b9609470627691439196719031 box27519_7_gram8_run0_eq (run_from_eq row27519Orientation.signs 32 8 0xa186a16586a46194817465b38672637286a176a184a1a681a7615361826196318621762163217190974021303210a6b9a165817465b36372706286a17691a68196318621632171903270974021306120 box27519_7_gram8_run32_eq (box27519_7_gram8_run64_eq))

def box27519_7_gram8 : Tree 12 := .close 72 0xa186a16586a46194817465b38672637286a176a184a1a681a7615361826196318621762163217190974021303210a6b9a165817465b36372706286a17691a681963186216321719032709740213061203210a6b9639460948672637270627691a6719671827186417341719032702130612032106094706296714031719032702160a6b9609470627691439196719031
private theorem box27519_7_gram8_checked : box27519_7_gram8.checkToFrom row27519Orientation.signs (fun _ => false) box27519_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27519_7_gram8_run (by decide +kernel)

def box27519_7_gram6 : Tree 12 := .split 2 0x65b9ba95 1 9 (98393175573994) box27519_7_gram7 box27519_7_gram8
private theorem box27519_7_gram6_checked : box27519_7_gram6.checkToFrom row27519Orientation.signs (fun _ => false) box27519_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box27519_7_gram6_run box27519_7_gram6_left_eq box27519_7_gram6_right_eq box27519_7_gram7_checked box27519_7_gram8_checked

private def box27519_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram5_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_7_gram9_run0 : Option (Grid 12) := box27519_7_gram9_run0Rows.map Grid.ofRows
private theorem box27519_7_gram9_run0_eq : (box27519_7_gram5_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_7_gram9_run0 := by decide +kernel

private theorem box27519_7_gram9_run : box27519_7_gram5_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_7_gram9_run0 :=
  box27519_7_gram9_run0_eq

def box27519_7_gram9 : Tree 12 := .close 1 0xba95
private theorem box27519_7_gram9_checked : box27519_7_gram9.checkToFrom row27519Orientation.signs (fun _ => false) box27519_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box27519_7_gram9_run (by decide +kernel)

def box27519_7_gram5 : Tree 12 := .split 3 0x609496717194 5 9 (-60311136765813) box27519_7_gram6 box27519_7_gram9
private theorem box27519_7_gram5_checked : box27519_7_gram5.checkToFrom row27519Orientation.signs (fun _ => false) box27519_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box27519_7_gram5_run box27519_7_gram5_left_eq box27519_7_gram5_right_eq box27519_7_gram6_checked box27519_7_gram9_checked

private def box27519_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram4_right.bind (run row27519Orientation.signs 6 0x2160a6b9609496b198a1ba91))).map Grid.toRows)
private def box27519_7_gram10_run0 : Option (Grid 12) := box27519_7_gram10_run0Rows.map Grid.ofRows
private theorem box27519_7_gram10_run0_eq : (box27519_7_gram4_right.bind (run row27519Orientation.signs 6 0x2160a6b9609496b198a1ba91)) = box27519_7_gram10_run0 := by decide +kernel

private theorem box27519_7_gram10_run : box27519_7_gram4_right.bind (run row27519Orientation.signs 6 0x2160a6b9609496b198a1ba91) = box27519_7_gram10_run0 :=
  box27519_7_gram10_run0_eq

private def box27519_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_7_gram10_run0 0 0 5 9 (-60311136765813) false).map Grid.toRows)
private def box27519_7_gram10_left : Option (Grid 12) := box27519_7_gram10_leftRows.map Grid.ofRows
private theorem box27519_7_gram10_left_eq : splitChild? row27519Orientation.signs box27519_7_gram10_run0 0 0 5 9 (-60311136765813) false = box27519_7_gram10_left := by decide +kernel

private def box27519_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_7_gram10_run0 0 0 5 9 (-60311136765813) true).map Grid.toRows)
private def box27519_7_gram10_right : Option (Grid 12) := box27519_7_gram10_rightRows.map Grid.ofRows
private theorem box27519_7_gram10_right_eq : splitChild? row27519Orientation.signs box27519_7_gram10_run0 0 0 5 9 (-60311136765813) true = box27519_7_gram10_right := by decide +kernel

private def box27519_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram10_left.bind (run row27519Orientation.signs 32 0x9132924192312130321092b642a6326563a465b352b36372a6b176a1a681b281a2814281b26171302130321073a8428763a46194a764a681826152619631327021303210a28765b3867263727062b8a176a1826132702130321073a871a4a764706286b176a1a681327071a46394a76481938672706282b1b8a186a176a1a681b281a671a761b261435198418641a341216052106094a784718486748193a6b1b8a176a184a154a14391509198419031602165b9b8a9a3b5b195a195619481939153))).map Grid.toRows)
private def box27519_7_gram11_run0 : Option (Grid 12) := box27519_7_gram11_run0Rows.map Grid.ofRows
private theorem box27519_7_gram11_run0_eq : (box27519_7_gram10_left.bind (run row27519Orientation.signs 32 0x9132924192312130321092b642a6326563a465b352b36372a6b176a1a681b281a2814281b26171302130321073a8428763a46194a764a681826152619631327021303210a28765b3867263727062b8a176a1826132702130321073a871a4a764706286b176a1a681327071a46394a76481938672706282b1b8a186a176a1a681b281a671a761b261435198418641a341216052106094a784718486748193a6b1b8a176a184a154a14391509198419031602165b9b8a9a3b5b195a195619481939153)) = box27519_7_gram11_run0 := by decide +kernel

private def box27519_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram11_run0.bind (run row27519Orientation.signs 32 0x9132924192312130321092b642a6326563a465b352b36372a6b176a1a681b281a2814281b26171302130321073a8428763a46194a764a681826152619631327021303210a28765b3867263727062b8a176a1826132702130321073a871a4a764706286b176a1a681327071a46394a76481938672706282b1b8a186a176a1a681b281))).map Grid.toRows)
private def box27519_7_gram11_run32 : Option (Grid 12) := box27519_7_gram11_run32Rows.map Grid.ofRows
private theorem box27519_7_gram11_run32_eq : (box27519_7_gram11_run0.bind (run row27519Orientation.signs 32 0x9132924192312130321092b642a6326563a465b352b36372a6b176a1a681b281a2814281b26171302130321073a8428763a46194a764a681826152619631327021303210a28765b3867263727062b8a176a1826132702130321073a871a4a764706286b176a1a681327071a46394a76481938672706282b1b8a186a176a1a681b281)) = box27519_7_gram11_run32 := by decide +kernel

private def box27519_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram11_run32.bind (run row27519Orientation.signs 32 0x9132924192312130321092b642a6326563a465b352b36372a6b176a1a681b281a2814281b26171302130321073a8428763a46194a764a68182615261963132702130))).map Grid.toRows)
private def box27519_7_gram11_run64 : Option (Grid 12) := box27519_7_gram11_run64Rows.map Grid.ofRows
private theorem box27519_7_gram11_run64_eq : (box27519_7_gram11_run32.bind (run row27519Orientation.signs 32 0x9132924192312130321092b642a6326563a465b352b36372a6b176a1a681b281a2814281b26171302130321073a8428763a46194a764a68182615261963132702130)) = box27519_7_gram11_run64 := by decide +kernel

private def box27519_7_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram11_run64.bind (run row27519Orientation.signs 1 0x9132))).map Grid.toRows)
private def box27519_7_gram11_run96 : Option (Grid 12) := box27519_7_gram11_run96Rows.map Grid.ofRows
private theorem box27519_7_gram11_run96_eq : (box27519_7_gram11_run64.bind (run row27519Orientation.signs 1 0x9132)) = box27519_7_gram11_run96 := by decide +kernel

private theorem box27519_7_gram11_run : box27519_7_gram10_left.bind (run row27519Orientation.signs 97 0x9132924192312130321092b642a6326563a465b352b36372a6b176a1a681b281a2814281b26171302130321073a8428763a46194a764a681826152619631327021303210a28765b3867263727062b8a176a1826132702130321073a871a4a764706286b176a1a681327071a46394a76481938672706282b1b8a186a176a1a681b281a671a761b261435198418641a341216052106094a784718486748193a6b1b8a176a184a154a14391509198419031602165b9b8a9a3b5b195a195619481939153) = box27519_7_gram11_run96 :=
  run_from_eq row27519Orientation.signs 32 65 0x9132924192312130321092b642a6326563a465b352b36372a6b176a1a681b281a2814281b26171302130321073a8428763a46194a764a681826152619631327021303210a28765b3867263727062b8a176a1826132702130321073a871a4a764706286b176a1a681327071a46394a76481938672706282b1b8a186a176a1a681b281a671a761b261435198418641a341216052106094a784718486748193a6b1b8a176a184a154a14391509198419031602165b9b8a9a3b5b195a195619481939153 box27519_7_gram11_run0_eq (run_from_eq row27519Orientation.signs 32 33 0x9132924192312130321092b642a6326563a465b352b36372a6b176a1a681b281a2814281b26171302130321073a8428763a46194a764a681826152619631327021303210a28765b3867263727062b8a176a1826132702130321073a871a4a764706286b176a1a681327071a46394a76481938672706282b1b8a186a176a1a681b281 box27519_7_gram11_run32_eq (run_from_eq row27519Orientation.signs 32 1 0x9132924192312130321092b642a6326563a465b352b36372a6b176a1a681b281a2814281b26171302130321073a8428763a46194a764a68182615261963132702130 box27519_7_gram11_run64_eq (box27519_7_gram11_run96_eq)))

def box27519_7_gram11 : Tree 12 := .close 97 0x9132924192312130321092b642a6326563a465b352b36372a6b176a1a681b281a2814281b26171302130321073a8428763a46194a764a681826152619631327021303210a28765b3867263727062b8a176a1826132702130321073a871a4a764706286b176a1a681327071a46394a76481938672706282b1b8a186a176a1a681b281a671a761b261435198418641a341216052106094a784718486748193a6b1b8a176a184a154a14391509198419031602165b9b8a9a3b5b195a195619481939153
private theorem box27519_7_gram11_checked : box27519_7_gram11.checkToFrom row27519Orientation.signs (fun _ => false) box27519_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27519_7_gram11_run (by decide +kernel)

private def box27519_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_7_gram10_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_7_gram12_run0 : Option (Grid 12) := box27519_7_gram12_run0Rows.map Grid.ofRows
private theorem box27519_7_gram12_run0_eq : (box27519_7_gram10_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_7_gram12_run0 := by decide +kernel

private theorem box27519_7_gram12_run : box27519_7_gram10_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_7_gram12_run0 :=
  box27519_7_gram12_run0_eq

def box27519_7_gram12 : Tree 12 := .close 1 0xba95
private theorem box27519_7_gram12_checked : box27519_7_gram12.checkToFrom row27519Orientation.signs (fun _ => false) box27519_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27519_7_gram12_run (by decide +kernel)

def box27519_7_gram10 : Tree 12 := .split 6 0x2160a6b9609496b198a1ba91 5 9 (-60311136765813) box27519_7_gram11 box27519_7_gram12
private theorem box27519_7_gram10_checked : box27519_7_gram10.checkToFrom row27519Orientation.signs (fun _ => false) box27519_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27519_7_gram10_run box27519_7_gram10_left_eq box27519_7_gram10_right_eq box27519_7_gram11_checked box27519_7_gram12_checked

def box27519_7_gram4 : Tree 12 := .split 0 0x0 1 9 (134509907180655) box27519_7_gram5 box27519_7_gram10
private theorem box27519_7_gram4_checked : box27519_7_gram4.checkToFrom row27519Orientation.signs (fun _ => false) box27519_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27519_7_gram4_run box27519_7_gram4_left_eq box27519_7_gram4_right_eq box27519_7_gram5_checked box27519_7_gram10_checked

def box27519_7_gram0 : Tree 12 := .split 14 0xa7847184917484a1548185a4a1847184a67484a1a184b85384a1a185 5 9 (-99475672058845) box27519_7_gram1 box27519_7_gram4
private theorem box27519_7_gram0_checked : box27519_7_gram0.checkToFrom row27519Orientation.signs (fun _ => false) box27519_7_start = true :=
  Tree.checkToFrom_split_eq box27519_7_gram0_run box27519_7_gram0_left_eq box27519_7_gram0_right_eq box27519_7_gram1_checked box27519_7_gram4_checked

def box27519_7 : CoherenceTree 12 := .box box27519_7_gram0

theorem box27519_7_checked : box27519_7.withAngles row27519Pattern row27519Orientation.signs row27519Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27519Pattern) (s := row27519Orientation.signs) (cuts := row27519Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27519_7_gram0)
    box27519_7_start_eq box27519_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
