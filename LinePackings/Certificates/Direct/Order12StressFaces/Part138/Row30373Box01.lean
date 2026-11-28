module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30373 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30373_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30373Pattern row30373Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30373_1_start : Option (Grid 12) := box30373_1_startRows.map Grid.ofRows
private theorem box30373_1_start_eq : (some (angleStart row30373Pattern row30373Cuts (204157319045446, 204526754952379))) = box30373_1_start := by decide +kernel

private def box30373_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_start.bind (run row30373Orientation.signs 3 0x95739273a072))).map Grid.toRows)
private def box30373_1_gram0_run0 : Option (Grid 12) := box30373_1_gram0_run0Rows.map Grid.ofRows
private theorem box30373_1_gram0_run0_eq : (box30373_1_start.bind (run row30373Orientation.signs 3 0x95739273a072)) = box30373_1_gram0_run0 := by decide +kernel

private theorem box30373_1_gram0_run : box30373_1_start.bind (run row30373Orientation.signs 3 0x95739273a072) = box30373_1_gram0_run0 :=
  box30373_1_gram0_run0_eq

private def box30373_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram0_run0 0 0 0 5 (105009358350744) false).map Grid.toRows)
private def box30373_1_gram0_left : Option (Grid 12) := box30373_1_gram0_leftRows.map Grid.ofRows
private theorem box30373_1_gram0_left_eq : splitChild? row30373Orientation.signs box30373_1_gram0_run0 0 0 0 5 (105009358350744) false = box30373_1_gram0_left := by decide +kernel

private def box30373_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram0_run0 0 0 0 5 (105009358350744) true).map Grid.toRows)
private def box30373_1_gram0_right : Option (Grid 12) := box30373_1_gram0_rightRows.map Grid.ofRows
private theorem box30373_1_gram0_right_eq : splitChild? row30373Orientation.signs box30373_1_gram0_run0 0 0 0 5 (105009358350744) true = box30373_1_gram0_right := by decide +kernel

private def box30373_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram0_left.bind (run row30373Orientation.signs 1 0x7085))).map Grid.toRows)
private def box30373_1_gram1_run0 : Option (Grid 12) := box30373_1_gram1_run0Rows.map Grid.ofRows
private theorem box30373_1_gram1_run0_eq : (box30373_1_gram0_left.bind (run row30373Orientation.signs 1 0x7085)) = box30373_1_gram1_run0 := by decide +kernel

private theorem box30373_1_gram1_run : box30373_1_gram0_left.bind (run row30373Orientation.signs 1 0x7085) = box30373_1_gram1_run0 :=
  box30373_1_gram1_run0_eq

private def box30373_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram1_run0 0 0 0 9 (115717161723039) false).map Grid.toRows)
private def box30373_1_gram1_left : Option (Grid 12) := box30373_1_gram1_leftRows.map Grid.ofRows
private theorem box30373_1_gram1_left_eq : splitChild? row30373Orientation.signs box30373_1_gram1_run0 0 0 0 9 (115717161723039) false = box30373_1_gram1_left := by decide +kernel

private def box30373_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram1_run0 0 0 0 9 (115717161723039) true).map Grid.toRows)
private def box30373_1_gram1_right : Option (Grid 12) := box30373_1_gram1_rightRows.map Grid.ofRows
private theorem box30373_1_gram1_right_eq : splitChild? row30373Orientation.signs box30373_1_gram1_run0 0 0 0 9 (115717161723039) true = box30373_1_gram1_right := by decide +kernel

private def box30373_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram1_left.bind (run row30373Orientation.signs 3 0x923032707093))).map Grid.toRows)
private def box30373_1_gram2_run0 : Option (Grid 12) := box30373_1_gram2_run0Rows.map Grid.ofRows
private theorem box30373_1_gram2_run0_eq : (box30373_1_gram1_left.bind (run row30373Orientation.signs 3 0x923032707093)) = box30373_1_gram2_run0 := by decide +kernel

private theorem box30373_1_gram2_run : box30373_1_gram1_left.bind (run row30373Orientation.signs 3 0x923032707093) = box30373_1_gram2_run0 :=
  box30373_1_gram2_run0_eq

private def box30373_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram2_run0 0 0 0 5 (59845046290192) false).map Grid.toRows)
private def box30373_1_gram2_left : Option (Grid 12) := box30373_1_gram2_leftRows.map Grid.ofRows
private theorem box30373_1_gram2_left_eq : splitChild? row30373Orientation.signs box30373_1_gram2_run0 0 0 0 5 (59845046290192) false = box30373_1_gram2_left := by decide +kernel

private def box30373_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram2_run0 0 0 0 5 (59845046290192) true).map Grid.toRows)
private def box30373_1_gram2_right : Option (Grid 12) := box30373_1_gram2_rightRows.map Grid.ofRows
private theorem box30373_1_gram2_right_eq : splitChild? row30373Orientation.signs box30373_1_gram2_run0 0 0 0 5 (59845046290192) true = box30373_1_gram2_right := by decide +kernel

private def box30373_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram2_left.bind (run row30373Orientation.signs 2 0x72307053))).map Grid.toRows)
private def box30373_1_gram3_run0 : Option (Grid 12) := box30373_1_gram3_run0Rows.map Grid.ofRows
private theorem box30373_1_gram3_run0_eq : (box30373_1_gram2_left.bind (run row30373Orientation.signs 2 0x72307053)) = box30373_1_gram3_run0 := by decide +kernel

private theorem box30373_1_gram3_run : box30373_1_gram2_left.bind (run row30373Orientation.signs 2 0x72307053) = box30373_1_gram3_run0 :=
  box30373_1_gram3_run0_eq

def box30373_1_gram3 : Tree 12 := .close 2 0x72307053
private theorem box30373_1_gram3_checked : box30373_1_gram3.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box30373_1_gram3_run (by decide +kernel)

private def box30373_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram2_right.bind (run row30373Orientation.signs 32 0xba83a873b3a2a372ba62a230a320321031a821a7a2b6a194a983a972a372ba62a081ba80b380a320912090b8a2b6a194a972a072ba62b062a081ba80912090b8a2b660b5a194a972b062a081ba80b580b297a2b660b5a19465b2a9729172b062ba80b58092b7a2b660b565b2b062ba80b580b297b097978380739853a0726072b062953270329230b29772858253607232509230321092b7b29731877285825371803270983031208210807370532150))).map Grid.toRows)
private def box30373_1_gram4_run0 : Option (Grid 12) := box30373_1_gram4_run0Rows.map Grid.ofRows
private theorem box30373_1_gram4_run0_eq : (box30373_1_gram2_right.bind (run row30373Orientation.signs 32 0xba83a873b3a2a372ba62a230a320321031a821a7a2b6a194a983a972a372ba62a081ba80b380a320912090b8a2b6a194a972a072ba62b062a081ba80912090b8a2b660b5a194a972b062a081ba80b580b297a2b660b5a19465b2a9729172b062ba80b58092b7a2b660b565b2b062ba80b580b297b097978380739853a0726072b062953270329230b29772858253607232509230321092b7b29731877285825371803270983031208210807370532150)) = box30373_1_gram4_run0 := by decide +kernel

private def box30373_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram4_run0.bind (run row30373Orientation.signs 32 0xba83a873b3a2a372ba62a230a320321031a821a7a2b6a194a983a972a372ba62a081ba80b380a320912090b8a2b6a194a972a072ba62b062a081ba80912090b8a2b660b5a194a972b062a081ba80b580b297a2b660b5a19465b2a9729172b062ba80b58092b7a2b660b565b2b062ba80))).map Grid.toRows)
private def box30373_1_gram4_run32 : Option (Grid 12) := box30373_1_gram4_run32Rows.map Grid.ofRows
private theorem box30373_1_gram4_run32_eq : (box30373_1_gram4_run0.bind (run row30373Orientation.signs 32 0xba83a873b3a2a372ba62a230a320321031a821a7a2b6a194a983a972a372ba62a081ba80b380a320912090b8a2b6a194a972a072ba62b062a081ba80912090b8a2b660b5a194a972b062a081ba80b580b297a2b660b5a19465b2a9729172b062ba80b58092b7a2b660b565b2b062ba80)) = box30373_1_gram4_run32 := by decide +kernel

private def box30373_1_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram4_run32.bind (run row30373Orientation.signs 24 0xba83a873b3a2a372ba62a230a320321031a821a7a2b6a194a983a972a372ba62a081ba80b380a320912090b8a2b6a194))).map Grid.toRows)
private def box30373_1_gram4_run64 : Option (Grid 12) := box30373_1_gram4_run64Rows.map Grid.ofRows
private theorem box30373_1_gram4_run64_eq : (box30373_1_gram4_run32.bind (run row30373Orientation.signs 24 0xba83a873b3a2a372ba62a230a320321031a821a7a2b6a194a983a972a372ba62a081ba80b380a320912090b8a2b6a194)) = box30373_1_gram4_run64 := by decide +kernel

private theorem box30373_1_gram4_run : box30373_1_gram2_right.bind (run row30373Orientation.signs 88 0xba83a873b3a2a372ba62a230a320321031a821a7a2b6a194a983a972a372ba62a081ba80b380a320912090b8a2b6a194a972a072ba62b062a081ba80912090b8a2b660b5a194a972b062a081ba80b580b297a2b660b5a19465b2a9729172b062ba80b58092b7a2b660b565b2b062ba80b580b297b097978380739853a0726072b062953270329230b29772858253607232509230321092b7b29731877285825371803270983031208210807370532150) = box30373_1_gram4_run64 :=
  run_from_eq row30373Orientation.signs 32 56 0xba83a873b3a2a372ba62a230a320321031a821a7a2b6a194a983a972a372ba62a081ba80b380a320912090b8a2b6a194a972a072ba62b062a081ba80912090b8a2b660b5a194a972b062a081ba80b580b297a2b660b5a19465b2a9729172b062ba80b58092b7a2b660b565b2b062ba80b580b297b097978380739853a0726072b062953270329230b29772858253607232509230321092b7b29731877285825371803270983031208210807370532150 box30373_1_gram4_run0_eq (run_from_eq row30373Orientation.signs 32 24 0xba83a873b3a2a372ba62a230a320321031a821a7a2b6a194a983a972a372ba62a081ba80b380a320912090b8a2b6a194a972a072ba62b062a081ba80912090b8a2b660b5a194a972b062a081ba80b580b297a2b660b5a19465b2a9729172b062ba80b58092b7a2b660b565b2b062ba80 box30373_1_gram4_run32_eq (box30373_1_gram4_run64_eq))

def box30373_1_gram4 : Tree 12 := .close 88 0xba83a873b3a2a372ba62a230a320321031a821a7a2b6a194a983a972a372ba62a081ba80b380a320912090b8a2b6a194a972a072ba62b062a081ba80912090b8a2b660b5a194a972b062a081ba80b580b297a2b660b5a19465b2a9729172b062ba80b58092b7a2b660b565b2b062ba80b580b297b097978380739853a0726072b062953270329230b29772858253607232509230321092b7b29731877285825371803270983031208210807370532150
private theorem box30373_1_gram4_checked : box30373_1_gram4.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box30373_1_gram4_run (by decide +kernel)

def box30373_1_gram2 : Tree 12 := .split 3 0x923032707093 0 5 (59845046290192) box30373_1_gram3 box30373_1_gram4
private theorem box30373_1_gram2_checked : box30373_1_gram2.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box30373_1_gram2_run box30373_1_gram2_left_eq box30373_1_gram2_right_eq box30373_1_gram3_checked box30373_1_gram4_checked

private theorem box30373_1_gram5_run : box30373_1_gram1_right.bind (run row30373Orientation.signs 0 0x0) = box30373_1_gram1_right :=
  run_from_zero row30373Orientation.signs 0 box30373_1_gram1_right

private def box30373_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram1_right 0 0 0 5 (59845046290192) false).map Grid.toRows)
private def box30373_1_gram5_left : Option (Grid 12) := box30373_1_gram5_leftRows.map Grid.ofRows
private theorem box30373_1_gram5_left_eq : splitChild? row30373Orientation.signs box30373_1_gram1_right 0 0 0 5 (59845046290192) false = box30373_1_gram5_left := by decide +kernel

private def box30373_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram1_right 0 0 0 5 (59845046290192) true).map Grid.toRows)
private def box30373_1_gram5_right : Option (Grid 12) := box30373_1_gram5_rightRows.map Grid.ofRows
private theorem box30373_1_gram5_right_eq : splitChild? row30373Orientation.signs box30373_1_gram1_right 0 0 0 5 (59845046290192) true = box30373_1_gram5_right := by decide +kernel

private def box30373_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram5_left.bind (run row30373Orientation.signs 4 0x7230705350212150))).map Grid.toRows)
private def box30373_1_gram6_run0 : Option (Grid 12) := box30373_1_gram6_run0Rows.map Grid.ofRows
private theorem box30373_1_gram6_run0_eq : (box30373_1_gram5_left.bind (run row30373Orientation.signs 4 0x7230705350212150)) = box30373_1_gram6_run0 := by decide +kernel

private theorem box30373_1_gram6_run : box30373_1_gram5_left.bind (run row30373Orientation.signs 4 0x7230705350212150) = box30373_1_gram6_run0 :=
  box30373_1_gram6_run0_eq

def box30373_1_gram6 : Tree 12 := .close 4 0x7230705350212150
private theorem box30373_1_gram6_checked : box30373_1_gram6.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box30373_1_gram6_run (by decide +kernel)

private def box30373_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram5_right.bind (run row30373Orientation.signs 16 0x8073703291307285825331523250321031877180807370533120821070852150))).map Grid.toRows)
private def box30373_1_gram7_run0 : Option (Grid 12) := box30373_1_gram7_run0Rows.map Grid.ofRows
private theorem box30373_1_gram7_run0_eq : (box30373_1_gram5_right.bind (run row30373Orientation.signs 16 0x8073703291307285825331523250321031877180807370533120821070852150)) = box30373_1_gram7_run0 := by decide +kernel

private theorem box30373_1_gram7_run : box30373_1_gram5_right.bind (run row30373Orientation.signs 16 0x8073703291307285825331523250321031877180807370533120821070852150) = box30373_1_gram7_run0 :=
  box30373_1_gram7_run0_eq

private def box30373_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram7_run0 0 0 0 9 (160121958337709) false).map Grid.toRows)
private def box30373_1_gram7_left : Option (Grid 12) := box30373_1_gram7_leftRows.map Grid.ofRows
private theorem box30373_1_gram7_left_eq : splitChild? row30373Orientation.signs box30373_1_gram7_run0 0 0 0 9 (160121958337709) false = box30373_1_gram7_left := by decide +kernel

private def box30373_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram7_run0 0 0 0 9 (160121958337709) true).map Grid.toRows)
private def box30373_1_gram7_right : Option (Grid 12) := box30373_1_gram7_rightRows.map Grid.ofRows
private theorem box30373_1_gram7_right_eq : splitChild? row30373Orientation.signs box30373_1_gram7_run0 0 0 0 9 (160121958337709) true = box30373_1_gram7_right := by decide +kernel

private def box30373_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram7_left.bind (run row30373Orientation.signs 8 0x4091b1809180b097b093985395309230))).map Grid.toRows)
private def box30373_1_gram8_run0 : Option (Grid 12) := box30373_1_gram8_run0Rows.map Grid.ofRows
private theorem box30373_1_gram8_run0_eq : (box30373_1_gram7_left.bind (run row30373Orientation.signs 8 0x4091b1809180b097b093985395309230)) = box30373_1_gram8_run0 := by decide +kernel

private theorem box30373_1_gram8_run : box30373_1_gram7_left.bind (run row30373Orientation.signs 8 0x4091b1809180b097b093985395309230) = box30373_1_gram8_run0 :=
  box30373_1_gram8_run0_eq

private def box30373_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram8_run0 0 0 0 5 (82427202320468) false).map Grid.toRows)
private def box30373_1_gram8_left : Option (Grid 12) := box30373_1_gram8_leftRows.map Grid.ofRows
private theorem box30373_1_gram8_left_eq : splitChild? row30373Orientation.signs box30373_1_gram8_run0 0 0 0 5 (82427202320468) false = box30373_1_gram8_left := by decide +kernel

private def box30373_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram8_run0 0 0 0 5 (82427202320468) true).map Grid.toRows)
private def box30373_1_gram8_right : Option (Grid 12) := box30373_1_gram8_rightRows.map Grid.ofRows
private theorem box30373_1_gram8_right_eq : splitChild? row30373Orientation.signs box30373_1_gram8_run0 0 0 0 5 (82427202320468) true = box30373_1_gram8_right := by decide +kernel

private def box30373_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram8_left.bind (run row30373Orientation.signs 5 0x72307285825370533250))).map Grid.toRows)
private def box30373_1_gram9_run0 : Option (Grid 12) := box30373_1_gram9_run0Rows.map Grid.ofRows
private theorem box30373_1_gram9_run0_eq : (box30373_1_gram8_left.bind (run row30373Orientation.signs 5 0x72307285825370533250)) = box30373_1_gram9_run0 := by decide +kernel

private theorem box30373_1_gram9_run : box30373_1_gram8_left.bind (run row30373Orientation.signs 5 0x72307285825370533250) = box30373_1_gram9_run0 :=
  box30373_1_gram9_run0_eq

def box30373_1_gram9 : Tree 12 := .close 5 0x72307285825370533250
private theorem box30373_1_gram9_checked : box30373_1_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box30373_1_gram9_run (by decide +kernel)

private def box30373_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram8_right.bind (run row30373Orientation.signs 32 0x94839873847398538453974374a243a27492a39243928472a372a942743254324251543095109210321092b742a7a2b6728597839853825384927492439295324091ba8142515490b180815091302130312095109210321092b7b297b197b0977285a1949783807398539253825371537053954154909850325091503150215095309510))).map Grid.toRows)
private def box30373_1_gram10_run0 : Option (Grid 12) := box30373_1_gram10_run0Rows.map Grid.ofRows
private theorem box30373_1_gram10_run0_eq : (box30373_1_gram8_right.bind (run row30373Orientation.signs 32 0x94839873847398538453974374a243a27492a39243928472a372a942743254324251543095109210321092b742a7a2b6728597839853825384927492439295324091ba8142515490b180815091302130312095109210321092b7b297b197b0977285a1949783807398539253825371537053954154909850325091503150215095309510)) = box30373_1_gram10_run0 := by decide +kernel

private def box30373_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram10_run0.bind (run row30373Orientation.signs 32 0x94839873847398538453974374a243a27492a39243928472a372a942743254324251543095109210321092b742a7a2b6728597839853825384927492439295324091ba81))).map Grid.toRows)
private def box30373_1_gram10_run32 : Option (Grid 12) := box30373_1_gram10_run32Rows.map Grid.ofRows
private theorem box30373_1_gram10_run32_eq : (box30373_1_gram10_run0.bind (run row30373Orientation.signs 32 0x94839873847398538453974374a243a27492a39243928472a372a942743254324251543095109210321092b742a7a2b6728597839853825384927492439295324091ba81)) = box30373_1_gram10_run32 := by decide +kernel

private def box30373_1_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram10_run32.bind (run row30373Orientation.signs 2 0x94839873))).map Grid.toRows)
private def box30373_1_gram10_run64 : Option (Grid 12) := box30373_1_gram10_run64Rows.map Grid.ofRows
private theorem box30373_1_gram10_run64_eq : (box30373_1_gram10_run32.bind (run row30373Orientation.signs 2 0x94839873)) = box30373_1_gram10_run64 := by decide +kernel

private theorem box30373_1_gram10_run : box30373_1_gram8_right.bind (run row30373Orientation.signs 66 0x94839873847398538453974374a243a27492a39243928472a372a942743254324251543095109210321092b742a7a2b6728597839853825384927492439295324091ba8142515490b180815091302130312095109210321092b7b297b197b0977285a1949783807398539253825371537053954154909850325091503150215095309510) = box30373_1_gram10_run64 :=
  run_from_eq row30373Orientation.signs 32 34 0x94839873847398538453974374a243a27492a39243928472a372a942743254324251543095109210321092b742a7a2b6728597839853825384927492439295324091ba8142515490b180815091302130312095109210321092b7b297b197b0977285a1949783807398539253825371537053954154909850325091503150215095309510 box30373_1_gram10_run0_eq (run_from_eq row30373Orientation.signs 32 2 0x94839873847398538453974374a243a27492a39243928472a372a942743254324251543095109210321092b742a7a2b6728597839853825384927492439295324091ba81 box30373_1_gram10_run32_eq (box30373_1_gram10_run64_eq))

def box30373_1_gram10 : Tree 12 := .close 66 0x94839873847398538453974374a243a27492a39243928472a372a942743254324251543095109210321092b742a7a2b6728597839853825384927492439295324091ba8142515490b180815091302130312095109210321092b7b297b197b0977285a1949783807398539253825371537053954154909850325091503150215095309510
private theorem box30373_1_gram10_checked : box30373_1_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box30373_1_gram10_run (by decide +kernel)

def box30373_1_gram8 : Tree 12 := .split 8 0x4091b1809180b097b093985395309230 0 5 (82427202320468) box30373_1_gram9 box30373_1_gram10
private theorem box30373_1_gram8_checked : box30373_1_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box30373_1_gram8_run box30373_1_gram8_left_eq box30373_1_gram8_right_eq box30373_1_gram9_checked box30373_1_gram10_checked

private def box30373_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram7_right.bind (run row30373Orientation.signs 9 0x905191509530913095105093905395309510))).map Grid.toRows)
private def box30373_1_gram11_run0 : Option (Grid 12) := box30373_1_gram11_run0Rows.map Grid.ofRows
private theorem box30373_1_gram11_run0_eq : (box30373_1_gram7_right.bind (run row30373Orientation.signs 9 0x905191509530913095105093905395309510)) = box30373_1_gram11_run0 := by decide +kernel

private theorem box30373_1_gram11_run : box30373_1_gram7_right.bind (run row30373Orientation.signs 9 0x905191509530913095105093905395309510) = box30373_1_gram11_run0 :=
  box30373_1_gram11_run0_eq

def box30373_1_gram11 : Tree 12 := .close 9 0x905191509530913095105093905395309510
private theorem box30373_1_gram11_checked : box30373_1_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box30373_1_gram11_run (by decide +kernel)

def box30373_1_gram7 : Tree 12 := .split 16 0x8073703291307285825331523250321031877180807370533120821070852150 0 9 (160121958337709) box30373_1_gram8 box30373_1_gram11
private theorem box30373_1_gram7_checked : box30373_1_gram7.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box30373_1_gram7_run box30373_1_gram7_left_eq box30373_1_gram7_right_eq box30373_1_gram8_checked box30373_1_gram11_checked

def box30373_1_gram5 : Tree 12 := .split 0 0x0 0 5 (59845046290192) box30373_1_gram6 box30373_1_gram7
private theorem box30373_1_gram5_checked : box30373_1_gram5.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30373_1_gram5_run box30373_1_gram5_left_eq box30373_1_gram5_right_eq box30373_1_gram6_checked box30373_1_gram7_checked

def box30373_1_gram1 : Tree 12 := .split 1 0x7085 0 9 (115717161723039) box30373_1_gram2 box30373_1_gram5
private theorem box30373_1_gram1_checked : box30373_1_gram1.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30373_1_gram1_run box30373_1_gram1_left_eq box30373_1_gram1_right_eq box30373_1_gram2_checked box30373_1_gram5_checked

private def box30373_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram0_right.bind (run row30373Orientation.signs 4 0x9230327090537053))).map Grid.toRows)
private def box30373_1_gram12_run0 : Option (Grid 12) := box30373_1_gram12_run0Rows.map Grid.ofRows
private theorem box30373_1_gram12_run0_eq : (box30373_1_gram0_right.bind (run row30373Orientation.signs 4 0x9230327090537053)) = box30373_1_gram12_run0 := by decide +kernel

private theorem box30373_1_gram12_run : box30373_1_gram0_right.bind (run row30373Orientation.signs 4 0x9230327090537053) = box30373_1_gram12_run0 :=
  box30373_1_gram12_run0_eq

private def box30373_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram12_run0 0 0 0 9 (141904376351872) false).map Grid.toRows)
private def box30373_1_gram12_left : Option (Grid 12) := box30373_1_gram12_leftRows.map Grid.ofRows
private theorem box30373_1_gram12_left_eq : splitChild? row30373Orientation.signs box30373_1_gram12_run0 0 0 0 9 (141904376351872) false = box30373_1_gram12_left := by decide +kernel

private def box30373_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram12_run0 0 0 0 9 (141904376351872) true).map Grid.toRows)
private def box30373_1_gram12_right : Option (Grid 12) := box30373_1_gram12_rightRows.map Grid.ofRows
private theorem box30373_1_gram12_right_eq : splitChild? row30373Orientation.signs box30373_1_gram12_run0 0 0 0 9 (141904376351872) true = box30373_1_gram12_right := by decide +kernel

private def box30373_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram12_left.bind (run row30373Orientation.signs 12 0x985391529870927032702150953092b7b297709350939230))).map Grid.toRows)
private def box30373_1_gram13_run0 : Option (Grid 12) := box30373_1_gram13_run0Rows.map Grid.ofRows
private theorem box30373_1_gram13_run0_eq : (box30373_1_gram12_left.bind (run row30373Orientation.signs 12 0x985391529870927032702150953092b7b297709350939230)) = box30373_1_gram13_run0 := by decide +kernel

private theorem box30373_1_gram13_run : box30373_1_gram12_left.bind (run row30373Orientation.signs 12 0x985391529870927032702150953092b7b297709350939230) = box30373_1_gram13_run0 :=
  box30373_1_gram13_run0_eq

private def box30373_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram13_run0 0 0 0 9 (110810632147833) false).map Grid.toRows)
private def box30373_1_gram13_left : Option (Grid 12) := box30373_1_gram13_leftRows.map Grid.ofRows
private theorem box30373_1_gram13_left_eq : splitChild? row30373Orientation.signs box30373_1_gram13_run0 0 0 0 9 (110810632147833) false = box30373_1_gram13_left := by decide +kernel

private def box30373_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram13_run0 0 0 0 9 (110810632147833) true).map Grid.toRows)
private def box30373_1_gram13_right : Option (Grid 12) := box30373_1_gram13_rightRows.map Grid.ofRows
private theorem box30373_1_gram13_right_eq : splitChild? row30373Orientation.signs box30373_1_gram13_run0 0 0 0 9 (110810632147833) true = box30373_1_gram13_right := by decide +kernel

private def box30373_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram13_left.bind (run row30373Orientation.signs 6 0x952092b79753905395309520))).map Grid.toRows)
private def box30373_1_gram14_run0 : Option (Grid 12) := box30373_1_gram14_run0Rows.map Grid.ofRows
private theorem box30373_1_gram14_run0_eq : (box30373_1_gram13_left.bind (run row30373Orientation.signs 6 0x952092b79753905395309520)) = box30373_1_gram14_run0 := by decide +kernel

private theorem box30373_1_gram14_run : box30373_1_gram13_left.bind (run row30373Orientation.signs 6 0x952092b79753905395309520) = box30373_1_gram14_run0 :=
  box30373_1_gram14_run0_eq

def box30373_1_gram14 : Tree 12 := .close 6 0x952092b79753905395309520
private theorem box30373_1_gram14_checked : box30373_1_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box30373_1_gram14_run (by decide +kernel)

private def box30373_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram13_right.bind (run row30373Orientation.signs 32 0xa072a081a2b6a194a972a941ba80a180a2b67285a194809398538253a972b072a072a0813290ba8091209510921092b7b297a2b67285a1948253b072a0813290ba809120921092b7b297b0977285a194809398538253b072a081912095108210b297b097a19480939150))).map Grid.toRows)
private def box30373_1_gram15_run0 : Option (Grid 12) := box30373_1_gram15_run0Rows.map Grid.ofRows
private theorem box30373_1_gram15_run0_eq : (box30373_1_gram13_right.bind (run row30373Orientation.signs 32 0xa072a081a2b6a194a972a941ba80a180a2b67285a194809398538253a972b072a072a0813290ba8091209510921092b7b297a2b67285a1948253b072a0813290ba809120921092b7b297b0977285a194809398538253b072a081912095108210b297b097a19480939150)) = box30373_1_gram15_run0 := by decide +kernel

private def box30373_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram15_run0.bind (run row30373Orientation.signs 21 0xa072a081a2b6a194a972a941ba80a180a2b67285a194809398538253a972b072a072a0813290ba809120))).map Grid.toRows)
private def box30373_1_gram15_run32 : Option (Grid 12) := box30373_1_gram15_run32Rows.map Grid.ofRows
private theorem box30373_1_gram15_run32_eq : (box30373_1_gram15_run0.bind (run row30373Orientation.signs 21 0xa072a081a2b6a194a972a941ba80a180a2b67285a194809398538253a972b072a072a0813290ba809120)) = box30373_1_gram15_run32 := by decide +kernel

private theorem box30373_1_gram15_run : box30373_1_gram13_right.bind (run row30373Orientation.signs 53 0xa072a081a2b6a194a972a941ba80a180a2b67285a194809398538253a972b072a072a0813290ba8091209510921092b7b297a2b67285a1948253b072a0813290ba809120921092b7b297b0977285a194809398538253b072a081912095108210b297b097a19480939150) = box30373_1_gram15_run32 :=
  run_from_eq row30373Orientation.signs 32 21 0xa072a081a2b6a194a972a941ba80a180a2b67285a194809398538253a972b072a072a0813290ba8091209510921092b7b297a2b67285a1948253b072a0813290ba809120921092b7b297b0977285a194809398538253b072a081912095108210b297b097a19480939150 box30373_1_gram15_run0_eq (box30373_1_gram15_run32_eq)

def box30373_1_gram15 : Tree 12 := .close 53 0xa072a081a2b6a194a972a941ba80a180a2b67285a194809398538253a972b072a072a0813290ba8091209510921092b7b297a2b67285a1948253b072a0813290ba809120921092b7b297b0977285a194809398538253b072a081912095108210b297b097a19480939150
private theorem box30373_1_gram15_checked : box30373_1_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box30373_1_gram15_run (by decide +kernel)

def box30373_1_gram13 : Tree 12 := .split 12 0x985391529870927032702150953092b7b297709350939230 0 9 (110810632147833) box30373_1_gram14 box30373_1_gram15
private theorem box30373_1_gram13_checked : box30373_1_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box30373_1_gram13_run box30373_1_gram13_left_eq box30373_1_gram13_right_eq box30373_1_gram14_checked box30373_1_gram15_checked

private theorem box30373_1_gram16_run : box30373_1_gram12_right.bind (run row30373Orientation.signs 0 0x0) = box30373_1_gram12_right :=
  run_from_zero row30373Orientation.signs 0 box30373_1_gram12_right

private def box30373_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram12_right 0 0 0 5 (146643993306575) false).map Grid.toRows)
private def box30373_1_gram16_left : Option (Grid 12) := box30373_1_gram16_leftRows.map Grid.ofRows
private theorem box30373_1_gram16_left_eq : splitChild? row30373Orientation.signs box30373_1_gram12_right 0 0 0 5 (146643993306575) false = box30373_1_gram16_left := by decide +kernel

private def box30373_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram12_right 0 0 0 5 (146643993306575) true).map Grid.toRows)
private def box30373_1_gram16_right : Option (Grid 12) := box30373_1_gram16_rightRows.map Grid.ofRows
private theorem box30373_1_gram16_right_eq : splitChild? row30373Orientation.signs box30373_1_gram12_right 0 0 0 5 (146643993306575) true = box30373_1_gram16_right := by decide +kernel

private def box30373_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram16_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_1_gram17_run0 : Option (Grid 12) := box30373_1_gram17_run0Rows.map Grid.ofRows
private theorem box30373_1_gram17_run0_eq : (box30373_1_gram16_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_1_gram17_run0 := by decide +kernel

private theorem box30373_1_gram17_run : box30373_1_gram16_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_1_gram17_run0 :=
  box30373_1_gram17_run0_eq

private def box30373_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram17_run0 0 0 0 9 (173215565652125) false).map Grid.toRows)
private def box30373_1_gram17_left : Option (Grid 12) := box30373_1_gram17_leftRows.map Grid.ofRows
private theorem box30373_1_gram17_left_eq : splitChild? row30373Orientation.signs box30373_1_gram17_run0 0 0 0 9 (173215565652125) false = box30373_1_gram17_left := by decide +kernel

private def box30373_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram17_run0 0 0 0 9 (173215565652125) true).map Grid.toRows)
private def box30373_1_gram17_right : Option (Grid 12) := box30373_1_gram17_rightRows.map Grid.ofRows
private theorem box30373_1_gram17_right_eq : splitChild? row30373Orientation.signs box30373_1_gram17_run0 0 0 0 9 (173215565652125) true = box30373_1_gram17_right := by decide +kernel

private def box30373_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram17_left.bind (run row30373Orientation.signs 7 0x9130318092708210809331909870))).map Grid.toRows)
private def box30373_1_gram18_run0 : Option (Grid 12) := box30373_1_gram18_run0Rows.map Grid.ofRows
private theorem box30373_1_gram18_run0_eq : (box30373_1_gram17_left.bind (run row30373Orientation.signs 7 0x9130318092708210809331909870)) = box30373_1_gram18_run0 := by decide +kernel

private theorem box30373_1_gram18_run : box30373_1_gram17_left.bind (run row30373Orientation.signs 7 0x9130318092708210809331909870) = box30373_1_gram18_run0 :=
  box30373_1_gram18_run0_eq

private def box30373_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram18_run0 0 0 0 5 (125826675828659) false).map Grid.toRows)
private def box30373_1_gram18_left : Option (Grid 12) := box30373_1_gram18_leftRows.map Grid.ofRows
private theorem box30373_1_gram18_left_eq : splitChild? row30373Orientation.signs box30373_1_gram18_run0 0 0 0 5 (125826675828659) false = box30373_1_gram18_left := by decide +kernel

private def box30373_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram18_run0 0 0 0 5 (125826675828659) true).map Grid.toRows)
private def box30373_1_gram18_right : Option (Grid 12) := box30373_1_gram18_rightRows.map Grid.ofRows
private theorem box30373_1_gram18_right_eq : splitChild? row30373Orientation.signs box30373_1_gram18_run0 0 0 0 5 (125826675828659) true = box30373_1_gram18_right := by decide +kernel

private def box30373_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram18_left.bind (run row30373Orientation.signs 32 0xa972a942921092b742a7a2b642317490ba80b78031509130b297b09772859783825370533152a08143903250815032857085a1948093985340914251925082509150215095309510))).map Grid.toRows)
private def box30373_1_gram19_run0 : Option (Grid 12) := box30373_1_gram19_run0Rows.map Grid.ofRows
private theorem box30373_1_gram19_run0_eq : (box30373_1_gram18_left.bind (run row30373Orientation.signs 32 0xa972a942921092b742a7a2b642317490ba80b78031509130b297b09772859783825370533152a08143903250815032857085a1948093985340914251925082509150215095309510)) = box30373_1_gram19_run0 := by decide +kernel

private def box30373_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram19_run0.bind (run row30373Orientation.signs 4 0xa972a942921092b7))).map Grid.toRows)
private def box30373_1_gram19_run32 : Option (Grid 12) := box30373_1_gram19_run32Rows.map Grid.ofRows
private theorem box30373_1_gram19_run32_eq : (box30373_1_gram19_run0.bind (run row30373Orientation.signs 4 0xa972a942921092b7)) = box30373_1_gram19_run32 := by decide +kernel

private theorem box30373_1_gram19_run : box30373_1_gram18_left.bind (run row30373Orientation.signs 36 0xa972a942921092b742a7a2b642317490ba80b78031509130b297b09772859783825370533152a08143903250815032857085a1948093985340914251925082509150215095309510) = box30373_1_gram19_run32 :=
  run_from_eq row30373Orientation.signs 32 4 0xa972a942921092b742a7a2b642317490ba80b78031509130b297b09772859783825370533152a08143903250815032857085a1948093985340914251925082509150215095309510 box30373_1_gram19_run0_eq (box30373_1_gram19_run32_eq)

def box30373_1_gram19 : Tree 12 := .close 36 0xa972a942921092b742a7a2b642317490ba80b78031509130b297b09772859783825370533152a08143903250815032857085a1948093985340914251925082509150215095309510
private theorem box30373_1_gram19_checked : box30373_1_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box30373_1_gram19_run (by decide +kernel)

private def box30373_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram18_right.bind (run row30373Orientation.signs 23 0x10a8a194a972a07292b7a2b6ba80b2977285b072a081825092108210b297b097a194978398537053915021509510))).map Grid.toRows)
private def box30373_1_gram20_run0 : Option (Grid 12) := box30373_1_gram20_run0Rows.map Grid.ofRows
private theorem box30373_1_gram20_run0_eq : (box30373_1_gram18_right.bind (run row30373Orientation.signs 23 0x10a8a194a972a07292b7a2b6ba80b2977285b072a081825092108210b297b097a194978398537053915021509510)) = box30373_1_gram20_run0 := by decide +kernel

private theorem box30373_1_gram20_run : box30373_1_gram18_right.bind (run row30373Orientation.signs 23 0x10a8a194a972a07292b7a2b6ba80b2977285b072a081825092108210b297b097a194978398537053915021509510) = box30373_1_gram20_run0 :=
  box30373_1_gram20_run0_eq

def box30373_1_gram20 : Tree 12 := .close 23 0x10a8a194a972a07292b7a2b6ba80b2977285b072a081825092108210b297b097a194978398537053915021509510
private theorem box30373_1_gram20_checked : box30373_1_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box30373_1_gram20_run (by decide +kernel)

def box30373_1_gram18 : Tree 12 := .split 7 0x9130318092708210809331909870 0 5 (125826675828659) box30373_1_gram19 box30373_1_gram20
private theorem box30373_1_gram18_checked : box30373_1_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box30373_1_gram18_run box30373_1_gram18_left_eq box30373_1_gram18_right_eq box30373_1_gram19_checked box30373_1_gram20_checked

private def box30373_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram17_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
private def box30373_1_gram21_run0 : Option (Grid 12) := box30373_1_gram21_run0Rows.map Grid.ofRows
private theorem box30373_1_gram21_run0_eq : (box30373_1_gram17_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_1_gram21_run0 := by decide +kernel

private theorem box30373_1_gram21_run : box30373_1_gram17_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_1_gram21_run0 :=
  box30373_1_gram21_run0_eq

private def box30373_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram21_run0 0 0 0 5 (125826675828659) false).map Grid.toRows)
private def box30373_1_gram21_left : Option (Grid 12) := box30373_1_gram21_leftRows.map Grid.ofRows
private theorem box30373_1_gram21_left_eq : splitChild? row30373Orientation.signs box30373_1_gram21_run0 0 0 0 5 (125826675828659) false = box30373_1_gram21_left := by decide +kernel

private def box30373_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram21_run0 0 0 0 5 (125826675828659) true).map Grid.toRows)
private def box30373_1_gram21_right : Option (Grid 12) := box30373_1_gram21_rightRows.map Grid.ofRows
private theorem box30373_1_gram21_right_eq : splitChild? row30373Orientation.signs box30373_1_gram21_run0 0 0 0 5 (125826675828659) true = box30373_1_gram21_right := by decide +kernel

private def box30373_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram21_left.bind (run row30373Orientation.signs 6 0x905191509152925095309510))).map Grid.toRows)
private def box30373_1_gram22_run0 : Option (Grid 12) := box30373_1_gram22_run0Rows.map Grid.ofRows
private theorem box30373_1_gram22_run0_eq : (box30373_1_gram21_left.bind (run row30373Orientation.signs 6 0x905191509152925095309510)) = box30373_1_gram22_run0 := by decide +kernel

private theorem box30373_1_gram22_run : box30373_1_gram21_left.bind (run row30373Orientation.signs 6 0x905191509152925095309510) = box30373_1_gram22_run0 :=
  box30373_1_gram22_run0_eq

def box30373_1_gram22 : Tree 12 := .close 6 0x905191509152925095309510
private theorem box30373_1_gram22_checked : box30373_1_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box30373_1_gram22_run (by decide +kernel)

private def box30373_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram21_right.bind (run row30373Orientation.signs 13 0x917292b7b2979270978398539510917298709270712070532150))).map Grid.toRows)
private def box30373_1_gram23_run0 : Option (Grid 12) := box30373_1_gram23_run0Rows.map Grid.ofRows
private theorem box30373_1_gram23_run0_eq : (box30373_1_gram21_right.bind (run row30373Orientation.signs 13 0x917292b7b2979270978398539510917298709270712070532150)) = box30373_1_gram23_run0 := by decide +kernel

private theorem box30373_1_gram23_run : box30373_1_gram21_right.bind (run row30373Orientation.signs 13 0x917292b7b2979270978398539510917298709270712070532150) = box30373_1_gram23_run0 :=
  box30373_1_gram23_run0_eq

private def box30373_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram23_run0 0 0 0 9 (188871160302252) false).map Grid.toRows)
private def box30373_1_gram23_left : Option (Grid 12) := box30373_1_gram23_leftRows.map Grid.ofRows
private theorem box30373_1_gram23_left_eq : splitChild? row30373Orientation.signs box30373_1_gram23_run0 0 0 0 9 (188871160302252) false = box30373_1_gram23_left := by decide +kernel

private def box30373_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_1_gram23_run0 0 0 0 9 (188871160302252) true).map Grid.toRows)
private def box30373_1_gram23_right : Option (Grid 12) := box30373_1_gram23_rightRows.map Grid.ofRows
private theorem box30373_1_gram23_right_eq : splitChild? row30373Orientation.signs box30373_1_gram23_run0 0 0 0 9 (188871160302252) true = box30373_1_gram23_right := by decide +kernel

private def box30373_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram23_left.bind (run row30373Orientation.signs 22 0xb2a6a281ba80a194a972a072b297a2b6a081ba8092108210b297b097a097a194809397839853927091509510))).map Grid.toRows)
private def box30373_1_gram24_run0 : Option (Grid 12) := box30373_1_gram24_run0Rows.map Grid.ofRows
private theorem box30373_1_gram24_run0_eq : (box30373_1_gram23_left.bind (run row30373Orientation.signs 22 0xb2a6a281ba80a194a972a072b297a2b6a081ba8092108210b297b097a097a194809397839853927091509510)) = box30373_1_gram24_run0 := by decide +kernel

private theorem box30373_1_gram24_run : box30373_1_gram23_left.bind (run row30373Orientation.signs 22 0xb2a6a281ba80a194a972a072b297a2b6a081ba8092108210b297b097a097a194809397839853927091509510) = box30373_1_gram24_run0 :=
  box30373_1_gram24_run0_eq

def box30373_1_gram24 : Tree 12 := .close 22 0xb2a6a281ba80a194a972a072b297a2b6a081ba8092108210b297b097a097a194809397839853927091509510
private theorem box30373_1_gram24_checked : box30373_1_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box30373_1_gram24_run (by decide +kernel)

private def box30373_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram23_right.bind (run row30373Orientation.signs 32 0xa941a921a120921021a8a2b691a4a194a182a972a072a081ba80a180a2b6a072ba80a2b6a072ba80b297b097a2b6ba80b78082709210b297b097a097a1948093709397839853b7809150951092108210b097809370939783985391539172319095109210))).map Grid.toRows)
private def box30373_1_gram25_run0 : Option (Grid 12) := box30373_1_gram25_run0Rows.map Grid.ofRows
private theorem box30373_1_gram25_run0_eq : (box30373_1_gram23_right.bind (run row30373Orientation.signs 32 0xa941a921a120921021a8a2b691a4a194a182a972a072a081ba80a180a2b6a072ba80a2b6a072ba80b297b097a2b6ba80b78082709210b297b097a097a1948093709397839853b7809150951092108210b097809370939783985391539172319095109210)) = box30373_1_gram25_run0 := by decide +kernel

private def box30373_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram25_run0.bind (run row30373Orientation.signs 18 0xa941a921a120921021a8a2b691a4a194a182a972a072a081ba80a180a2b6a072ba80a2b6))).map Grid.toRows)
private def box30373_1_gram25_run32 : Option (Grid 12) := box30373_1_gram25_run32Rows.map Grid.ofRows
private theorem box30373_1_gram25_run32_eq : (box30373_1_gram25_run0.bind (run row30373Orientation.signs 18 0xa941a921a120921021a8a2b691a4a194a182a972a072a081ba80a180a2b6a072ba80a2b6)) = box30373_1_gram25_run32 := by decide +kernel

private theorem box30373_1_gram25_run : box30373_1_gram23_right.bind (run row30373Orientation.signs 50 0xa941a921a120921021a8a2b691a4a194a182a972a072a081ba80a180a2b6a072ba80a2b6a072ba80b297b097a2b6ba80b78082709210b297b097a097a1948093709397839853b7809150951092108210b097809370939783985391539172319095109210) = box30373_1_gram25_run32 :=
  run_from_eq row30373Orientation.signs 32 18 0xa941a921a120921021a8a2b691a4a194a182a972a072a081ba80a180a2b6a072ba80a2b6a072ba80b297b097a2b6ba80b78082709210b297b097a097a1948093709397839853b7809150951092108210b097809370939783985391539172319095109210 box30373_1_gram25_run0_eq (box30373_1_gram25_run32_eq)

def box30373_1_gram25 : Tree 12 := .close 50 0xa941a921a120921021a8a2b691a4a194a182a972a072a081ba80a180a2b6a072ba80a2b6a072ba80b297b097a2b6ba80b78082709210b297b097a097a1948093709397839853b7809150951092108210b097809370939783985391539172319095109210
private theorem box30373_1_gram25_checked : box30373_1_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box30373_1_gram25_run (by decide +kernel)

def box30373_1_gram23 : Tree 12 := .split 13 0x917292b7b2979270978398539510917298709270712070532150 0 9 (188871160302252) box30373_1_gram24 box30373_1_gram25
private theorem box30373_1_gram23_checked : box30373_1_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram21_right = true :=
  Tree.checkToFrom_split_eq box30373_1_gram23_run box30373_1_gram23_left_eq box30373_1_gram23_right_eq box30373_1_gram24_checked box30373_1_gram25_checked

def box30373_1_gram21 : Tree 12 := .split 1 0x9130 0 5 (125826675828659) box30373_1_gram22 box30373_1_gram23
private theorem box30373_1_gram21_checked : box30373_1_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box30373_1_gram21_run box30373_1_gram21_left_eq box30373_1_gram21_right_eq box30373_1_gram22_checked box30373_1_gram23_checked

def box30373_1_gram17 : Tree 12 := .split 1 0x2150 0 9 (173215565652125) box30373_1_gram18 box30373_1_gram21
private theorem box30373_1_gram17_checked : box30373_1_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box30373_1_gram17_run box30373_1_gram17_left_eq box30373_1_gram17_right_eq box30373_1_gram18_checked box30373_1_gram21_checked

private def box30373_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_1_gram16_right.bind (run row30373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30373_1_gram26_run0 : Option (Grid 12) := box30373_1_gram26_run0Rows.map Grid.ofRows
private theorem box30373_1_gram26_run0_eq : (box30373_1_gram16_right.bind (run row30373Orientation.signs 1 0x5130)) = box30373_1_gram26_run0 := by decide +kernel

private theorem box30373_1_gram26_run : box30373_1_gram16_right.bind (run row30373Orientation.signs 1 0x5130) = box30373_1_gram26_run0 :=
  box30373_1_gram26_run0_eq

def box30373_1_gram26 : Tree 12 := .close 1 0x5130
private theorem box30373_1_gram26_checked : box30373_1_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box30373_1_gram26_run (by decide +kernel)

def box30373_1_gram16 : Tree 12 := .split 0 0x0 0 5 (146643993306575) box30373_1_gram17 box30373_1_gram26
private theorem box30373_1_gram16_checked : box30373_1_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box30373_1_gram16_run box30373_1_gram16_left_eq box30373_1_gram16_right_eq box30373_1_gram17_checked box30373_1_gram26_checked

def box30373_1_gram12 : Tree 12 := .split 4 0x9230327090537053 0 9 (141904376351872) box30373_1_gram13 box30373_1_gram16
private theorem box30373_1_gram12_checked : box30373_1_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_1_gram12_run box30373_1_gram12_left_eq box30373_1_gram12_right_eq box30373_1_gram13_checked box30373_1_gram16_checked

def box30373_1_gram0 : Tree 12 := .split 3 0x95739273a072 0 5 (105009358350744) box30373_1_gram1 box30373_1_gram12
private theorem box30373_1_gram0_checked : box30373_1_gram0.checkToFrom row30373Orientation.signs (fun _ => false) box30373_1_start = true :=
  Tree.checkToFrom_split_eq box30373_1_gram0_run box30373_1_gram0_left_eq box30373_1_gram0_right_eq box30373_1_gram1_checked box30373_1_gram12_checked

def box30373_1 : CoherenceTree 12 := .box box30373_1_gram0

theorem box30373_1_checked : box30373_1.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30373Pattern) (s := row30373Orientation.signs) (cuts := row30373Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30373_1_gram0)
    box30373_1_start_eq box30373_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
