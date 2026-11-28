module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.Bounds

/-! # Gram checks for row 30300 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_1_gram2_run : box30300_1_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_1_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_1_gram1_left

private def box30300_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram1_left 0 0 4 5 (62142239410324) false).map Grid.toRows)
private def box30300_1_gram2_left : Option (Grid 12) := box30300_1_gram2_leftRows.map Grid.ofRows
private theorem box30300_1_gram2_left_eq : splitChild? row30300Orientation.signs box30300_1_gram1_left 0 0 4 5 (62142239410324) false = box30300_1_gram2_left := by decide +kernel

private def box30300_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram1_left 0 0 4 5 (62142239410324) true).map Grid.toRows)
private def box30300_1_gram2_right : Option (Grid 12) := box30300_1_gram2_rightRows.map Grid.ofRows
private theorem box30300_1_gram2_right_eq : splitChild? row30300Orientation.signs box30300_1_gram1_left 0 0 4 5 (62142239410324) true = box30300_1_gram2_right := by decide +kernel

private def box30300_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram2_left.bind (run row30300Orientation.signs 19 0x91545491a1958564a95491542154549191545491915454919154a6525491a9412194a2549154))).map Grid.toRows)
private def box30300_1_gram3_run0 : Option (Grid 12) := box30300_1_gram3_run0Rows.map Grid.ofRows
private theorem box30300_1_gram3_run0_eq : (box30300_1_gram2_left.bind (run row30300Orientation.signs 19 0x91545491a1958564a95491542154549191545491915454919154a6525491a9412194a2549154)) = box30300_1_gram3_run0 := by decide +kernel

private theorem box30300_1_gram3_run : box30300_1_gram2_left.bind (run row30300Orientation.signs 19 0x91545491a1958564a95491542154549191545491915454919154a6525491a9412194a2549154) = box30300_1_gram3_run0 :=
  box30300_1_gram3_run0_eq

private def box30300_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram3_run0 0 0 5 6 (59768838358014) false).map Grid.toRows)
private def box30300_1_gram3_left : Option (Grid 12) := box30300_1_gram3_leftRows.map Grid.ofRows
private theorem box30300_1_gram3_left_eq : splitChild? row30300Orientation.signs box30300_1_gram3_run0 0 0 5 6 (59768838358014) false = box30300_1_gram3_left := by decide +kernel

private def box30300_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram3_run0 0 0 5 6 (59768838358014) true).map Grid.toRows)
private def box30300_1_gram3_right : Option (Grid 12) := box30300_1_gram3_rightRows.map Grid.ofRows
private theorem box30300_1_gram3_right_eq : splitChild? row30300Orientation.signs box30300_1_gram3_run0 0 0 5 6 (59768838358014) true = box30300_1_gram3_right := by decide +kernel

private def box30300_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram3_left.bind (run row30300Orientation.signs 16 0xba73ba61b361a361b198b3a731a66194ba64a65496548154a652a36196513120))).map Grid.toRows)
private def box30300_1_gram4_run0 : Option (Grid 12) := box30300_1_gram4_run0Rows.map Grid.ofRows
private theorem box30300_1_gram4_run0_eq : (box30300_1_gram3_left.bind (run row30300Orientation.signs 16 0xba73ba61b361a361b198b3a731a66194ba64a65496548154a652a36196513120)) = box30300_1_gram4_run0 := by decide +kernel

private theorem box30300_1_gram4_run : box30300_1_gram3_left.bind (run row30300Orientation.signs 16 0xba73ba61b361a361b198b3a731a66194ba64a65496548154a652a36196513120) = box30300_1_gram4_run0 :=
  box30300_1_gram4_run0_eq

def box30300_1_gram4 : Tree 12 := .close 16 0xba73ba61b361a361b198b3a731a66194ba64a65496548154a652a36196513120
private theorem box30300_1_gram4_checked : box30300_1_gram4.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram4_run (by decide +kernel)

private def box30300_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram3_right.bind (run row30300Orientation.signs 32 0xb3a7ba96b396938663a5a96498649654ba73a653a36253626352a6326532ba61b361936193413120321053a8b198b3a731a68564a65496548154615421545491a3613120))).map Grid.toRows)
private def box30300_1_gram5_run0 : Option (Grid 12) := box30300_1_gram5_run0Rows.map Grid.ofRows
private theorem box30300_1_gram5_run0_eq : (box30300_1_gram3_right.bind (run row30300Orientation.signs 32 0xb3a7ba96b396938663a5a96498649654ba73a653a36253626352a6326532ba61b361936193413120321053a8b198b3a731a68564a65496548154615421545491a3613120)) = box30300_1_gram5_run0 := by decide +kernel

private def box30300_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram5_run0.bind (run row30300Orientation.signs 2 0xb3a7ba96))).map Grid.toRows)
private def box30300_1_gram5_run32 : Option (Grid 12) := box30300_1_gram5_run32Rows.map Grid.ofRows
private theorem box30300_1_gram5_run32_eq : (box30300_1_gram5_run0.bind (run row30300Orientation.signs 2 0xb3a7ba96)) = box30300_1_gram5_run32 := by decide +kernel

private theorem box30300_1_gram5_run : box30300_1_gram3_right.bind (run row30300Orientation.signs 34 0xb3a7ba96b396938663a5a96498649654ba73a653a36253626352a6326532ba61b361936193413120321053a8b198b3a731a68564a65496548154615421545491a3613120) = box30300_1_gram5_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0xb3a7ba96b396938663a5a96498649654ba73a653a36253626352a6326532ba61b361936193413120321053a8b198b3a731a68564a65496548154615421545491a3613120 box30300_1_gram5_run0_eq (box30300_1_gram5_run32_eq)

def box30300_1_gram5 : Tree 12 := .close 34 0xb3a7ba96b396938663a5a96498649654ba73a653a36253626352a6326532ba61b361936193413120321053a8b198b3a731a68564a65496548154615421545491a3613120
private theorem box30300_1_gram5_checked : box30300_1_gram5.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram5_run (by decide +kernel)

def box30300_1_gram3 : Tree 12 := .split 19 0x91545491a1958564a95491542154549191545491915454919154a6525491a9412194a2549154 5 6 (59768838358014) box30300_1_gram4 box30300_1_gram5
private theorem box30300_1_gram3_checked : box30300_1_gram3.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram3_run box30300_1_gram3_left_eq box30300_1_gram3_right_eq box30300_1_gram4_checked box30300_1_gram5_checked

private def box30300_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram2_right.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30300_1_gram6_run0 : Option (Grid 12) := box30300_1_gram6_run0Rows.map Grid.ofRows
private theorem box30300_1_gram6_run0_eq : (box30300_1_gram2_right.bind (run row30300Orientation.signs 1 0x9154)) = box30300_1_gram6_run0 := by decide +kernel

private theorem box30300_1_gram6_run : box30300_1_gram2_right.bind (run row30300Orientation.signs 1 0x9154) = box30300_1_gram6_run0 :=
  box30300_1_gram6_run0_eq

private def box30300_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram6_run0 0 0 5 6 (59768838358014) false).map Grid.toRows)
private def box30300_1_gram6_left : Option (Grid 12) := box30300_1_gram6_leftRows.map Grid.ofRows
private theorem box30300_1_gram6_left_eq : splitChild? row30300Orientation.signs box30300_1_gram6_run0 0 0 5 6 (59768838358014) false = box30300_1_gram6_left := by decide +kernel

private def box30300_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram6_run0 0 0 5 6 (59768838358014) true).map Grid.toRows)
private def box30300_1_gram6_right : Option (Grid 12) := box30300_1_gram6_rightRows.map Grid.ofRows
private theorem box30300_1_gram6_right_eq : splitChild? row30300Orientation.signs box30300_1_gram6_run0 0 0 5 6 (59768838358014) true = box30300_1_gram6_right := by decide +kernel

private theorem box30300_1_gram7_run : box30300_1_gram6_left.bind (run row30300Orientation.signs 0 0x0) = box30300_1_gram6_left :=
  run_from_zero row30300Orientation.signs 0 box30300_1_gram6_left

private def box30300_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram6_left 0 0 4 5 (85872992000666) false).map Grid.toRows)
private def box30300_1_gram7_left : Option (Grid 12) := box30300_1_gram7_leftRows.map Grid.ofRows
private theorem box30300_1_gram7_left_eq : splitChild? row30300Orientation.signs box30300_1_gram6_left 0 0 4 5 (85872992000666) false = box30300_1_gram7_left := by decide +kernel

private def box30300_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram6_left 0 0 4 5 (85872992000666) true).map Grid.toRows)
private def box30300_1_gram7_right : Option (Grid 12) := box30300_1_gram7_rightRows.map Grid.ofRows
private theorem box30300_1_gram7_right_eq : splitChild? row30300Orientation.signs box30300_1_gram6_left 0 0 4 5 (85872992000666) true = box30300_1_gram7_right := by decide +kernel

private def box30300_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram7_left.bind (run row30300Orientation.signs 11 0xa361312053a82154a6529651b19421948564a2549154))).map Grid.toRows)
private def box30300_1_gram8_run0 : Option (Grid 12) := box30300_1_gram8_run0Rows.map Grid.ofRows
private theorem box30300_1_gram8_run0_eq : (box30300_1_gram7_left.bind (run row30300Orientation.signs 11 0xa361312053a82154a6529651b19421948564a2549154)) = box30300_1_gram8_run0 := by decide +kernel

private theorem box30300_1_gram8_run : box30300_1_gram7_left.bind (run row30300Orientation.signs 11 0xa361312053a82154a6529651b19421948564a2549154) = box30300_1_gram8_run0 :=
  box30300_1_gram8_run0_eq

private def box30300_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram8_run0 0 0 5 6 (37224786293827) false).map Grid.toRows)
private def box30300_1_gram8_left : Option (Grid 12) := box30300_1_gram8_leftRows.map Grid.ofRows
private theorem box30300_1_gram8_left_eq : splitChild? row30300Orientation.signs box30300_1_gram8_run0 0 0 5 6 (37224786293827) false = box30300_1_gram8_left := by decide +kernel

private def box30300_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram8_run0 0 0 5 6 (37224786293827) true).map Grid.toRows)
private def box30300_1_gram8_right : Option (Grid 12) := box30300_1_gram8_rightRows.map Grid.ofRows
private theorem box30300_1_gram8_right_eq : splitChild? row30300Orientation.signs box30300_1_gram8_run0 0 0 5 6 (37224786293827) true = box30300_1_gram8_right := by decide +kernel

private def box30300_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram8_left.bind (run row30300Orientation.signs 13 0xa3b7ba61b361a361b19831a6a165816561a498648564a6549654))).map Grid.toRows)
private def box30300_1_gram9_run0 : Option (Grid 12) := box30300_1_gram9_run0Rows.map Grid.ofRows
private theorem box30300_1_gram9_run0_eq : (box30300_1_gram8_left.bind (run row30300Orientation.signs 13 0xa3b7ba61b361a361b19831a6a165816561a498648564a6549654)) = box30300_1_gram9_run0 := by decide +kernel

private theorem box30300_1_gram9_run : box30300_1_gram8_left.bind (run row30300Orientation.signs 13 0xa3b7ba61b361a361b19831a6a165816561a498648564a6549654) = box30300_1_gram9_run0 :=
  box30300_1_gram9_run0_eq

def box30300_1_gram9 : Tree 12 := .close 13 0xa3b7ba61b361a361b19831a6a165816561a498648564a6549654
private theorem box30300_1_gram9_checked : box30300_1_gram9.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram9_run (by decide +kernel)

private def box30300_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram8_right.bind (run row30300Orientation.signs 17 0xa3b7a365ba61b36153613120b19853a631a6a16581652165619498648564a6549654))).map Grid.toRows)
private def box30300_1_gram10_run0 : Option (Grid 12) := box30300_1_gram10_run0Rows.map Grid.ofRows
private theorem box30300_1_gram10_run0_eq : (box30300_1_gram8_right.bind (run row30300Orientation.signs 17 0xa3b7a365ba61b36153613120b19853a631a6a16581652165619498648564a6549654)) = box30300_1_gram10_run0 := by decide +kernel

private theorem box30300_1_gram10_run : box30300_1_gram8_right.bind (run row30300Orientation.signs 17 0xa3b7a365ba61b36153613120b19853a631a6a16581652165619498648564a6549654) = box30300_1_gram10_run0 :=
  box30300_1_gram10_run0_eq

def box30300_1_gram10 : Tree 12 := .close 17 0xa3b7a365ba61b36153613120b19853a631a6a16581652165619498648564a6549654
private theorem box30300_1_gram10_checked : box30300_1_gram10.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram10_run (by decide +kernel)

def box30300_1_gram8 : Tree 12 := .split 11 0xa361312053a82154a6529651b19421948564a2549154 5 6 (37224786293827) box30300_1_gram9 box30300_1_gram10
private theorem box30300_1_gram8_checked : box30300_1_gram8.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram8_run box30300_1_gram8_left_eq box30300_1_gram8_right_eq box30300_1_gram9_checked box30300_1_gram10_checked

private def box30300_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram7_right.bind (run row30300Orientation.signs 16 0x316553a8a36153203120619496542154a6529651a941b19421948564a2549154))).map Grid.toRows)
private def box30300_1_gram11_run0 : Option (Grid 12) := box30300_1_gram11_run0Rows.map Grid.ofRows
private theorem box30300_1_gram11_run0_eq : (box30300_1_gram7_right.bind (run row30300Orientation.signs 16 0x316553a8a36153203120619496542154a6529651a941b19421948564a2549154)) = box30300_1_gram11_run0 := by decide +kernel

private theorem box30300_1_gram11_run : box30300_1_gram7_right.bind (run row30300Orientation.signs 16 0x316553a8a36153203120619496542154a6529651a941b19421948564a2549154) = box30300_1_gram11_run0 :=
  box30300_1_gram11_run0_eq

private def box30300_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram11_run0 0 0 5 6 (37224786293827) false).map Grid.toRows)
private def box30300_1_gram11_left : Option (Grid 12) := box30300_1_gram11_leftRows.map Grid.ofRows
private theorem box30300_1_gram11_left_eq : splitChild? row30300Orientation.signs box30300_1_gram11_run0 0 0 5 6 (37224786293827) false = box30300_1_gram11_left := by decide +kernel

private def box30300_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram11_run0 0 0 5 6 (37224786293827) true).map Grid.toRows)
private def box30300_1_gram11_right : Option (Grid 12) := box30300_1_gram11_rightRows.map Grid.ofRows
private theorem box30300_1_gram11_right_eq : splitChild? row30300Orientation.signs box30300_1_gram11_run0 0 0 5 6 (37224786293827) true = box30300_1_gram11_right := by decide +kernel

private def box30300_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram11_left.bind (run row30300Orientation.signs 32 0xb5a4b594b483ba73b5634392b362b2305320321093b8b098b3a793b6ba95b495a365b56380929051532031203210b3a7215450626032ba61b5615061312032104286b1652154b5636032829053203210b198b3a74286ba61905182908140213092a5a1953165a954506190514051a941b19853a6a365a1658194a964a654b062806250626032506160513210a685a2658265816531652165986485649654536250626032536153203210))).map Grid.toRows)
private def box30300_1_gram12_run0 : Option (Grid 12) := box30300_1_gram12_run0Rows.map Grid.ofRows
private theorem box30300_1_gram12_run0_eq : (box30300_1_gram11_left.bind (run row30300Orientation.signs 32 0xb5a4b594b483ba73b5634392b362b2305320321093b8b098b3a793b6ba95b495a365b56380929051532031203210b3a7215450626032ba61b5615061312032104286b1652154b5636032829053203210b198b3a74286ba61905182908140213092a5a1953165a954506190514051a941b19853a6a365a1658194a964a654b062806250626032506160513210a685a2658265816531652165986485649654536250626032536153203210)) = box30300_1_gram12_run0 := by decide +kernel

private def box30300_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram12_run0.bind (run row30300Orientation.signs 32 0xb5a4b594b483ba73b5634392b362b2305320321093b8b098b3a793b6ba95b495a365b56380929051532031203210b3a7215450626032ba61b5615061312032104286b1652154b5636032829053203210b198b3a74286ba61905182908140213092a5a1953165a9545061))).map Grid.toRows)
private def box30300_1_gram12_run32 : Option (Grid 12) := box30300_1_gram12_run32Rows.map Grid.ofRows
private theorem box30300_1_gram12_run32_eq : (box30300_1_gram12_run0.bind (run row30300Orientation.signs 32 0xb5a4b594b483ba73b5634392b362b2305320321093b8b098b3a793b6ba95b495a365b56380929051532031203210b3a7215450626032ba61b5615061312032104286b1652154b5636032829053203210b198b3a74286ba61905182908140213092a5a1953165a9545061)) = box30300_1_gram12_run32 := by decide +kernel

private def box30300_1_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram12_run32.bind (run row30300Orientation.signs 21 0xb5a4b594b483ba73b5634392b362b2305320321093b8b098b3a793b6ba95b495a365b563809290515320))).map Grid.toRows)
private def box30300_1_gram12_run64 : Option (Grid 12) := box30300_1_gram12_run64Rows.map Grid.ofRows
private theorem box30300_1_gram12_run64_eq : (box30300_1_gram12_run32.bind (run row30300Orientation.signs 21 0xb5a4b594b483ba73b5634392b362b2305320321093b8b098b3a793b6ba95b495a365b563809290515320)) = box30300_1_gram12_run64 := by decide +kernel

private theorem box30300_1_gram12_run : box30300_1_gram11_left.bind (run row30300Orientation.signs 85 0xb5a4b594b483ba73b5634392b362b2305320321093b8b098b3a793b6ba95b495a365b56380929051532031203210b3a7215450626032ba61b5615061312032104286b1652154b5636032829053203210b198b3a74286ba61905182908140213092a5a1953165a954506190514051a941b19853a6a365a1658194a964a654b062806250626032506160513210a685a2658265816531652165986485649654536250626032536153203210) = box30300_1_gram12_run64 :=
  run_from_eq row30300Orientation.signs 32 53 0xb5a4b594b483ba73b5634392b362b2305320321093b8b098b3a793b6ba95b495a365b56380929051532031203210b3a7215450626032ba61b5615061312032104286b1652154b5636032829053203210b198b3a74286ba61905182908140213092a5a1953165a954506190514051a941b19853a6a365a1658194a964a654b062806250626032506160513210a685a2658265816531652165986485649654536250626032536153203210 box30300_1_gram12_run0_eq (run_from_eq row30300Orientation.signs 32 21 0xb5a4b594b483ba73b5634392b362b2305320321093b8b098b3a793b6ba95b495a365b56380929051532031203210b3a7215450626032ba61b5615061312032104286b1652154b5636032829053203210b198b3a74286ba61905182908140213092a5a1953165a9545061 box30300_1_gram12_run32_eq (box30300_1_gram12_run64_eq))

def box30300_1_gram12 : Tree 12 := .close 85 0xb5a4b594b483ba73b5634392b362b2305320321093b8b098b3a793b6ba95b495a365b56380929051532031203210b3a7215450626032ba61b5615061312032104286b1652154b5636032829053203210b198b3a74286ba61905182908140213092a5a1953165a954506190514051a941b19853a6a365a1658194a964a654b062806250626032506160513210a685a2658265816531652165986485649654536250626032536153203210
private theorem box30300_1_gram12_checked : box30300_1_gram12.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram12_run (by decide +kernel)

private def box30300_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram11_right.bind (run row30300Orientation.signs 3 0xa361a6858564))).map Grid.toRows)
private def box30300_1_gram13_run0 : Option (Grid 12) := box30300_1_gram13_run0Rows.map Grid.ofRows
private theorem box30300_1_gram13_run0_eq : (box30300_1_gram11_right.bind (run row30300Orientation.signs 3 0xa361a6858564)) = box30300_1_gram13_run0 := by decide +kernel

private theorem box30300_1_gram13_run : box30300_1_gram11_right.bind (run row30300Orientation.signs 3 0xa361a6858564) = box30300_1_gram13_run0 :=
  box30300_1_gram13_run0_eq

private def box30300_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram13_run0 0 0 4 5 (97738368295837) false).map Grid.toRows)
private def box30300_1_gram13_left : Option (Grid 12) := box30300_1_gram13_leftRows.map Grid.ofRows
private theorem box30300_1_gram13_left_eq : splitChild? row30300Orientation.signs box30300_1_gram13_run0 0 0 4 5 (97738368295837) false = box30300_1_gram13_left := by decide +kernel

private def box30300_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram13_run0 0 0 4 5 (97738368295837) true).map Grid.toRows)
private def box30300_1_gram13_right : Option (Grid 12) := box30300_1_gram13_rightRows.map Grid.ofRows
private theorem box30300_1_gram13_right_eq : splitChild? row30300Orientation.signs box30300_1_gram13_run0 0 0 4 5 (97738368295837) true = box30300_1_gram13_right := by decide +kernel

private def box30300_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram13_left.bind (run row30300Orientation.signs 16 0xb3a7ba61b361a3613120b19831a6a16581652165619498648564a65496549154))).map Grid.toRows)
private def box30300_1_gram14_run0 : Option (Grid 12) := box30300_1_gram14_run0Rows.map Grid.ofRows
private theorem box30300_1_gram14_run0_eq : (box30300_1_gram13_left.bind (run row30300Orientation.signs 16 0xb3a7ba61b361a3613120b19831a6a16581652165619498648564a65496549154)) = box30300_1_gram14_run0 := by decide +kernel

private theorem box30300_1_gram14_run : box30300_1_gram13_left.bind (run row30300Orientation.signs 16 0xb3a7ba61b361a3613120b19831a6a16581652165619498648564a65496549154) = box30300_1_gram14_run0 :=
  box30300_1_gram14_run0_eq

def box30300_1_gram14 : Tree 12 := .close 16 0xb3a7ba61b361a3613120b19831a6a16581652165619498648564a65496549154
private theorem box30300_1_gram14_checked : box30300_1_gram14.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram14_run (by decide +kernel)

private def box30300_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram13_right.bind (run row30300Orientation.signs 15 0x63a5a68585a3a3615361312053a8a195a685216561948564a95496549154))).map Grid.toRows)
private def box30300_1_gram15_run0 : Option (Grid 12) := box30300_1_gram15_run0Rows.map Grid.ofRows
private theorem box30300_1_gram15_run0_eq : (box30300_1_gram13_right.bind (run row30300Orientation.signs 15 0x63a5a68585a3a3615361312053a8a195a685216561948564a95496549154)) = box30300_1_gram15_run0 := by decide +kernel

private theorem box30300_1_gram15_run : box30300_1_gram13_right.bind (run row30300Orientation.signs 15 0x63a5a68585a3a3615361312053a8a195a685216561948564a95496549154) = box30300_1_gram15_run0 :=
  box30300_1_gram15_run0_eq

def box30300_1_gram15 : Tree 12 := .close 15 0x63a5a68585a3a3615361312053a8a195a685216561948564a95496549154
private theorem box30300_1_gram15_checked : box30300_1_gram15.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram15_run (by decide +kernel)

def box30300_1_gram13 : Tree 12 := .split 3 0xa361a6858564 4 5 (97738368295837) box30300_1_gram14 box30300_1_gram15
private theorem box30300_1_gram13_checked : box30300_1_gram13.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram13_run box30300_1_gram13_left_eq box30300_1_gram13_right_eq box30300_1_gram14_checked box30300_1_gram15_checked

def box30300_1_gram11 : Tree 12 := .split 16 0x316553a8a36153203120619496542154a6529651a941b19421948564a2549154 5 6 (37224786293827) box30300_1_gram12 box30300_1_gram13
private theorem box30300_1_gram11_checked : box30300_1_gram11.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram11_run box30300_1_gram11_left_eq box30300_1_gram11_right_eq box30300_1_gram12_checked box30300_1_gram13_checked

def box30300_1_gram7 : Tree 12 := .split 0 0x0 4 5 (85872992000666) box30300_1_gram8 box30300_1_gram11
private theorem box30300_1_gram7_checked : box30300_1_gram7.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram7_run box30300_1_gram7_left_eq box30300_1_gram7_right_eq box30300_1_gram8_checked box30300_1_gram11_checked

private def box30300_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram6_right.bind (run row30300Orientation.signs 1 0xb194))).map Grid.toRows)
private def box30300_1_gram16_run0 : Option (Grid 12) := box30300_1_gram16_run0Rows.map Grid.ofRows
private theorem box30300_1_gram16_run0_eq : (box30300_1_gram6_right.bind (run row30300Orientation.signs 1 0xb194)) = box30300_1_gram16_run0 := by decide +kernel

private theorem box30300_1_gram16_run : box30300_1_gram6_right.bind (run row30300Orientation.signs 1 0xb194) = box30300_1_gram16_run0 :=
  box30300_1_gram16_run0_eq

private def box30300_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram16_run0 0 0 4 5 (85872992000666) false).map Grid.toRows)
private def box30300_1_gram16_left : Option (Grid 12) := box30300_1_gram16_leftRows.map Grid.ofRows
private theorem box30300_1_gram16_left_eq : splitChild? row30300Orientation.signs box30300_1_gram16_run0 0 0 4 5 (85872992000666) false = box30300_1_gram16_left := by decide +kernel

private def box30300_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram16_run0 0 0 4 5 (85872992000666) true).map Grid.toRows)
private def box30300_1_gram16_right : Option (Grid 12) := box30300_1_gram16_rightRows.map Grid.ofRows
private theorem box30300_1_gram16_right_eq : splitChild? row30300Orientation.signs box30300_1_gram16_run0 0 0 4 5 (85872992000666) true = box30300_1_gram16_right := by decide +kernel

private def box30300_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram16_left.bind (run row30300Orientation.signs 7 0xa361a954a652a9422194a2549154))).map Grid.toRows)
private def box30300_1_gram17_run0 : Option (Grid 12) := box30300_1_gram17_run0Rows.map Grid.ofRows
private theorem box30300_1_gram17_run0_eq : (box30300_1_gram16_left.bind (run row30300Orientation.signs 7 0xa361a954a652a9422194a2549154)) = box30300_1_gram17_run0 := by decide +kernel

private theorem box30300_1_gram17_run : box30300_1_gram16_left.bind (run row30300Orientation.signs 7 0xa361a954a652a9422194a2549154) = box30300_1_gram17_run0 :=
  box30300_1_gram17_run0_eq

private def box30300_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram17_run0 0 0 5 6 (82312890422201) false).map Grid.toRows)
private def box30300_1_gram17_left : Option (Grid 12) := box30300_1_gram17_leftRows.map Grid.ofRows
private theorem box30300_1_gram17_left_eq : splitChild? row30300Orientation.signs box30300_1_gram17_run0 0 0 5 6 (82312890422201) false = box30300_1_gram17_left := by decide +kernel

private def box30300_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram17_run0 0 0 5 6 (82312890422201) true).map Grid.toRows)
private def box30300_1_gram17_right : Option (Grid 12) := box30300_1_gram17_rightRows.map Grid.ofRows
private theorem box30300_1_gram17_right_eq : splitChild? row30300Orientation.signs box30300_1_gram17_run0 0 0 5 6 (82312890422201) true = box30300_1_gram17_right := by decide +kernel

private def box30300_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram17_left.bind (run row30300Orientation.signs 32 0xba95ba73b563b361b3a7ba95a365ba73b563b16353623210b198b3a7a3653165216561949864ba735362ba61b361a3613120321053a8b198b3a731a696a5a365216561949864a6549654815453619651312053a831a65386a685216585646154))).map Grid.toRows)
private def box30300_1_gram18_run0 : Option (Grid 12) := box30300_1_gram18_run0Rows.map Grid.ofRows
private theorem box30300_1_gram18_run0_eq : (box30300_1_gram17_left.bind (run row30300Orientation.signs 32 0xba95ba73b563b361b3a7ba95a365ba73b563b16353623210b198b3a7a3653165216561949864ba735362ba61b361a3613120321053a8b198b3a731a696a5a365216561949864a6549654815453619651312053a831a65386a685216585646154)) = box30300_1_gram18_run0 := by decide +kernel

private def box30300_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram18_run0.bind (run row30300Orientation.signs 16 0xba95ba73b563b361b3a7ba95a365ba73b563b16353623210b198b3a7a3653165))).map Grid.toRows)
private def box30300_1_gram18_run32 : Option (Grid 12) := box30300_1_gram18_run32Rows.map Grid.ofRows
private theorem box30300_1_gram18_run32_eq : (box30300_1_gram18_run0.bind (run row30300Orientation.signs 16 0xba95ba73b563b361b3a7ba95a365ba73b563b16353623210b198b3a7a3653165)) = box30300_1_gram18_run32 := by decide +kernel

private theorem box30300_1_gram18_run : box30300_1_gram17_left.bind (run row30300Orientation.signs 48 0xba95ba73b563b361b3a7ba95a365ba73b563b16353623210b198b3a7a3653165216561949864ba735362ba61b361a3613120321053a8b198b3a731a696a5a365216561949864a6549654815453619651312053a831a65386a685216585646154) = box30300_1_gram18_run32 :=
  run_from_eq row30300Orientation.signs 32 16 0xba95ba73b563b361b3a7ba95a365ba73b563b16353623210b198b3a7a3653165216561949864ba735362ba61b361a3613120321053a8b198b3a731a696a5a365216561949864a6549654815453619651312053a831a65386a685216585646154 box30300_1_gram18_run0_eq (box30300_1_gram18_run32_eq)

def box30300_1_gram18 : Tree 12 := .close 48 0xba95ba73b563b361b3a7ba95a365ba73b563b16353623210b198b3a7a3653165216561949864ba735362ba61b361a3613120321053a8b198b3a731a696a5a365216561949864a6549654815453619651312053a831a65386a685216585646154
private theorem box30300_1_gram18_checked : box30300_1_gram18.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram18_run (by decide +kernel)

private def box30300_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram17_right.bind (run row30300Orientation.signs 4 0xa361312021656154))).map Grid.toRows)
private def box30300_1_gram19_run0 : Option (Grid 12) := box30300_1_gram19_run0Rows.map Grid.ofRows
private theorem box30300_1_gram19_run0_eq : (box30300_1_gram17_right.bind (run row30300Orientation.signs 4 0xa361312021656154)) = box30300_1_gram19_run0 := by decide +kernel

private theorem box30300_1_gram19_run : box30300_1_gram17_right.bind (run row30300Orientation.signs 4 0xa361312021656154) = box30300_1_gram19_run0 :=
  box30300_1_gram19_run0_eq

private def box30300_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram19_run0 0 0 4 5 (74007615705495) false).map Grid.toRows)
private def box30300_1_gram19_left : Option (Grid 12) := box30300_1_gram19_leftRows.map Grid.ofRows
private theorem box30300_1_gram19_left_eq : splitChild? row30300Orientation.signs box30300_1_gram19_run0 0 0 4 5 (74007615705495) false = box30300_1_gram19_left := by decide +kernel

private def box30300_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram19_run0 0 0 4 5 (74007615705495) true).map Grid.toRows)
private def box30300_1_gram19_right : Option (Grid 12) := box30300_1_gram19_rightRows.map Grid.ofRows
private theorem box30300_1_gram19_right_eq : splitChild? row30300Orientation.signs box30300_1_gram19_run0 0 0 4 5 (74007615705495) true = box30300_1_gram19_right := by decide +kernel

private def box30300_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram19_left.bind (run row30300Orientation.signs 21 0xa65353626352a6313120321053a8a36532653165a65421545362321053a831a6a6854265216585646154))).map Grid.toRows)
private def box30300_1_gram20_run0 : Option (Grid 12) := box30300_1_gram20_run0Rows.map Grid.ofRows
private theorem box30300_1_gram20_run0_eq : (box30300_1_gram19_left.bind (run row30300Orientation.signs 21 0xa65353626352a6313120321053a8a36532653165a65421545362321053a831a6a6854265216585646154)) = box30300_1_gram20_run0 := by decide +kernel

private theorem box30300_1_gram20_run : box30300_1_gram19_left.bind (run row30300Orientation.signs 21 0xa65353626352a6313120321053a8a36532653165a65421545362321053a831a6a6854265216585646154) = box30300_1_gram20_run0 :=
  box30300_1_gram20_run0_eq

def box30300_1_gram20 : Tree 12 := .close 21 0xa65353626352a6313120321053a8a36532653165a65421545362321053a831a6a6854265216585646154
private theorem box30300_1_gram20_checked : box30300_1_gram20.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram20_run (by decide +kernel)

private def box30300_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram19_right.bind (run row30300Orientation.signs 31 0x856353626352653232103165536263523120321053a8316521656194965421545362a36196513120321053a831a6a195a685426521658564a65491546154))).map Grid.toRows)
private def box30300_1_gram21_run0 : Option (Grid 12) := box30300_1_gram21_run0Rows.map Grid.ofRows
private theorem box30300_1_gram21_run0_eq : (box30300_1_gram19_right.bind (run row30300Orientation.signs 31 0x856353626352653232103165536263523120321053a8316521656194965421545362a36196513120321053a831a6a195a685426521658564a65491546154)) = box30300_1_gram21_run0 := by decide +kernel

private theorem box30300_1_gram21_run : box30300_1_gram19_right.bind (run row30300Orientation.signs 31 0x856353626352653232103165536263523120321053a8316521656194965421545362a36196513120321053a831a6a195a685426521658564a65491546154) = box30300_1_gram21_run0 :=
  box30300_1_gram21_run0_eq

def box30300_1_gram21 : Tree 12 := .close 31 0x856353626352653232103165536263523120321053a8316521656194965421545362a36196513120321053a831a6a195a685426521658564a65491546154
private theorem box30300_1_gram21_checked : box30300_1_gram21.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram21_run (by decide +kernel)

def box30300_1_gram19 : Tree 12 := .split 4 0xa361312021656154 4 5 (74007615705495) box30300_1_gram20 box30300_1_gram21
private theorem box30300_1_gram19_checked : box30300_1_gram19.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram19_run box30300_1_gram19_left_eq box30300_1_gram19_right_eq box30300_1_gram20_checked box30300_1_gram21_checked

def box30300_1_gram17 : Tree 12 := .split 7 0xa361a954a652a9422194a2549154 5 6 (82312890422201) box30300_1_gram18 box30300_1_gram19
private theorem box30300_1_gram17_checked : box30300_1_gram17.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram17_run box30300_1_gram17_left_eq box30300_1_gram17_right_eq box30300_1_gram18_checked box30300_1_gram19_checked

private def box30300_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram16_right.bind (run row30300Orientation.signs 3 0xa94121949154))).map Grid.toRows)
private def box30300_1_gram22_run0 : Option (Grid 12) := box30300_1_gram22_run0Rows.map Grid.ofRows
private theorem box30300_1_gram22_run0_eq : (box30300_1_gram16_right.bind (run row30300Orientation.signs 3 0xa94121949154)) = box30300_1_gram22_run0 := by decide +kernel

private theorem box30300_1_gram22_run : box30300_1_gram16_right.bind (run row30300Orientation.signs 3 0xa94121949154) = box30300_1_gram22_run0 :=
  box30300_1_gram22_run0_eq

private def box30300_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram22_run0 0 0 5 6 (82312890422201) false).map Grid.toRows)
private def box30300_1_gram22_left : Option (Grid 12) := box30300_1_gram22_leftRows.map Grid.ofRows
private theorem box30300_1_gram22_left_eq : splitChild? row30300Orientation.signs box30300_1_gram22_run0 0 0 5 6 (82312890422201) false = box30300_1_gram22_left := by decide +kernel

private def box30300_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram22_run0 0 0 5 6 (82312890422201) true).map Grid.toRows)
private def box30300_1_gram22_right : Option (Grid 12) := box30300_1_gram22_rightRows.map Grid.ofRows
private theorem box30300_1_gram22_right_eq : splitChild? row30300Orientation.signs box30300_1_gram22_run0 0 0 5 6 (82312890422201) true = box30300_1_gram22_right := by decide +kernel

private def box30300_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram22_left.bind (run row30300Orientation.signs 2 0x96516154))).map Grid.toRows)
private def box30300_1_gram23_run0 : Option (Grid 12) := box30300_1_gram23_run0Rows.map Grid.ofRows
private theorem box30300_1_gram23_run0_eq : (box30300_1_gram22_left.bind (run row30300Orientation.signs 2 0x96516154)) = box30300_1_gram23_run0 := by decide +kernel

private theorem box30300_1_gram23_run : box30300_1_gram22_left.bind (run row30300Orientation.signs 2 0x96516154) = box30300_1_gram23_run0 :=
  box30300_1_gram23_run0_eq

private def box30300_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram23_run0 0 0 4 5 (97738368295837) false).map Grid.toRows)
private def box30300_1_gram23_left : Option (Grid 12) := box30300_1_gram23_leftRows.map Grid.ofRows
private theorem box30300_1_gram23_left_eq : splitChild? row30300Orientation.signs box30300_1_gram23_run0 0 0 4 5 (97738368295837) false = box30300_1_gram23_left := by decide +kernel

private def box30300_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram23_run0 0 0 4 5 (97738368295837) true).map Grid.toRows)
private def box30300_1_gram23_right : Option (Grid 12) := box30300_1_gram23_rightRows.map Grid.ofRows
private theorem box30300_1_gram23_right_eq : splitChild? row30300Orientation.signs box30300_1_gram23_run0 0 0 4 5 (97738368295837) true = box30300_1_gram23_right := by decide +kernel

private def box30300_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram23_left.bind (run row30300Orientation.signs 21 0x653263a1321053a8a3b7ba61b361a3613120b19831a6a195a68581652165619498648564a95496549154))).map Grid.toRows)
private def box30300_1_gram24_run0 : Option (Grid 12) := box30300_1_gram24_run0Rows.map Grid.ofRows
private theorem box30300_1_gram24_run0_eq : (box30300_1_gram23_left.bind (run row30300Orientation.signs 21 0x653263a1321053a8a3b7ba61b361a3613120b19831a6a195a68581652165619498648564a95496549154)) = box30300_1_gram24_run0 := by decide +kernel

private theorem box30300_1_gram24_run : box30300_1_gram23_left.bind (run row30300Orientation.signs 21 0x653263a1321053a8a3b7ba61b361a3613120b19831a6a195a68581652165619498648564a95496549154) = box30300_1_gram24_run0 :=
  box30300_1_gram24_run0_eq

def box30300_1_gram24 : Tree 12 := .close 21 0x653263a1321053a8a3b7ba61b361a3613120b19831a6a195a68581652165619498648564a95496549154
private theorem box30300_1_gram24_checked : box30300_1_gram24.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram24_run (by decide +kernel)

private def box30300_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram23_right.bind (run row30300Orientation.signs 27 0x3210a19531655361a941312053a8b59821656194219498649654925453a1a36196513120a195a68542652165b5948564a95491546154))).map Grid.toRows)
private def box30300_1_gram25_run0 : Option (Grid 12) := box30300_1_gram25_run0Rows.map Grid.ofRows
private theorem box30300_1_gram25_run0_eq : (box30300_1_gram23_right.bind (run row30300Orientation.signs 27 0x3210a19531655361a941312053a8b59821656194219498649654925453a1a36196513120a195a68542652165b5948564a95491546154)) = box30300_1_gram25_run0 := by decide +kernel

private theorem box30300_1_gram25_run : box30300_1_gram23_right.bind (run row30300Orientation.signs 27 0x3210a19531655361a941312053a8b59821656194219498649654925453a1a36196513120a195a68542652165b5948564a95491546154) = box30300_1_gram25_run0 :=
  box30300_1_gram25_run0_eq

private def box30300_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram25_run0 0 0 5 6 (71040864390107) false).map Grid.toRows)
private def box30300_1_gram25_left : Option (Grid 12) := box30300_1_gram25_leftRows.map Grid.ofRows
private theorem box30300_1_gram25_left_eq : splitChild? row30300Orientation.signs box30300_1_gram25_run0 0 0 5 6 (71040864390107) false = box30300_1_gram25_left := by decide +kernel

private def box30300_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram25_run0 0 0 5 6 (71040864390107) true).map Grid.toRows)
private def box30300_1_gram25_right : Option (Grid 12) := box30300_1_gram25_rightRows.map Grid.ofRows
private theorem box30300_1_gram25_right_eq : splitChild? row30300Orientation.signs box30300_1_gram25_run0 0 0 5 6 (71040864390107) true = box30300_1_gram25_right := by decide +kernel

private def box30300_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram25_left.bind (run row30300Orientation.signs 5 0x53a8a3b7ba85b3658564))).map Grid.toRows)
private def box30300_1_gram26_run0 : Option (Grid 12) := box30300_1_gram26_run0Rows.map Grid.ofRows
private theorem box30300_1_gram26_run0_eq : (box30300_1_gram25_left.bind (run row30300Orientation.signs 5 0x53a8a3b7ba85b3658564)) = box30300_1_gram26_run0 := by decide +kernel

private theorem box30300_1_gram26_run : box30300_1_gram25_left.bind (run row30300Orientation.signs 5 0x53a8a3b7ba85b3658564) = box30300_1_gram26_run0 :=
  box30300_1_gram26_run0_eq

def box30300_1_gram26 : Tree 12 := .close 5 0x53a8a3b7ba85b3658564
private theorem box30300_1_gram26_checked : box30300_1_gram26.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram26_run (by decide +kernel)

private def box30300_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram25_right.bind (run row30300Orientation.signs 10 0x53a885a65386a6858564a65353626352a361a631))).map Grid.toRows)
private def box30300_1_gram27_run0 : Option (Grid 12) := box30300_1_gram27_run0Rows.map Grid.ofRows
private theorem box30300_1_gram27_run0_eq : (box30300_1_gram25_right.bind (run row30300Orientation.signs 10 0x53a885a65386a6858564a65353626352a361a631)) = box30300_1_gram27_run0 := by decide +kernel

private theorem box30300_1_gram27_run : box30300_1_gram25_right.bind (run row30300Orientation.signs 10 0x53a885a65386a6858564a65353626352a361a631) = box30300_1_gram27_run0 :=
  box30300_1_gram27_run0_eq

def box30300_1_gram27 : Tree 12 := .close 10 0x53a885a65386a6858564a65353626352a361a631
private theorem box30300_1_gram27_checked : box30300_1_gram27.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram27_run (by decide +kernel)

def box30300_1_gram25 : Tree 12 := .split 27 0x3210a19531655361a941312053a8b59821656194219498649654925453a1a36196513120a195a68542652165b5948564a95491546154 5 6 (71040864390107) box30300_1_gram26 box30300_1_gram27
private theorem box30300_1_gram25_checked : box30300_1_gram25.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram23_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram25_run box30300_1_gram25_left_eq box30300_1_gram25_right_eq box30300_1_gram26_checked box30300_1_gram27_checked

def box30300_1_gram23 : Tree 12 := .split 2 0x96516154 4 5 (97738368295837) box30300_1_gram24 box30300_1_gram25
private theorem box30300_1_gram23_checked : box30300_1_gram23.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram23_run box30300_1_gram23_left_eq box30300_1_gram23_right_eq box30300_1_gram24_checked box30300_1_gram25_checked

private def box30300_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram22_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_1_gram28_run0 : Option (Grid 12) := box30300_1_gram28_run0Rows.map Grid.ofRows
private theorem box30300_1_gram28_run0_eq : (box30300_1_gram22_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_1_gram28_run0 := by decide +kernel

private theorem box30300_1_gram28_run : box30300_1_gram22_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_1_gram28_run0 :=
  box30300_1_gram28_run0_eq

private def box30300_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram28_run0 0 0 4 5 (97738368295837) false).map Grid.toRows)
private def box30300_1_gram28_left : Option (Grid 12) := box30300_1_gram28_leftRows.map Grid.ofRows
private theorem box30300_1_gram28_left_eq : splitChild? row30300Orientation.signs box30300_1_gram28_run0 0 0 4 5 (97738368295837) false = box30300_1_gram28_left := by decide +kernel

private def box30300_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram28_run0 0 0 4 5 (97738368295837) true).map Grid.toRows)
private def box30300_1_gram28_right : Option (Grid 12) := box30300_1_gram28_rightRows.map Grid.ofRows
private theorem box30300_1_gram28_right_eq : splitChild? row30300Orientation.signs box30300_1_gram28_run0 0 0 4 5 (97738368295837) true = box30300_1_gram28_right := by decide +kernel

private def box30300_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram28_left.bind (run row30300Orientation.signs 11 0xa36193b8a6b1b3613120a195b194a954915461542154))).map Grid.toRows)
private def box30300_1_gram29_run0 : Option (Grid 12) := box30300_1_gram29_run0Rows.map Grid.ofRows
private theorem box30300_1_gram29_run0_eq : (box30300_1_gram28_left.bind (run row30300Orientation.signs 11 0xa36193b8a6b1b3613120a195b194a954915461542154)) = box30300_1_gram29_run0 := by decide +kernel

private theorem box30300_1_gram29_run : box30300_1_gram28_left.bind (run row30300Orientation.signs 11 0xa36193b8a6b1b3613120a195b194a954915461542154) = box30300_1_gram29_run0 :=
  box30300_1_gram29_run0_eq

private def box30300_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram29_run0 0 0 5 6 (93584916454295) false).map Grid.toRows)
private def box30300_1_gram29_left : Option (Grid 12) := box30300_1_gram29_leftRows.map Grid.ofRows
private theorem box30300_1_gram29_left_eq : splitChild? row30300Orientation.signs box30300_1_gram29_run0 0 0 5 6 (93584916454295) false = box30300_1_gram29_left := by decide +kernel

private def box30300_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram29_run0 0 0 5 6 (93584916454295) true).map Grid.toRows)
private def box30300_1_gram29_right : Option (Grid 12) := box30300_1_gram29_rightRows.map Grid.ofRows
private theorem box30300_1_gram29_right_eq : splitChild? row30300Orientation.signs box30300_1_gram29_run0 0 0 5 6 (93584916454295) true = box30300_1_gram29_right := by decide +kernel

private def box30300_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram29_left.bind (run row30300Orientation.signs 12 0x8563536263525320321053a831a6a6852165619485649654))).map Grid.toRows)
private def box30300_1_gram30_run0 : Option (Grid 12) := box30300_1_gram30_run0Rows.map Grid.ofRows
private theorem box30300_1_gram30_run0_eq : (box30300_1_gram29_left.bind (run row30300Orientation.signs 12 0x8563536263525320321053a831a6a6852165619485649654)) = box30300_1_gram30_run0 := by decide +kernel

private theorem box30300_1_gram30_run : box30300_1_gram29_left.bind (run row30300Orientation.signs 12 0x8563536263525320321053a831a6a6852165619485649654) = box30300_1_gram30_run0 :=
  box30300_1_gram30_run0_eq

def box30300_1_gram30 : Tree 12 := .close 12 0x8563536263525320321053a831a6a6852165619485649654
private theorem box30300_1_gram30_checked : box30300_1_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram30_run (by decide +kernel)

private def box30300_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram29_right.bind (run row30300Orientation.signs 32 0x6483439243826352321093b7b3a7a395319597ba93b7ba7397bab3a7ba73a342b361936131203210b3a732653165ba7343825362a3423210b3a7316543825362b36132103165439253a85398b194a2549254a36193613120b46582654265b1652165856496546154))).map Grid.toRows)
private def box30300_1_gram31_run0 : Option (Grid 12) := box30300_1_gram31_run0Rows.map Grid.ofRows
private theorem box30300_1_gram31_run0_eq : (box30300_1_gram29_right.bind (run row30300Orientation.signs 32 0x6483439243826352321093b7b3a7a395319597ba93b7ba7397bab3a7ba73a342b361936131203210b3a732653165ba7343825362a3423210b3a7316543825362b36132103165439253a85398b194a2549254a36193613120b46582654265b1652165856496546154)) = box30300_1_gram31_run0 := by decide +kernel

private def box30300_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram31_run0.bind (run row30300Orientation.signs 20 0x6483439243826352321093b7b3a7a395319597ba93b7ba7397bab3a7ba73a342b361936131203210))).map Grid.toRows)
private def box30300_1_gram31_run32 : Option (Grid 12) := box30300_1_gram31_run32Rows.map Grid.ofRows
private theorem box30300_1_gram31_run32_eq : (box30300_1_gram31_run0.bind (run row30300Orientation.signs 20 0x6483439243826352321093b7b3a7a395319597ba93b7ba7397bab3a7ba73a342b361936131203210)) = box30300_1_gram31_run32 := by decide +kernel

private theorem box30300_1_gram31_run : box30300_1_gram29_right.bind (run row30300Orientation.signs 52 0x6483439243826352321093b7b3a7a395319597ba93b7ba7397bab3a7ba73a342b361936131203210b3a732653165ba7343825362a3423210b3a7316543825362b36132103165439253a85398b194a2549254a36193613120b46582654265b1652165856496546154) = box30300_1_gram31_run32 :=
  run_from_eq row30300Orientation.signs 32 20 0x6483439243826352321093b7b3a7a395319597ba93b7ba7397bab3a7ba73a342b361936131203210b3a732653165ba7343825362a3423210b3a7316543825362b36132103165439253a85398b194a2549254a36193613120b46582654265b1652165856496546154 box30300_1_gram31_run0_eq (box30300_1_gram31_run32_eq)

def box30300_1_gram31 : Tree 12 := .close 52 0x6483439243826352321093b7b3a7a395319597ba93b7ba7397bab3a7ba73a342b361936131203210b3a732653165ba7343825362a3423210b3a7316543825362b36132103165439253a85398b194a2549254a36193613120b46582654265b1652165856496546154
private theorem box30300_1_gram31_checked : box30300_1_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram31_run (by decide +kernel)

def box30300_1_gram29 : Tree 12 := .split 11 0xa36193b8a6b1b3613120a195b194a954915461542154 5 6 (93584916454295) box30300_1_gram30 box30300_1_gram31
private theorem box30300_1_gram29_checked : box30300_1_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram29_run box30300_1_gram29_left_eq box30300_1_gram29_right_eq box30300_1_gram30_checked box30300_1_gram31_checked

private def box30300_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram28_right.bind (run row30300Orientation.signs 16 0xa195a941a195a941a195a941a195b19490514051a941a195b465a25491545042))).map Grid.toRows)
private def box30300_1_gram32_run0 : Option (Grid 12) := box30300_1_gram32_run0Rows.map Grid.ofRows
private theorem box30300_1_gram32_run0_eq : (box30300_1_gram28_right.bind (run row30300Orientation.signs 16 0xa195a941a195a941a195a941a195b19490514051a941a195b465a25491545042)) = box30300_1_gram32_run0 := by decide +kernel

private theorem box30300_1_gram32_run : box30300_1_gram28_right.bind (run row30300Orientation.signs 16 0xa195a941a195a941a195a941a195b19490514051a941a195b465a25491545042) = box30300_1_gram32_run0 :=
  box30300_1_gram32_run0_eq

private def box30300_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram32_run0 0 0 5 6 (93584916454295) false).map Grid.toRows)
private def box30300_1_gram32_left : Option (Grid 12) := box30300_1_gram32_leftRows.map Grid.ofRows
private theorem box30300_1_gram32_left_eq : splitChild? row30300Orientation.signs box30300_1_gram32_run0 0 0 5 6 (93584916454295) false = box30300_1_gram32_left := by decide +kernel

private def box30300_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram32_run0 0 0 5 6 (93584916454295) true).map Grid.toRows)
private def box30300_1_gram32_right : Option (Grid 12) := box30300_1_gram32_rightRows.map Grid.ofRows
private theorem box30300_1_gram32_right_eq : splitChild? row30300Orientation.signs box30300_1_gram32_run0 0 0 5 6 (93584916454295) true = box30300_1_gram32_right := by decide +kernel

private def box30300_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram32_left.bind (run row30300Orientation.signs 9 0x53a1a361312053a8216585646154a6b1a361))).map Grid.toRows)
private def box30300_1_gram33_run0 : Option (Grid 12) := box30300_1_gram33_run0Rows.map Grid.ofRows
private theorem box30300_1_gram33_run0_eq : (box30300_1_gram32_left.bind (run row30300Orientation.signs 9 0x53a1a361312053a8216585646154a6b1a361)) = box30300_1_gram33_run0 := by decide +kernel

private theorem box30300_1_gram33_run : box30300_1_gram32_left.bind (run row30300Orientation.signs 9 0x53a1a361312053a8216585646154a6b1a361) = box30300_1_gram33_run0 :=
  box30300_1_gram33_run0_eq

private def box30300_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram33_run0 0 0 4 5 (103671056443423) false).map Grid.toRows)
private def box30300_1_gram33_left : Option (Grid 12) := box30300_1_gram33_leftRows.map Grid.ofRows
private theorem box30300_1_gram33_left_eq : splitChild? row30300Orientation.signs box30300_1_gram33_run0 0 0 4 5 (103671056443423) false = box30300_1_gram33_left := by decide +kernel

private def box30300_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram33_run0 0 0 4 5 (103671056443423) true).map Grid.toRows)
private def box30300_1_gram33_right : Option (Grid 12) := box30300_1_gram33_rightRows.map Grid.ofRows
private theorem box30300_1_gram33_right_eq : splitChild? row30300Orientation.signs box30300_1_gram33_run0 0 0 4 5 (103671056443423) true = box30300_1_gram33_right := by decide +kernel

private def box30300_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram33_left.bind (run row30300Orientation.signs 15 0x86535362635285325361321053a831a6a685826521656194856496549154))).map Grid.toRows)
private def box30300_1_gram34_run0 : Option (Grid 12) := box30300_1_gram34_run0Rows.map Grid.ofRows
private theorem box30300_1_gram34_run0_eq : (box30300_1_gram33_left.bind (run row30300Orientation.signs 15 0x86535362635285325361321053a831a6a685826521656194856496549154)) = box30300_1_gram34_run0 := by decide +kernel

private theorem box30300_1_gram34_run : box30300_1_gram33_left.bind (run row30300Orientation.signs 15 0x86535362635285325361321053a831a6a685826521656194856496549154) = box30300_1_gram34_run0 :=
  box30300_1_gram34_run0_eq

def box30300_1_gram34 : Tree 12 := .close 15 0x86535362635285325361321053a831a6a685826521656194856496549154
private theorem box30300_1_gram34_checked : box30300_1_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram34_run (by decide +kernel)

private def box30300_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram33_right.bind (run row30300Orientation.signs 32 0x93b7b3a797b593a5b385a3655362a6b1ba619361a9413120321075b963a8b59893a7a19531652165b1946194219498649654a361536196519251a94153a8a1953165216521948564a65491546154))).map Grid.toRows)
private def box30300_1_gram35_run0 : Option (Grid 12) := box30300_1_gram35_run0Rows.map Grid.ofRows
private theorem box30300_1_gram35_run0_eq : (box30300_1_gram33_right.bind (run row30300Orientation.signs 32 0x93b7b3a797b593a5b385a3655362a6b1ba619361a9413120321075b963a8b59893a7a19531652165b1946194219498649654a361536196519251a94153a8a1953165216521948564a65491546154)) = box30300_1_gram35_run0 := by decide +kernel

private def box30300_1_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram35_run0.bind (run row30300Orientation.signs 7 0x93b7b3a797b593a5b385a3655362))).map Grid.toRows)
private def box30300_1_gram35_run32 : Option (Grid 12) := box30300_1_gram35_run32Rows.map Grid.ofRows
private theorem box30300_1_gram35_run32_eq : (box30300_1_gram35_run0.bind (run row30300Orientation.signs 7 0x93b7b3a797b593a5b385a3655362)) = box30300_1_gram35_run32 := by decide +kernel

private theorem box30300_1_gram35_run : box30300_1_gram33_right.bind (run row30300Orientation.signs 39 0x93b7b3a797b593a5b385a3655362a6b1ba619361a9413120321075b963a8b59893a7a19531652165b1946194219498649654a361536196519251a94153a8a1953165216521948564a65491546154) = box30300_1_gram35_run32 :=
  run_from_eq row30300Orientation.signs 32 7 0x93b7b3a797b593a5b385a3655362a6b1ba619361a9413120321075b963a8b59893a7a19531652165b1946194219498649654a361536196519251a94153a8a1953165216521948564a65491546154 box30300_1_gram35_run0_eq (box30300_1_gram35_run32_eq)

def box30300_1_gram35 : Tree 12 := .close 39 0x93b7b3a797b593a5b385a3655362a6b1ba619361a9413120321075b963a8b59893a7a19531652165b1946194219498649654a361536196519251a94153a8a1953165216521948564a65491546154
private theorem box30300_1_gram35_checked : box30300_1_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram35_run (by decide +kernel)

def box30300_1_gram33 : Tree 12 := .split 9 0x53a1a361312053a8216585646154a6b1a361 4 5 (103671056443423) box30300_1_gram34 box30300_1_gram35
private theorem box30300_1_gram33_checked : box30300_1_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram33_run box30300_1_gram33_left_eq box30300_1_gram33_right_eq box30300_1_gram34_checked box30300_1_gram35_checked

private def box30300_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram32_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b3a5a395ba655364976343925362a652973276a19361a210321063a872a893b7b3a797b592a5316575a431a487a374a37263a04343825362a652a34240a1b361a210321031a4a0434382a342321031a4a08380924382a3613210809631a44382a36190613210319643655362321093b7b3a7319697b571a5b361a36175ba63a893b7b3a7319697b5a265a042a6b1ba61b361a361312075ba96b863a893a797b52165b594b194618498648154a052a6b1ba61a3615021312096b893b8a1958195b4657465a2658265b165216598648564a65496546052a6b1a941))).map Grid.toRows)
private def box30300_1_gram36_run0 : Option (Grid 12) := box30300_1_gram36_run0Rows.map Grid.ofRows
private theorem box30300_1_gram36_run0_eq : (box30300_1_gram32_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b3a5a395ba655364976343925362a652973276a19361a210321063a872a893b7b3a797b592a5316575a431a487a374a37263a04343825362a652a34240a1b361a210321031a4a0434382a342321031a4a08380924382a3613210809631a44382a36190613210319643655362321093b7b3a7319697b571a5b361a36175ba63a893b7b3a7319697b5a265a042a6b1ba61b361a361312075ba96b863a893a797b52165b594b194618498648154a052a6b1ba61a3615021312096b893b8a1958195b4657465a2658265b165216598648564a65496546052a6b1a941)) = box30300_1_gram36_run0 := by decide +kernel

private def box30300_1_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram36_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7b3a5a395ba655364976343925362a652973276a19361a210321063a872a893b7b3a797b592a5316575a431a487a374a37263a04343825362a652a34240a1b361a210321031a4a0434382a342321031a4a08380924382a3613210809631a44382a36190613210319643655362321093b7b3a7319697b571a5b361a36175ba63a893b7b3a7319697b5a265a042a6b1ba61b361a361312075ba96b8))).map Grid.toRows)
private def box30300_1_gram36_run32 : Option (Grid 12) := box30300_1_gram36_run32Rows.map Grid.ofRows
private theorem box30300_1_gram36_run32_eq : (box30300_1_gram36_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7b3a5a395ba655364976343925362a652973276a19361a210321063a872a893b7b3a797b592a5316575a431a487a374a37263a04343825362a652a34240a1b361a210321031a4a0434382a342321031a4a08380924382a3613210809631a44382a36190613210319643655362321093b7b3a7319697b571a5b361a36175ba63a893b7b3a7319697b5a265a042a6b1ba61b361a361312075ba96b8)) = box30300_1_gram36_run32 := by decide +kernel

private def box30300_1_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram36_run32.bind (run row30300Orientation.signs 32 0x93b7b3a7b3a5a395ba655364976343925362a652973276a19361a210321063a872a893b7b3a797b592a5316575a431a487a374a37263a04343825362a652a34240a1b361a210321031a4a0434382a342321031a4a08380924382a3613210))).map Grid.toRows)
private def box30300_1_gram36_run64 : Option (Grid 12) := box30300_1_gram36_run64Rows.map Grid.ofRows
private theorem box30300_1_gram36_run64_eq : (box30300_1_gram36_run32.bind (run row30300Orientation.signs 32 0x93b7b3a7b3a5a395ba655364976343925362a652973276a19361a210321063a872a893b7b3a797b592a5316575a431a487a374a37263a04343825362a652a34240a1b361a210321031a4a0434382a342321031a4a08380924382a3613210)) = box30300_1_gram36_run64 := by decide +kernel

private def box30300_1_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram36_run64.bind (run row30300Orientation.signs 15 0x93b7b3a7b3a5a395ba655364976343925362a652973276a19361a2103210))).map Grid.toRows)
private def box30300_1_gram36_run96 : Option (Grid 12) := box30300_1_gram36_run96Rows.map Grid.ofRows
private theorem box30300_1_gram36_run96_eq : (box30300_1_gram36_run64.bind (run row30300Orientation.signs 15 0x93b7b3a7b3a5a395ba655364976343925362a652973276a19361a2103210)) = box30300_1_gram36_run96 := by decide +kernel

private theorem box30300_1_gram36_run : box30300_1_gram32_right.bind (run row30300Orientation.signs 111 0x93b7b3a7b3a5a395ba655364976343925362a652973276a19361a210321063a872a893b7b3a797b592a5316575a431a487a374a37263a04343825362a652a34240a1b361a210321031a4a0434382a342321031a4a08380924382a3613210809631a44382a36190613210319643655362321093b7b3a7319697b571a5b361a36175ba63a893b7b3a7319697b5a265a042a6b1ba61b361a361312075ba96b863a893a797b52165b594b194618498648154a052a6b1ba61a3615021312096b893b8a1958195b4657465a2658265b165216598648564a65496546052a6b1a941) = box30300_1_gram36_run96 :=
  run_from_eq row30300Orientation.signs 32 79 0x93b7b3a7b3a5a395ba655364976343925362a652973276a19361a210321063a872a893b7b3a797b592a5316575a431a487a374a37263a04343825362a652a34240a1b361a210321031a4a0434382a342321031a4a08380924382a3613210809631a44382a36190613210319643655362321093b7b3a7319697b571a5b361a36175ba63a893b7b3a7319697b5a265a042a6b1ba61b361a361312075ba96b863a893a797b52165b594b194618498648154a052a6b1ba61a3615021312096b893b8a1958195b4657465a2658265b165216598648564a65496546052a6b1a941 box30300_1_gram36_run0_eq (run_from_eq row30300Orientation.signs 32 47 0x93b7b3a7b3a5a395ba655364976343925362a652973276a19361a210321063a872a893b7b3a797b592a5316575a431a487a374a37263a04343825362a652a34240a1b361a210321031a4a0434382a342321031a4a08380924382a3613210809631a44382a36190613210319643655362321093b7b3a7319697b571a5b361a36175ba63a893b7b3a7319697b5a265a042a6b1ba61b361a361312075ba96b8 box30300_1_gram36_run32_eq (run_from_eq row30300Orientation.signs 32 15 0x93b7b3a7b3a5a395ba655364976343925362a652973276a19361a210321063a872a893b7b3a797b592a5316575a431a487a374a37263a04343825362a652a34240a1b361a210321031a4a0434382a342321031a4a08380924382a3613210 box30300_1_gram36_run64_eq (box30300_1_gram36_run96_eq)))

def box30300_1_gram36 : Tree 12 := .close 111 0x93b7b3a7b3a5a395ba655364976343925362a652973276a19361a210321063a872a893b7b3a797b592a5316575a431a487a374a37263a04343825362a652a34240a1b361a210321031a4a0434382a342321031a4a08380924382a3613210809631a44382a36190613210319643655362321093b7b3a7319697b571a5b361a36175ba63a893b7b3a7319697b5a265a042a6b1ba61b361a361312075ba96b863a893a797b52165b594b194618498648154a052a6b1ba61a3615021312096b893b8a1958195b4657465a2658265b165216598648564a65496546052a6b1a941
private theorem box30300_1_gram36_checked : box30300_1_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram36_run (by decide +kernel)

def box30300_1_gram32 : Tree 12 := .split 16 0xa195a941a195a941a195a941a195b19490514051a941a195b465a25491545042 5 6 (93584916454295) box30300_1_gram33 box30300_1_gram36
private theorem box30300_1_gram32_checked : box30300_1_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram32_run box30300_1_gram32_left_eq box30300_1_gram32_right_eq box30300_1_gram33_checked box30300_1_gram36_checked

def box30300_1_gram28 : Tree 12 := .split 1 0xb465 4 5 (97738368295837) box30300_1_gram29 box30300_1_gram32
private theorem box30300_1_gram28_checked : box30300_1_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram28_run box30300_1_gram28_left_eq box30300_1_gram28_right_eq box30300_1_gram29_checked box30300_1_gram32_checked

def box30300_1_gram22 : Tree 12 := .split 3 0xa94121949154 5 6 (82312890422201) box30300_1_gram23 box30300_1_gram28
private theorem box30300_1_gram22_checked : box30300_1_gram22.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram22_run box30300_1_gram22_left_eq box30300_1_gram22_right_eq box30300_1_gram23_checked box30300_1_gram28_checked

def box30300_1_gram16 : Tree 12 := .split 1 0xb194 4 5 (85872992000666) box30300_1_gram17 box30300_1_gram22
private theorem box30300_1_gram16_checked : box30300_1_gram16.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram16_run box30300_1_gram16_left_eq box30300_1_gram16_right_eq box30300_1_gram17_checked box30300_1_gram22_checked

def box30300_1_gram6 : Tree 12 := .split 1 0x9154 5 6 (59768838358014) box30300_1_gram7 box30300_1_gram16
private theorem box30300_1_gram6_checked : box30300_1_gram6.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram6_run box30300_1_gram6_left_eq box30300_1_gram6_right_eq box30300_1_gram7_checked box30300_1_gram16_checked

def box30300_1_gram2 : Tree 12 := .split 0 0x0 4 5 (62142239410324) box30300_1_gram3 box30300_1_gram6
theorem box30300_1_gram2_checked : box30300_1_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram2_run box30300_1_gram2_left_eq box30300_1_gram2_right_eq box30300_1_gram3_checked box30300_1_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
