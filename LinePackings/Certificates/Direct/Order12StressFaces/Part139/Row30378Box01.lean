module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30378 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30378_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30378Pattern row30378Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30378_1_start : Option (Grid 12) := box30378_1_startRows.map Grid.ofRows
private theorem box30378_1_start_eq : (some (angleStart row30378Pattern row30378Cuts (204157319045446, 204526754952379))) = box30378_1_start := by decide +kernel

private def box30378_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_start.bind (run row30378Orientation.signs 5 0x326075b9b286b3956082))).map Grid.toRows)
private def box30378_1_gram0_run0 : Option (Grid 12) := box30378_1_gram0_run0Rows.map Grid.ofRows
private theorem box30378_1_gram0_run0_eq : (box30378_1_start.bind (run row30378Orientation.signs 5 0x326075b9b286b3956082)) = box30378_1_gram0_run0 := by decide +kernel

private theorem box30378_1_gram0_run : box30378_1_start.bind (run row30378Orientation.signs 5 0x326075b9b286b3956082) = box30378_1_gram0_run0 :=
  box30378_1_gram0_run0_eq

private def box30378_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram0_run0 0 0 7 8 (115530544146237) false).map Grid.toRows)
private def box30378_1_gram0_left : Option (Grid 12) := box30378_1_gram0_leftRows.map Grid.ofRows
private theorem box30378_1_gram0_left_eq : splitChild? row30378Orientation.signs box30378_1_gram0_run0 0 0 7 8 (115530544146237) false = box30378_1_gram0_left := by decide +kernel

private def box30378_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram0_run0 0 0 7 8 (115530544146237) true).map Grid.toRows)
private def box30378_1_gram0_right : Option (Grid 12) := box30378_1_gram0_rightRows.map Grid.ofRows
private theorem box30378_1_gram0_right_eq : splitChild? row30378Orientation.signs box30378_1_gram0_run0 0 0 7 8 (115530544146237) true = box30378_1_gram0_right := by decide +kernel

private def box30378_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram0_left.bind (run row30378Orientation.signs 12 0x82b5b285b286b2768276b7a97286a95372807260a3877086))).map Grid.toRows)
private def box30378_1_gram1_run0 : Option (Grid 12) := box30378_1_gram1_run0Rows.map Grid.ofRows
private theorem box30378_1_gram1_run0_eq : (box30378_1_gram0_left.bind (run row30378Orientation.signs 12 0x82b5b285b286b2768276b7a97286a95372807260a3877086)) = box30378_1_gram1_run0 := by decide +kernel

private theorem box30378_1_gram1_run : box30378_1_gram0_left.bind (run row30378Orientation.signs 12 0x82b5b285b286b2768276b7a97286a95372807260a3877086) = box30378_1_gram1_run0 :=
  box30378_1_gram1_run0_eq

def box30378_1_gram1 : Tree 12 := .close 12 0x82b5b285b286b2768276b7a97286a95372807260a3877086
private theorem box30378_1_gram1_checked : box30378_1_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box30378_1_gram1_run (by decide +kernel)

private def box30378_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram0_right.bind (run row30378Orientation.signs 1 0xb786))).map Grid.toRows)
private def box30378_1_gram2_run0 : Option (Grid 12) := box30378_1_gram2_run0Rows.map Grid.ofRows
private theorem box30378_1_gram2_run0_eq : (box30378_1_gram0_right.bind (run row30378Orientation.signs 1 0xb786)) = box30378_1_gram2_run0 := by decide +kernel

private theorem box30378_1_gram2_run : box30378_1_gram0_right.bind (run row30378Orientation.signs 1 0xb786) = box30378_1_gram2_run0 :=
  box30378_1_gram2_run0_eq

private def box30378_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram2_run0 0 0 7 11 (75025580695261) false).map Grid.toRows)
private def box30378_1_gram2_left : Option (Grid 12) := box30378_1_gram2_leftRows.map Grid.ofRows
private theorem box30378_1_gram2_left_eq : splitChild? row30378Orientation.signs box30378_1_gram2_run0 0 0 7 11 (75025580695261) false = box30378_1_gram2_left := by decide +kernel

private def box30378_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram2_run0 0 0 7 11 (75025580695261) true).map Grid.toRows)
private def box30378_1_gram2_right : Option (Grid 12) := box30378_1_gram2_rightRows.map Grid.ofRows
private theorem box30378_1_gram2_right_eq : splitChild? row30378Orientation.signs box30378_1_gram2_run0 0 0 7 11 (75025580695261) true = box30378_1_gram2_right := by decide +kernel

private theorem box30378_1_gram3_run : box30378_1_gram2_left.bind (run row30378Orientation.signs 0 0x0) = box30378_1_gram2_left :=
  run_from_zero row30378Orientation.signs 0 box30378_1_gram2_left

private def box30378_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram2_left 0 0 7 8 (160028649549308) false).map Grid.toRows)
private def box30378_1_gram3_left : Option (Grid 12) := box30378_1_gram3_leftRows.map Grid.ofRows
private theorem box30378_1_gram3_left_eq : splitChild? row30378Orientation.signs box30378_1_gram2_left 0 0 7 8 (160028649549308) false = box30378_1_gram3_left := by decide +kernel

private def box30378_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram2_left 0 0 7 8 (160028649549308) true).map Grid.toRows)
private def box30378_1_gram3_right : Option (Grid 12) := box30378_1_gram3_rightRows.map Grid.ofRows
private theorem box30378_1_gram3_right_eq : splitChild? row30378Orientation.signs box30378_1_gram2_left 0 0 7 8 (160028649549308) true = box30378_1_gram3_right := by decide +kernel

private def box30378_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram3_left.bind (run row30378Orientation.signs 2 0xa3877083))).map Grid.toRows)
private def box30378_1_gram4_run0 : Option (Grid 12) := box30378_1_gram4_run0Rows.map Grid.ofRows
private theorem box30378_1_gram4_run0_eq : (box30378_1_gram3_left.bind (run row30378Orientation.signs 2 0xa3877083)) = box30378_1_gram4_run0 := by decide +kernel

private theorem box30378_1_gram4_run : box30378_1_gram3_left.bind (run row30378Orientation.signs 2 0xa3877083) = box30378_1_gram4_run0 :=
  box30378_1_gram4_run0_eq

private def box30378_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram4_run0 0 0 7 11 (44853157462450) false).map Grid.toRows)
private def box30378_1_gram4_left : Option (Grid 12) := box30378_1_gram4_leftRows.map Grid.ofRows
private theorem box30378_1_gram4_left_eq : splitChild? row30378Orientation.signs box30378_1_gram4_run0 0 0 7 11 (44853157462450) false = box30378_1_gram4_left := by decide +kernel

private def box30378_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram4_run0 0 0 7 11 (44853157462450) true).map Grid.toRows)
private def box30378_1_gram4_right : Option (Grid 12) := box30378_1_gram4_rightRows.map Grid.ofRows
private theorem box30378_1_gram4_right_eq : splitChild? row30378Orientation.signs box30378_1_gram4_run0 0 0 7 11 (44853157462450) true = box30378_1_gram4_right := by decide +kernel

private def box30378_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram4_left.bind (run row30378Orientation.signs 2 0x96b775b6))).map Grid.toRows)
private def box30378_1_gram5_run0 : Option (Grid 12) := box30378_1_gram5_run0Rows.map Grid.ofRows
private theorem box30378_1_gram5_run0_eq : (box30378_1_gram4_left.bind (run row30378Orientation.signs 2 0x96b775b6)) = box30378_1_gram5_run0 := by decide +kernel

private theorem box30378_1_gram5_run : box30378_1_gram4_left.bind (run row30378Orientation.signs 2 0x96b775b6) = box30378_1_gram5_run0 :=
  box30378_1_gram5_run0_eq

private def box30378_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram5_run0 0 0 7 8 (137779596847772) false).map Grid.toRows)
private def box30378_1_gram5_left : Option (Grid 12) := box30378_1_gram5_leftRows.map Grid.ofRows
private theorem box30378_1_gram5_left_eq : splitChild? row30378Orientation.signs box30378_1_gram5_run0 0 0 7 8 (137779596847772) false = box30378_1_gram5_left := by decide +kernel

private def box30378_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram5_run0 0 0 7 8 (137779596847772) true).map Grid.toRows)
private def box30378_1_gram5_right : Option (Grid 12) := box30378_1_gram5_rightRows.map Grid.ofRows
private theorem box30378_1_gram5_right_eq : splitChild? row30378Orientation.signs box30378_1_gram5_run0 0 0 7 8 (137779596847772) true = box30378_1_gram5_right := by decide +kernel

private def box30378_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram5_left.bind (run row30378Orientation.signs 25 0xb27672b5b2809286b07670534051b0935093706398539680923053b895b765b763b7b3879086a07375b8759898b7b3a7a387))).map Grid.toRows)
private def box30378_1_gram6_run0 : Option (Grid 12) := box30378_1_gram6_run0Rows.map Grid.ofRows
private theorem box30378_1_gram6_run0_eq : (box30378_1_gram5_left.bind (run row30378Orientation.signs 25 0xb27672b5b2809286b07670534051b0935093706398539680923053b895b765b763b7b3879086a07375b8759898b7b3a7a387)) = box30378_1_gram6_run0 := by decide +kernel

private theorem box30378_1_gram6_run : box30378_1_gram5_left.bind (run row30378Orientation.signs 25 0xb27672b5b2809286b07670534051b0935093706398539680923053b895b765b763b7b3879086a07375b8759898b7b3a7a387) = box30378_1_gram6_run0 :=
  box30378_1_gram6_run0_eq

private def box30378_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram6_run0 0 0 7 11 (29766945846045) false).map Grid.toRows)
private def box30378_1_gram6_left : Option (Grid 12) := box30378_1_gram6_leftRows.map Grid.ofRows
private theorem box30378_1_gram6_left_eq : splitChild? row30378Orientation.signs box30378_1_gram6_run0 0 0 7 11 (29766945846045) false = box30378_1_gram6_left := by decide +kernel

private def box30378_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram6_run0 0 0 7 11 (29766945846045) true).map Grid.toRows)
private def box30378_1_gram6_right : Option (Grid 12) := box30378_1_gram6_rightRows.map Grid.ofRows
private theorem box30378_1_gram6_right_eq : splitChild? row30378Orientation.signs box30378_1_gram6_run0 0 0 7 11 (29766945846045) true = box30378_1_gram6_right := by decide +kernel

private def box30378_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram6_left.bind (run row30378Orientation.signs 32 0x104242b140b1402121b02130421042ba21ba40bab4a9a9b7a2b740b7b297ba87b276b07687b57295429532959275b0939783a073a063759297526052928074bab4a975b87098a9b798b7a6b795b765b763b7b3a7ba87b38775b672b5))).map Grid.toRows)
private def box30378_1_gram7_run0 : Option (Grid 12) := box30378_1_gram7_run0Rows.map Grid.ofRows
private theorem box30378_1_gram7_run0_eq : (box30378_1_gram6_left.bind (run row30378Orientation.signs 32 0x104242b140b1402121b02130421042ba21ba40bab4a9a9b7a2b740b7b297ba87b276b07687b57295429532959275b0939783a073a063759297526052928074bab4a975b87098a9b798b7a6b795b765b763b7b3a7ba87b38775b672b5)) = box30378_1_gram7_run0 := by decide +kernel

private def box30378_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram7_run0.bind (run row30378Orientation.signs 14 0x104242b140b1402121b02130421042ba21ba40bab4a9a9b7a2b740b7))).map Grid.toRows)
private def box30378_1_gram7_run32 : Option (Grid 12) := box30378_1_gram7_run32Rows.map Grid.ofRows
private theorem box30378_1_gram7_run32_eq : (box30378_1_gram7_run0.bind (run row30378Orientation.signs 14 0x104242b140b1402121b02130421042ba21ba40bab4a9a9b7a2b740b7)) = box30378_1_gram7_run32 := by decide +kernel

private theorem box30378_1_gram7_run : box30378_1_gram6_left.bind (run row30378Orientation.signs 46 0x104242b140b1402121b02130421042ba21ba40bab4a9a9b7a2b740b7b297ba87b276b07687b57295429532959275b0939783a073a063759297526052928074bab4a975b87098a9b798b7a6b795b765b763b7b3a7ba87b38775b672b5) = box30378_1_gram7_run32 :=
  run_from_eq row30378Orientation.signs 32 14 0x104242b140b1402121b02130421042ba21ba40bab4a9a9b7a2b740b7b297ba87b276b07687b57295429532959275b0939783a073a063759297526052928074bab4a975b87098a9b798b7a6b795b765b763b7b3a7ba87b38775b672b5 box30378_1_gram7_run0_eq (box30378_1_gram7_run32_eq)

def box30378_1_gram7 : Tree 12 := .close 46 0x104242b140b1402121b02130421042ba21ba40bab4a9a9b7a2b740b7b297ba87b276b07687b57295429532959275b0939783a073a063759297526052928074bab4a975b87098a9b798b7a6b795b765b763b7b3a7ba87b38775b672b5
private theorem box30378_1_gram7_checked : box30378_1_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box30378_1_gram7_run (by decide +kernel)

private def box30378_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram6_right.bind (run row30378Orientation.signs 26 0x706550937053659275625062928098609230652065b975b853b832b850b8609898b796b795b7b3a7b38797b675b672b6b276b076))).map Grid.toRows)
private def box30378_1_gram8_run0 : Option (Grid 12) := box30378_1_gram8_run0Rows.map Grid.ofRows
private theorem box30378_1_gram8_run0_eq : (box30378_1_gram6_right.bind (run row30378Orientation.signs 26 0x706550937053659275625062928098609230652065b975b853b832b850b8609898b796b795b7b3a7b38797b675b672b6b276b076)) = box30378_1_gram8_run0 := by decide +kernel

private theorem box30378_1_gram8_run : box30378_1_gram6_right.bind (run row30378Orientation.signs 26 0x706550937053659275625062928098609230652065b975b853b832b850b8609898b796b795b7b3a7b38797b675b672b6b276b076) = box30378_1_gram8_run0 :=
  box30378_1_gram8_run0_eq

def box30378_1_gram8 : Tree 12 := .close 26 0x706550937053659275625062928098609230652065b975b853b832b850b8609898b796b795b7b3a7b38797b675b672b6b276b076
private theorem box30378_1_gram8_checked : box30378_1_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box30378_1_gram8_run (by decide +kernel)

def box30378_1_gram6 : Tree 12 := .split 25 0xb27672b5b2809286b07670534051b0935093706398539680923053b895b765b763b7b3879086a07375b8759898b7b3a7a387 7 11 (29766945846045) box30378_1_gram7 box30378_1_gram8
private theorem box30378_1_gram6_checked : box30378_1_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box30378_1_gram6_run box30378_1_gram6_left_eq box30378_1_gram6_right_eq box30378_1_gram7_checked box30378_1_gram8_checked

private def box30378_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram5_right.bind (run row30378Orientation.signs 6 0x98a790869783a07398b7a387))).map Grid.toRows)
private def box30378_1_gram9_run0 : Option (Grid 12) := box30378_1_gram9_run0Rows.map Grid.ofRows
private theorem box30378_1_gram9_run0_eq : (box30378_1_gram5_right.bind (run row30378Orientation.signs 6 0x98a790869783a07398b7a387)) = box30378_1_gram9_run0 := by decide +kernel

private theorem box30378_1_gram9_run : box30378_1_gram5_right.bind (run row30378Orientation.signs 6 0x98a790869783a07398b7a387) = box30378_1_gram9_run0 :=
  box30378_1_gram9_run0_eq

private def box30378_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram9_run0 0 0 7 11 (29766945846045) false).map Grid.toRows)
private def box30378_1_gram9_left : Option (Grid 12) := box30378_1_gram9_leftRows.map Grid.ofRows
private theorem box30378_1_gram9_left_eq : splitChild? row30378Orientation.signs box30378_1_gram9_run0 0 0 7 11 (29766945846045) false = box30378_1_gram9_left := by decide +kernel

private def box30378_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram9_run0 0 0 7 11 (29766945846045) true).map Grid.toRows)
private def box30378_1_gram9_right : Option (Grid 12) := box30378_1_gram9_rightRows.map Grid.ofRows
private theorem box30378_1_gram9_right_eq : splitChild? row30378Orientation.signs box30378_1_gram9_run0 0 0 7 11 (29766945846045) true = box30378_1_gram9_right := by decide +kernel

private def box30378_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram9_left.bind (run row30378Orientation.signs 32 0xa0636082a3b1a0b1637171b061b086a0ba80a680312071ba61a9a1b791b761b721b7b17591a4a194978380737063915371537592b0826082a0b17051a1b071b09680928098602150312071ba21ba50b8a9b798b795b7a2b7a1b7b29792869086b27682b572953295a094a0637063975371537592b0826082405171b09680928071306130312021ba95b7a2b7b2979086b276a27672953295b09380935093706375929280923053b895b763b763a7b387928690869276b07672b575b875987098a9b798b7a6b796b7b3a7))).map Grid.toRows)
private def box30378_1_gram10_run0 : Option (Grid 12) := box30378_1_gram10_run0Rows.map Grid.ofRows
private theorem box30378_1_gram10_run0_eq : (box30378_1_gram9_left.bind (run row30378Orientation.signs 32 0xa0636082a3b1a0b1637171b061b086a0ba80a680312071ba61a9a1b791b761b721b7b17591a4a194978380737063915371537592b0826082a0b17051a1b071b09680928098602150312071ba21ba50b8a9b798b795b7a2b7a1b7b29792869086b27682b572953295a094a0637063975371537592b0826082405171b09680928071306130312021ba95b7a2b7b2979086b276a27672953295b09380935093706375929280923053b895b763b763a7b387928690869276b07672b575b875987098a9b798b7a6b796b7b3a7)) = box30378_1_gram10_run0 := by decide +kernel

private def box30378_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram10_run0.bind (run row30378Orientation.signs 32 0xa0636082a3b1a0b1637171b061b086a0ba80a680312071ba61a9a1b791b761b721b7b17591a4a194978380737063915371537592b0826082a0b17051a1b071b09680928098602150312071ba21ba50b8a9b798b795b7a2b7a1b7b29792869086b27682b572953295a094a0637063975371537592b0826082405171b09680928071306130312021ba95b7))).map Grid.toRows)
private def box30378_1_gram10_run32 : Option (Grid 12) := box30378_1_gram10_run32Rows.map Grid.ofRows
private theorem box30378_1_gram10_run32_eq : (box30378_1_gram10_run0.bind (run row30378Orientation.signs 32 0xa0636082a3b1a0b1637171b061b086a0ba80a680312071ba61a9a1b791b761b721b7b17591a4a194978380737063915371537592b0826082a0b17051a1b071b09680928098602150312071ba21ba50b8a9b798b795b7a2b7a1b7b29792869086b27682b572953295a094a0637063975371537592b0826082405171b09680928071306130312021ba95b7)) = box30378_1_gram10_run32 := by decide +kernel

private def box30378_1_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram10_run32.bind (run row30378Orientation.signs 32 0xa0636082a3b1a0b1637171b061b086a0ba80a680312071ba61a9a1b791b761b721b7b17591a4a194978380737063915371537592b0826082a0b17051a1b071b096809280986021503120))).map Grid.toRows)
private def box30378_1_gram10_run64 : Option (Grid 12) := box30378_1_gram10_run64Rows.map Grid.ofRows
private theorem box30378_1_gram10_run64_eq : (box30378_1_gram10_run32.bind (run row30378Orientation.signs 32 0xa0636082a3b1a0b1637171b061b086a0ba80a680312071ba61a9a1b791b761b721b7b17591a4a194978380737063915371537592b0826082a0b17051a1b071b096809280986021503120)) = box30378_1_gram10_run64 := by decide +kernel

private def box30378_1_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram10_run64.bind (run row30378Orientation.signs 5 0xa0636082a3b1a0b16371))).map Grid.toRows)
private def box30378_1_gram10_run96 : Option (Grid 12) := box30378_1_gram10_run96Rows.map Grid.ofRows
private theorem box30378_1_gram10_run96_eq : (box30378_1_gram10_run64.bind (run row30378Orientation.signs 5 0xa0636082a3b1a0b16371)) = box30378_1_gram10_run96 := by decide +kernel

private theorem box30378_1_gram10_run : box30378_1_gram9_left.bind (run row30378Orientation.signs 101 0xa0636082a3b1a0b1637171b061b086a0ba80a680312071ba61a9a1b791b761b721b7b17591a4a194978380737063915371537592b0826082a0b17051a1b071b09680928098602150312071ba21ba50b8a9b798b795b7a2b7a1b7b29792869086b27682b572953295a094a0637063975371537592b0826082405171b09680928071306130312021ba95b7a2b7b2979086b276a27672953295b09380935093706375929280923053b895b763b763a7b387928690869276b07672b575b875987098a9b798b7a6b796b7b3a7) = box30378_1_gram10_run96 :=
  run_from_eq row30378Orientation.signs 32 69 0xa0636082a3b1a0b1637171b061b086a0ba80a680312071ba61a9a1b791b761b721b7b17591a4a194978380737063915371537592b0826082a0b17051a1b071b09680928098602150312071ba21ba50b8a9b798b795b7a2b7a1b7b29792869086b27682b572953295a094a0637063975371537592b0826082405171b09680928071306130312021ba95b7a2b7b2979086b276a27672953295b09380935093706375929280923053b895b763b763a7b387928690869276b07672b575b875987098a9b798b7a6b796b7b3a7 box30378_1_gram10_run0_eq (run_from_eq row30378Orientation.signs 32 37 0xa0636082a3b1a0b1637171b061b086a0ba80a680312071ba61a9a1b791b761b721b7b17591a4a194978380737063915371537592b0826082a0b17051a1b071b09680928098602150312071ba21ba50b8a9b798b795b7a2b7a1b7b29792869086b27682b572953295a094a0637063975371537592b0826082405171b09680928071306130312021ba95b7 box30378_1_gram10_run32_eq (run_from_eq row30378Orientation.signs 32 5 0xa0636082a3b1a0b1637171b061b086a0ba80a680312071ba61a9a1b791b761b721b7b17591a4a194978380737063915371537592b0826082a0b17051a1b071b096809280986021503120 box30378_1_gram10_run64_eq (box30378_1_gram10_run96_eq)))

def box30378_1_gram10 : Tree 12 := .close 101 0xa0636082a3b1a0b1637171b061b086a0ba80a680312071ba61a9a1b791b761b721b7b17591a4a194978380737063915371537592b0826082a0b17051a1b071b09680928098602150312071ba21ba50b8a9b798b795b7a2b7a1b7b29792869086b27682b572953295a094a0637063975371537592b0826082405171b09680928071306130312021ba95b7a2b7b2979086b276a27672953295b09380935093706375929280923053b895b763b763a7b387928690869276b07672b575b875987098a9b798b7a6b796b7b3a7
private theorem box30378_1_gram10_checked : box30378_1_gram10.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box30378_1_gram10_run (by decide +kernel)

private def box30378_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram9_right.bind (run row30378Orientation.signs 32 0x6097709697837083605250b896b798a76597b09770a6b07680939783a0b1986075a896b798a7a597b09775b670a6a096a0869086b093978365b9a9b798b7a6b796b7b3a7b076))).map Grid.toRows)
private def box30378_1_gram11_run0 : Option (Grid 12) := box30378_1_gram11_run0Rows.map Grid.ofRows
private theorem box30378_1_gram11_run0_eq : (box30378_1_gram9_right.bind (run row30378Orientation.signs 32 0x6097709697837083605250b896b798a76597b09770a6b07680939783a0b1986075a896b798a7a597b09775b670a6a096a0869086b093978365b9a9b798b7a6b796b7b3a7b076)) = box30378_1_gram11_run0 := by decide +kernel

private def box30378_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram11_run0.bind (run row30378Orientation.signs 3 0x609770969783))).map Grid.toRows)
private def box30378_1_gram11_run32 : Option (Grid 12) := box30378_1_gram11_run32Rows.map Grid.ofRows
private theorem box30378_1_gram11_run32_eq : (box30378_1_gram11_run0.bind (run row30378Orientation.signs 3 0x609770969783)) = box30378_1_gram11_run32 := by decide +kernel

private theorem box30378_1_gram11_run : box30378_1_gram9_right.bind (run row30378Orientation.signs 35 0x6097709697837083605250b896b798a76597b09770a6b07680939783a0b1986075a896b798a7a597b09775b670a6a096a0869086b093978365b9a9b798b7a6b796b7b3a7b076) = box30378_1_gram11_run32 :=
  run_from_eq row30378Orientation.signs 32 3 0x6097709697837083605250b896b798a76597b09770a6b07680939783a0b1986075a896b798a7a597b09775b670a6a096a0869086b093978365b9a9b798b7a6b796b7b3a7b076 box30378_1_gram11_run0_eq (box30378_1_gram11_run32_eq)

def box30378_1_gram11 : Tree 12 := .close 35 0x6097709697837083605250b896b798a76597b09770a6b07680939783a0b1986075a896b798a7a597b09775b670a6a096a0869086b093978365b9a9b798b7a6b796b7b3a7b076
private theorem box30378_1_gram11_checked : box30378_1_gram11.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box30378_1_gram11_run (by decide +kernel)

def box30378_1_gram9 : Tree 12 := .split 6 0x98a790869783a07398b7a387 7 11 (29766945846045) box30378_1_gram10 box30378_1_gram11
private theorem box30378_1_gram9_checked : box30378_1_gram9.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box30378_1_gram9_run box30378_1_gram9_left_eq box30378_1_gram9_right_eq box30378_1_gram10_checked box30378_1_gram11_checked

def box30378_1_gram5 : Tree 12 := .split 2 0x96b775b6 7 8 (137779596847772) box30378_1_gram6 box30378_1_gram9
private theorem box30378_1_gram5_checked : box30378_1_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box30378_1_gram5_run box30378_1_gram5_left_eq box30378_1_gram5_right_eq box30378_1_gram6_checked box30378_1_gram9_checked

private def box30378_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram4_right.bind (run row30378Orientation.signs 19 0x70b990b8b097b076b0939783986070baa096a0869086b076a0737062a9b7a6b796b7b3a772b6))).map Grid.toRows)
private def box30378_1_gram12_run0 : Option (Grid 12) := box30378_1_gram12_run0Rows.map Grid.ofRows
private theorem box30378_1_gram12_run0_eq : (box30378_1_gram4_right.bind (run row30378Orientation.signs 19 0x70b990b8b097b076b0939783986070baa096a0869086b076a0737062a9b7a6b796b7b3a772b6)) = box30378_1_gram12_run0 := by decide +kernel

private theorem box30378_1_gram12_run : box30378_1_gram4_right.bind (run row30378Orientation.signs 19 0x70b990b8b097b076b0939783986070baa096a0869086b076a0737062a9b7a6b796b7b3a772b6) = box30378_1_gram12_run0 :=
  box30378_1_gram12_run0_eq

def box30378_1_gram12 : Tree 12 := .close 19 0x70b990b8b097b076b0939783986070baa096a0869086b076a0737062a9b7a6b796b7b3a772b6
private theorem box30378_1_gram12_checked : box30378_1_gram12.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box30378_1_gram12_run (by decide +kernel)

def box30378_1_gram4 : Tree 12 := .split 2 0xa3877083 7 11 (44853157462450) box30378_1_gram5 box30378_1_gram12
private theorem box30378_1_gram4_checked : box30378_1_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box30378_1_gram4_run box30378_1_gram4_left_eq box30378_1_gram4_right_eq box30378_1_gram5_checked box30378_1_gram12_checked

private def box30378_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram3_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
private def box30378_1_gram13_run0 : Option (Grid 12) := box30378_1_gram13_run0Rows.map Grid.ofRows
private theorem box30378_1_gram13_run0_eq : (box30378_1_gram3_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_1_gram13_run0 := by decide +kernel

private theorem box30378_1_gram13_run : box30378_1_gram3_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_1_gram13_run0 :=
  box30378_1_gram13_run0_eq

private def box30378_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram13_run0 0 0 7 11 (44853157462450) false).map Grid.toRows)
private def box30378_1_gram13_left : Option (Grid 12) := box30378_1_gram13_leftRows.map Grid.ofRows
private theorem box30378_1_gram13_left_eq : splitChild? row30378Orientation.signs box30378_1_gram13_run0 0 0 7 11 (44853157462450) false = box30378_1_gram13_left := by decide +kernel

private def box30378_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram13_run0 0 0 7 11 (44853157462450) true).map Grid.toRows)
private def box30378_1_gram13_right : Option (Grid 12) := box30378_1_gram13_rightRows.map Grid.ofRows
private theorem box30378_1_gram13_right_eq : splitChild? row30378Orientation.signs box30378_1_gram13_run0 0 0 7 11 (44853157462450) true = box30378_1_gram13_right := by decide +kernel

private def box30378_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram13_left.bind (run row30378Orientation.signs 1 0xa9b7))).map Grid.toRows)
private def box30378_1_gram14_run0 : Option (Grid 12) := box30378_1_gram14_run0Rows.map Grid.ofRows
private theorem box30378_1_gram14_run0_eq : (box30378_1_gram13_left.bind (run row30378Orientation.signs 1 0xa9b7)) = box30378_1_gram14_run0 := by decide +kernel

private theorem box30378_1_gram14_run : box30378_1_gram13_left.bind (run row30378Orientation.signs 1 0xa9b7) = box30378_1_gram14_run0 :=
  box30378_1_gram14_run0_eq

private def box30378_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram14_run0 0 0 7 8 (182277702250843) false).map Grid.toRows)
private def box30378_1_gram14_left : Option (Grid 12) := box30378_1_gram14_leftRows.map Grid.ofRows
private theorem box30378_1_gram14_left_eq : splitChild? row30378Orientation.signs box30378_1_gram14_run0 0 0 7 8 (182277702250843) false = box30378_1_gram14_left := by decide +kernel

private def box30378_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram14_run0 0 0 7 8 (182277702250843) true).map Grid.toRows)
private def box30378_1_gram14_right : Option (Grid 12) := box30378_1_gram14_rightRows.map Grid.ofRows
private theorem box30378_1_gram14_right_eq : splitChild? row30378Orientation.signs box30378_1_gram14_run0 0 0 7 8 (182277702250843) true = box30378_1_gram14_right := by decide +kernel

private def box30378_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram14_left.bind (run row30378Orientation.signs 11 0x75a8a59775a8a5979086a08375b8b3a896b7a3879783))).map Grid.toRows)
private def box30378_1_gram15_run0 : Option (Grid 12) := box30378_1_gram15_run0Rows.map Grid.ofRows
private theorem box30378_1_gram15_run0_eq : (box30378_1_gram14_left.bind (run row30378Orientation.signs 11 0x75a8a59775a8a5979086a08375b8b3a896b7a3879783)) = box30378_1_gram15_run0 := by decide +kernel

private theorem box30378_1_gram15_run : box30378_1_gram14_left.bind (run row30378Orientation.signs 11 0x75a8a59775a8a5979086a08375b8b3a896b7a3879783) = box30378_1_gram15_run0 :=
  box30378_1_gram15_run0_eq

private def box30378_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram15_run0 0 0 7 11 (29766945846045) false).map Grid.toRows)
private def box30378_1_gram15_left : Option (Grid 12) := box30378_1_gram15_leftRows.map Grid.ofRows
private theorem box30378_1_gram15_left_eq : splitChild? row30378Orientation.signs box30378_1_gram15_run0 0 0 7 11 (29766945846045) false = box30378_1_gram15_left := by decide +kernel

private def box30378_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram15_run0 0 0 7 11 (29766945846045) true).map Grid.toRows)
private def box30378_1_gram15_right : Option (Grid 12) := box30378_1_gram15_rightRows.map Grid.ofRows
private theorem box30378_1_gram15_right_eq : splitChild? row30378Orientation.signs box30378_1_gram15_run0 0 0 7 11 (29766945846045) true = box30378_1_gram15_right := by decide +kernel

private def box30378_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram15_left.bind (run row30378Orientation.signs 10 0x312095b721533260a5b763a775a8a6b7a5b763b7))).map Grid.toRows)
private def box30378_1_gram16_run0 : Option (Grid 12) := box30378_1_gram16_run0Rows.map Grid.ofRows
private theorem box30378_1_gram16_run0_eq : (box30378_1_gram15_left.bind (run row30378Orientation.signs 10 0x312095b721533260a5b763a775a8a6b7a5b763b7)) = box30378_1_gram16_run0 := by decide +kernel

private theorem box30378_1_gram16_run : box30378_1_gram15_left.bind (run row30378Orientation.signs 10 0x312095b721533260a5b763a775a8a6b7a5b763b7) = box30378_1_gram16_run0 :=
  box30378_1_gram16_run0_eq

private def box30378_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram16_run0 0 0 7 8 (171153175900075) false).map Grid.toRows)
private def box30378_1_gram16_left : Option (Grid 12) := box30378_1_gram16_leftRows.map Grid.ofRows
private theorem box30378_1_gram16_left_eq : splitChild? row30378Orientation.signs box30378_1_gram16_run0 0 0 7 8 (171153175900075) false = box30378_1_gram16_left := by decide +kernel

private def box30378_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_1_gram16_run0 0 0 7 8 (171153175900075) true).map Grid.toRows)
private def box30378_1_gram16_right : Option (Grid 12) := box30378_1_gram16_rightRows.map Grid.ofRows
private theorem box30378_1_gram16_right_eq : splitChild? row30378Orientation.signs box30378_1_gram16_run0 0 0 7 8 (171153175900075) true = box30378_1_gram16_right := by decide +kernel

private def box30378_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram16_left.bind (run row30378Orientation.signs 32 0x60a3608263b1a0b18671a051a1b081b071b081606130312071ba31baa1b77186b076a19480937083a063706371536153215360823260613031baa9b791b798b5a194a0948093978371536082405131baa9b795b7a1b791b76597908698b5a194809350939783a9b795b791b798a77186b09397837153613053b875a8a9b796b798a7b3a763a7a3879783))).map Grid.toRows)
private def box30378_1_gram17_run0 : Option (Grid 12) := box30378_1_gram17_run0Rows.map Grid.ofRows
private theorem box30378_1_gram17_run0_eq : (box30378_1_gram16_left.bind (run row30378Orientation.signs 32 0x60a3608263b1a0b18671a051a1b081b071b081606130312071ba31baa1b77186b076a19480937083a063706371536153215360823260613031baa9b791b798b5a194a0948093978371536082405131baa9b795b7a1b791b76597908698b5a194809350939783a9b795b791b798a77186b09397837153613053b875a8a9b796b798a7b3a763a7a3879783)) = box30378_1_gram17_run0 := by decide +kernel

private def box30378_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram17_run0.bind (run row30378Orientation.signs 32 0x60a3608263b1a0b18671a051a1b081b071b081606130312071ba31baa1b77186b076a19480937083a063706371536153215360823260613031baa9b791b798b5a194a094809397837153))).map Grid.toRows)
private def box30378_1_gram17_run32 : Option (Grid 12) := box30378_1_gram17_run32Rows.map Grid.ofRows
private theorem box30378_1_gram17_run32_eq : (box30378_1_gram17_run0.bind (run row30378Orientation.signs 32 0x60a3608263b1a0b18671a051a1b081b071b081606130312071ba31baa1b77186b076a19480937083a063706371536153215360823260613031baa9b791b798b5a194a094809397837153)) = box30378_1_gram17_run32 := by decide +kernel

private def box30378_1_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram17_run32.bind (run row30378Orientation.signs 5 0x60a3608263b1a0b18671))).map Grid.toRows)
private def box30378_1_gram17_run64 : Option (Grid 12) := box30378_1_gram17_run64Rows.map Grid.ofRows
private theorem box30378_1_gram17_run64_eq : (box30378_1_gram17_run32.bind (run row30378Orientation.signs 5 0x60a3608263b1a0b18671)) = box30378_1_gram17_run64 := by decide +kernel

private theorem box30378_1_gram17_run : box30378_1_gram16_left.bind (run row30378Orientation.signs 69 0x60a3608263b1a0b18671a051a1b081b071b081606130312071ba31baa1b77186b076a19480937083a063706371536153215360823260613031baa9b791b798b5a194a0948093978371536082405131baa9b795b7a1b791b76597908698b5a194809350939783a9b795b791b798a77186b09397837153613053b875a8a9b796b798a7b3a763a7a3879783) = box30378_1_gram17_run64 :=
  run_from_eq row30378Orientation.signs 32 37 0x60a3608263b1a0b18671a051a1b081b071b081606130312071ba31baa1b77186b076a19480937083a063706371536153215360823260613031baa9b791b798b5a194a0948093978371536082405131baa9b795b7a1b791b76597908698b5a194809350939783a9b795b791b798a77186b09397837153613053b875a8a9b796b798a7b3a763a7a3879783 box30378_1_gram17_run0_eq (run_from_eq row30378Orientation.signs 32 5 0x60a3608263b1a0b18671a051a1b081b071b081606130312071ba31baa1b77186b076a19480937083a063706371536153215360823260613031baa9b791b798b5a194a094809397837153 box30378_1_gram17_run32_eq (box30378_1_gram17_run64_eq))

def box30378_1_gram17 : Tree 12 := .close 69 0x60a3608263b1a0b18671a051a1b081b071b081606130312071ba31baa1b77186b076a19480937083a063706371536153215360823260613031baa9b791b798b5a194a0948093978371536082405131baa9b795b7a1b791b76597908698b5a194809350939783a9b795b791b798a77186b09397837153613053b875a8a9b796b798a7b3a763a7a3879783
private theorem box30378_1_gram17_checked : box30378_1_gram17.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box30378_1_gram17_run (by decide +kernel)

private def box30378_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram16_right.bind (run row30378Orientation.signs 31 0x719591a49753a1b071b071baa9b795b7a1b77186a0867086b076b093809370939873a063975371536082613031ba75b853b875a8b3a886b763a7b387a387))).map Grid.toRows)
private def box30378_1_gram18_run0 : Option (Grid 12) := box30378_1_gram18_run0Rows.map Grid.ofRows
private theorem box30378_1_gram18_run0_eq : (box30378_1_gram16_right.bind (run row30378Orientation.signs 31 0x719591a49753a1b071b071baa9b795b7a1b77186a0867086b076b093809370939873a063975371536082613031ba75b853b875a8b3a886b763a7b387a387)) = box30378_1_gram18_run0 := by decide +kernel

private theorem box30378_1_gram18_run : box30378_1_gram16_right.bind (run row30378Orientation.signs 31 0x719591a49753a1b071b071baa9b795b7a1b77186a0867086b076b093809370939873a063975371536082613031ba75b853b875a8b3a886b763a7b387a387) = box30378_1_gram18_run0 :=
  box30378_1_gram18_run0_eq

def box30378_1_gram18 : Tree 12 := .close 31 0x719591a49753a1b071b071baa9b795b7a1b77186a0867086b076b093809370939873a063975371536082613031ba75b853b875a8b3a886b763a7b387a387
private theorem box30378_1_gram18_checked : box30378_1_gram18.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box30378_1_gram18_run (by decide +kernel)

def box30378_1_gram16 : Tree 12 := .split 10 0x312095b721533260a5b763a775a8a6b7a5b763b7 7 8 (171153175900075) box30378_1_gram17 box30378_1_gram18
private theorem box30378_1_gram16_checked : box30378_1_gram16.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box30378_1_gram16_run box30378_1_gram16_left_eq box30378_1_gram16_right_eq box30378_1_gram17_checked box30378_1_gram18_checked

private def box30378_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram15_right.bind (run row30378Orientation.signs 31 0xba10a1b7b097a196a094715371b061b071306130312070bab0762153a0b1326063a7b09770a6a096a0869086b076b093975375b875a8a9b7a6b796b7a5b7))).map Grid.toRows)
private def box30378_1_gram19_run0 : Option (Grid 12) := box30378_1_gram19_run0Rows.map Grid.ofRows
private theorem box30378_1_gram19_run0_eq : (box30378_1_gram15_right.bind (run row30378Orientation.signs 31 0xba10a1b7b097a196a094715371b061b071306130312070bab0762153a0b1326063a7b09770a6a096a0869086b076b093975375b875a8a9b7a6b796b7a5b7)) = box30378_1_gram19_run0 := by decide +kernel

private theorem box30378_1_gram19_run : box30378_1_gram15_right.bind (run row30378Orientation.signs 31 0xba10a1b7b097a196a094715371b061b071306130312070bab0762153a0b1326063a7b09770a6a096a0869086b076b093975375b875a8a9b7a6b796b7a5b7) = box30378_1_gram19_run0 :=
  box30378_1_gram19_run0_eq

def box30378_1_gram19 : Tree 12 := .close 31 0xba10a1b7b097a196a094715371b061b071306130312070bab0762153a0b1326063a7b09770a6a096a0869086b076b093975375b875a8a9b7a6b796b7a5b7
private theorem box30378_1_gram19_checked : box30378_1_gram19.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box30378_1_gram19_run (by decide +kernel)

def box30378_1_gram15 : Tree 12 := .split 11 0x75a8a59775a8a5979086a08375b8b3a896b7a3879783 7 11 (29766945846045) box30378_1_gram16 box30378_1_gram19
private theorem box30378_1_gram15_checked : box30378_1_gram15.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box30378_1_gram15_run box30378_1_gram15_left_eq box30378_1_gram15_right_eq box30378_1_gram16_checked box30378_1_gram19_checked

private def box30378_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram14_right.bind (run row30378Orientation.signs 1 0xa7b8))).map Grid.toRows)
private def box30378_1_gram20_run0 : Option (Grid 12) := box30378_1_gram20_run0Rows.map Grid.ofRows
private theorem box30378_1_gram20_run0_eq : (box30378_1_gram14_right.bind (run row30378Orientation.signs 1 0xa7b8)) = box30378_1_gram20_run0 := by decide +kernel

private theorem box30378_1_gram20_run : box30378_1_gram14_right.bind (run row30378Orientation.signs 1 0xa7b8) = box30378_1_gram20_run0 :=
  box30378_1_gram20_run0_eq

def box30378_1_gram20 : Tree 12 := .close 1 0xa7b8
private theorem box30378_1_gram20_checked : box30378_1_gram20.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box30378_1_gram20_run (by decide +kernel)

def box30378_1_gram14 : Tree 12 := .split 1 0xa9b7 7 8 (182277702250843) box30378_1_gram15 box30378_1_gram20
private theorem box30378_1_gram14_checked : box30378_1_gram14.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box30378_1_gram14_run box30378_1_gram14_left_eq box30378_1_gram14_right_eq box30378_1_gram15_checked box30378_1_gram20_checked

private def box30378_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram13_right.bind (run row30378Orientation.signs 1 0xb087))).map Grid.toRows)
private def box30378_1_gram21_run0 : Option (Grid 12) := box30378_1_gram21_run0Rows.map Grid.ofRows
private theorem box30378_1_gram21_run0_eq : (box30378_1_gram13_right.bind (run row30378Orientation.signs 1 0xb087)) = box30378_1_gram21_run0 := by decide +kernel

private theorem box30378_1_gram21_run : box30378_1_gram13_right.bind (run row30378Orientation.signs 1 0xb087) = box30378_1_gram21_run0 :=
  box30378_1_gram21_run0_eq

def box30378_1_gram21 : Tree 12 := .close 1 0xb087
private theorem box30378_1_gram21_checked : box30378_1_gram21.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box30378_1_gram21_run (by decide +kernel)

def box30378_1_gram13 : Tree 12 := .split 1 0x98b7 7 11 (44853157462450) box30378_1_gram14 box30378_1_gram21
private theorem box30378_1_gram13_checked : box30378_1_gram13.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box30378_1_gram13_run box30378_1_gram13_left_eq box30378_1_gram13_right_eq box30378_1_gram14_checked box30378_1_gram21_checked

def box30378_1_gram3 : Tree 12 := .split 0 0x0 7 8 (160028649549308) box30378_1_gram4 box30378_1_gram13
private theorem box30378_1_gram3_checked : box30378_1_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box30378_1_gram3_run box30378_1_gram3_left_eq box30378_1_gram3_right_eq box30378_1_gram4_checked box30378_1_gram13_checked

private def box30378_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_1_gram2_right.bind (run row30378Orientation.signs 20 0xb0a990b8a0b7a086b076b0937083a0739073706297ba87bab7a9a9b798b7a6b7a3b7b3a7ba9772b6))).map Grid.toRows)
private def box30378_1_gram22_run0 : Option (Grid 12) := box30378_1_gram22_run0Rows.map Grid.ofRows
private theorem box30378_1_gram22_run0_eq : (box30378_1_gram2_right.bind (run row30378Orientation.signs 20 0xb0a990b8a0b7a086b076b0937083a0739073706297ba87bab7a9a9b798b7a6b7a3b7b3a7ba9772b6)) = box30378_1_gram22_run0 := by decide +kernel

private theorem box30378_1_gram22_run : box30378_1_gram2_right.bind (run row30378Orientation.signs 20 0xb0a990b8a0b7a086b076b0937083a0739073706297ba87bab7a9a9b798b7a6b7a3b7b3a7ba9772b6) = box30378_1_gram22_run0 :=
  box30378_1_gram22_run0_eq

def box30378_1_gram22 : Tree 12 := .close 20 0xb0a990b8a0b7a086b076b0937083a0739073706297ba87bab7a9a9b798b7a6b7a3b7b3a7ba9772b6
private theorem box30378_1_gram22_checked : box30378_1_gram22.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box30378_1_gram22_run (by decide +kernel)

def box30378_1_gram2 : Tree 12 := .split 1 0xb786 7 11 (75025580695261) box30378_1_gram3 box30378_1_gram22
private theorem box30378_1_gram2_checked : box30378_1_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_1_gram2_run box30378_1_gram2_left_eq box30378_1_gram2_right_eq box30378_1_gram3_checked box30378_1_gram22_checked

def box30378_1_gram0 : Tree 12 := .split 5 0x326075b9b286b3956082 7 8 (115530544146237) box30378_1_gram1 box30378_1_gram2
private theorem box30378_1_gram0_checked : box30378_1_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_1_start = true :=
  Tree.checkToFrom_split_eq box30378_1_gram0_run box30378_1_gram0_left_eq box30378_1_gram0_right_eq box30378_1_gram1_checked box30378_1_gram2_checked

def box30378_1 : CoherenceTree 12 := .box box30378_1_gram0

theorem box30378_1_checked : box30378_1.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30378_1_gram0)
    box30378_1_start_eq box30378_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
