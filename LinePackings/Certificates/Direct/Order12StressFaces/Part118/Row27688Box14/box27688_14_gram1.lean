module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

/-! # Gram checks for row 27688 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram0_left.bind (run row27688Orientation.signs 6 0x213032102130321021303271))).map Grid.toRows)
private def box27688_14_gram1_run0 : Option (Grid 12) := box27688_14_gram1_run0Rows.map Grid.ofRows
private theorem box27688_14_gram1_run0_eq : (box27688_14_gram0_left.bind (run row27688Orientation.signs 6 0x213032102130321021303271)) = box27688_14_gram1_run0 := by decide +kernel

private theorem box27688_14_gram1_run : box27688_14_gram0_left.bind (run row27688Orientation.signs 6 0x213032102130321021303271) = box27688_14_gram1_run0 :=
  box27688_14_gram1_run0_eq

private def box27688_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram1_run0 0 0 3 7 (63824576117176) false).map Grid.toRows)
private def box27688_14_gram1_left : Option (Grid 12) := box27688_14_gram1_leftRows.map Grid.ofRows
private theorem box27688_14_gram1_left_eq : splitChild? row27688Orientation.signs box27688_14_gram1_run0 0 0 3 7 (63824576117176) false = box27688_14_gram1_left := by decide +kernel

private def box27688_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram1_run0 0 0 3 7 (63824576117176) true).map Grid.toRows)
private def box27688_14_gram1_right : Option (Grid 12) := box27688_14_gram1_rightRows.map Grid.ofRows
private theorem box27688_14_gram1_right_eq : splitChild? row27688Orientation.signs box27688_14_gram1_run0 0 0 3 7 (63824576117176) true = box27688_14_gram1_right := by decide +kernel

private def box27688_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram1_left.bind (run row27688Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27688_14_gram2_run0 : Option (Grid 12) := box27688_14_gram2_run0Rows.map Grid.ofRows
private theorem box27688_14_gram2_run0_eq : (box27688_14_gram1_left.bind (run row27688Orientation.signs 1 0x9173)) = box27688_14_gram2_run0 := by decide +kernel

private theorem box27688_14_gram2_run : box27688_14_gram1_left.bind (run row27688Orientation.signs 1 0x9173) = box27688_14_gram2_run0 :=
  box27688_14_gram2_run0_eq

private def box27688_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram2_run0 0 0 1 7 (-144549324944618) false).map Grid.toRows)
private def box27688_14_gram2_left : Option (Grid 12) := box27688_14_gram2_leftRows.map Grid.ofRows
private theorem box27688_14_gram2_left_eq : splitChild? row27688Orientation.signs box27688_14_gram2_run0 0 0 1 7 (-144549324944618) false = box27688_14_gram2_left := by decide +kernel

private def box27688_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram2_run0 0 0 1 7 (-144549324944618) true).map Grid.toRows)
private def box27688_14_gram2_right : Option (Grid 12) := box27688_14_gram2_rightRows.map Grid.ofRows
private theorem box27688_14_gram2_right_eq : splitChild? row27688Orientation.signs box27688_14_gram2_run0 0 0 1 7 (-144549324944618) true = box27688_14_gram2_right := by decide +kernel

private def box27688_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram2_left.bind (run row27688Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27688_14_gram3_run0 : Option (Grid 12) := box27688_14_gram3_run0Rows.map Grid.ofRows
private theorem box27688_14_gram3_run0_eq : (box27688_14_gram2_left.bind (run row27688Orientation.signs 1 0x3271)) = box27688_14_gram3_run0 := by decide +kernel

private theorem box27688_14_gram3_run : box27688_14_gram2_left.bind (run row27688Orientation.signs 1 0x3271) = box27688_14_gram3_run0 :=
  box27688_14_gram3_run0_eq

def box27688_14_gram3 : Tree 12 := .close 1 0x3271
private theorem box27688_14_gram3_checked : box27688_14_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram3_run (by decide +kernel)

private def box27688_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram2_right.bind (run row27688Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27688_14_gram4_run0 : Option (Grid 12) := box27688_14_gram4_run0Rows.map Grid.ofRows
private theorem box27688_14_gram4_run0_eq : (box27688_14_gram2_right.bind (run row27688Orientation.signs 1 0x9741)) = box27688_14_gram4_run0 := by decide +kernel

private theorem box27688_14_gram4_run : box27688_14_gram2_right.bind (run row27688Orientation.signs 1 0x9741) = box27688_14_gram4_run0 :=
  box27688_14_gram4_run0_eq

private def box27688_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram4_run0 0 0 3 7 (46301469187943) false).map Grid.toRows)
private def box27688_14_gram4_left : Option (Grid 12) := box27688_14_gram4_leftRows.map Grid.ofRows
private theorem box27688_14_gram4_left_eq : splitChild? row27688Orientation.signs box27688_14_gram4_run0 0 0 3 7 (46301469187943) false = box27688_14_gram4_left := by decide +kernel

private def box27688_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram4_run0 0 0 3 7 (46301469187943) true).map Grid.toRows)
private def box27688_14_gram4_right : Option (Grid 12) := box27688_14_gram4_rightRows.map Grid.ofRows
private theorem box27688_14_gram4_right_eq : splitChild? row27688Orientation.signs box27688_14_gram4_run0 0 0 3 7 (46301469187943) true = box27688_14_gram4_right := by decide +kernel

private theorem box27688_14_gram5_run : box27688_14_gram4_left.bind (run row27688Orientation.signs 0 0x0) = box27688_14_gram4_left :=
  run_from_zero row27688Orientation.signs 0 box27688_14_gram4_left

private def box27688_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram4_left 0 0 1 7 (-129914764651708) false).map Grid.toRows)
private def box27688_14_gram5_left : Option (Grid 12) := box27688_14_gram5_leftRows.map Grid.ofRows
private theorem box27688_14_gram5_left_eq : splitChild? row27688Orientation.signs box27688_14_gram4_left 0 0 1 7 (-129914764651708) false = box27688_14_gram5_left := by decide +kernel

private def box27688_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram4_left 0 0 1 7 (-129914764651708) true).map Grid.toRows)
private def box27688_14_gram5_right : Option (Grid 12) := box27688_14_gram5_rightRows.map Grid.ofRows
private theorem box27688_14_gram5_right_eq : splitChild? row27688Orientation.signs box27688_14_gram4_left 0 0 1 7 (-129914764651708) true = box27688_14_gram5_right := by decide +kernel

private def box27688_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram5_left.bind (run row27688Orientation.signs 32 0xb1a7b1a5b174b763a172a1527632b49063b7b497b39752b6b376b076b273b0739073b563b2635263b062763297406320321063b7b397b276b365b57376327032603240317321532197402130321063b7b39790737563437276327032427142317031403173216321974021306320321090734372613270324271423140316021974021306320321043716021437021303210a187217332717031))).map Grid.toRows)
private def box27688_14_gram6_run0 : Option (Grid 12) := box27688_14_gram6_run0Rows.map Grid.ofRows
private theorem box27688_14_gram6_run0_eq : (box27688_14_gram5_left.bind (run row27688Orientation.signs 32 0xb1a7b1a5b174b763a172a1527632b49063b7b497b39752b6b376b076b273b0739073b563b2635263b062763297406320321063b7b397b276b365b57376327032603240317321532197402130321063b7b39790737563437276327032427142317031403173216321974021306320321090734372613270324271423140316021974021306320321043716021437021303210a187217332717031)) = box27688_14_gram6_run0 := by decide +kernel

private def box27688_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram6_run0.bind (run row27688Orientation.signs 32 0xb1a7b1a5b174b763a172a1527632b49063b7b497b39752b6b376b076b273b0739073b563b2635263b062763297406320321063b7b397b276b365b57376327032603240317321532197402130321063b7b3979073756343727632))).map Grid.toRows)
private def box27688_14_gram6_run32 : Option (Grid 12) := box27688_14_gram6_run32Rows.map Grid.ofRows
private theorem box27688_14_gram6_run32_eq : (box27688_14_gram6_run0.bind (run row27688Orientation.signs 32 0xb1a7b1a5b174b763a172a1527632b49063b7b497b39752b6b376b076b273b0739073b563b2635263b062763297406320321063b7b397b276b365b57376327032603240317321532197402130321063b7b3979073756343727632)) = box27688_14_gram6_run32 := by decide +kernel

private def box27688_14_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram6_run32.bind (run row27688Orientation.signs 13 0xb1a7b1a5b174b763a172a1527632b49063b7b497b39752b6b376))).map Grid.toRows)
private def box27688_14_gram6_run64 : Option (Grid 12) := box27688_14_gram6_run64Rows.map Grid.ofRows
private theorem box27688_14_gram6_run64_eq : (box27688_14_gram6_run32.bind (run row27688Orientation.signs 13 0xb1a7b1a5b174b763a172a1527632b49063b7b497b39752b6b376)) = box27688_14_gram6_run64 := by decide +kernel

private theorem box27688_14_gram6_run : box27688_14_gram5_left.bind (run row27688Orientation.signs 77 0xb1a7b1a5b174b763a172a1527632b49063b7b497b39752b6b376b076b273b0739073b563b2635263b062763297406320321063b7b397b276b365b57376327032603240317321532197402130321063b7b39790737563437276327032427142317031403173216321974021306320321090734372613270324271423140316021974021306320321043716021437021303210a187217332717031) = box27688_14_gram6_run64 :=
  run_from_eq row27688Orientation.signs 32 45 0xb1a7b1a5b174b763a172a1527632b49063b7b497b39752b6b376b076b273b0739073b563b2635263b062763297406320321063b7b397b276b365b57376327032603240317321532197402130321063b7b39790737563437276327032427142317031403173216321974021306320321090734372613270324271423140316021974021306320321043716021437021303210a187217332717031 box27688_14_gram6_run0_eq (run_from_eq row27688Orientation.signs 32 13 0xb1a7b1a5b174b763a172a1527632b49063b7b497b39752b6b376b076b273b0739073b563b2635263b062763297406320321063b7b397b276b365b57376327032603240317321532197402130321063b7b3979073756343727632 box27688_14_gram6_run32_eq (box27688_14_gram6_run64_eq))

def box27688_14_gram6 : Tree 12 := .close 77 0xb1a7b1a5b174b763a172a1527632b49063b7b497b39752b6b376b076b273b0739073b563b2635263b062763297406320321063b7b397b276b365b57376327032603240317321532197402130321063b7b39790737563437276327032427142317031403173216321974021306320321090734372613270324271423140316021974021306320321043716021437021303210a187217332717031
private theorem box27688_14_gram6_checked : box27688_14_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram6_run (by decide +kernel)

private def box27688_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram5_right.bind (run row27688Orientation.signs 7 0x9740403143714370632060727031))).map Grid.toRows)
private def box27688_14_gram7_run0 : Option (Grid 12) := box27688_14_gram7_run0Rows.map Grid.ofRows
private theorem box27688_14_gram7_run0_eq : (box27688_14_gram5_right.bind (run row27688Orientation.signs 7 0x9740403143714370632060727031)) = box27688_14_gram7_run0 := by decide +kernel

private theorem box27688_14_gram7_run : box27688_14_gram5_right.bind (run row27688Orientation.signs 7 0x9740403143714370632060727031) = box27688_14_gram7_run0 :=
  box27688_14_gram7_run0_eq

private def box27688_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram7_run0 0 0 3 7 (37539915723326) false).map Grid.toRows)
private def box27688_14_gram7_left : Option (Grid 12) := box27688_14_gram7_leftRows.map Grid.ofRows
private theorem box27688_14_gram7_left_eq : splitChild? row27688Orientation.signs box27688_14_gram7_run0 0 0 3 7 (37539915723326) false = box27688_14_gram7_left := by decide +kernel

private def box27688_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram7_run0 0 0 3 7 (37539915723326) true).map Grid.toRows)
private def box27688_14_gram7_right : Option (Grid 12) := box27688_14_gram7_rightRows.map Grid.ofRows
private theorem box27688_14_gram7_right_eq : splitChild? row27688Orientation.signs box27688_14_gram7_run0 0 0 3 7 (37539915723326) true = box27688_14_gram7_right := by decide +kernel

private def box27688_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram7_left.bind (run row27688Orientation.signs 12 0x9740b397b19391739073403163709740b397a38743717031))).map Grid.toRows)
private def box27688_14_gram8_run0 : Option (Grid 12) := box27688_14_gram8_run0Rows.map Grid.ofRows
private theorem box27688_14_gram8_run0_eq : (box27688_14_gram7_left.bind (run row27688Orientation.signs 12 0x9740b397b19391739073403163709740b397a38743717031)) = box27688_14_gram8_run0 := by decide +kernel

private theorem box27688_14_gram8_run : box27688_14_gram7_left.bind (run row27688Orientation.signs 12 0x9740b397b19391739073403163709740b397a38743717031) = box27688_14_gram8_run0 :=
  box27688_14_gram8_run0_eq

private def box27688_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram8_run0 0 0 1 7 (-122597484505253) false).map Grid.toRows)
private def box27688_14_gram8_left : Option (Grid 12) := box27688_14_gram8_leftRows.map Grid.ofRows
private theorem box27688_14_gram8_left_eq : splitChild? row27688Orientation.signs box27688_14_gram8_run0 0 0 1 7 (-122597484505253) false = box27688_14_gram8_left := by decide +kernel

private def box27688_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram8_run0 0 0 1 7 (-122597484505253) true).map Grid.toRows)
private def box27688_14_gram8_right : Option (Grid 12) := box27688_14_gram8_rightRows.map Grid.ofRows
private theorem box27688_14_gram8_right_eq : splitChild? row27688Orientation.signs box27688_14_gram8_run0 0 0 1 7 (-122597484505253) true = box27688_14_gram8_right := by decide +kernel

private def box27688_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram8_left.bind (run row27688Orientation.signs 32 0xba71b741b490b1a5b174b7a3b073b062a152b2a152a1b341a341a4b0b490b397a28752b6b276b1a576b3b7a3b573b173b073a073907376b2b062a1526052b2a152a1a471b371a3718271a05150412130632063b981a7b39752b6b1a5b7a39673b573b273b173a15260525471b37163203210b39752b6b276b1a5b7a375a3b573b27376b2a1526052b37197402130321053bab39752b6b1a5b573b273b17390735073974021303210b39775a39073756340316321974021303210a287a1736173907343718271327175317031))).map Grid.toRows)
private def box27688_14_gram9_run0 : Option (Grid 12) := box27688_14_gram9_run0Rows.map Grid.ofRows
private theorem box27688_14_gram9_run0_eq : (box27688_14_gram8_left.bind (run row27688Orientation.signs 32 0xba71b741b490b1a5b174b7a3b073b062a152b2a152a1b341a341a4b0b490b397a28752b6b276b1a576b3b7a3b573b173b073a073907376b2b062a1526052b2a152a1a471b371a3718271a05150412130632063b981a7b39752b6b1a5b7a39673b573b273b173a15260525471b37163203210b39752b6b276b1a5b7a375a3b573b27376b2a1526052b37197402130321053bab39752b6b1a5b573b273b17390735073974021303210b39775a39073756340316321974021303210a287a1736173907343718271327175317031)) = box27688_14_gram9_run0 := by decide +kernel

private def box27688_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram9_run0.bind (run row27688Orientation.signs 32 0xba71b741b490b1a5b174b7a3b073b062a152b2a152a1b341a341a4b0b490b397a28752b6b276b1a576b3b7a3b573b173b073a073907376b2b062a1526052b2a152a1a471b371a3718271a05150412130632063b981a7b39752b6b1a5b7a39673b573b273b173a15260525471b37163203210b39752b6b276b1a5b7a375a3b573b27376b2a1526052b3719740))).map Grid.toRows)
private def box27688_14_gram9_run32 : Option (Grid 12) := box27688_14_gram9_run32Rows.map Grid.ofRows
private theorem box27688_14_gram9_run32_eq : (box27688_14_gram9_run0.bind (run row27688Orientation.signs 32 0xba71b741b490b1a5b174b7a3b073b062a152b2a152a1b341a341a4b0b490b397a28752b6b276b1a576b3b7a3b573b173b073a073907376b2b062a1526052b2a152a1a471b371a3718271a05150412130632063b981a7b39752b6b1a5b7a39673b573b273b173a15260525471b37163203210b39752b6b276b1a5b7a375a3b573b27376b2a1526052b3719740)) = box27688_14_gram9_run32 := by decide +kernel

private def box27688_14_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram9_run32.bind (run row27688Orientation.signs 32 0xba71b741b490b1a5b174b7a3b073b062a152b2a152a1b341a341a4b0b490b397a28752b6b276b1a576b3b7a3b573b173b073a073907376b2b062a1526052b2a152a1a471b371a3718271a051))).map Grid.toRows)
private def box27688_14_gram9_run64 : Option (Grid 12) := box27688_14_gram9_run64Rows.map Grid.ofRows
private theorem box27688_14_gram9_run64_eq : (box27688_14_gram9_run32.bind (run row27688Orientation.signs 32 0xba71b741b490b1a5b174b7a3b073b062a152b2a152a1b341a341a4b0b490b397a28752b6b276b1a576b3b7a3b573b173b073a073907376b2b062a1526052b2a152a1a471b371a3718271a051)) = box27688_14_gram9_run64 := by decide +kernel

private def box27688_14_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram9_run64.bind (run row27688Orientation.signs 6 0xba71b741b490b1a5b174b7a3))).map Grid.toRows)
private def box27688_14_gram9_run96 : Option (Grid 12) := box27688_14_gram9_run96Rows.map Grid.ofRows
private theorem box27688_14_gram9_run96_eq : (box27688_14_gram9_run64.bind (run row27688Orientation.signs 6 0xba71b741b490b1a5b174b7a3)) = box27688_14_gram9_run96 := by decide +kernel

private theorem box27688_14_gram9_run : box27688_14_gram8_left.bind (run row27688Orientation.signs 102 0xba71b741b490b1a5b174b7a3b073b062a152b2a152a1b341a341a4b0b490b397a28752b6b276b1a576b3b7a3b573b173b073a073907376b2b062a1526052b2a152a1a471b371a3718271a05150412130632063b981a7b39752b6b1a5b7a39673b573b273b173a15260525471b37163203210b39752b6b276b1a5b7a375a3b573b27376b2a1526052b37197402130321053bab39752b6b1a5b573b273b17390735073974021303210b39775a39073756340316321974021303210a287a1736173907343718271327175317031) = box27688_14_gram9_run96 :=
  run_from_eq row27688Orientation.signs 32 70 0xba71b741b490b1a5b174b7a3b073b062a152b2a152a1b341a341a4b0b490b397a28752b6b276b1a576b3b7a3b573b173b073a073907376b2b062a1526052b2a152a1a471b371a3718271a05150412130632063b981a7b39752b6b1a5b7a39673b573b273b173a15260525471b37163203210b39752b6b276b1a5b7a375a3b573b27376b2a1526052b37197402130321053bab39752b6b1a5b573b273b17390735073974021303210b39775a39073756340316321974021303210a287a1736173907343718271327175317031 box27688_14_gram9_run0_eq (run_from_eq row27688Orientation.signs 32 38 0xba71b741b490b1a5b174b7a3b073b062a152b2a152a1b341a341a4b0b490b397a28752b6b276b1a576b3b7a3b573b173b073a073907376b2b062a1526052b2a152a1a471b371a3718271a05150412130632063b981a7b39752b6b1a5b7a39673b573b273b173a15260525471b37163203210b39752b6b276b1a5b7a375a3b573b27376b2a1526052b3719740 box27688_14_gram9_run32_eq (run_from_eq row27688Orientation.signs 32 6 0xba71b741b490b1a5b174b7a3b073b062a152b2a152a1b341a341a4b0b490b397a28752b6b276b1a576b3b7a3b573b173b073a073907376b2b062a1526052b2a152a1a471b371a3718271a051 box27688_14_gram9_run64_eq (box27688_14_gram9_run96_eq)))

def box27688_14_gram9 : Tree 12 := .close 102 0xba71b741b490b1a5b174b7a3b073b062a152b2a152a1b341a341a4b0b490b397a28752b6b276b1a576b3b7a3b573b173b073a073907376b2b062a1526052b2a152a1a471b371a3718271a05150412130632063b981a7b39752b6b1a5b7a39673b573b273b173a15260525471b37163203210b39752b6b276b1a5b7a375a3b573b27376b2a1526052b37197402130321053bab39752b6b1a5b573b273b17390735073974021303210b39775a39073756340316321974021303210a287a1736173907343718271327175317031
private theorem box27688_14_gram9_checked : box27688_14_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram9_run (by decide +kernel)

private def box27688_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram8_right.bind (run row27688Orientation.signs 32 0x63b9b276b1a59673a15252b6b573b273b39775a3607375636370974063b9b397609796739073b3714031637032709740b1a5b573b173a173907360737563637143717031))).map Grid.toRows)
private def box27688_14_gram10_run0 : Option (Grid 12) := box27688_14_gram10_run0Rows.map Grid.ofRows
private theorem box27688_14_gram10_run0_eq : (box27688_14_gram8_right.bind (run row27688Orientation.signs 32 0x63b9b276b1a59673a15252b6b573b273b39775a3607375636370974063b9b397609796739073b3714031637032709740b1a5b573b173a173907360737563637143717031)) = box27688_14_gram10_run0 := by decide +kernel

private def box27688_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram10_run0.bind (run row27688Orientation.signs 2 0x63b9b276))).map Grid.toRows)
private def box27688_14_gram10_run32 : Option (Grid 12) := box27688_14_gram10_run32Rows.map Grid.ofRows
private theorem box27688_14_gram10_run32_eq : (box27688_14_gram10_run0.bind (run row27688Orientation.signs 2 0x63b9b276)) = box27688_14_gram10_run32 := by decide +kernel

private theorem box27688_14_gram10_run : box27688_14_gram8_right.bind (run row27688Orientation.signs 34 0x63b9b276b1a59673a15252b6b573b273b39775a3607375636370974063b9b397609796739073b3714031637032709740b1a5b573b173a173907360737563637143717031) = box27688_14_gram10_run32 :=
  run_from_eq row27688Orientation.signs 32 2 0x63b9b276b1a59673a15252b6b573b273b39775a3607375636370974063b9b397609796739073b3714031637032709740b1a5b573b173a173907360737563637143717031 box27688_14_gram10_run0_eq (box27688_14_gram10_run32_eq)

private def box27688_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram10_run32 0 0 3 7 (33159138991018) false).map Grid.toRows)
private def box27688_14_gram10_left : Option (Grid 12) := box27688_14_gram10_leftRows.map Grid.ofRows
private theorem box27688_14_gram10_left_eq : splitChild? row27688Orientation.signs box27688_14_gram10_run32 0 0 3 7 (33159138991018) false = box27688_14_gram10_left := by decide +kernel

private def box27688_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram10_run32 0 0 3 7 (33159138991018) true).map Grid.toRows)
private def box27688_14_gram10_right : Option (Grid 12) := box27688_14_gram10_rightRows.map Grid.ofRows
private theorem box27688_14_gram10_right_eq : splitChild? row27688Orientation.signs box27688_14_gram10_run32 0 0 3 7 (33159138991018) true = box27688_14_gram10_right := by decide +kernel

private def box27688_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram10_left.bind (run row27688Orientation.signs 32 0xb7637632b3713251b7315231637053ba71b963b791b760b7b397b09752b6b276b1a5b7a3b573b273b173a1739173b07390736073a1527632b37132709740213063b9b397a387a28752b6b276b1a5b7a39673b573b2738273a173907376b27532b371703132706320))).map Grid.toRows)
private def box27688_14_gram11_run0 : Option (Grid 12) := box27688_14_gram11_run0Rows.map Grid.ofRows
private theorem box27688_14_gram11_run0_eq : (box27688_14_gram10_left.bind (run row27688Orientation.signs 32 0xb7637632b3713251b7315231637053ba71b963b791b760b7b397b09752b6b276b1a5b7a3b573b273b173a1739173b07390736073a1527632b37132709740213063b9b397a387a28752b6b276b1a5b7a39673b573b2738273a173907376b27532b371703132706320)) = box27688_14_gram11_run0 := by decide +kernel

private def box27688_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram11_run0.bind (run row27688Orientation.signs 20 0xb7637632b3713251b7315231637053ba71b963b791b760b7b397b09752b6b276b1a5b7a3b573b273))).map Grid.toRows)
private def box27688_14_gram11_run32 : Option (Grid 12) := box27688_14_gram11_run32Rows.map Grid.ofRows
private theorem box27688_14_gram11_run32_eq : (box27688_14_gram11_run0.bind (run row27688Orientation.signs 20 0xb7637632b3713251b7315231637053ba71b963b791b760b7b397b09752b6b276b1a5b7a3b573b273)) = box27688_14_gram11_run32 := by decide +kernel

private theorem box27688_14_gram11_run : box27688_14_gram10_left.bind (run row27688Orientation.signs 52 0xb7637632b3713251b7315231637053ba71b963b791b760b7b397b09752b6b276b1a5b7a3b573b273b173a1739173b07390736073a1527632b37132709740213063b9b397a387a28752b6b276b1a5b7a39673b573b2738273a173907376b27532b371703132706320) = box27688_14_gram11_run32 :=
  run_from_eq row27688Orientation.signs 32 20 0xb7637632b3713251b7315231637053ba71b963b791b760b7b397b09752b6b276b1a5b7a3b573b273b173a1739173b07390736073a1527632b37132709740213063b9b397a387a28752b6b276b1a5b7a39673b573b2738273a173907376b27532b371703132706320 box27688_14_gram11_run0_eq (box27688_14_gram11_run32_eq)

def box27688_14_gram11 : Tree 12 := .close 52 0xb7637632b3713251b7315231637053ba71b963b791b760b7b397b09752b6b276b1a5b7a3b573b273b173a1739173b07390736073a1527632b37132709740213063b9b397a387a28752b6b276b1a5b7a39673b573b2738273a173907376b27532b371703132706320
private theorem box27688_14_gram11_checked : box27688_14_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram11_run (by decide +kernel)

private def box27688_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram10_right.bind (run row27688Orientation.signs 15 0x32a5327575a352a3a2737532327053baa38752b6b273b371327170313270))).map Grid.toRows)
private def box27688_14_gram12_run0 : Option (Grid 12) := box27688_14_gram12_run0Rows.map Grid.ofRows
private theorem box27688_14_gram12_run0_eq : (box27688_14_gram10_right.bind (run row27688Orientation.signs 15 0x32a5327575a352a3a2737532327053baa38752b6b273b371327170313270)) = box27688_14_gram12_run0 := by decide +kernel

private theorem box27688_14_gram12_run : box27688_14_gram10_right.bind (run row27688Orientation.signs 15 0x32a5327575a352a3a2737532327053baa38752b6b273b371327170313270) = box27688_14_gram12_run0 :=
  box27688_14_gram12_run0_eq

def box27688_14_gram12 : Tree 12 := .close 15 0x32a5327575a352a3a2737532327053baa38752b6b273b371327170313270
private theorem box27688_14_gram12_checked : box27688_14_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram12_run (by decide +kernel)

def box27688_14_gram10 : Tree 12 := .split 34 0x63b9b276b1a59673a15252b6b573b273b39775a3607375636370974063b9b397609796739073b3714031637032709740b1a5b573b173a173907360737563637143717031 3 7 (33159138991018) box27688_14_gram11 box27688_14_gram12
private theorem box27688_14_gram10_checked : box27688_14_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram10_run box27688_14_gram10_left_eq box27688_14_gram10_right_eq box27688_14_gram11_checked box27688_14_gram12_checked

def box27688_14_gram8 : Tree 12 := .split 12 0x9740b397b19391739073403163709740b397a38743717031 1 7 (-122597484505253) box27688_14_gram9 box27688_14_gram10
private theorem box27688_14_gram8_checked : box27688_14_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram8_run box27688_14_gram8_left_eq box27688_14_gram8_right_eq box27688_14_gram9_checked box27688_14_gram10_checked

private def box27688_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram7_right.bind (run row27688Orientation.signs 32 0x21b6b174b7a3b2a3b493615243b9b397a287528752b6b1a5b475b375a3754375a175b7a375a3b573b2738273547153715431974021303210b397b375a37575a3b573907340319740213053a7b397a387756363714371327175317031))).map Grid.toRows)
private def box27688_14_gram13_run0 : Option (Grid 12) := box27688_14_gram13_run0Rows.map Grid.ofRows
private theorem box27688_14_gram13_run0_eq : (box27688_14_gram7_right.bind (run row27688Orientation.signs 32 0x21b6b174b7a3b2a3b493615243b9b397a287528752b6b1a5b475b375a3754375a175b7a375a3b573b2738273547153715431974021303210b397b375a37575a3b573907340319740213053a7b397a387756363714371327175317031)) = box27688_14_gram13_run0 := by decide +kernel

private def box27688_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram13_run0.bind (run row27688Orientation.signs 14 0x21b6b174b7a3b2a3b493615243b9b397a287528752b6b1a5b475b375))).map Grid.toRows)
private def box27688_14_gram13_run32 : Option (Grid 12) := box27688_14_gram13_run32Rows.map Grid.ofRows
private theorem box27688_14_gram13_run32_eq : (box27688_14_gram13_run0.bind (run row27688Orientation.signs 14 0x21b6b174b7a3b2a3b493615243b9b397a287528752b6b1a5b475b375)) = box27688_14_gram13_run32 := by decide +kernel

private theorem box27688_14_gram13_run : box27688_14_gram7_right.bind (run row27688Orientation.signs 46 0x21b6b174b7a3b2a3b493615243b9b397a287528752b6b1a5b475b375a3754375a175b7a375a3b573b2738273547153715431974021303210b397b375a37575a3b573907340319740213053a7b397a387756363714371327175317031) = box27688_14_gram13_run32 :=
  run_from_eq row27688Orientation.signs 32 14 0x21b6b174b7a3b2a3b493615243b9b397a287528752b6b1a5b475b375a3754375a175b7a375a3b573b2738273547153715431974021303210b397b375a37575a3b573907340319740213053a7b397a387756363714371327175317031 box27688_14_gram13_run0_eq (box27688_14_gram13_run32_eq)

def box27688_14_gram13 : Tree 12 := .close 46 0x21b6b174b7a3b2a3b493615243b9b397a287528752b6b1a5b475b375a3754375a175b7a375a3b573b2738273547153715431974021303210b397b375a37575a3b573907340319740213053a7b397a387756363714371327175317031
private theorem box27688_14_gram13_checked : box27688_14_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram13_run (by decide +kernel)

def box27688_14_gram7 : Tree 12 := .split 7 0x9740403143714370632060727031 3 7 (37539915723326) box27688_14_gram8 box27688_14_gram13
private theorem box27688_14_gram7_checked : box27688_14_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram7_run box27688_14_gram7_left_eq box27688_14_gram7_right_eq box27688_14_gram8_checked box27688_14_gram13_checked

def box27688_14_gram5 : Tree 12 := .split 0 0x0 1 7 (-129914764651708) box27688_14_gram6 box27688_14_gram7
private theorem box27688_14_gram5_checked : box27688_14_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram5_run box27688_14_gram5_left_eq box27688_14_gram5_right_eq box27688_14_gram6_checked box27688_14_gram7_checked

private def box27688_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531))).map Grid.toRows)
private def box27688_14_gram14_run0 : Option (Grid 12) := box27688_14_gram14_run0Rows.map Grid.ofRows
private theorem box27688_14_gram14_run0_eq : (box27688_14_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531)) = box27688_14_gram14_run0 := by decide +kernel

private theorem box27688_14_gram14_run : box27688_14_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531) = box27688_14_gram14_run0 :=
  box27688_14_gram14_run0_eq

def box27688_14_gram14 : Tree 12 := .close 3 0x75a3a3877531
private theorem box27688_14_gram14_checked : box27688_14_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram14_run (by decide +kernel)

def box27688_14_gram4 : Tree 12 := .split 1 0x9741 3 7 (46301469187943) box27688_14_gram5 box27688_14_gram14
private theorem box27688_14_gram4_checked : box27688_14_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram4_run box27688_14_gram4_left_eq box27688_14_gram4_right_eq box27688_14_gram5_checked box27688_14_gram14_checked

def box27688_14_gram2 : Tree 12 := .split 1 0x9173 1 7 (-144549324944618) box27688_14_gram3 box27688_14_gram4
private theorem box27688_14_gram2_checked : box27688_14_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram2_run box27688_14_gram2_left_eq box27688_14_gram2_right_eq box27688_14_gram3_checked box27688_14_gram4_checked

private def box27688_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram1_right.bind (run row27688Orientation.signs 7 0x53a7a38775323271753173217130))).map Grid.toRows)
private def box27688_14_gram15_run0 : Option (Grid 12) := box27688_14_gram15_run0Rows.map Grid.ofRows
private theorem box27688_14_gram15_run0_eq : (box27688_14_gram1_right.bind (run row27688Orientation.signs 7 0x53a7a38775323271753173217130)) = box27688_14_gram15_run0 := by decide +kernel

private theorem box27688_14_gram15_run : box27688_14_gram1_right.bind (run row27688Orientation.signs 7 0x53a7a38775323271753173217130) = box27688_14_gram15_run0 :=
  box27688_14_gram15_run0_eq

def box27688_14_gram15 : Tree 12 := .close 7 0x53a7a38775323271753173217130
private theorem box27688_14_gram15_checked : box27688_14_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram15_run (by decide +kernel)

def box27688_14_gram1 : Tree 12 := .split 6 0x213032102130321021303271 3 7 (63824576117176) box27688_14_gram2 box27688_14_gram15
theorem box27688_14_gram1_checked : box27688_14_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram1_run box27688_14_gram1_left_eq box27688_14_gram1_right_eq box27688_14_gram2_checked box27688_14_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
