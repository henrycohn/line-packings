module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.Bounds

/-! # Gram checks for row 27688 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram0_left.bind (run row27688Orientation.signs 9 0x3210213032102130a2878271327170417531))).map Grid.toRows)
private def box27688_13_gram1_run0 : Option (Grid 12) := box27688_13_gram1_run0Rows.map Grid.ofRows
private theorem box27688_13_gram1_run0_eq : (box27688_13_gram0_left.bind (run row27688Orientation.signs 9 0x3210213032102130a2878271327170417531)) = box27688_13_gram1_run0 := by decide +kernel

private theorem box27688_13_gram1_run : box27688_13_gram0_left.bind (run row27688Orientation.signs 9 0x3210213032102130a2878271327170417531) = box27688_13_gram1_run0 :=
  box27688_13_gram1_run0_eq

private def box27688_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram1_run0 0 0 3 7 (66380782601953) false).map Grid.toRows)
private def box27688_13_gram1_left : Option (Grid 12) := box27688_13_gram1_leftRows.map Grid.ofRows
private theorem box27688_13_gram1_left_eq : splitChild? row27688Orientation.signs box27688_13_gram1_run0 0 0 3 7 (66380782601953) false = box27688_13_gram1_left := by decide +kernel

private def box27688_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram1_run0 0 0 3 7 (66380782601953) true).map Grid.toRows)
private def box27688_13_gram1_right : Option (Grid 12) := box27688_13_gram1_rightRows.map Grid.ofRows
private theorem box27688_13_gram1_right_eq : splitChild? row27688Orientation.signs box27688_13_gram1_run0 0 0 3 7 (66380782601953) true = box27688_13_gram1_right := by decide +kernel

private theorem box27688_13_gram2_run : box27688_13_gram1_left.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram1_left :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram1_left

private def box27688_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram1_left 0 0 1 7 (-145933430465963) false).map Grid.toRows)
private def box27688_13_gram2_left : Option (Grid 12) := box27688_13_gram2_leftRows.map Grid.ofRows
private theorem box27688_13_gram2_left_eq : splitChild? row27688Orientation.signs box27688_13_gram1_left 0 0 1 7 (-145933430465963) false = box27688_13_gram2_left := by decide +kernel

private def box27688_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram1_left 0 0 1 7 (-145933430465963) true).map Grid.toRows)
private def box27688_13_gram2_right : Option (Grid 12) := box27688_13_gram2_rightRows.map Grid.ofRows
private theorem box27688_13_gram2_right_eq : splitChild? row27688Orientation.signs box27688_13_gram1_left 0 0 1 7 (-145933430465963) true = box27688_13_gram2_right := by decide +kernel

private def box27688_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram2_left.bind (run row27688Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27688_13_gram3_run0 : Option (Grid 12) := box27688_13_gram3_run0Rows.map Grid.ofRows
private theorem box27688_13_gram3_run0_eq : (box27688_13_gram2_left.bind (run row27688Orientation.signs 1 0x3271)) = box27688_13_gram3_run0 := by decide +kernel

private theorem box27688_13_gram3_run : box27688_13_gram2_left.bind (run row27688Orientation.signs 1 0x3271) = box27688_13_gram3_run0 :=
  box27688_13_gram3_run0_eq

def box27688_13_gram3 : Tree 12 := .close 1 0x3271
private theorem box27688_13_gram3_checked : box27688_13_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram3_run (by decide +kernel)

private theorem box27688_13_gram4_run : box27688_13_gram2_right.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram2_right :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram2_right

private def box27688_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram2_right 0 0 3 7 (47031537352140) false).map Grid.toRows)
private def box27688_13_gram4_left : Option (Grid 12) := box27688_13_gram4_leftRows.map Grid.ofRows
private theorem box27688_13_gram4_left_eq : splitChild? row27688Orientation.signs box27688_13_gram2_right 0 0 3 7 (47031537352140) false = box27688_13_gram4_left := by decide +kernel

private def box27688_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram2_right 0 0 3 7 (47031537352140) true).map Grid.toRows)
private def box27688_13_gram4_right : Option (Grid 12) := box27688_13_gram4_rightRows.map Grid.ofRows
private theorem box27688_13_gram4_right_eq : splitChild? row27688Orientation.signs box27688_13_gram2_right 0 0 3 7 (47031537352140) true = box27688_13_gram4_right := by decide +kernel

private theorem box27688_13_gram5_run : box27688_13_gram4_left.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram4_left :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram4_left

private def box27688_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram4_left 0 0 1 7 (-130571807061657) false).map Grid.toRows)
private def box27688_13_gram5_left : Option (Grid 12) := box27688_13_gram5_leftRows.map Grid.ofRows
private theorem box27688_13_gram5_left_eq : splitChild? row27688Orientation.signs box27688_13_gram4_left 0 0 1 7 (-130571807061657) false = box27688_13_gram5_left := by decide +kernel

private def box27688_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram4_left 0 0 1 7 (-130571807061657) true).map Grid.toRows)
private def box27688_13_gram5_right : Option (Grid 12) := box27688_13_gram5_rightRows.map Grid.ofRows
private theorem box27688_13_gram5_right_eq : splitChild? row27688Orientation.signs box27688_13_gram4_left 0 0 1 7 (-130571807061657) true = box27688_13_gram5_right := by decide +kernel

private def box27688_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram5_left.bind (run row27688Orientation.signs 32 0xb1a7b1a5b174b763a1527632b49063b7b39752b6b376b076b273b0739073b563b263a172b062763260329740632063b7b497b397b276b3659073763270326032403173215321974021306320321063b7b397b5739073756343727632423170314031732197402130321063b7b3974372763270324271423170317321632197402130321061739073403160219740213063203210437140316021437021303210a287a18721734371827132717031))).map Grid.toRows)
private def box27688_13_gram6_run0 : Option (Grid 12) := box27688_13_gram6_run0Rows.map Grid.ofRows
private theorem box27688_13_gram6_run0_eq : (box27688_13_gram5_left.bind (run row27688Orientation.signs 32 0xb1a7b1a5b174b763a1527632b49063b7b39752b6b376b076b273b0739073b563b263a172b062763260329740632063b7b497b397b276b3659073763270326032403173215321974021306320321063b7b397b5739073756343727632423170314031732197402130321063b7b3974372763270324271423170317321632197402130321061739073403160219740213063203210437140316021437021303210a287a18721734371827132717031)) = box27688_13_gram6_run0 := by decide +kernel

private def box27688_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram6_run0.bind (run row27688Orientation.signs 32 0xb1a7b1a5b174b763a1527632b49063b7b39752b6b376b076b273b0739073b563b263a172b062763260329740632063b7b497b397b276b3659073763270326032403173215321974021306320321063b7b397b5739073756343727632423170314031732197402130321063b7b397))).map Grid.toRows)
private def box27688_13_gram6_run32 : Option (Grid 12) := box27688_13_gram6_run32Rows.map Grid.ofRows
private theorem box27688_13_gram6_run32_eq : (box27688_13_gram6_run0.bind (run row27688Orientation.signs 32 0xb1a7b1a5b174b763a1527632b49063b7b39752b6b376b076b273b0739073b563b263a172b062763260329740632063b7b497b397b276b3659073763270326032403173215321974021306320321063b7b397b5739073756343727632423170314031732197402130321063b7b397)) = box27688_13_gram6_run32 := by decide +kernel

private def box27688_13_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram6_run32.bind (run row27688Orientation.signs 23 0xb1a7b1a5b174b763a1527632b49063b7b39752b6b376b076b273b0739073b563b263a172b0627632603297406320))).map Grid.toRows)
private def box27688_13_gram6_run64 : Option (Grid 12) := box27688_13_gram6_run64Rows.map Grid.ofRows
private theorem box27688_13_gram6_run64_eq : (box27688_13_gram6_run32.bind (run row27688Orientation.signs 23 0xb1a7b1a5b174b763a1527632b49063b7b39752b6b376b076b273b0739073b563b263a172b0627632603297406320)) = box27688_13_gram6_run64 := by decide +kernel

private theorem box27688_13_gram6_run : box27688_13_gram5_left.bind (run row27688Orientation.signs 87 0xb1a7b1a5b174b763a1527632b49063b7b39752b6b376b076b273b0739073b563b263a172b062763260329740632063b7b497b397b276b3659073763270326032403173215321974021306320321063b7b397b5739073756343727632423170314031732197402130321063b7b3974372763270324271423170317321632197402130321061739073403160219740213063203210437140316021437021303210a287a18721734371827132717031) = box27688_13_gram6_run64 :=
  run_from_eq row27688Orientation.signs 32 55 0xb1a7b1a5b174b763a1527632b49063b7b39752b6b376b076b273b0739073b563b263a172b062763260329740632063b7b497b397b276b3659073763270326032403173215321974021306320321063b7b397b5739073756343727632423170314031732197402130321063b7b3974372763270324271423170317321632197402130321061739073403160219740213063203210437140316021437021303210a287a18721734371827132717031 box27688_13_gram6_run0_eq (run_from_eq row27688Orientation.signs 32 23 0xb1a7b1a5b174b763a1527632b49063b7b39752b6b376b076b273b0739073b563b263a172b062763260329740632063b7b497b397b276b3659073763270326032403173215321974021306320321063b7b397b5739073756343727632423170314031732197402130321063b7b397 box27688_13_gram6_run32_eq (box27688_13_gram6_run64_eq))

def box27688_13_gram6 : Tree 12 := .close 87 0xb1a7b1a5b174b763a1527632b49063b7b39752b6b376b076b273b0739073b563b263a172b062763260329740632063b7b497b397b276b3659073763270326032403173215321974021306320321063b7b397b5739073756343727632423170314031732197402130321063b7b3974372763270324271423170317321632197402130321061739073403160219740213063203210437140316021437021303210a287a18721734371827132717031
private theorem box27688_13_gram6_checked : box27688_13_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram6_run (by decide +kernel)

private def box27688_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram5_right.bind (run row27688Orientation.signs 5 0x97404031437143707031))).map Grid.toRows)
private def box27688_13_gram7_run0 : Option (Grid 12) := box27688_13_gram7_run0Rows.map Grid.ofRows
private theorem box27688_13_gram7_run0_eq : (box27688_13_gram5_right.bind (run row27688Orientation.signs 5 0x97404031437143707031)) = box27688_13_gram7_run0 := by decide +kernel

private theorem box27688_13_gram7_run : box27688_13_gram5_right.bind (run row27688Orientation.signs 5 0x97404031437143707031) = box27688_13_gram7_run0 :=
  box27688_13_gram7_run0_eq

private def box27688_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram7_run0 0 0 3 7 (37356914727234) false).map Grid.toRows)
private def box27688_13_gram7_left : Option (Grid 12) := box27688_13_gram7_leftRows.map Grid.ofRows
private theorem box27688_13_gram7_left_eq : splitChild? row27688Orientation.signs box27688_13_gram7_run0 0 0 3 7 (37356914727234) false = box27688_13_gram7_left := by decide +kernel

private def box27688_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram7_run0 0 0 3 7 (37356914727234) true).map Grid.toRows)
private def box27688_13_gram7_right : Option (Grid 12) := box27688_13_gram7_rightRows.map Grid.ofRows
private theorem box27688_13_gram7_right_eq : splitChild? row27688Orientation.signs box27688_13_gram7_run0 0 0 3 7 (37356914727234) true = box27688_13_gram7_right := by decide +kernel

private def box27688_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram7_left.bind (run row27688Orientation.signs 8 0xb19363706320b397a387917360727031))).map Grid.toRows)
private def box27688_13_gram8_run0 : Option (Grid 12) := box27688_13_gram8_run0Rows.map Grid.ofRows
private theorem box27688_13_gram8_run0_eq : (box27688_13_gram7_left.bind (run row27688Orientation.signs 8 0xb19363706320b397a387917360727031)) = box27688_13_gram8_run0 := by decide +kernel

private theorem box27688_13_gram8_run : box27688_13_gram7_left.bind (run row27688Orientation.signs 8 0xb19363706320b397a387917360727031) = box27688_13_gram8_run0 :=
  box27688_13_gram8_run0_eq

private def box27688_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram8_run0 0 0 1 7 (-122890995359504) false).map Grid.toRows)
private def box27688_13_gram8_left : Option (Grid 12) := box27688_13_gram8_leftRows.map Grid.ofRows
private theorem box27688_13_gram8_left_eq : splitChild? row27688Orientation.signs box27688_13_gram8_run0 0 0 1 7 (-122890995359504) false = box27688_13_gram8_left := by decide +kernel

private def box27688_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram8_run0 0 0 1 7 (-122890995359504) true).map Grid.toRows)
private def box27688_13_gram8_right : Option (Grid 12) := box27688_13_gram8_rightRows.map Grid.ofRows
private theorem box27688_13_gram8_right_eq : splitChild? row27688Orientation.signs box27688_13_gram8_run0 0 0 1 7 (-122890995359504) true = box27688_13_gram8_right := by decide +kernel

private def box27688_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram8_left.bind (run row27688Orientation.signs 32 0xb310b3a7b1a7b397b1a5b174b7a3b793b073b062a152b7a1b2a152a1a371b341b49097402130b1a5b0739073b062a152605252b6b276b573b273b173507376b2b371b397b276b1a575a3b573b273b17375639740321053bab39763979673b573907397402130632032104031752163212130a287a187a17390736073637143718271327175317031))).map Grid.toRows)
private def box27688_13_gram9_run0 : Option (Grid 12) := box27688_13_gram9_run0Rows.map Grid.ofRows
private theorem box27688_13_gram9_run0_eq : (box27688_13_gram8_left.bind (run row27688Orientation.signs 32 0xb310b3a7b1a7b397b1a5b174b7a3b793b073b062a152b7a1b2a152a1a371b341b49097402130b1a5b0739073b062a152605252b6b276b573b273b173507376b2b371b397b276b1a575a3b573b273b17375639740321053bab39763979673b573907397402130632032104031752163212130a287a187a17390736073637143718271327175317031)) = box27688_13_gram9_run0 := by decide +kernel

private def box27688_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram9_run0.bind (run row27688Orientation.signs 32 0xb310b3a7b1a7b397b1a5b174b7a3b793b073b062a152b7a1b2a152a1a371b341b49097402130b1a5b0739073b062a152605252b6b276b573b273b173507376b2b371b397b276b1a5))).map Grid.toRows)
private def box27688_13_gram9_run32 : Option (Grid 12) := box27688_13_gram9_run32Rows.map Grid.ofRows
private theorem box27688_13_gram9_run32_eq : (box27688_13_gram9_run0.bind (run row27688Orientation.signs 32 0xb310b3a7b1a7b397b1a5b174b7a3b793b073b062a152b7a1b2a152a1a371b341b49097402130b1a5b0739073b062a152605252b6b276b573b273b173507376b2b371b397b276b1a5)) = box27688_13_gram9_run32 := by decide +kernel

private def box27688_13_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram9_run32.bind (run row27688Orientation.signs 4 0xb310b3a7b1a7b397))).map Grid.toRows)
private def box27688_13_gram9_run64 : Option (Grid 12) := box27688_13_gram9_run64Rows.map Grid.ofRows
private theorem box27688_13_gram9_run64_eq : (box27688_13_gram9_run32.bind (run row27688Orientation.signs 4 0xb310b3a7b1a7b397)) = box27688_13_gram9_run64 := by decide +kernel

private theorem box27688_13_gram9_run : box27688_13_gram8_left.bind (run row27688Orientation.signs 68 0xb310b3a7b1a7b397b1a5b174b7a3b793b073b062a152b7a1b2a152a1a371b341b49097402130b1a5b0739073b062a152605252b6b276b573b273b173507376b2b371b397b276b1a575a3b573b273b17375639740321053bab39763979673b573907397402130632032104031752163212130a287a187a17390736073637143718271327175317031) = box27688_13_gram9_run64 :=
  run_from_eq row27688Orientation.signs 32 36 0xb310b3a7b1a7b397b1a5b174b7a3b793b073b062a152b7a1b2a152a1a371b341b49097402130b1a5b0739073b062a152605252b6b276b573b273b173507376b2b371b397b276b1a575a3b573b273b17375639740321053bab39763979673b573907397402130632032104031752163212130a287a187a17390736073637143718271327175317031 box27688_13_gram9_run0_eq (run_from_eq row27688Orientation.signs 32 4 0xb310b3a7b1a7b397b1a5b174b7a3b793b073b062a152b7a1b2a152a1a371b341b49097402130b1a5b0739073b062a152605252b6b276b573b273b173507376b2b371b397b276b1a5 box27688_13_gram9_run32_eq (box27688_13_gram9_run64_eq))

def box27688_13_gram9 : Tree 12 := .close 68 0xb310b3a7b1a7b397b1a5b174b7a3b793b073b062a152b7a1b2a152a1a371b341b49097402130b1a5b0739073b062a152605252b6b276b573b273b173507376b2b371b397b276b1a575a3b573b273b17375639740321053bab39763979673b573907397402130632032104031752163212130a287a187a17390736073637143718271327175317031
private theorem box27688_13_gram9_checked : box27688_13_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram9_run (by decide +kernel)

private def box27688_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram8_right.bind (run row27688Orientation.signs 32 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276b1a5b7a375a39673b273b173a15276327532b571a471b3718271a341637053ba63b981a7b397a28752b6b1a5b7a375a39673b273b1736073a1527532b571a471b371a37182716370974063b981a752b6b276b1a59673b573b273607376b2a1527532b37152b6b276b1a5b573b273b173b39775a39073756376b2b3716370974063b9b397b276b1a59673b573907360737563b3719740213063b9b397b1a596739073b571b3714031637032709740b1a5b573b173a17390737563637143717031))).map Grid.toRows)
private def box27688_13_gram10_run0 : Option (Grid 12) := box27688_13_gram10_run0Rows.map Grid.ofRows
private theorem box27688_13_gram10_run0_eq : (box27688_13_gram8_right.bind (run row27688Orientation.signs 32 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276b1a5b7a375a39673b273b173a15276327532b571a471b3718271a341637053ba63b981a7b397a28752b6b1a5b7a375a39673b273b1736073a1527532b571a471b371a37182716370974063b981a752b6b276b1a59673b573b273607376b2a1527532b37152b6b276b1a5b573b273b173b39775a39073756376b2b3716370974063b9b397b276b1a59673b573907360737563b3719740213063b9b397b1a596739073b571b3714031637032709740b1a5b573b173a17390737563637143717031)) = box27688_13_gram10_run0 := by decide +kernel

private def box27688_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram10_run0.bind (run row27688Orientation.signs 32 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276b1a5b7a375a39673b273b173a15276327532b571a471b3718271a341637053ba63b981a7b397a28752b6b1a5b7a375a39673b273b1736073a1527532b571a471b371a37182716370974063b981a752b6b276b1a59673b573b273607376b2a1527532b37152b6b276b1a5b573b273b173b39775a39073756376b2b37163709740))).map Grid.toRows)
private def box27688_13_gram10_run32 : Option (Grid 12) := box27688_13_gram10_run32Rows.map Grid.ofRows
private theorem box27688_13_gram10_run32_eq : (box27688_13_gram10_run0.bind (run row27688Orientation.signs 32 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276b1a5b7a375a39673b273b173a15276327532b571a471b3718271a341637053ba63b981a7b397a28752b6b1a5b7a375a39673b273b1736073a1527532b571a471b371a37182716370974063b981a752b6b276b1a59673b573b273607376b2a1527532b37152b6b276b1a5b573b273b173b39775a39073756376b2b37163709740)) = box27688_13_gram10_run32 := by decide +kernel

private def box27688_13_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram10_run32.bind (run row27688Orientation.signs 32 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276b1a5b7a375a39673b273b173a15276327532b571a471b3718271a341637053ba63b981a7b397a28752b6b1a5b7a375a39673b273b1736073a1527532b571a471))).map Grid.toRows)
private def box27688_13_gram10_run64 : Option (Grid 12) := box27688_13_gram10_run64Rows.map Grid.ofRows
private theorem box27688_13_gram10_run64_eq : (box27688_13_gram10_run32.bind (run row27688Orientation.signs 32 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276b1a5b7a375a39673b273b173a15276327532b571a471b3718271a341637053ba63b981a7b397a28752b6b1a5b7a375a39673b273b1736073a1527532b571a471)) = box27688_13_gram10_run64 := by decide +kernel

private def box27688_13_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram10_run64.bind (run row27688Orientation.signs 32 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276))).map Grid.toRows)
private def box27688_13_gram10_run96 : Option (Grid 12) := box27688_13_gram10_run96Rows.map Grid.ofRows
private theorem box27688_13_gram10_run96_eq : (box27688_13_gram10_run64.bind (run row27688Orientation.signs 32 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276)) = box27688_13_gram10_run96 := by decide +kernel

private def box27688_13_gram10_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram10_run96.bind (run row27688Orientation.signs 11 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3))).map Grid.toRows)
private def box27688_13_gram10_run128 : Option (Grid 12) := box27688_13_gram10_run128Rows.map Grid.ofRows
private theorem box27688_13_gram10_run128_eq : (box27688_13_gram10_run96.bind (run row27688Orientation.signs 11 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3)) = box27688_13_gram10_run128 := by decide +kernel

private theorem box27688_13_gram10_run : box27688_13_gram8_right.bind (run row27688Orientation.signs 139 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276b1a5b7a375a39673b273b173a15276327532b571a471b3718271a341637053ba63b981a7b397a28752b6b1a5b7a375a39673b273b1736073a1527532b571a471b371a37182716370974063b981a752b6b276b1a59673b573b273607376b2a1527532b37152b6b276b1a5b573b273b173b39775a39073756376b2b3716370974063b9b397b276b1a59673b573907360737563b3719740213063b9b397b1a596739073b571b3714031637032709740b1a5b573b173a17390737563637143717031) = box27688_13_gram10_run128 :=
  run_from_eq row27688Orientation.signs 32 107 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276b1a5b7a375a39673b273b173a15276327532b571a471b3718271a341637053ba63b981a7b397a28752b6b1a5b7a375a39673b273b1736073a1527532b571a471b371a37182716370974063b981a752b6b276b1a59673b573b273607376b2a1527532b37152b6b276b1a5b573b273b173b39775a39073756376b2b3716370974063b9b397b276b1a59673b573907360737563b3719740213063b9b397b1a596739073b571b3714031637032709740b1a5b573b173a17390737563637143717031 box27688_13_gram10_run0_eq (run_from_eq row27688Orientation.signs 32 75 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276b1a5b7a375a39673b273b173a15276327532b571a471b3718271a341637053ba63b981a7b397a28752b6b1a5b7a375a39673b273b1736073a1527532b571a471b371a37182716370974063b981a752b6b276b1a59673b573b273607376b2a1527532b37152b6b276b1a5b573b273b173b39775a39073756376b2b37163709740 box27688_13_gram10_run32_eq (run_from_eq row27688Orientation.signs 32 43 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276b1a5b7a375a39673b273b173a15276327532b571a471b3718271a341637053ba63b981a7b397a28752b6b1a5b7a375a39673b273b1736073a1527532b571a471 box27688_13_gram10_run64_eq (run_from_eq row27688Orientation.signs 32 11 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276 box27688_13_gram10_run96_eq (box27688_13_gram10_run128_eq))))

def box27688_13_gram10 : Tree 12 := .close 139 0xb174b7a3b493b341a341b49043b9b397b1a5b094b7a3b493b062a152b2a152a1a471b371a341b431b397a28752b6b276b1a5b7a3b273b173b0736073a1527632b571a471b3718271a34163b981a7b397a28752b6b276b1a5b7a375a39673b273b173a15276327532b571a471b3718271a341637053ba63b981a7b397a28752b6b1a5b7a375a39673b273b1736073a1527532b571a471b371a37182716370974063b981a752b6b276b1a59673b573b273607376b2a1527532b37152b6b276b1a5b573b273b173b39775a39073756376b2b3716370974063b9b397b276b1a59673b573907360737563b3719740213063b9b397b1a596739073b571b3714031637032709740b1a5b573b173a17390737563637143717031
private theorem box27688_13_gram10_checked : box27688_13_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram10_run (by decide +kernel)

def box27688_13_gram8 : Tree 12 := .split 8 0xb19363706320b397a387917360727031 1 7 (-122890995359504) box27688_13_gram9 box27688_13_gram10
private theorem box27688_13_gram8_checked : box27688_13_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram8_run box27688_13_gram8_left_eq box27688_13_gram8_right_eq box27688_13_gram9_checked box27688_13_gram10_checked

private def box27688_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram7_right.bind (run row27688Orientation.signs 25 0x528752b6b26575a3b2a3b5738273321085a753a7b3975287b375a37575a39740213053a7a387a28782739073327175317031))).map Grid.toRows)
private def box27688_13_gram11_run0 : Option (Grid 12) := box27688_13_gram11_run0Rows.map Grid.ofRows
private theorem box27688_13_gram11_run0_eq : (box27688_13_gram7_right.bind (run row27688Orientation.signs 25 0x528752b6b26575a3b2a3b5738273321085a753a7b3975287b375a37575a39740213053a7a387a28782739073327175317031)) = box27688_13_gram11_run0 := by decide +kernel

private theorem box27688_13_gram11_run : box27688_13_gram7_right.bind (run row27688Orientation.signs 25 0x528752b6b26575a3b2a3b5738273321085a753a7b3975287b375a37575a39740213053a7a387a28782739073327175317031) = box27688_13_gram11_run0 :=
  box27688_13_gram11_run0_eq

def box27688_13_gram11 : Tree 12 := .close 25 0x528752b6b26575a3b2a3b5738273321085a753a7b3975287b375a37575a39740213053a7a387a28782739073327175317031
private theorem box27688_13_gram11_checked : box27688_13_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram11_run (by decide +kernel)

def box27688_13_gram7 : Tree 12 := .split 5 0x97404031437143707031 3 7 (37356914727234) box27688_13_gram8 box27688_13_gram11
private theorem box27688_13_gram7_checked : box27688_13_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram7_run box27688_13_gram7_left_eq box27688_13_gram7_right_eq box27688_13_gram8_checked box27688_13_gram11_checked

def box27688_13_gram5 : Tree 12 := .split 0 0x0 1 7 (-130571807061657) box27688_13_gram6 box27688_13_gram7
private theorem box27688_13_gram5_checked : box27688_13_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram5_run box27688_13_gram5_left_eq box27688_13_gram5_right_eq box27688_13_gram6_checked box27688_13_gram7_checked

private def box27688_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531))).map Grid.toRows)
private def box27688_13_gram12_run0 : Option (Grid 12) := box27688_13_gram12_run0Rows.map Grid.ofRows
private theorem box27688_13_gram12_run0_eq : (box27688_13_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531)) = box27688_13_gram12_run0 := by decide +kernel

private theorem box27688_13_gram12_run : box27688_13_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531) = box27688_13_gram12_run0 :=
  box27688_13_gram12_run0_eq

def box27688_13_gram12 : Tree 12 := .close 3 0x75a3a3877531
private theorem box27688_13_gram12_checked : box27688_13_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram12_run (by decide +kernel)

def box27688_13_gram4 : Tree 12 := .split 0 0x0 3 7 (47031537352140) box27688_13_gram5 box27688_13_gram12
private theorem box27688_13_gram4_checked : box27688_13_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram4_run box27688_13_gram4_left_eq box27688_13_gram4_right_eq box27688_13_gram5_checked box27688_13_gram12_checked

def box27688_13_gram2 : Tree 12 := .split 0 0x0 1 7 (-145933430465963) box27688_13_gram3 box27688_13_gram4
private theorem box27688_13_gram2_checked : box27688_13_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram2_run box27688_13_gram2_left_eq box27688_13_gram2_right_eq box27688_13_gram3_checked box27688_13_gram4_checked

private def box27688_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram1_right.bind (run row27688Orientation.signs 7 0x2075528382733271753173217130))).map Grid.toRows)
private def box27688_13_gram13_run0 : Option (Grid 12) := box27688_13_gram13_run0Rows.map Grid.ofRows
private theorem box27688_13_gram13_run0_eq : (box27688_13_gram1_right.bind (run row27688Orientation.signs 7 0x2075528382733271753173217130)) = box27688_13_gram13_run0 := by decide +kernel

private theorem box27688_13_gram13_run : box27688_13_gram1_right.bind (run row27688Orientation.signs 7 0x2075528382733271753173217130) = box27688_13_gram13_run0 :=
  box27688_13_gram13_run0_eq

def box27688_13_gram13 : Tree 12 := .close 7 0x2075528382733271753173217130
private theorem box27688_13_gram13_checked : box27688_13_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram13_run (by decide +kernel)

def box27688_13_gram1 : Tree 12 := .split 9 0x3210213032102130a2878271327170417531 3 7 (66380782601953) box27688_13_gram2 box27688_13_gram13
theorem box27688_13_gram1_checked : box27688_13_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram1_run box27688_13_gram1_left_eq box27688_13_gram1_right_eq box27688_13_gram2_checked box27688_13_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
