module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11982_10_start : Option (Grid 12) := box11982_10_startRows.map Grid.ofRows
private theorem box11982_10_start_eq : (some (angleStart row11982Pattern row11982Cuts (207482242207841, 207851678114774))) = box11982_10_start := by decide +kernel

private def box11982_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_start.bind (run row11982Orientation.signs 24 0x763270325032213053b7b376b276327692b5b2637063b372607276323276b2637063b372607276326173b26340313270))).map Grid.toRows)
private def box11982_10_gram0_run0 : Option (Grid 12) := box11982_10_gram0_run0Rows.map Grid.ofRows
private theorem box11982_10_gram0_run0_eq : (box11982_10_start.bind (run row11982Orientation.signs 24 0x763270325032213053b7b376b276327692b5b2637063b372607276323276b2637063b372607276326173b26340313270)) = box11982_10_gram0_run0 := by decide +kernel

private theorem box11982_10_gram0_run : box11982_10_start.bind (run row11982Orientation.signs 24 0x763270325032213053b7b376b276327692b5b2637063b372607276323276b2637063b372607276326173b26340313270) = box11982_10_gram0_run0 :=
  box11982_10_gram0_run0_eq

private def box11982_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram0_run0 0 0 0 5 (107386578884923) false).map Grid.toRows)
private def box11982_10_gram0_left : Option (Grid 12) := box11982_10_gram0_leftRows.map Grid.ofRows
private theorem box11982_10_gram0_left_eq : splitChild? row11982Orientation.signs box11982_10_gram0_run0 0 0 0 5 (107386578884923) false = box11982_10_gram0_left := by decide +kernel

private def box11982_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram0_run0 0 0 0 5 (107386578884923) true).map Grid.toRows)
private def box11982_10_gram0_right : Option (Grid 12) := box11982_10_gram0_rightRows.map Grid.ofRows
private theorem box11982_10_gram0_right_eq : splitChild? row11982Orientation.signs box11982_10_gram0_run0 0 0 0 5 (107386578884923) true = box11982_10_gram0_right := by decide +kernel

private theorem box11982_10_gram1_run : box11982_10_gram0_left.bind (run row11982Orientation.signs 0 0x0) = box11982_10_gram0_left :=
  run_from_zero row11982Orientation.signs 0 box11982_10_gram0_left

private def box11982_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram0_left 0 0 3 5 (-131620549605194) false).map Grid.toRows)
private def box11982_10_gram1_left : Option (Grid 12) := box11982_10_gram1_leftRows.map Grid.ofRows
private theorem box11982_10_gram1_left_eq : splitChild? row11982Orientation.signs box11982_10_gram0_left 0 0 3 5 (-131620549605194) false = box11982_10_gram1_left := by decide +kernel

private def box11982_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram0_left 0 0 3 5 (-131620549605194) true).map Grid.toRows)
private def box11982_10_gram1_right : Option (Grid 12) := box11982_10_gram1_rightRows.map Grid.ofRows
private theorem box11982_10_gram1_right_eq : splitChild? row11982Orientation.signs box11982_10_gram0_left 0 0 3 5 (-131620549605194) true = box11982_10_gram1_right := by decide +kernel

private theorem box11982_10_gram2_run : box11982_10_gram1_left.bind (run row11982Orientation.signs 0 0x0) = box11982_10_gram1_left :=
  run_from_zero row11982Orientation.signs 0 box11982_10_gram1_left

private def box11982_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram1_left 0 0 0 5 (65896148874586) false).map Grid.toRows)
private def box11982_10_gram2_left : Option (Grid 12) := box11982_10_gram2_leftRows.map Grid.ofRows
private theorem box11982_10_gram2_left_eq : splitChild? row11982Orientation.signs box11982_10_gram1_left 0 0 0 5 (65896148874586) false = box11982_10_gram2_left := by decide +kernel

private def box11982_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram1_left 0 0 0 5 (65896148874586) true).map Grid.toRows)
private def box11982_10_gram2_right : Option (Grid 12) := box11982_10_gram2_rightRows.map Grid.ofRows
private theorem box11982_10_gram2_right_eq : splitChild? row11982Orientation.signs box11982_10_gram1_left 0 0 0 5 (65896148874586) true = box11982_10_gram2_right := by decide +kernel

private theorem box11982_10_gram3_run : box11982_10_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_10_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_10_gram2_left

private def box11982_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram2_left 0 0 3 5 (-169736113859984) false).map Grid.toRows)
private def box11982_10_gram3_left : Option (Grid 12) := box11982_10_gram3_leftRows.map Grid.ofRows
private theorem box11982_10_gram3_left_eq : splitChild? row11982Orientation.signs box11982_10_gram2_left 0 0 3 5 (-169736113859984) false = box11982_10_gram3_left := by decide +kernel

private def box11982_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram2_left 0 0 3 5 (-169736113859984) true).map Grid.toRows)
private def box11982_10_gram3_right : Option (Grid 12) := box11982_10_gram3_rightRows.map Grid.ofRows
private theorem box11982_10_gram3_right_eq : splitChild? row11982Orientation.signs box11982_10_gram2_left 0 0 3 5 (-169736113859984) true = box11982_10_gram3_right := by decide +kernel

private def box11982_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram3_left.bind (run row11982Orientation.signs 32 0x61b9619891b5b19591a4a1835183b172b13291323250915081502130531090b6a9869286b376b27672a56085a875a3758275826551838073b263b0638753a253937291725362b062a6527652b352973287327132513270326032503232506130213063a89286b27692b572a58275b173b2638753a25365725372a6527652b352603250329041403181704350325096b572a58753a2538253705365325032403143503250))).map Grid.toRows)
private def box11982_10_gram4_run0 : Option (Grid 12) := box11982_10_gram4_run0Rows.map Grid.ofRows
private theorem box11982_10_gram4_run0_eq : (box11982_10_gram3_left.bind (run row11982Orientation.signs 32 0x61b9619891b5b19591a4a1835183b172b13291323250915081502130531090b6a9869286b376b27672a56085a875a3758275826551838073b263b0638753a253937291725362b062a6527652b352973287327132513270326032503232506130213063a89286b27692b572a58275b173b2638753a25365725372a6527652b352603250329041403181704350325096b572a58753a2538253705365325032403143503250)) = box11982_10_gram4_run0 := by decide +kernel

private def box11982_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram4_run0.bind (run row11982Orientation.signs 32 0x61b9619891b5b19591a4a1835183b172b13291323250915081502130531090b6a9869286b376b27672a56085a875a3758275826551838073b263b0638753a253937291725362b062a6527652b352973287327132513270326032503232506130213063a8))).map Grid.toRows)
private def box11982_10_gram4_run32 : Option (Grid 12) := box11982_10_gram4_run32Rows.map Grid.ofRows
private theorem box11982_10_gram4_run32_eq : (box11982_10_gram4_run0.bind (run row11982Orientation.signs 32 0x61b9619891b5b19591a4a1835183b172b13291323250915081502130531090b6a9869286b376b27672a56085a875a3758275826551838073b263b0638753a253937291725362b062a6527652b352973287327132513270326032503232506130213063a8)) = box11982_10_gram4_run32 := by decide +kernel

private def box11982_10_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram4_run32.bind (run row11982Orientation.signs 18 0x61b9619891b5b19591a4a1835183b172b13291323250915081502130531090b6a9869286))).map Grid.toRows)
private def box11982_10_gram4_run64 : Option (Grid 12) := box11982_10_gram4_run64Rows.map Grid.ofRows
private theorem box11982_10_gram4_run64_eq : (box11982_10_gram4_run32.bind (run row11982Orientation.signs 18 0x61b9619891b5b19591a4a1835183b172b13291323250915081502130531090b6a9869286)) = box11982_10_gram4_run64 := by decide +kernel

private theorem box11982_10_gram4_run : box11982_10_gram3_left.bind (run row11982Orientation.signs 82 0x61b9619891b5b19591a4a1835183b172b13291323250915081502130531090b6a9869286b376b27672a56085a875a3758275826551838073b263b0638753a253937291725362b062a6527652b352973287327132513270326032503232506130213063a89286b27692b572a58275b173b2638753a25365725372a6527652b352603250329041403181704350325096b572a58753a2538253705365325032403143503250) = box11982_10_gram4_run64 :=
  run_from_eq row11982Orientation.signs 32 50 0x61b9619891b5b19591a4a1835183b172b13291323250915081502130531090b6a9869286b376b27672a56085a875a3758275826551838073b263b0638753a253937291725362b062a6527652b352973287327132513270326032503232506130213063a89286b27692b572a58275b173b2638753a25365725372a6527652b352603250329041403181704350325096b572a58753a2538253705365325032403143503250 box11982_10_gram4_run0_eq (run_from_eq row11982Orientation.signs 32 18 0x61b9619891b5b19591a4a1835183b172b13291323250915081502130531090b6a9869286b376b27672a56085a875a3758275826551838073b263b0638753a253937291725362b062a6527652b352973287327132513270326032503232506130213063a8 box11982_10_gram4_run32_eq (box11982_10_gram4_run64_eq))

def box11982_10_gram4 : Tree 12 := .close 82 0x61b9619891b5b19591a4a1835183b172b13291323250915081502130531090b6a9869286b376b27672a56085a875a3758275826551838073b263b0638753a253937291725362b062a6527652b352973287327132513270326032503232506130213063a89286b27692b572a58275b173b2638753a25365725372a6527652b352603250329041403181704350325096b572a58753a2538253705365325032403143503250
private theorem box11982_10_gram4_checked : box11982_10_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box11982_10_gram4_run (by decide +kernel)

private def box11982_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram3_right.bind (run row11982Orientation.signs 2 0xa3756573))).map Grid.toRows)
private def box11982_10_gram5_run0 : Option (Grid 12) := box11982_10_gram5_run0Rows.map Grid.ofRows
private theorem box11982_10_gram5_run0_eq : (box11982_10_gram3_right.bind (run row11982Orientation.signs 2 0xa3756573)) = box11982_10_gram5_run0 := by decide +kernel

private theorem box11982_10_gram5_run : box11982_10_gram3_right.bind (run row11982Orientation.signs 2 0xa3756573) = box11982_10_gram5_run0 :=
  box11982_10_gram5_run0_eq

private def box11982_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram5_run0 0 0 0 5 (45150933869418) false).map Grid.toRows)
private def box11982_10_gram5_left : Option (Grid 12) := box11982_10_gram5_leftRows.map Grid.ofRows
private theorem box11982_10_gram5_left_eq : splitChild? row11982Orientation.signs box11982_10_gram5_run0 0 0 0 5 (45150933869418) false = box11982_10_gram5_left := by decide +kernel

private def box11982_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram5_run0 0 0 0 5 (45150933869418) true).map Grid.toRows)
private def box11982_10_gram5_right : Option (Grid 12) := box11982_10_gram5_rightRows.map Grid.ofRows
private theorem box11982_10_gram5_right_eq : splitChild? row11982Orientation.signs box11982_10_gram5_run0 0 0 0 5 (45150933869418) true = box11982_10_gram5_right := by decide +kernel

private def box11982_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram5_left.bind (run row11982Orientation.signs 1 0x5120))).map Grid.toRows)
private def box11982_10_gram6_run0 : Option (Grid 12) := box11982_10_gram6_run0Rows.map Grid.ofRows
private theorem box11982_10_gram6_run0_eq : (box11982_10_gram5_left.bind (run row11982Orientation.signs 1 0x5120)) = box11982_10_gram6_run0 := by decide +kernel

private theorem box11982_10_gram6_run : box11982_10_gram5_left.bind (run row11982Orientation.signs 1 0x5120) = box11982_10_gram6_run0 :=
  box11982_10_gram6_run0_eq

private def box11982_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram6_run0 0 0 3 5 (-150678331732589) false).map Grid.toRows)
private def box11982_10_gram6_left : Option (Grid 12) := box11982_10_gram6_leftRows.map Grid.ofRows
private theorem box11982_10_gram6_left_eq : splitChild? row11982Orientation.signs box11982_10_gram6_run0 0 0 3 5 (-150678331732589) false = box11982_10_gram6_left := by decide +kernel

private def box11982_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram6_run0 0 0 3 5 (-150678331732589) true).map Grid.toRows)
private def box11982_10_gram6_right : Option (Grid 12) := box11982_10_gram6_rightRows.map Grid.ofRows
private theorem box11982_10_gram6_right_eq : splitChild? row11982Orientation.signs box11982_10_gram6_run0 0 0 3 5 (-150678331732589) true = box11982_10_gram6_right := by decide +kernel

private def box11982_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram6_left.bind (run row11982Orientation.signs 22 0x91a451a4a183815051a4a183815051a4a183a253a053513281702130a875a375827582738073875370323250))).map Grid.toRows)
private def box11982_10_gram7_run0 : Option (Grid 12) := box11982_10_gram7_run0Rows.map Grid.ofRows
private theorem box11982_10_gram7_run0_eq : (box11982_10_gram6_left.bind (run row11982Orientation.signs 22 0x91a451a4a183815051a4a183815051a4a183a253a053513281702130a875a375827582738073875370323250)) = box11982_10_gram7_run0 := by decide +kernel

private theorem box11982_10_gram7_run : box11982_10_gram6_left.bind (run row11982Orientation.signs 22 0x91a451a4a183815051a4a183815051a4a183a253a053513281702130a875a375827582738073875370323250) = box11982_10_gram7_run0 :=
  box11982_10_gram7_run0_eq

private def box11982_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram7_run0 0 0 0 5 (34778326366834) false).map Grid.toRows)
private def box11982_10_gram7_left : Option (Grid 12) := box11982_10_gram7_leftRows.map Grid.ofRows
private theorem box11982_10_gram7_left_eq : splitChild? row11982Orientation.signs box11982_10_gram7_run0 0 0 0 5 (34778326366834) false = box11982_10_gram7_left := by decide +kernel

private def box11982_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram7_run0 0 0 0 5 (34778326366834) true).map Grid.toRows)
private def box11982_10_gram7_right : Option (Grid 12) := box11982_10_gram7_rightRows.map Grid.ofRows
private theorem box11982_10_gram7_right_eq : splitChild? row11982Orientation.signs box11982_10_gram7_run0 0 0 0 5 (34778326366834) true = box11982_10_gram7_right := by decide +kernel

private def box11982_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram7_left.bind (run row11982Orientation.signs 32 0x2194915454a342a342939372915292519231432154a097609350213051203210928690856085703260326571965142519051705140519041823154a042508150213051203210a075915276326132703240a121303210928696b5a075a15461726532705121505120))).map Grid.toRows)
private def box11982_10_gram8_run0 : Option (Grid 12) := box11982_10_gram8_run0Rows.map Grid.ofRows
private theorem box11982_10_gram8_run0_eq : (box11982_10_gram7_left.bind (run row11982Orientation.signs 32 0x2194915454a342a342939372915292519231432154a097609350213051203210928690856085703260326571965142519051705140519041823154a042508150213051203210a075915276326132703240a121303210928696b5a075a15461726532705121505120)) = box11982_10_gram8_run0 := by decide +kernel

private def box11982_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram8_run0.bind (run row11982Orientation.signs 20 0x2194915454a342a342939372915292519231432154a0976093502130512032109286908560857032))).map Grid.toRows)
private def box11982_10_gram8_run32 : Option (Grid 12) := box11982_10_gram8_run32Rows.map Grid.ofRows
private theorem box11982_10_gram8_run32_eq : (box11982_10_gram8_run0.bind (run row11982Orientation.signs 20 0x2194915454a342a342939372915292519231432154a0976093502130512032109286908560857032)) = box11982_10_gram8_run32 := by decide +kernel

private theorem box11982_10_gram8_run : box11982_10_gram7_left.bind (run row11982Orientation.signs 52 0x2194915454a342a342939372915292519231432154a097609350213051203210928690856085703260326571965142519051705140519041823154a042508150213051203210a075915276326132703240a121303210928696b5a075a15461726532705121505120) = box11982_10_gram8_run32 :=
  run_from_eq row11982Orientation.signs 32 20 0x2194915454a342a342939372915292519231432154a097609350213051203210928690856085703260326571965142519051705140519041823154a042508150213051203210a075915276326132703240a121303210928696b5a075a15461726532705121505120 box11982_10_gram8_run0_eq (box11982_10_gram8_run32_eq)

def box11982_10_gram8 : Tree 12 := .close 52 0x2194915454a342a342939372915292519231432154a097609350213051203210928690856085703260326571965142519051705140519041823154a042508150213051203210a075915276326132703240a121303210928696b5a075a15461726532705121505120
private theorem box11982_10_gram8_checked : box11982_10_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box11982_10_gram8_run (by decide +kernel)

private def box11982_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram7_right.bind (run row11982Orientation.signs 32 0x61b996a86198b19591a4a693a9639652b13291329251a94192319350b1509150b1309286b376b095a154a673657396519051904163a861986573b062a6529152613254a140a1213063a89286b27696b590856085a075a154a183a6738073a2536172a65276326532703254a13250815021505130))).map Grid.toRows)
private def box11982_10_gram9_run0 : Option (Grid 12) := box11982_10_gram9_run0Rows.map Grid.ofRows
private theorem box11982_10_gram9_run0_eq : (box11982_10_gram7_right.bind (run row11982Orientation.signs 32 0x61b996a86198b19591a4a693a9639652b13291329251a94192319350b1509150b1309286b376b095a154a673657396519051904163a861986573b062a6529152613254a140a1213063a89286b27696b590856085a075a154a183a6738073a2536172a65276326532703254a13250815021505130)) = box11982_10_gram9_run0 := by decide +kernel

private def box11982_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram9_run0.bind (run row11982Orientation.signs 26 0x61b996a86198b19591a4a693a9639652b13291329251a94192319350b1509150b1309286b376b095a154a6736573965190519041))).map Grid.toRows)
private def box11982_10_gram9_run32 : Option (Grid 12) := box11982_10_gram9_run32Rows.map Grid.ofRows
private theorem box11982_10_gram9_run32_eq : (box11982_10_gram9_run0.bind (run row11982Orientation.signs 26 0x61b996a86198b19591a4a693a9639652b13291329251a94192319350b1509150b1309286b376b095a154a6736573965190519041)) = box11982_10_gram9_run32 := by decide +kernel

private theorem box11982_10_gram9_run : box11982_10_gram7_right.bind (run row11982Orientation.signs 58 0x61b996a86198b19591a4a693a9639652b13291329251a94192319350b1509150b1309286b376b095a154a673657396519051904163a861986573b062a6529152613254a140a1213063a89286b27696b590856085a075a154a183a6738073a2536172a65276326532703254a13250815021505130) = box11982_10_gram9_run32 :=
  run_from_eq row11982Orientation.signs 32 26 0x61b996a86198b19591a4a693a9639652b13291329251a94192319350b1509150b1309286b376b095a154a673657396519051904163a861986573b062a6529152613254a140a1213063a89286b27696b590856085a075a154a183a6738073a2536172a65276326532703254a13250815021505130 box11982_10_gram9_run0_eq (box11982_10_gram9_run32_eq)

def box11982_10_gram9 : Tree 12 := .close 58 0x61b996a86198b19591a4a693a9639652b13291329251a94192319350b1509150b1309286b376b095a154a673657396519051904163a861986573b062a6529152613254a140a1213063a89286b27696b590856085a075a154a183a6738073a2536172a65276326532703254a13250815021505130
private theorem box11982_10_gram9_checked : box11982_10_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box11982_10_gram9_run (by decide +kernel)

def box11982_10_gram7 : Tree 12 := .split 22 0x91a451a4a183815051a4a183815051a4a183a253a053513281702130a875a375827582738073875370323250 0 5 (34778326366834) box11982_10_gram8 box11982_10_gram9
private theorem box11982_10_gram7_checked : box11982_10_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box11982_10_gram7_run box11982_10_gram7_left_eq box11982_10_gram7_right_eq box11982_10_gram8_checked box11982_10_gram9_checked

private def box11982_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram6_right.bind (run row11982Orientation.signs 32 0x978670326032905191529031512092868276908591a4a18391527632815021305120321021303210928682762130321021505130518381505183a0536072817096877085a875a3759375657382738753))).map Grid.toRows)
private def box11982_10_gram10_run0 : Option (Grid 12) := box11982_10_gram10_run0Rows.map Grid.ofRows
private theorem box11982_10_gram10_run0_eq : (box11982_10_gram6_right.bind (run row11982Orientation.signs 32 0x978670326032905191529031512092868276908591a4a18391527632815021305120321021303210928682762130321021505130518381505183a0536072817096877085a875a3759375657382738753)) = box11982_10_gram10_run0 := by decide +kernel

private def box11982_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram10_run0.bind (run row11982Orientation.signs 8 0x97867032603290519152903151209286))).map Grid.toRows)
private def box11982_10_gram10_run32 : Option (Grid 12) := box11982_10_gram10_run32Rows.map Grid.ofRows
private theorem box11982_10_gram10_run32_eq : (box11982_10_gram10_run0.bind (run row11982Orientation.signs 8 0x97867032603290519152903151209286)) = box11982_10_gram10_run32 := by decide +kernel

private theorem box11982_10_gram10_run : box11982_10_gram6_right.bind (run row11982Orientation.signs 40 0x978670326032905191529031512092868276908591a4a18391527632815021305120321021303210928682762130321021505130518381505183a0536072817096877085a875a3759375657382738753) = box11982_10_gram10_run32 :=
  run_from_eq row11982Orientation.signs 32 8 0x978670326032905191529031512092868276908591a4a18391527632815021305120321021303210928682762130321021505130518381505183a0536072817096877085a875a3759375657382738753 box11982_10_gram10_run0_eq (box11982_10_gram10_run32_eq)

private def box11982_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram10_run32 0 0 0 5 (34778326366834) false).map Grid.toRows)
private def box11982_10_gram10_left : Option (Grid 12) := box11982_10_gram10_leftRows.map Grid.ofRows
private theorem box11982_10_gram10_left_eq : splitChild? row11982Orientation.signs box11982_10_gram10_run32 0 0 0 5 (34778326366834) false = box11982_10_gram10_left := by decide +kernel

private def box11982_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram10_run32 0 0 0 5 (34778326366834) true).map Grid.toRows)
private def box11982_10_gram10_right : Option (Grid 12) := box11982_10_gram10_rightRows.map Grid.ofRows
private theorem box11982_10_gram10_right_eq : splitChild? row11982Orientation.signs box11982_10_gram10_run32 0 0 0 5 (34778326366834) true = box11982_10_gram10_right := by decide +kernel

private def box11982_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram10_left.bind (run row11982Orientation.signs 8 0xa194a9529152a2519251215051305120))).map Grid.toRows)
private def box11982_10_gram11_run0 : Option (Grid 12) := box11982_10_gram11_run0Rows.map Grid.ofRows
private theorem box11982_10_gram11_run0_eq : (box11982_10_gram10_left.bind (run row11982Orientation.signs 8 0xa194a9529152a2519251215051305120)) = box11982_10_gram11_run0 := by decide +kernel

private theorem box11982_10_gram11_run : box11982_10_gram10_left.bind (run row11982Orientation.signs 8 0xa194a9529152a2519251215051305120) = box11982_10_gram11_run0 :=
  box11982_10_gram11_run0_eq

def box11982_10_gram11 : Tree 12 := .close 8 0xa194a9529152a2519251215051305120
private theorem box11982_10_gram11_checked : box11982_10_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box11982_10_gram11_run (by decide +kernel)

private def box11982_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram10_right.bind (run row11982Orientation.signs 17 0xa194a183915292519231a95093509150928690769085a07597609650815021505130))).map Grid.toRows)
private def box11982_10_gram12_run0 : Option (Grid 12) := box11982_10_gram12_run0Rows.map Grid.ofRows
private theorem box11982_10_gram12_run0_eq : (box11982_10_gram10_right.bind (run row11982Orientation.signs 17 0xa194a183915292519231a95093509150928690769085a07597609650815021505130)) = box11982_10_gram12_run0 := by decide +kernel

private theorem box11982_10_gram12_run : box11982_10_gram10_right.bind (run row11982Orientation.signs 17 0xa194a183915292519231a95093509150928690769085a07597609650815021505130) = box11982_10_gram12_run0 :=
  box11982_10_gram12_run0_eq

def box11982_10_gram12 : Tree 12 := .close 17 0xa194a183915292519231a95093509150928690769085a07597609650815021505130
private theorem box11982_10_gram12_checked : box11982_10_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box11982_10_gram12_run (by decide +kernel)

def box11982_10_gram10 : Tree 12 := .split 40 0x978670326032905191529031512092868276908591a4a18391527632815021305120321021303210928682762130321021505130518381505183a0536072817096877085a875a3759375657382738753 0 5 (34778326366834) box11982_10_gram11 box11982_10_gram12
private theorem box11982_10_gram10_checked : box11982_10_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box11982_10_gram10_run box11982_10_gram10_left_eq box11982_10_gram10_right_eq box11982_10_gram11_checked box11982_10_gram12_checked

def box11982_10_gram6 : Tree 12 := .split 1 0x5120 3 5 (-150678331732589) box11982_10_gram7 box11982_10_gram10
private theorem box11982_10_gram6_checked : box11982_10_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box11982_10_gram6_run box11982_10_gram6_left_eq box11982_10_gram6_right_eq box11982_10_gram7_checked box11982_10_gram10_checked

private theorem box11982_10_gram13_run : box11982_10_gram5_right.bind (run row11982Orientation.signs 0 0x0) = box11982_10_gram5_right :=
  run_from_zero row11982Orientation.signs 0 box11982_10_gram5_right

private def box11982_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram5_right 0 0 3 5 (-150678331732589) false).map Grid.toRows)
private def box11982_10_gram13_left : Option (Grid 12) := box11982_10_gram13_leftRows.map Grid.ofRows
private theorem box11982_10_gram13_left_eq : splitChild? row11982Orientation.signs box11982_10_gram5_right 0 0 3 5 (-150678331732589) false = box11982_10_gram13_left := by decide +kernel

private def box11982_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram5_right 0 0 3 5 (-150678331732589) true).map Grid.toRows)
private def box11982_10_gram13_right : Option (Grid 12) := box11982_10_gram13_rightRows.map Grid.ofRows
private theorem box11982_10_gram13_right_eq : splitChild? row11982Orientation.signs box11982_10_gram5_right 0 0 3 5 (-150678331732589) true = box11982_10_gram13_right := by decide +kernel

private def box11982_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram13_left.bind (run row11982Orientation.signs 32 0x95809560652060989065905454a3605240a165719651a0519051904160314321617042106198a154915421539152605254a140a1657196512150619842a591a451a4a154a1837183a2539172607254a0658061702150813071309786928696b59085a875a37582758175a075518370838273817380738753a05370536052763265324031435032505130))).map Grid.toRows)
private def box11982_10_gram14_run0 : Option (Grid 12) := box11982_10_gram14_run0Rows.map Grid.ofRows
private theorem box11982_10_gram14_run0_eq : (box11982_10_gram13_left.bind (run row11982Orientation.signs 32 0x95809560652060989065905454a3605240a165719651a0519051904160314321617042106198a154915421539152605254a140a1657196512150619842a591a451a4a154a1837183a2539172607254a0658061702150813071309786928696b59085a875a37582758175a075518370838273817380738753a05370536052763265324031435032505130)) = box11982_10_gram14_run0 := by decide +kernel

private def box11982_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram14_run0.bind (run row11982Orientation.signs 32 0x95809560652060989065905454a3605240a165719651a0519051904160314321617042106198a154915421539152605254a140a1657196512150619842a591a451a4a154a1837183a253))).map Grid.toRows)
private def box11982_10_gram14_run32 : Option (Grid 12) := box11982_10_gram14_run32Rows.map Grid.ofRows
private theorem box11982_10_gram14_run32_eq : (box11982_10_gram14_run0.bind (run row11982Orientation.signs 32 0x95809560652060989065905454a3605240a165719651a0519051904160314321617042106198a154915421539152605254a140a1657196512150619842a591a451a4a154a1837183a253)) = box11982_10_gram14_run32 := by decide +kernel

private def box11982_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram14_run32.bind (run row11982Orientation.signs 5 0x95809560652060989065))).map Grid.toRows)
private def box11982_10_gram14_run64 : Option (Grid 12) := box11982_10_gram14_run64Rows.map Grid.ofRows
private theorem box11982_10_gram14_run64_eq : (box11982_10_gram14_run32.bind (run row11982Orientation.signs 5 0x95809560652060989065)) = box11982_10_gram14_run64 := by decide +kernel

private theorem box11982_10_gram14_run : box11982_10_gram13_left.bind (run row11982Orientation.signs 69 0x95809560652060989065905454a3605240a165719651a0519051904160314321617042106198a154915421539152605254a140a1657196512150619842a591a451a4a154a1837183a2539172607254a0658061702150813071309786928696b59085a875a37582758175a075518370838273817380738753a05370536052763265324031435032505130) = box11982_10_gram14_run64 :=
  run_from_eq row11982Orientation.signs 32 37 0x95809560652060989065905454a3605240a165719651a0519051904160314321617042106198a154915421539152605254a140a1657196512150619842a591a451a4a154a1837183a2539172607254a0658061702150813071309786928696b59085a875a37582758175a075518370838273817380738753a05370536052763265324031435032505130 box11982_10_gram14_run0_eq (run_from_eq row11982Orientation.signs 32 5 0x95809560652060989065905454a3605240a165719651a0519051904160314321617042106198a154915421539152605254a140a1657196512150619842a591a451a4a154a1837183a253 box11982_10_gram14_run32_eq (box11982_10_gram14_run64_eq))

def box11982_10_gram14 : Tree 12 := .close 69 0x95809560652060989065905454a3605240a165719651a0519051904160314321617042106198a154915421539152605254a140a1657196512150619842a591a451a4a154a1837183a2539172607254a0658061702150813071309786928696b59085a875a37582758175a075518370838273817380738753a05370536052763265324031435032505130
private theorem box11982_10_gram14_checked : box11982_10_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box11982_10_gram14_run (by decide +kernel)

private def box11982_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram13_right.bind (run row11982Orientation.signs 9 0x5183817096877085a875a375937582738753))).map Grid.toRows)
private def box11982_10_gram15_run0 : Option (Grid 12) := box11982_10_gram15_run0Rows.map Grid.ofRows
private theorem box11982_10_gram15_run0_eq : (box11982_10_gram13_right.bind (run row11982Orientation.signs 9 0x5183817096877085a875a375937582738753)) = box11982_10_gram15_run0 := by decide +kernel

private theorem box11982_10_gram15_run : box11982_10_gram13_right.bind (run row11982Orientation.signs 9 0x5183817096877085a875a375937582738753) = box11982_10_gram15_run0 :=
  box11982_10_gram15_run0_eq

private def box11982_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram15_run0 0 0 0 5 (55523541372002) false).map Grid.toRows)
private def box11982_10_gram15_left : Option (Grid 12) := box11982_10_gram15_leftRows.map Grid.ofRows
private theorem box11982_10_gram15_left_eq : splitChild? row11982Orientation.signs box11982_10_gram15_run0 0 0 0 5 (55523541372002) false = box11982_10_gram15_left := by decide +kernel

private def box11982_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram15_run0 0 0 0 5 (55523541372002) true).map Grid.toRows)
private def box11982_10_gram15_right : Option (Grid 12) := box11982_10_gram15_rightRows.map Grid.ofRows
private theorem box11982_10_gram15_right_eq : splitChild? row11982Orientation.signs box11982_10_gram15_run0 0 0 0 5 (55523541372002) true = box11982_10_gram15_right := by decide +kernel

private theorem box11982_10_gram16_run : box11982_10_gram15_left.bind (run row11982Orientation.signs 0 0x0) = box11982_10_gram15_left :=
  run_from_zero row11982Orientation.signs 0 box11982_10_gram15_left

private def box11982_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram15_left 0 0 3 5 (-141149440668892) false).map Grid.toRows)
private def box11982_10_gram16_left : Option (Grid 12) := box11982_10_gram16_leftRows.map Grid.ofRows
private theorem box11982_10_gram16_left_eq : splitChild? row11982Orientation.signs box11982_10_gram15_left 0 0 3 5 (-141149440668892) false = box11982_10_gram16_left := by decide +kernel

private def box11982_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram15_left 0 0 3 5 (-141149440668892) true).map Grid.toRows)
private def box11982_10_gram16_right : Option (Grid 12) := box11982_10_gram16_rightRows.map Grid.ofRows
private theorem box11982_10_gram16_right_eq : splitChild? row11982Orientation.signs box11982_10_gram15_left 0 0 3 5 (-141149440668892) true = box11982_10_gram16_right := by decide +kernel

private def box11982_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram16_left.bind (run row11982Orientation.signs 20 0xa194a18391529271215092868276a9859785a875a37591a451a4a183718382738753815381505130))).map Grid.toRows)
private def box11982_10_gram17_run0 : Option (Grid 12) := box11982_10_gram17_run0Rows.map Grid.ofRows
private theorem box11982_10_gram17_run0_eq : (box11982_10_gram16_left.bind (run row11982Orientation.signs 20 0xa194a18391529271215092868276a9859785a875a37591a451a4a183718382738753815381505130)) = box11982_10_gram17_run0 := by decide +kernel

private theorem box11982_10_gram17_run : box11982_10_gram16_left.bind (run row11982Orientation.signs 20 0xa194a18391529271215092868276a9859785a875a37591a451a4a183718382738753815381505130) = box11982_10_gram17_run0 :=
  box11982_10_gram17_run0_eq

def box11982_10_gram17 : Tree 12 := .close 20 0xa194a18391529271215092868276a9859785a875a37591a451a4a183718382738753815381505130
private theorem box11982_10_gram17_checked : box11982_10_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box11982_10_gram17_run (by decide +kernel)

private def box11982_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram16_right.bind (run row11982Orientation.signs 16 0xa194a183915281502130321092868276a985a875a37581758273875321505130))).map Grid.toRows)
private def box11982_10_gram18_run0 : Option (Grid 12) := box11982_10_gram18_run0Rows.map Grid.ofRows
private theorem box11982_10_gram18_run0_eq : (box11982_10_gram16_right.bind (run row11982Orientation.signs 16 0xa194a183915281502130321092868276a985a875a37581758273875321505130)) = box11982_10_gram18_run0 := by decide +kernel

private theorem box11982_10_gram18_run : box11982_10_gram16_right.bind (run row11982Orientation.signs 16 0xa194a183915281502130321092868276a985a875a37581758273875321505130) = box11982_10_gram18_run0 :=
  box11982_10_gram18_run0_eq

def box11982_10_gram18 : Tree 12 := .close 16 0xa194a183915281502130321092868276a985a875a37581758273875321505130
private theorem box11982_10_gram18_checked : box11982_10_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box11982_10_gram18_run (by decide +kernel)

def box11982_10_gram16 : Tree 12 := .split 0 0x0 3 5 (-141149440668892) box11982_10_gram17 box11982_10_gram18
private theorem box11982_10_gram16_checked : box11982_10_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box11982_10_gram16_run box11982_10_gram16_left_eq box11982_10_gram16_right_eq box11982_10_gram17_checked box11982_10_gram18_checked

private def box11982_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram15_right.bind (run row11982Orientation.signs 18 0x9052925190519231903191a451a4a18391528150215092868276908551a4a18381505130))).map Grid.toRows)
private def box11982_10_gram19_run0 : Option (Grid 12) := box11982_10_gram19_run0Rows.map Grid.ofRows
private theorem box11982_10_gram19_run0_eq : (box11982_10_gram15_right.bind (run row11982Orientation.signs 18 0x9052925190519231903191a451a4a18391528150215092868276908551a4a18381505130)) = box11982_10_gram19_run0 := by decide +kernel

private theorem box11982_10_gram19_run : box11982_10_gram15_right.bind (run row11982Orientation.signs 18 0x9052925190519231903191a451a4a18391528150215092868276908551a4a18381505130) = box11982_10_gram19_run0 :=
  box11982_10_gram19_run0_eq

def box11982_10_gram19 : Tree 12 := .close 18 0x9052925190519231903191a451a4a18391528150215092868276908551a4a18381505130
private theorem box11982_10_gram19_checked : box11982_10_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box11982_10_gram19_run (by decide +kernel)

def box11982_10_gram15 : Tree 12 := .split 9 0x5183817096877085a875a375937582738753 0 5 (55523541372002) box11982_10_gram16 box11982_10_gram19
private theorem box11982_10_gram15_checked : box11982_10_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box11982_10_gram15_run box11982_10_gram15_left_eq box11982_10_gram15_right_eq box11982_10_gram16_checked box11982_10_gram19_checked

def box11982_10_gram13 : Tree 12 := .split 0 0x0 3 5 (-150678331732589) box11982_10_gram14 box11982_10_gram15
private theorem box11982_10_gram13_checked : box11982_10_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box11982_10_gram13_run box11982_10_gram13_left_eq box11982_10_gram13_right_eq box11982_10_gram14_checked box11982_10_gram15_checked

def box11982_10_gram5 : Tree 12 := .split 2 0xa3756573 0 5 (45150933869418) box11982_10_gram6 box11982_10_gram13
private theorem box11982_10_gram5_checked : box11982_10_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_10_gram5_run box11982_10_gram5_left_eq box11982_10_gram5_right_eq box11982_10_gram6_checked box11982_10_gram13_checked

def box11982_10_gram3 : Tree 12 := .split 0 0x0 3 5 (-169736113859984) box11982_10_gram4 box11982_10_gram5
private theorem box11982_10_gram3_checked : box11982_10_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_10_gram3_run box11982_10_gram3_left_eq box11982_10_gram3_right_eq box11982_10_gram4_checked box11982_10_gram5_checked

private theorem box11982_10_gram20_run : box11982_10_gram2_right.bind (run row11982Orientation.signs 0 0x0) = box11982_10_gram2_right :=
  run_from_zero row11982Orientation.signs 0 box11982_10_gram2_right

private def box11982_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram2_right 0 0 3 5 (-161737120880407) false).map Grid.toRows)
private def box11982_10_gram20_left : Option (Grid 12) := box11982_10_gram20_leftRows.map Grid.ofRows
private theorem box11982_10_gram20_left_eq : splitChild? row11982Orientation.signs box11982_10_gram2_right 0 0 3 5 (-161737120880407) false = box11982_10_gram20_left := by decide +kernel

private def box11982_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram2_right 0 0 3 5 (-161737120880407) true).map Grid.toRows)
private def box11982_10_gram20_right : Option (Grid 12) := box11982_10_gram20_rightRows.map Grid.ofRows
private theorem box11982_10_gram20_right_eq : splitChild? row11982Orientation.signs box11982_10_gram2_right 0 0 3 5 (-161737120880407) true = box11982_10_gram20_right := by decide +kernel

private def box11982_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram20_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_10_gram21_run0 : Option (Grid 12) := box11982_10_gram21_run0Rows.map Grid.ofRows
private theorem box11982_10_gram21_run0_eq : (box11982_10_gram20_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_10_gram21_run0 := by decide +kernel

private theorem box11982_10_gram21_run : box11982_10_gram20_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_10_gram21_run0 :=
  box11982_10_gram21_run0_eq

def box11982_10_gram21 : Tree 12 := .close 1 0x5130
private theorem box11982_10_gram21_checked : box11982_10_gram21.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box11982_10_gram21_run (by decide +kernel)

private def box11982_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram20_right.bind (run row11982Orientation.signs 4 0x8170968787537053))).map Grid.toRows)
private def box11982_10_gram22_run0 : Option (Grid 12) := box11982_10_gram22_run0Rows.map Grid.ofRows
private theorem box11982_10_gram22_run0_eq : (box11982_10_gram20_right.bind (run row11982Orientation.signs 4 0x8170968787537053)) = box11982_10_gram22_run0 := by decide +kernel

private theorem box11982_10_gram22_run : box11982_10_gram20_right.bind (run row11982Orientation.signs 4 0x8170968787537053) = box11982_10_gram22_run0 :=
  box11982_10_gram22_run0_eq

private def box11982_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram22_run0 0 0 0 5 (86641363879754) false).map Grid.toRows)
private def box11982_10_gram22_left : Option (Grid 12) := box11982_10_gram22_leftRows.map Grid.ofRows
private theorem box11982_10_gram22_left_eq : splitChild? row11982Orientation.signs box11982_10_gram22_run0 0 0 0 5 (86641363879754) false = box11982_10_gram22_left := by decide +kernel

private def box11982_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram22_run0 0 0 0 5 (86641363879754) true).map Grid.toRows)
private def box11982_10_gram22_right : Option (Grid 12) := box11982_10_gram22_rightRows.map Grid.ofRows
private theorem box11982_10_gram22_right_eq : splitChild? row11982Orientation.signs box11982_10_gram22_run0 0 0 0 5 (86641363879754) true = box11982_10_gram22_right := by decide +kernel

private def box11982_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram22_left.bind (run row11982Orientation.signs 4 0x6052763265323250))).map Grid.toRows)
private def box11982_10_gram23_run0 : Option (Grid 12) := box11982_10_gram23_run0Rows.map Grid.ofRows
private theorem box11982_10_gram23_run0_eq : (box11982_10_gram22_left.bind (run row11982Orientation.signs 4 0x6052763265323250)) = box11982_10_gram23_run0 := by decide +kernel

private theorem box11982_10_gram23_run : box11982_10_gram22_left.bind (run row11982Orientation.signs 4 0x6052763265323250) = box11982_10_gram23_run0 :=
  box11982_10_gram23_run0_eq

private def box11982_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram23_run0 0 0 3 5 (-146678835242801) false).map Grid.toRows)
private def box11982_10_gram23_left : Option (Grid 12) := box11982_10_gram23_leftRows.map Grid.ofRows
private theorem box11982_10_gram23_left_eq : splitChild? row11982Orientation.signs box11982_10_gram23_run0 0 0 3 5 (-146678835242801) false = box11982_10_gram23_left := by decide +kernel

private def box11982_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram23_run0 0 0 3 5 (-146678835242801) true).map Grid.toRows)
private def box11982_10_gram23_right : Option (Grid 12) := box11982_10_gram23_rightRows.map Grid.ofRows
private theorem box11982_10_gram23_right_eq : splitChild? row11982Orientation.signs box11982_10_gram23_run0 0 0 3 5 (-146678835242801) true = box11982_10_gram23_right := by decide +kernel

private def box11982_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram23_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_10_gram24_run0 : Option (Grid 12) := box11982_10_gram24_run0Rows.map Grid.ofRows
private theorem box11982_10_gram24_run0_eq : (box11982_10_gram23_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_10_gram24_run0 := by decide +kernel

private theorem box11982_10_gram24_run : box11982_10_gram23_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_10_gram24_run0 :=
  box11982_10_gram24_run0_eq

def box11982_10_gram24 : Tree 12 := .close 1 0x5130
private theorem box11982_10_gram24_checked : box11982_10_gram24.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box11982_10_gram24_run (by decide +kernel)

private def box11982_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram23_right.bind (run row11982Orientation.signs 21 0x6198619791a4a18371839172617081309687978692868276a985a875a375718370838273807387537053))).map Grid.toRows)
private def box11982_10_gram25_run0 : Option (Grid 12) := box11982_10_gram25_run0Rows.map Grid.ofRows
private theorem box11982_10_gram25_run0_eq : (box11982_10_gram23_right.bind (run row11982Orientation.signs 21 0x6198619791a4a18371839172617081309687978692868276a985a875a375718370838273807387537053)) = box11982_10_gram25_run0 := by decide +kernel

private theorem box11982_10_gram25_run : box11982_10_gram23_right.bind (run row11982Orientation.signs 21 0x6198619791a4a18371839172617081309687978692868276a985a875a375718370838273807387537053) = box11982_10_gram25_run0 :=
  box11982_10_gram25_run0_eq

def box11982_10_gram25 : Tree 12 := .close 21 0x6198619791a4a18371839172617081309687978692868276a985a875a375718370838273807387537053
private theorem box11982_10_gram25_checked : box11982_10_gram25.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box11982_10_gram25_run (by decide +kernel)

def box11982_10_gram23 : Tree 12 := .split 4 0x6052763265323250 3 5 (-146678835242801) box11982_10_gram24 box11982_10_gram25
private theorem box11982_10_gram23_checked : box11982_10_gram23.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box11982_10_gram23_run box11982_10_gram23_left_eq box11982_10_gram23_right_eq box11982_10_gram24_checked box11982_10_gram25_checked

private def box11982_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram22_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_10_gram26_run0 : Option (Grid 12) := box11982_10_gram26_run0Rows.map Grid.ofRows
private theorem box11982_10_gram26_run0_eq : (box11982_10_gram22_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_10_gram26_run0 := by decide +kernel

private theorem box11982_10_gram26_run : box11982_10_gram22_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_10_gram26_run0 :=
  box11982_10_gram26_run0_eq

def box11982_10_gram26 : Tree 12 := .close 1 0x5130
private theorem box11982_10_gram26_checked : box11982_10_gram26.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box11982_10_gram26_run (by decide +kernel)

def box11982_10_gram22 : Tree 12 := .split 4 0x8170968787537053 0 5 (86641363879754) box11982_10_gram23 box11982_10_gram26
private theorem box11982_10_gram22_checked : box11982_10_gram22.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box11982_10_gram22_run box11982_10_gram22_left_eq box11982_10_gram22_right_eq box11982_10_gram23_checked box11982_10_gram26_checked

def box11982_10_gram20 : Tree 12 := .split 0 0x0 3 5 (-161737120880407) box11982_10_gram21 box11982_10_gram22
private theorem box11982_10_gram20_checked : box11982_10_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_10_gram20_run box11982_10_gram20_left_eq box11982_10_gram20_right_eq box11982_10_gram21_checked box11982_10_gram22_checked

def box11982_10_gram2 : Tree 12 := .split 0 0x0 0 5 (65896148874586) box11982_10_gram3 box11982_10_gram20
private theorem box11982_10_gram2_checked : box11982_10_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_10_gram2_run box11982_10_gram2_left_eq box11982_10_gram2_right_eq box11982_10_gram3_checked box11982_10_gram20_checked

private def box11982_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram1_right.bind (run row11982Orientation.signs 5 0x92b69687937551738753))).map Grid.toRows)
private def box11982_10_gram27_run0 : Option (Grid 12) := box11982_10_gram27_run0Rows.map Grid.ofRows
private theorem box11982_10_gram27_run0_eq : (box11982_10_gram1_right.bind (run row11982Orientation.signs 5 0x92b69687937551738753)) = box11982_10_gram27_run0 := by decide +kernel

private theorem box11982_10_gram27_run : box11982_10_gram1_right.bind (run row11982Orientation.signs 5 0x92b69687937551738753) = box11982_10_gram27_run0 :=
  box11982_10_gram27_run0_eq

private def box11982_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram27_run0 0 0 0 5 (65896148874586) false).map Grid.toRows)
private def box11982_10_gram27_left : Option (Grid 12) := box11982_10_gram27_leftRows.map Grid.ofRows
private theorem box11982_10_gram27_left_eq : splitChild? row11982Orientation.signs box11982_10_gram27_run0 0 0 0 5 (65896148874586) false = box11982_10_gram27_left := by decide +kernel

private def box11982_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram27_run0 0 0 0 5 (65896148874586) true).map Grid.toRows)
private def box11982_10_gram27_right : Option (Grid 12) := box11982_10_gram27_rightRows.map Grid.ofRows
private theorem box11982_10_gram27_right_eq : splitChild? row11982Orientation.signs box11982_10_gram27_run0 0 0 0 5 (65896148874586) true = box11982_10_gram27_right := by decide +kernel

private theorem box11982_10_gram28_run : box11982_10_gram27_left.bind (run row11982Orientation.signs 0 0x0) = box11982_10_gram27_left :=
  run_from_zero row11982Orientation.signs 0 box11982_10_gram27_left

private def box11982_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram27_left 0 0 3 5 (-93504985350404) false).map Grid.toRows)
private def box11982_10_gram28_left : Option (Grid 12) := box11982_10_gram28_leftRows.map Grid.ofRows
private theorem box11982_10_gram28_left_eq : splitChild? row11982Orientation.signs box11982_10_gram27_left 0 0 3 5 (-93504985350404) false = box11982_10_gram28_left := by decide +kernel

private def box11982_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram27_left 0 0 3 5 (-93504985350404) true).map Grid.toRows)
private def box11982_10_gram28_right : Option (Grid 12) := box11982_10_gram28_rightRows.map Grid.ofRows
private theorem box11982_10_gram28_right_eq : splitChild? row11982Orientation.signs box11982_10_gram27_left 0 0 3 5 (-93504985350404) true = box11982_10_gram28_right := by decide +kernel

private def box11982_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram28_left.bind (run row11982Orientation.signs 7 0xa953968782769385a875a3758753))).map Grid.toRows)
private def box11982_10_gram29_run0 : Option (Grid 12) := box11982_10_gram29_run0Rows.map Grid.ofRows
private theorem box11982_10_gram29_run0_eq : (box11982_10_gram28_left.bind (run row11982Orientation.signs 7 0xa953968782769385a875a3758753)) = box11982_10_gram29_run0 := by decide +kernel

private theorem box11982_10_gram29_run : box11982_10_gram28_left.bind (run row11982Orientation.signs 7 0xa953968782769385a875a3758753) = box11982_10_gram29_run0 :=
  box11982_10_gram29_run0_eq

private def box11982_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram29_run0 0 0 0 5 (45150933869418) false).map Grid.toRows)
private def box11982_10_gram29_left : Option (Grid 12) := box11982_10_gram29_leftRows.map Grid.ofRows
private theorem box11982_10_gram29_left_eq : splitChild? row11982Orientation.signs box11982_10_gram29_run0 0 0 0 5 (45150933869418) false = box11982_10_gram29_left := by decide +kernel

private def box11982_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram29_run0 0 0 0 5 (45150933869418) true).map Grid.toRows)
private def box11982_10_gram29_right : Option (Grid 12) := box11982_10_gram29_rightRows.map Grid.ofRows
private theorem box11982_10_gram29_right_eq : splitChild? row11982Orientation.signs box11982_10_gram29_run0 0 0 0 5 (45150933869418) true = box11982_10_gram29_right := by decide +kernel

private def box11982_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram29_left.bind (run row11982Orientation.signs 16 0x925195212130321091a4a1839152815021505130518380737053708581755120))).map Grid.toRows)
private def box11982_10_gram30_run0 : Option (Grid 12) := box11982_10_gram30_run0Rows.map Grid.ofRows
private theorem box11982_10_gram30_run0_eq : (box11982_10_gram29_left.bind (run row11982Orientation.signs 16 0x925195212130321091a4a1839152815021505130518380737053708581755120)) = box11982_10_gram30_run0 := by decide +kernel

private theorem box11982_10_gram30_run : box11982_10_gram29_left.bind (run row11982Orientation.signs 16 0x925195212130321091a4a1839152815021505130518380737053708581755120) = box11982_10_gram30_run0 :=
  box11982_10_gram30_run0_eq

def box11982_10_gram30 : Tree 12 := .close 16 0x925195212130321091a4a1839152815021505130518380737053708581755120
private theorem box11982_10_gram30_checked : box11982_10_gram30.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box11982_10_gram30_run (by decide +kernel)

private theorem box11982_10_gram31_run : box11982_10_gram29_right.bind (run row11982Orientation.signs 0 0x0) = box11982_10_gram29_right :=
  run_from_zero row11982Orientation.signs 0 box11982_10_gram29_right

private def box11982_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram29_right 0 0 3 5 (-112562767477799) false).map Grid.toRows)
private def box11982_10_gram31_left : Option (Grid 12) := box11982_10_gram31_leftRows.map Grid.ofRows
private theorem box11982_10_gram31_left_eq : splitChild? row11982Orientation.signs box11982_10_gram29_right 0 0 3 5 (-112562767477799) false = box11982_10_gram31_left := by decide +kernel

private def box11982_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram29_right 0 0 3 5 (-112562767477799) true).map Grid.toRows)
private def box11982_10_gram31_right : Option (Grid 12) := box11982_10_gram31_rightRows.map Grid.ofRows
private theorem box11982_10_gram31_right_eq : splitChild? row11982Orientation.signs box11982_10_gram29_right 0 0 3 5 (-112562767477799) true = box11982_10_gram31_right := by decide +kernel

private def box11982_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram31_left.bind (run row11982Orientation.signs 32 0x932121303210219791a4a183a9539372917292319721817021979286728591a4a1838273a9539172703281709687978692868276938572857085a875a37582738753))).map Grid.toRows)
private def box11982_10_gram32_run0 : Option (Grid 12) := box11982_10_gram32_run0Rows.map Grid.ofRows
private theorem box11982_10_gram32_run0_eq : (box11982_10_gram31_left.bind (run row11982Orientation.signs 32 0x932121303210219791a4a183a9539372917292319721817021979286728591a4a1838273a9539172703281709687978692868276938572857085a875a37582738753)) = box11982_10_gram32_run0 := by decide +kernel

private def box11982_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram32_run0.bind (run row11982Orientation.signs 1 0x9321))).map Grid.toRows)
private def box11982_10_gram32_run32 : Option (Grid 12) := box11982_10_gram32_run32Rows.map Grid.ofRows
private theorem box11982_10_gram32_run32_eq : (box11982_10_gram32_run0.bind (run row11982Orientation.signs 1 0x9321)) = box11982_10_gram32_run32 := by decide +kernel

private theorem box11982_10_gram32_run : box11982_10_gram31_left.bind (run row11982Orientation.signs 33 0x932121303210219791a4a183a9539372917292319721817021979286728591a4a1838273a9539172703281709687978692868276938572857085a875a37582738753) = box11982_10_gram32_run32 :=
  run_from_eq row11982Orientation.signs 32 1 0x932121303210219791a4a183a9539372917292319721817021979286728591a4a1838273a9539172703281709687978692868276938572857085a875a37582738753 box11982_10_gram32_run0_eq (box11982_10_gram32_run32_eq)

def box11982_10_gram32 : Tree 12 := .close 33 0x932121303210219791a4a183a9539372917292319721817021979286728591a4a1838273a9539172703281709687978692868276938572857085a875a37582738753
private theorem box11982_10_gram32_checked : box11982_10_gram32.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box11982_10_gram32_run (by decide +kernel)

private def box11982_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram31_right.bind (run row11982Orientation.signs 4 0xb087b89696878753))).map Grid.toRows)
private def box11982_10_gram33_run0 : Option (Grid 12) := box11982_10_gram33_run0Rows.map Grid.ofRows
private theorem box11982_10_gram33_run0_eq : (box11982_10_gram31_right.bind (run row11982Orientation.signs 4 0xb087b89696878753)) = box11982_10_gram33_run0 := by decide +kernel

private theorem box11982_10_gram33_run : box11982_10_gram31_right.bind (run row11982Orientation.signs 4 0xb087b89696878753) = box11982_10_gram33_run0 :=
  box11982_10_gram33_run0_eq

def box11982_10_gram33 : Tree 12 := .close 4 0xb087b89696878753
private theorem box11982_10_gram33_checked : box11982_10_gram33.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box11982_10_gram33_run (by decide +kernel)

def box11982_10_gram31 : Tree 12 := .split 0 0x0 3 5 (-112562767477799) box11982_10_gram32 box11982_10_gram33
private theorem box11982_10_gram31_checked : box11982_10_gram31.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box11982_10_gram31_run box11982_10_gram31_left_eq box11982_10_gram31_right_eq box11982_10_gram32_checked box11982_10_gram33_checked

def box11982_10_gram29 : Tree 12 := .split 7 0xa953968782769385a875a3758753 0 5 (45150933869418) box11982_10_gram30 box11982_10_gram31
private theorem box11982_10_gram29_checked : box11982_10_gram29.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box11982_10_gram29_run box11982_10_gram29_left_eq box11982_10_gram29_right_eq box11982_10_gram30_checked box11982_10_gram31_checked

private def box11982_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram28_right.bind (run row11982Orientation.signs 7 0x7386639576859375658365738753))).map Grid.toRows)
private def box11982_10_gram34_run0 : Option (Grid 12) := box11982_10_gram34_run0Rows.map Grid.ofRows
private theorem box11982_10_gram34_run0_eq : (box11982_10_gram28_right.bind (run row11982Orientation.signs 7 0x7386639576859375658365738753)) = box11982_10_gram34_run0 := by decide +kernel

private theorem box11982_10_gram34_run : box11982_10_gram28_right.bind (run row11982Orientation.signs 7 0x7386639576859375658365738753) = box11982_10_gram34_run0 :=
  box11982_10_gram34_run0_eq

def box11982_10_gram34 : Tree 12 := .close 7 0x7386639576859375658365738753
private theorem box11982_10_gram34_checked : box11982_10_gram34.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box11982_10_gram34_run (by decide +kernel)

def box11982_10_gram28 : Tree 12 := .split 0 0x0 3 5 (-93504985350404) box11982_10_gram29 box11982_10_gram34
private theorem box11982_10_gram28_checked : box11982_10_gram28.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box11982_10_gram28_run box11982_10_gram28_left_eq box11982_10_gram28_right_eq box11982_10_gram29_checked box11982_10_gram34_checked

private theorem box11982_10_gram35_run : box11982_10_gram27_right.bind (run row11982Orientation.signs 0 0x0) = box11982_10_gram27_right :=
  run_from_zero row11982Orientation.signs 0 box11982_10_gram27_right

private def box11982_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram27_right 0 0 3 5 (-93504985350404) false).map Grid.toRows)
private def box11982_10_gram35_left : Option (Grid 12) := box11982_10_gram35_leftRows.map Grid.ofRows
private theorem box11982_10_gram35_left_eq : splitChild? row11982Orientation.signs box11982_10_gram27_right 0 0 3 5 (-93504985350404) false = box11982_10_gram35_left := by decide +kernel

private def box11982_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram27_right 0 0 3 5 (-93504985350404) true).map Grid.toRows)
private def box11982_10_gram35_right : Option (Grid 12) := box11982_10_gram35_rightRows.map Grid.ofRows
private theorem box11982_10_gram35_right_eq : splitChild? row11982Orientation.signs box11982_10_gram27_right 0 0 3 5 (-93504985350404) true = box11982_10_gram35_right := by decide +kernel

private def box11982_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram35_left.bind (run row11982Orientation.signs 3 0x968782768753))).map Grid.toRows)
private def box11982_10_gram36_run0 : Option (Grid 12) := box11982_10_gram36_run0Rows.map Grid.ofRows
private theorem box11982_10_gram36_run0_eq : (box11982_10_gram35_left.bind (run row11982Orientation.signs 3 0x968782768753)) = box11982_10_gram36_run0 := by decide +kernel

private theorem box11982_10_gram36_run : box11982_10_gram35_left.bind (run row11982Orientation.signs 3 0x968782768753) = box11982_10_gram36_run0 :=
  box11982_10_gram36_run0_eq

private def box11982_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram36_run0 0 0 0 5 (86641363879754) false).map Grid.toRows)
private def box11982_10_gram36_left : Option (Grid 12) := box11982_10_gram36_leftRows.map Grid.ofRows
private theorem box11982_10_gram36_left_eq : splitChild? row11982Orientation.signs box11982_10_gram36_run0 0 0 0 5 (86641363879754) false = box11982_10_gram36_left := by decide +kernel

private def box11982_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram36_run0 0 0 0 5 (86641363879754) true).map Grid.toRows)
private def box11982_10_gram36_right : Option (Grid 12) := box11982_10_gram36_rightRows.map Grid.ofRows
private theorem box11982_10_gram36_right_eq : splitChild? row11982Orientation.signs box11982_10_gram36_run0 0 0 0 5 (86641363879754) true = box11982_10_gram36_right := by decide +kernel

private theorem box11982_10_gram37_run : box11982_10_gram36_left.bind (run row11982Orientation.signs 0 0x0) = box11982_10_gram36_left :=
  run_from_zero row11982Orientation.signs 0 box11982_10_gram36_left

private def box11982_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram36_left 0 0 3 5 (-112562767477799) false).map Grid.toRows)
private def box11982_10_gram37_left : Option (Grid 12) := box11982_10_gram37_leftRows.map Grid.ofRows
private theorem box11982_10_gram37_left_eq : splitChild? row11982Orientation.signs box11982_10_gram36_left 0 0 3 5 (-112562767477799) false = box11982_10_gram37_left := by decide +kernel

private def box11982_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram36_left 0 0 3 5 (-112562767477799) true).map Grid.toRows)
private def box11982_10_gram37_right : Option (Grid 12) := box11982_10_gram37_rightRows.map Grid.ofRows
private theorem box11982_10_gram37_right_eq : splitChild? row11982Orientation.signs box11982_10_gram36_left 0 0 3 5 (-112562767477799) true = box11982_10_gram37_right := by decide +kernel

private def box11982_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram37_left.bind (run row11982Orientation.signs 23 0x93212130321021979286728591a4a183a953917281708250968797869286827693857285a875a375827387537053))).map Grid.toRows)
private def box11982_10_gram38_run0 : Option (Grid 12) := box11982_10_gram38_run0Rows.map Grid.ofRows
private theorem box11982_10_gram38_run0_eq : (box11982_10_gram37_left.bind (run row11982Orientation.signs 23 0x93212130321021979286728591a4a183a953917281708250968797869286827693857285a875a375827387537053)) = box11982_10_gram38_run0 := by decide +kernel

private theorem box11982_10_gram38_run : box11982_10_gram37_left.bind (run row11982Orientation.signs 23 0x93212130321021979286728591a4a183a953917281708250968797869286827693857285a875a375827387537053) = box11982_10_gram38_run0 :=
  box11982_10_gram38_run0_eq

def box11982_10_gram38 : Tree 12 := .close 23 0x93212130321021979286728591a4a183a953917281708250968797869286827693857285a875a375827387537053
private theorem box11982_10_gram38_checked : box11982_10_gram38.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box11982_10_gram38_run (by decide +kernel)

private def box11982_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram37_right.bind (run row11982Orientation.signs 4 0xb087b89696878753))).map Grid.toRows)
private def box11982_10_gram39_run0 : Option (Grid 12) := box11982_10_gram39_run0Rows.map Grid.ofRows
private theorem box11982_10_gram39_run0_eq : (box11982_10_gram37_right.bind (run row11982Orientation.signs 4 0xb087b89696878753)) = box11982_10_gram39_run0 := by decide +kernel

private theorem box11982_10_gram39_run : box11982_10_gram37_right.bind (run row11982Orientation.signs 4 0xb087b89696878753) = box11982_10_gram39_run0 :=
  box11982_10_gram39_run0_eq

def box11982_10_gram39 : Tree 12 := .close 4 0xb087b89696878753
private theorem box11982_10_gram39_checked : box11982_10_gram39.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box11982_10_gram39_run (by decide +kernel)

def box11982_10_gram37 : Tree 12 := .split 0 0x0 3 5 (-112562767477799) box11982_10_gram38 box11982_10_gram39
private theorem box11982_10_gram37_checked : box11982_10_gram37.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box11982_10_gram37_run box11982_10_gram37_left_eq box11982_10_gram37_right_eq box11982_10_gram38_checked box11982_10_gram39_checked

private theorem box11982_10_gram40_run : box11982_10_gram36_right.bind (run row11982Orientation.signs 0 0x0) = box11982_10_gram36_right :=
  run_from_zero row11982Orientation.signs 0 box11982_10_gram36_right

private def box11982_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram36_right 0 0 3 5 (-112562767477799) false).map Grid.toRows)
private def box11982_10_gram40_left : Option (Grid 12) := box11982_10_gram40_leftRows.map Grid.ofRows
private theorem box11982_10_gram40_left_eq : splitChild? row11982Orientation.signs box11982_10_gram36_right 0 0 3 5 (-112562767477799) false = box11982_10_gram40_left := by decide +kernel

private def box11982_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_10_gram36_right 0 0 3 5 (-112562767477799) true).map Grid.toRows)
private def box11982_10_gram40_right : Option (Grid 12) := box11982_10_gram40_rightRows.map Grid.ofRows
private theorem box11982_10_gram40_right_eq : splitChild? row11982Orientation.signs box11982_10_gram36_right 0 0 3 5 (-112562767477799) true = box11982_10_gram40_right := by decide +kernel

private def box11982_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram40_left.bind (run row11982Orientation.signs 18 0x21979286728591a4a18371838273a9539786827693857285a875a3758175875321505130))).map Grid.toRows)
private def box11982_10_gram41_run0 : Option (Grid 12) := box11982_10_gram41_run0Rows.map Grid.ofRows
private theorem box11982_10_gram41_run0_eq : (box11982_10_gram40_left.bind (run row11982Orientation.signs 18 0x21979286728591a4a18371838273a9539786827693857285a875a3758175875321505130)) = box11982_10_gram41_run0 := by decide +kernel

private theorem box11982_10_gram41_run : box11982_10_gram40_left.bind (run row11982Orientation.signs 18 0x21979286728591a4a18371838273a9539786827693857285a875a3758175875321505130) = box11982_10_gram41_run0 :=
  box11982_10_gram41_run0_eq

def box11982_10_gram41 : Tree 12 := .close 18 0x21979286728591a4a18371838273a9539786827693857285a875a3758175875321505130
private theorem box11982_10_gram41_checked : box11982_10_gram41.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box11982_10_gram41_run (by decide +kernel)

private def box11982_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram40_right.bind (run row11982Orientation.signs 13 0xa194a183a9539172817097867285a37593759365657387537053))).map Grid.toRows)
private def box11982_10_gram42_run0 : Option (Grid 12) := box11982_10_gram42_run0Rows.map Grid.ofRows
private theorem box11982_10_gram42_run0_eq : (box11982_10_gram40_right.bind (run row11982Orientation.signs 13 0xa194a183a9539172817097867285a37593759365657387537053)) = box11982_10_gram42_run0 := by decide +kernel

private theorem box11982_10_gram42_run : box11982_10_gram40_right.bind (run row11982Orientation.signs 13 0xa194a183a9539172817097867285a37593759365657387537053) = box11982_10_gram42_run0 :=
  box11982_10_gram42_run0_eq

def box11982_10_gram42 : Tree 12 := .close 13 0xa194a183a9539172817097867285a37593759365657387537053
private theorem box11982_10_gram42_checked : box11982_10_gram42.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box11982_10_gram42_run (by decide +kernel)

def box11982_10_gram40 : Tree 12 := .split 0 0x0 3 5 (-112562767477799) box11982_10_gram41 box11982_10_gram42
private theorem box11982_10_gram40_checked : box11982_10_gram40.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box11982_10_gram40_run box11982_10_gram40_left_eq box11982_10_gram40_right_eq box11982_10_gram41_checked box11982_10_gram42_checked

def box11982_10_gram36 : Tree 12 := .split 3 0x968782768753 0 5 (86641363879754) box11982_10_gram37 box11982_10_gram40
private theorem box11982_10_gram36_checked : box11982_10_gram36.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box11982_10_gram36_run box11982_10_gram36_left_eq box11982_10_gram36_right_eq box11982_10_gram37_checked box11982_10_gram40_checked

private def box11982_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram35_right.bind (run row11982Orientation.signs 7 0x7386639576859375658365738753))).map Grid.toRows)
private def box11982_10_gram43_run0 : Option (Grid 12) := box11982_10_gram43_run0Rows.map Grid.ofRows
private theorem box11982_10_gram43_run0_eq : (box11982_10_gram35_right.bind (run row11982Orientation.signs 7 0x7386639576859375658365738753)) = box11982_10_gram43_run0 := by decide +kernel

private theorem box11982_10_gram43_run : box11982_10_gram35_right.bind (run row11982Orientation.signs 7 0x7386639576859375658365738753) = box11982_10_gram43_run0 :=
  box11982_10_gram43_run0_eq

def box11982_10_gram43 : Tree 12 := .close 7 0x7386639576859375658365738753
private theorem box11982_10_gram43_checked : box11982_10_gram43.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box11982_10_gram43_run (by decide +kernel)

def box11982_10_gram35 : Tree 12 := .split 0 0x0 3 5 (-93504985350404) box11982_10_gram36 box11982_10_gram43
private theorem box11982_10_gram35_checked : box11982_10_gram35.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box11982_10_gram35_run box11982_10_gram35_left_eq box11982_10_gram35_right_eq box11982_10_gram36_checked box11982_10_gram43_checked

def box11982_10_gram27 : Tree 12 := .split 5 0x92b69687937551738753 0 5 (65896148874586) box11982_10_gram28 box11982_10_gram35
private theorem box11982_10_gram27_checked : box11982_10_gram27.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11982_10_gram27_run box11982_10_gram27_left_eq box11982_10_gram27_right_eq box11982_10_gram28_checked box11982_10_gram35_checked

def box11982_10_gram1 : Tree 12 := .split 0 0x0 3 5 (-131620549605194) box11982_10_gram2 box11982_10_gram27
private theorem box11982_10_gram1_checked : box11982_10_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_10_gram1_run box11982_10_gram1_left_eq box11982_10_gram1_right_eq box11982_10_gram2_checked box11982_10_gram27_checked

private def box11982_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_10_gram0_right.bind (run row11982Orientation.signs 28 0x97309710931070959031938091709750509790867095917290529780968792b6907696b59785908593759075706250626052658087505320))).map Grid.toRows)
private def box11982_10_gram44_run0 : Option (Grid 12) := box11982_10_gram44_run0Rows.map Grid.ofRows
private theorem box11982_10_gram44_run0_eq : (box11982_10_gram0_right.bind (run row11982Orientation.signs 28 0x97309710931070959031938091709750509790867095917290529780968792b6907696b59785908593759075706250626052658087505320)) = box11982_10_gram44_run0 := by decide +kernel

private theorem box11982_10_gram44_run : box11982_10_gram0_right.bind (run row11982Orientation.signs 28 0x97309710931070959031938091709750509790867095917290529780968792b6907696b59785908593759075706250626052658087505320) = box11982_10_gram44_run0 :=
  box11982_10_gram44_run0_eq

def box11982_10_gram44 : Tree 12 := .close 28 0x97309710931070959031938091709750509790867095917290529780968792b6907696b59785908593759075706250626052658087505320
private theorem box11982_10_gram44_checked : box11982_10_gram44.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box11982_10_gram44_run (by decide +kernel)

def box11982_10_gram0 : Tree 12 := .split 24 0x763270325032213053b7b376b276327692b5b2637063b372607276323276b2637063b372607276326173b26340313270 0 5 (107386578884923) box11982_10_gram1 box11982_10_gram44
private theorem box11982_10_gram0_checked : box11982_10_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_10_start = true :=
  Tree.checkToFrom_split_eq box11982_10_gram0_run box11982_10_gram0_left_eq box11982_10_gram0_right_eq box11982_10_gram1_checked box11982_10_gram44_checked

def box11982_10 : CoherenceTree 12 := .box box11982_10_gram0

theorem box11982_10_checked : box11982_10.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11982_10_gram0)
    box11982_10_start_eq box11982_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
