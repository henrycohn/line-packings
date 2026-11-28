module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11137_13_start : Option (Grid 12) := box11137_13_startRows.map Grid.ofRows
private theorem box11137_13_start_eq : (some (angleStart row11137Pattern row11137Cuts (208590549928640, 208959985835573))) = box11137_13_start := by decide +kernel

private def box11137_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_start.bind (run row11137Orientation.signs 9 0x95b795a793a753a7ba7593846384a083a142))).map Grid.toRows)
private def box11137_13_gram0_run0 : Option (Grid 12) := box11137_13_gram0_run0Rows.map Grid.ofRows
private theorem box11137_13_gram0_run0_eq : (box11137_13_start.bind (run row11137Orientation.signs 9 0x95b795a793a753a7ba7593846384a083a142)) = box11137_13_gram0_run0 := by decide +kernel

private theorem box11137_13_gram0_run : box11137_13_start.bind (run row11137Orientation.signs 9 0x95b795a793a753a7ba7593846384a083a142) = box11137_13_gram0_run0 :=
  box11137_13_gram0_run0_eq

private def box11137_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram0_run0 0 0 1 10 (102549809926151) false).map Grid.toRows)
private def box11137_13_gram0_left : Option (Grid 12) := box11137_13_gram0_leftRows.map Grid.ofRows
private theorem box11137_13_gram0_left_eq : splitChild? row11137Orientation.signs box11137_13_gram0_run0 0 0 1 10 (102549809926151) false = box11137_13_gram0_left := by decide +kernel

private def box11137_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram0_run0 0 0 1 10 (102549809926151) true).map Grid.toRows)
private def box11137_13_gram0_right : Option (Grid 12) := box11137_13_gram0_rightRows.map Grid.ofRows
private theorem box11137_13_gram0_right_eq : splitChild? row11137Orientation.signs box11137_13_gram0_run0 0 0 1 10 (102549809926151) true = box11137_13_gram0_right := by decide +kernel

private def box11137_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram0_left.bind (run row11137Orientation.signs 7 0x91a49041402163a781a771a3a641))).map Grid.toRows)
private def box11137_13_gram1_run0 : Option (Grid 12) := box11137_13_gram1_run0Rows.map Grid.ofRows
private theorem box11137_13_gram1_run0_eq : (box11137_13_gram0_left.bind (run row11137Orientation.signs 7 0x91a49041402163a781a771a3a641)) = box11137_13_gram1_run0 := by decide +kernel

private theorem box11137_13_gram1_run : box11137_13_gram0_left.bind (run row11137Orientation.signs 7 0x91a49041402163a781a771a3a641) = box11137_13_gram1_run0 :=
  box11137_13_gram1_run0_eq

private def box11137_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram1_run0 0 0 1 10 (73449294034945) false).map Grid.toRows)
private def box11137_13_gram1_left : Option (Grid 12) := box11137_13_gram1_leftRows.map Grid.ofRows
private theorem box11137_13_gram1_left_eq : splitChild? row11137Orientation.signs box11137_13_gram1_run0 0 0 1 10 (73449294034945) false = box11137_13_gram1_left := by decide +kernel

private def box11137_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram1_run0 0 0 1 10 (73449294034945) true).map Grid.toRows)
private def box11137_13_gram1_right : Option (Grid 12) := box11137_13_gram1_rightRows.map Grid.ofRows
private theorem box11137_13_gram1_right_eq : splitChild? row11137Orientation.signs box11137_13_gram1_run0 0 0 1 10 (73449294034945) true = box11137_13_gram1_right := by decide +kernel

private def box11137_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram1_left.bind (run row11137Orientation.signs 5 0xa164a67363a1a671a641))).map Grid.toRows)
private def box11137_13_gram2_run0 : Option (Grid 12) := box11137_13_gram2_run0Rows.map Grid.ofRows
private theorem box11137_13_gram2_run0_eq : (box11137_13_gram1_left.bind (run row11137Orientation.signs 5 0xa164a67363a1a671a641)) = box11137_13_gram2_run0 := by decide +kernel

private theorem box11137_13_gram2_run : box11137_13_gram1_left.bind (run row11137Orientation.signs 5 0xa164a67363a1a671a641) = box11137_13_gram2_run0 :=
  box11137_13_gram2_run0_eq

def box11137_13_gram2 : Tree 12 := .close 5 0xa164a67363a1a671a641
private theorem box11137_13_gram2_checked : box11137_13_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box11137_13_gram2_run (by decide +kernel)

private def box11137_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram1_right.bind (run row11137Orientation.signs 32 0x64b9b69886a798b4a684986484b986a7b496b694b684a684986484b986a7b496b6949864b671a67184b9b496b694b194986484a3b4937183814343a1b671b3a886a7ba97b1974386b175a64393a151a986a763a7b194a9649164a643a671b39898a793a763a7519761a4a9647183a67151a0509781a371a370a390a1a031))).map Grid.toRows)
private def box11137_13_gram3_run0 : Option (Grid 12) := box11137_13_gram3_run0Rows.map Grid.ofRows
private theorem box11137_13_gram3_run0_eq : (box11137_13_gram1_right.bind (run row11137Orientation.signs 32 0x64b9b69886a798b4a684986484b986a7b496b694b684a684986484b986a7b496b6949864b671a67184b9b496b694b194986484a3b4937183814343a1b671b3a886a7ba97b1974386b175a64393a151a986a763a7b194a9649164a643a671b39898a793a763a7519761a4a9647183a67151a0509781a371a370a390a1a031)) = box11137_13_gram3_run0 := by decide +kernel

private def box11137_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram3_run0.bind (run row11137Orientation.signs 31 0x64b9b69886a798b4a684986484b986a7b496b694b684a684986484b986a7b496b6949864b671a67184b9b496b694b194986484a3b4937183814343a1b671))).map Grid.toRows)
private def box11137_13_gram3_run32 : Option (Grid 12) := box11137_13_gram3_run32Rows.map Grid.ofRows
private theorem box11137_13_gram3_run32_eq : (box11137_13_gram3_run0.bind (run row11137Orientation.signs 31 0x64b9b69886a798b4a684986484b986a7b496b694b684a684986484b986a7b496b6949864b671a67184b9b496b694b194986484a3b4937183814343a1b671)) = box11137_13_gram3_run32 := by decide +kernel

private theorem box11137_13_gram3_run : box11137_13_gram1_right.bind (run row11137Orientation.signs 63 0x64b9b69886a798b4a684986484b986a7b496b694b684a684986484b986a7b496b6949864b671a67184b9b496b694b194986484a3b4937183814343a1b671b3a886a7ba97b1974386b175a64393a151a986a763a7b194a9649164a643a671b39898a793a763a7519761a4a9647183a67151a0509781a371a370a390a1a031) = box11137_13_gram3_run32 :=
  run_from_eq row11137Orientation.signs 32 31 0x64b9b69886a798b4a684986484b986a7b496b694b684a684986484b986a7b496b6949864b671a67184b9b496b694b194986484a3b4937183814343a1b671b3a886a7ba97b1974386b175a64393a151a986a763a7b194a9649164a643a671b39898a793a763a7519761a4a9647183a67151a0509781a371a370a390a1a031 box11137_13_gram3_run0_eq (box11137_13_gram3_run32_eq)

def box11137_13_gram3 : Tree 12 := .close 63 0x64b9b69886a798b4a684986484b986a7b496b694b684a684986484b986a7b496b6949864b671a67184b9b496b694b194986484a3b4937183814343a1b671b3a886a7ba97b1974386b175a64393a151a986a763a7b194a9649164a643a671b39898a793a763a7519761a4a9647183a67151a0509781a371a370a390a1a031
private theorem box11137_13_gram3_checked : box11137_13_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box11137_13_gram3_run (by decide +kernel)

def box11137_13_gram1 : Tree 12 := .split 7 0x91a49041402163a781a771a3a641 1 10 (73449294034945) box11137_13_gram2 box11137_13_gram3
private theorem box11137_13_gram1_checked : box11137_13_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11137_13_gram1_run box11137_13_gram1_left_eq box11137_13_gram1_right_eq box11137_13_gram2_checked box11137_13_gram3_checked

private def box11137_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram0_right.bind (run row11137Orientation.signs 2 0x321051a3))).map Grid.toRows)
private def box11137_13_gram4_run0 : Option (Grid 12) := box11137_13_gram4_run0Rows.map Grid.ofRows
private theorem box11137_13_gram4_run0_eq : (box11137_13_gram0_right.bind (run row11137Orientation.signs 2 0x321051a3)) = box11137_13_gram4_run0 := by decide +kernel

private theorem box11137_13_gram4_run : box11137_13_gram0_right.bind (run row11137Orientation.signs 2 0x321051a3) = box11137_13_gram4_run0 :=
  box11137_13_gram4_run0_eq

private def box11137_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram4_run0 0 0 1 10 (131650325817357) false).map Grid.toRows)
private def box11137_13_gram4_left : Option (Grid 12) := box11137_13_gram4_leftRows.map Grid.ofRows
private theorem box11137_13_gram4_left_eq : splitChild? row11137Orientation.signs box11137_13_gram4_run0 0 0 1 10 (131650325817357) false = box11137_13_gram4_left := by decide +kernel

private def box11137_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram4_run0 0 0 1 10 (131650325817357) true).map Grid.toRows)
private def box11137_13_gram4_right : Option (Grid 12) := box11137_13_gram4_rightRows.map Grid.ofRows
private theorem box11137_13_gram4_right_eq : splitChild? row11137Orientation.signs box11137_13_gram4_run0 0 0 1 10 (131650325817357) true = box11137_13_gram4_right := by decide +kernel

private theorem box11137_13_gram5_run : box11137_13_gram4_left.bind (run row11137Orientation.signs 0 0x0) = box11137_13_gram4_left :=
  run_from_zero row11137Orientation.signs 0 box11137_13_gram4_left

private def box11137_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram4_left 0 0 1 10 (117100067871754) false).map Grid.toRows)
private def box11137_13_gram5_left : Option (Grid 12) := box11137_13_gram5_leftRows.map Grid.ofRows
private theorem box11137_13_gram5_left_eq : splitChild? row11137Orientation.signs box11137_13_gram4_left 0 0 1 10 (117100067871754) false = box11137_13_gram5_left := by decide +kernel

private def box11137_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram4_left 0 0 1 10 (117100067871754) true).map Grid.toRows)
private def box11137_13_gram5_right : Option (Grid 12) := box11137_13_gram5_rightRows.map Grid.ofRows
private theorem box11137_13_gram5_right_eq : splitChild? row11137Orientation.signs box11137_13_gram4_left 0 0 1 10 (117100067871754) true = box11137_13_gram5_right := by decide +kernel

private def box11137_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram5_left.bind (run row11137Orientation.signs 3 0x72a332102140))).map Grid.toRows)
private def box11137_13_gram6_run0 : Option (Grid 12) := box11137_13_gram6_run0Rows.map Grid.ofRows
private theorem box11137_13_gram6_run0_eq : (box11137_13_gram5_left.bind (run row11137Orientation.signs 3 0x72a332102140)) = box11137_13_gram6_run0 := by decide +kernel

private theorem box11137_13_gram6_run : box11137_13_gram5_left.bind (run row11137Orientation.signs 3 0x72a332102140) = box11137_13_gram6_run0 :=
  box11137_13_gram6_run0_eq

private def box11137_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram6_run0 0 0 1 10 (109824938898952) false).map Grid.toRows)
private def box11137_13_gram6_left : Option (Grid 12) := box11137_13_gram6_leftRows.map Grid.ofRows
private theorem box11137_13_gram6_left_eq : splitChild? row11137Orientation.signs box11137_13_gram6_run0 0 0 1 10 (109824938898952) false = box11137_13_gram6_left := by decide +kernel

private def box11137_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram6_run0 0 0 1 10 (109824938898952) true).map Grid.toRows)
private def box11137_13_gram6_right : Option (Grid 12) := box11137_13_gram6_rightRows.map Grid.ofRows
private theorem box11137_13_gram6_right_eq : splitChild? row11137Orientation.signs box11137_13_gram6_run0 0 0 1 10 (109824938898952) true = box11137_13_gram6_right := by decide +kernel

private def box11137_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram6_left.bind (run row11137Orientation.signs 30 0xa152a2717261a25151a021a0a25050a995b751b7b19791a690a5b17561a4a964976474a374a143a190a1a6717410431091a771a370a350a140a1a031))).map Grid.toRows)
private def box11137_13_gram7_run0 : Option (Grid 12) := box11137_13_gram7_run0Rows.map Grid.ofRows
private theorem box11137_13_gram7_run0_eq : (box11137_13_gram6_left.bind (run row11137Orientation.signs 30 0xa152a2717261a25151a021a0a25050a995b751b7b19791a690a5b17561a4a964976474a374a143a190a1a6717410431091a771a370a350a140a1a031)) = box11137_13_gram7_run0 := by decide +kernel

private theorem box11137_13_gram7_run : box11137_13_gram6_left.bind (run row11137Orientation.signs 30 0xa152a2717261a25151a021a0a25050a995b751b7b19791a690a5b17561a4a964976474a374a143a190a1a6717410431091a771a370a350a140a1a031) = box11137_13_gram7_run0 :=
  box11137_13_gram7_run0_eq

def box11137_13_gram7 : Tree 12 := .close 30 0xa152a2717261a25151a021a0a25050a995b751b7b19791a690a5b17561a4a964976474a374a143a190a1a6717410431091a771a370a350a140a1a031
private theorem box11137_13_gram7_checked : box11137_13_gram7.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box11137_13_gram7_run (by decide +kernel)

private def box11137_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram6_right.bind (run row11137Orientation.signs 1 0x8273))).map Grid.toRows)
private def box11137_13_gram8_run0 : Option (Grid 12) := box11137_13_gram8_run0Rows.map Grid.ofRows
private theorem box11137_13_gram8_run0_eq : (box11137_13_gram6_right.bind (run row11137Orientation.signs 1 0x8273)) = box11137_13_gram8_run0 := by decide +kernel

private theorem box11137_13_gram8_run : box11137_13_gram6_right.bind (run row11137Orientation.signs 1 0x8273) = box11137_13_gram8_run0 :=
  box11137_13_gram8_run0_eq

private def box11137_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram8_run0 0 0 1 10 (113462503385353) false).map Grid.toRows)
private def box11137_13_gram8_left : Option (Grid 12) := box11137_13_gram8_leftRows.map Grid.ofRows
private theorem box11137_13_gram8_left_eq : splitChild? row11137Orientation.signs box11137_13_gram8_run0 0 0 1 10 (113462503385353) false = box11137_13_gram8_left := by decide +kernel

private def box11137_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram8_run0 0 0 1 10 (113462503385353) true).map Grid.toRows)
private def box11137_13_gram8_right : Option (Grid 12) := box11137_13_gram8_rightRows.map Grid.ofRows
private theorem box11137_13_gram8_right_eq : splitChild? row11137Orientation.signs box11137_13_gram8_run0 0 0 1 10 (113462503385353) true = box11137_13_gram8_right := by decide +kernel

private def box11137_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram8_left.bind (run row11137Orientation.signs 19 0x321032a882a521a551a4a253a2438243543253a143a1857151a032402140431081a740a1a031))).map Grid.toRows)
private def box11137_13_gram9_run0 : Option (Grid 12) := box11137_13_gram9_run0Rows.map Grid.ofRows
private theorem box11137_13_gram9_run0_eq : (box11137_13_gram8_left.bind (run row11137Orientation.signs 19 0x321032a882a521a551a4a253a2438243543253a143a1857151a032402140431081a740a1a031)) = box11137_13_gram9_run0 := by decide +kernel

private theorem box11137_13_gram9_run : box11137_13_gram8_left.bind (run row11137Orientation.signs 19 0x321032a882a521a551a4a253a2438243543253a143a1857151a032402140431081a740a1a031) = box11137_13_gram9_run0 :=
  box11137_13_gram9_run0_eq

def box11137_13_gram9 : Tree 12 := .close 19 0x321032a882a521a551a4a253a2438243543253a143a1857151a032402140431081a740a1a031
private theorem box11137_13_gram9_checked : box11137_13_gram9.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box11137_13_gram9_run (by decide +kernel)

private def box11137_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram8_right.bind (run row11137Orientation.signs 3 0x708181a351a3))).map Grid.toRows)
private def box11137_13_gram10_run0 : Option (Grid 12) := box11137_13_gram10_run0Rows.map Grid.ofRows
private theorem box11137_13_gram10_run0_eq : (box11137_13_gram8_right.bind (run row11137Orientation.signs 3 0x708181a351a3)) = box11137_13_gram10_run0 := by decide +kernel

private theorem box11137_13_gram10_run : box11137_13_gram8_right.bind (run row11137Orientation.signs 3 0x708181a351a3) = box11137_13_gram10_run0 :=
  box11137_13_gram10_run0_eq

private def box11137_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram10_run0 0 0 1 10 (115281285628553) false).map Grid.toRows)
private def box11137_13_gram10_left : Option (Grid 12) := box11137_13_gram10_leftRows.map Grid.ofRows
private theorem box11137_13_gram10_left_eq : splitChild? row11137Orientation.signs box11137_13_gram10_run0 0 0 1 10 (115281285628553) false = box11137_13_gram10_left := by decide +kernel

private def box11137_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram10_run0 0 0 1 10 (115281285628553) true).map Grid.toRows)
private def box11137_13_gram10_right : Option (Grid 12) := box11137_13_gram10_rightRows.map Grid.ofRows
private theorem box11137_13_gram10_right_eq : splitChild? row11137Orientation.signs box11137_13_gram10_run0 0 0 1 10 (115281285628553) true = box11137_13_gram10_right := by decide +kernel

private def box11137_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram10_left.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031))).map Grid.toRows)
private def box11137_13_gram11_run0 : Option (Grid 12) := box11137_13_gram11_run0Rows.map Grid.ofRows
private theorem box11137_13_gram11_run0_eq : (box11137_13_gram10_left.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031)) = box11137_13_gram11_run0 := by decide +kernel

private theorem box11137_13_gram11_run : box11137_13_gram10_left.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031) = box11137_13_gram11_run0 :=
  box11137_13_gram11_run0_eq

def box11137_13_gram11 : Tree 12 := .close 6 0xa05250a151a0a24040a1a031
private theorem box11137_13_gram11_checked : box11137_13_gram11.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box11137_13_gram11_run (by decide +kernel)

private def box11137_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram10_right.bind (run row11137Orientation.signs 1 0x51a3))).map Grid.toRows)
private def box11137_13_gram12_run0 : Option (Grid 12) := box11137_13_gram12_run0Rows.map Grid.ofRows
private theorem box11137_13_gram12_run0_eq : (box11137_13_gram10_right.bind (run row11137Orientation.signs 1 0x51a3)) = box11137_13_gram12_run0 := by decide +kernel

private theorem box11137_13_gram12_run : box11137_13_gram10_right.bind (run row11137Orientation.signs 1 0x51a3) = box11137_13_gram12_run0 :=
  box11137_13_gram12_run0_eq

private def box11137_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram12_run0 0 0 0 10 (18005523746377) false).map Grid.toRows)
private def box11137_13_gram12_left : Option (Grid 12) := box11137_13_gram12_leftRows.map Grid.ofRows
private theorem box11137_13_gram12_left_eq : splitChild? row11137Orientation.signs box11137_13_gram12_run0 0 0 0 10 (18005523746377) false = box11137_13_gram12_left := by decide +kernel

private def box11137_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram12_run0 0 0 0 10 (18005523746377) true).map Grid.toRows)
private def box11137_13_gram12_right : Option (Grid 12) := box11137_13_gram12_rightRows.map Grid.ofRows
private theorem box11137_13_gram12_right_eq : splitChild? row11137Orientation.signs box11137_13_gram12_run0 0 0 0 10 (18005523746377) true = box11137_13_gram12_right := by decide +kernel

private def box11137_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram12_left.bind (run row11137Orientation.signs 4 0x73a1713070a3a031))).map Grid.toRows)
private def box11137_13_gram13_run0 : Option (Grid 12) := box11137_13_gram13_run0Rows.map Grid.ofRows
private theorem box11137_13_gram13_run0_eq : (box11137_13_gram12_left.bind (run row11137Orientation.signs 4 0x73a1713070a3a031)) = box11137_13_gram13_run0 := by decide +kernel

private theorem box11137_13_gram13_run : box11137_13_gram12_left.bind (run row11137Orientation.signs 4 0x73a1713070a3a031) = box11137_13_gram13_run0 :=
  box11137_13_gram13_run0_eq

def box11137_13_gram13 : Tree 12 := .close 4 0x73a1713070a3a031
private theorem box11137_13_gram13_checked : box11137_13_gram13.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box11137_13_gram13_run (by decide +kernel)

private def box11137_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram12_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031))).map Grid.toRows)
private def box11137_13_gram14_run0 : Option (Grid 12) := box11137_13_gram14_run0Rows.map Grid.ofRows
private theorem box11137_13_gram14_run0_eq : (box11137_13_gram12_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031)) = box11137_13_gram14_run0 := by decide +kernel

private theorem box11137_13_gram14_run : box11137_13_gram12_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031) = box11137_13_gram14_run0 :=
  box11137_13_gram14_run0_eq

def box11137_13_gram14 : Tree 12 := .close 6 0xa05250a151a0a24040a1a031
private theorem box11137_13_gram14_checked : box11137_13_gram14.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box11137_13_gram14_run (by decide +kernel)

def box11137_13_gram12 : Tree 12 := .split 1 0x51a3 0 10 (18005523746377) box11137_13_gram13 box11137_13_gram14
private theorem box11137_13_gram12_checked : box11137_13_gram12.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box11137_13_gram12_run box11137_13_gram12_left_eq box11137_13_gram12_right_eq box11137_13_gram13_checked box11137_13_gram14_checked

def box11137_13_gram10 : Tree 12 := .split 3 0x708181a351a3 1 10 (115281285628553) box11137_13_gram11 box11137_13_gram12
private theorem box11137_13_gram10_checked : box11137_13_gram10.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box11137_13_gram10_run box11137_13_gram10_left_eq box11137_13_gram10_right_eq box11137_13_gram11_checked box11137_13_gram12_checked

def box11137_13_gram8 : Tree 12 := .split 1 0x8273 1 10 (113462503385353) box11137_13_gram9 box11137_13_gram10
private theorem box11137_13_gram8_checked : box11137_13_gram8.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box11137_13_gram8_run box11137_13_gram8_left_eq box11137_13_gram8_right_eq box11137_13_gram9_checked box11137_13_gram10_checked

def box11137_13_gram6 : Tree 12 := .split 3 0x72a332102140 1 10 (109824938898952) box11137_13_gram7 box11137_13_gram8
private theorem box11137_13_gram6_checked : box11137_13_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box11137_13_gram6_run box11137_13_gram6_left_eq box11137_13_gram6_right_eq box11137_13_gram7_checked box11137_13_gram8_checked

private def box11137_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram5_right.bind (run row11137Orientation.signs 3 0x708181a351a3))).map Grid.toRows)
private def box11137_13_gram15_run0 : Option (Grid 12) := box11137_13_gram15_run0Rows.map Grid.ofRows
private theorem box11137_13_gram15_run0_eq : (box11137_13_gram5_right.bind (run row11137Orientation.signs 3 0x708181a351a3)) = box11137_13_gram15_run0 := by decide +kernel

private theorem box11137_13_gram15_run : box11137_13_gram5_right.bind (run row11137Orientation.signs 3 0x708181a351a3) = box11137_13_gram15_run0 :=
  box11137_13_gram15_run0_eq

private def box11137_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram15_run0 0 0 1 10 (124375196844555) false).map Grid.toRows)
private def box11137_13_gram15_left : Option (Grid 12) := box11137_13_gram15_leftRows.map Grid.ofRows
private theorem box11137_13_gram15_left_eq : splitChild? row11137Orientation.signs box11137_13_gram15_run0 0 0 1 10 (124375196844555) false = box11137_13_gram15_left := by decide +kernel

private def box11137_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram15_run0 0 0 1 10 (124375196844555) true).map Grid.toRows)
private def box11137_13_gram15_right : Option (Grid 12) := box11137_13_gram15_rightRows.map Grid.ofRows
private theorem box11137_13_gram15_right_eq : splitChild? row11137Orientation.signs box11137_13_gram15_run0 0 0 1 10 (124375196844555) true = box11137_13_gram15_right := by decide +kernel

private theorem box11137_13_gram16_run : box11137_13_gram15_left.bind (run row11137Orientation.signs 0 0x0) = box11137_13_gram15_left :=
  run_from_zero row11137Orientation.signs 0 box11137_13_gram15_left

private def box11137_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram15_left 0 0 1 10 (120737632358154) false).map Grid.toRows)
private def box11137_13_gram16_left : Option (Grid 12) := box11137_13_gram16_leftRows.map Grid.ofRows
private theorem box11137_13_gram16_left_eq : splitChild? row11137Orientation.signs box11137_13_gram15_left 0 0 1 10 (120737632358154) false = box11137_13_gram16_left := by decide +kernel

private def box11137_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram15_left 0 0 1 10 (120737632358154) true).map Grid.toRows)
private def box11137_13_gram16_right : Option (Grid 12) := box11137_13_gram16_rightRows.map Grid.ofRows
private theorem box11137_13_gram16_right_eq : splitChild? row11137Orientation.signs box11137_13_gram15_left 0 0 1 10 (120737632358154) true = box11137_13_gram16_right := by decide +kernel

private theorem box11137_13_gram17_run : box11137_13_gram16_left.bind (run row11137Orientation.signs 0 0x0) = box11137_13_gram16_left :=
  run_from_zero row11137Orientation.signs 0 box11137_13_gram16_left

private def box11137_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram16_left 0 0 1 10 (118918850114954) false).map Grid.toRows)
private def box11137_13_gram17_left : Option (Grid 12) := box11137_13_gram17_leftRows.map Grid.ofRows
private theorem box11137_13_gram17_left_eq : splitChild? row11137Orientation.signs box11137_13_gram16_left 0 0 1 10 (118918850114954) false = box11137_13_gram17_left := by decide +kernel

private def box11137_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram16_left 0 0 1 10 (118918850114954) true).map Grid.toRows)
private def box11137_13_gram17_right : Option (Grid 12) := box11137_13_gram17_rightRows.map Grid.ofRows
private theorem box11137_13_gram17_right_eq : splitChild? row11137Orientation.signs box11137_13_gram16_left 0 0 1 10 (118918850114954) true = box11137_13_gram17_right := by decide +kernel

private def box11137_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram17_left.bind (run row11137Orientation.signs 3 0x43a140a1a031))).map Grid.toRows)
private def box11137_13_gram18_run0 : Option (Grid 12) := box11137_13_gram18_run0Rows.map Grid.ofRows
private theorem box11137_13_gram18_run0_eq : (box11137_13_gram17_left.bind (run row11137Orientation.signs 3 0x43a140a1a031)) = box11137_13_gram18_run0 := by decide +kernel

private theorem box11137_13_gram18_run : box11137_13_gram17_left.bind (run row11137Orientation.signs 3 0x43a140a1a031) = box11137_13_gram18_run0 :=
  box11137_13_gram18_run0_eq

private def box11137_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram18_run0 0 0 0 10 (18768771229375) false).map Grid.toRows)
private def box11137_13_gram18_left : Option (Grid 12) := box11137_13_gram18_leftRows.map Grid.ofRows
private theorem box11137_13_gram18_left_eq : splitChild? row11137Orientation.signs box11137_13_gram18_run0 0 0 0 10 (18768771229375) false = box11137_13_gram18_left := by decide +kernel

private def box11137_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram18_run0 0 0 0 10 (18768771229375) true).map Grid.toRows)
private def box11137_13_gram18_right : Option (Grid 12) := box11137_13_gram18_rightRows.map Grid.ofRows
private theorem box11137_13_gram18_right_eq : splitChild? row11137Orientation.signs box11137_13_gram18_run0 0 0 0 10 (18768771229375) true = box11137_13_gram18_right := by decide +kernel

private def box11137_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram18_left.bind (run row11137Orientation.signs 32 0xb094908490749864976474a3b4839062b352b05243a1748184a053a043a0b2a032a0ba405340a240b0a8b087b295b084608470839243504354a250a2536280a140a1a03132a0a240))).map Grid.toRows)
private def box11137_13_gram19_run0 : Option (Grid 12) := box11137_13_gram19_run0Rows.map Grid.ofRows
private theorem box11137_13_gram19_run0_eq : (box11137_13_gram18_left.bind (run row11137Orientation.signs 32 0xb094908490749864976474a3b4839062b352b05243a1748184a053a043a0b2a032a0ba405340a240b0a8b087b295b084608470839243504354a250a2536280a140a1a03132a0a240)) = box11137_13_gram19_run0 := by decide +kernel

private def box11137_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram19_run0.bind (run row11137Orientation.signs 4 0xb094908490749864))).map Grid.toRows)
private def box11137_13_gram19_run32 : Option (Grid 12) := box11137_13_gram19_run32Rows.map Grid.ofRows
private theorem box11137_13_gram19_run32_eq : (box11137_13_gram19_run0.bind (run row11137Orientation.signs 4 0xb094908490749864)) = box11137_13_gram19_run32 := by decide +kernel

private theorem box11137_13_gram19_run : box11137_13_gram18_left.bind (run row11137Orientation.signs 36 0xb094908490749864976474a3b4839062b352b05243a1748184a053a043a0b2a032a0ba405340a240b0a8b087b295b084608470839243504354a250a2536280a140a1a03132a0a240) = box11137_13_gram19_run32 :=
  run_from_eq row11137Orientation.signs 32 4 0xb094908490749864976474a3b4839062b352b05243a1748184a053a043a0b2a032a0ba405340a240b0a8b087b295b084608470839243504354a250a2536280a140a1a03132a0a240 box11137_13_gram19_run0_eq (box11137_13_gram19_run32_eq)

def box11137_13_gram19 : Tree 12 := .close 36 0xb094908490749864976474a3b4839062b352b05243a1748184a053a043a0b2a032a0ba405340a240b0a8b087b295b084608470839243504354a250a2536280a140a1a03132a0a240
private theorem box11137_13_gram19_checked : box11137_13_gram19.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box11137_13_gram19_run (by decide +kernel)

private def box11137_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram18_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031))).map Grid.toRows)
private def box11137_13_gram20_run0 : Option (Grid 12) := box11137_13_gram20_run0Rows.map Grid.ofRows
private theorem box11137_13_gram20_run0_eq : (box11137_13_gram18_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031)) = box11137_13_gram20_run0 := by decide +kernel

private theorem box11137_13_gram20_run : box11137_13_gram18_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031) = box11137_13_gram20_run0 :=
  box11137_13_gram20_run0_eq

def box11137_13_gram20 : Tree 12 := .close 6 0xa05250a151a0a24040a1a031
private theorem box11137_13_gram20_checked : box11137_13_gram20.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box11137_13_gram20_run (by decide +kernel)

def box11137_13_gram18 : Tree 12 := .split 3 0x43a140a1a031 0 10 (18768771229375) box11137_13_gram19 box11137_13_gram20
private theorem box11137_13_gram18_checked : box11137_13_gram18.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box11137_13_gram18_run box11137_13_gram18_left_eq box11137_13_gram18_right_eq box11137_13_gram19_checked box11137_13_gram20_checked

private def box11137_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram17_right.bind (run row11137Orientation.signs 7 0x50a251a3a24343a140a1a041a031))).map Grid.toRows)
private def box11137_13_gram21_run0 : Option (Grid 12) := box11137_13_gram21_run0Rows.map Grid.ofRows
private theorem box11137_13_gram21_run0_eq : (box11137_13_gram17_right.bind (run row11137Orientation.signs 7 0x50a251a3a24343a140a1a041a031)) = box11137_13_gram21_run0 := by decide +kernel

private theorem box11137_13_gram21_run : box11137_13_gram17_right.bind (run row11137Orientation.signs 7 0x50a251a3a24343a140a1a041a031) = box11137_13_gram21_run0 :=
  box11137_13_gram21_run0_eq

private def box11137_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram21_run0 0 0 0 10 (19530443485901) false).map Grid.toRows)
private def box11137_13_gram21_left : Option (Grid 12) := box11137_13_gram21_leftRows.map Grid.ofRows
private theorem box11137_13_gram21_left_eq : splitChild? row11137Orientation.signs box11137_13_gram21_run0 0 0 0 10 (19530443485901) false = box11137_13_gram21_left := by decide +kernel

private def box11137_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram21_run0 0 0 0 10 (19530443485901) true).map Grid.toRows)
private def box11137_13_gram21_right : Option (Grid 12) := box11137_13_gram21_rightRows.map Grid.ofRows
private theorem box11137_13_gram21_right_eq : splitChild? row11137Orientation.signs box11137_13_gram21_run0 0 0 0 10 (19530443485901) true = box11137_13_gram21_right := by decide +kernel

private def box11137_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram21_left.bind (run row11137Orientation.signs 32 0xb0949074976474a3b48374839062b352b05243a1403184a053a043a0b2a032a0b380ba405340a240b0a8b087b295b084608480a370a39243504354a250a2536240a1a03132a0a240))).map Grid.toRows)
private def box11137_13_gram22_run0 : Option (Grid 12) := box11137_13_gram22_run0Rows.map Grid.ofRows
private theorem box11137_13_gram22_run0_eq : (box11137_13_gram21_left.bind (run row11137Orientation.signs 32 0xb0949074976474a3b48374839062b352b05243a1403184a053a043a0b2a032a0b380ba405340a240b0a8b087b295b084608480a370a39243504354a250a2536240a1a03132a0a240)) = box11137_13_gram22_run0 := by decide +kernel

private def box11137_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram22_run0.bind (run row11137Orientation.signs 4 0xb0949074976474a3))).map Grid.toRows)
private def box11137_13_gram22_run32 : Option (Grid 12) := box11137_13_gram22_run32Rows.map Grid.ofRows
private theorem box11137_13_gram22_run32_eq : (box11137_13_gram22_run0.bind (run row11137Orientation.signs 4 0xb0949074976474a3)) = box11137_13_gram22_run32 := by decide +kernel

private theorem box11137_13_gram22_run : box11137_13_gram21_left.bind (run row11137Orientation.signs 36 0xb0949074976474a3b48374839062b352b05243a1403184a053a043a0b2a032a0b380ba405340a240b0a8b087b295b084608480a370a39243504354a250a2536240a1a03132a0a240) = box11137_13_gram22_run32 :=
  run_from_eq row11137Orientation.signs 32 4 0xb0949074976474a3b48374839062b352b05243a1403184a053a043a0b2a032a0b380ba405340a240b0a8b087b295b084608480a370a39243504354a250a2536240a1a03132a0a240 box11137_13_gram22_run0_eq (box11137_13_gram22_run32_eq)

def box11137_13_gram22 : Tree 12 := .close 36 0xb0949074976474a3b48374839062b352b05243a1403184a053a043a0b2a032a0b380ba405340a240b0a8b087b295b084608480a370a39243504354a250a2536240a1a03132a0a240
private theorem box11137_13_gram22_checked : box11137_13_gram22.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box11137_13_gram22_run (by decide +kernel)

private def box11137_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram21_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031))).map Grid.toRows)
private def box11137_13_gram23_run0 : Option (Grid 12) := box11137_13_gram23_run0Rows.map Grid.ofRows
private theorem box11137_13_gram23_run0_eq : (box11137_13_gram21_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031)) = box11137_13_gram23_run0 := by decide +kernel

private theorem box11137_13_gram23_run : box11137_13_gram21_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031) = box11137_13_gram23_run0 :=
  box11137_13_gram23_run0_eq

def box11137_13_gram23 : Tree 12 := .close 6 0xa05250a151a0a24040a1a031
private theorem box11137_13_gram23_checked : box11137_13_gram23.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box11137_13_gram23_run (by decide +kernel)

def box11137_13_gram21 : Tree 12 := .split 7 0x50a251a3a24343a140a1a041a031 0 10 (19530443485901) box11137_13_gram22 box11137_13_gram23
private theorem box11137_13_gram21_checked : box11137_13_gram21.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box11137_13_gram21_run box11137_13_gram21_left_eq box11137_13_gram21_right_eq box11137_13_gram22_checked box11137_13_gram23_checked

def box11137_13_gram17 : Tree 12 := .split 0 0x0 1 10 (118918850114954) box11137_13_gram18 box11137_13_gram21
private theorem box11137_13_gram17_checked : box11137_13_gram17.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box11137_13_gram17_run box11137_13_gram17_left_eq box11137_13_gram17_right_eq box11137_13_gram18_checked box11137_13_gram21_checked

private def box11137_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram16_right.bind (run row11137Orientation.signs 1 0x51a3))).map Grid.toRows)
private def box11137_13_gram24_run0 : Option (Grid 12) := box11137_13_gram24_run0Rows.map Grid.ofRows
private theorem box11137_13_gram24_run0_eq : (box11137_13_gram16_right.bind (run row11137Orientation.signs 1 0x51a3)) = box11137_13_gram24_run0 := by decide +kernel

private theorem box11137_13_gram24_run : box11137_13_gram16_right.bind (run row11137Orientation.signs 1 0x51a3) = box11137_13_gram24_run0 :=
  box11137_13_gram24_run0_eq

private def box11137_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram24_run0 0 0 1 10 (122556414601354) false).map Grid.toRows)
private def box11137_13_gram24_left : Option (Grid 12) := box11137_13_gram24_leftRows.map Grid.ofRows
private theorem box11137_13_gram24_left_eq : splitChild? row11137Orientation.signs box11137_13_gram24_run0 0 0 1 10 (122556414601354) false = box11137_13_gram24_left := by decide +kernel

private def box11137_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram24_run0 0 0 1 10 (122556414601354) true).map Grid.toRows)
private def box11137_13_gram24_right : Option (Grid 12) := box11137_13_gram24_rightRows.map Grid.ofRows
private theorem box11137_13_gram24_right_eq : splitChild? row11137Orientation.signs box11137_13_gram24_run0 0 0 1 10 (122556414601354) true = box11137_13_gram24_right := by decide +kernel

private def box11137_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram24_left.bind (run row11137Orientation.signs 12 0x9062608163a7924350a2a6713240a24353a143a140a1a031))).map Grid.toRows)
private def box11137_13_gram25_run0 : Option (Grid 12) := box11137_13_gram25_run0Rows.map Grid.ofRows
private theorem box11137_13_gram25_run0_eq : (box11137_13_gram24_left.bind (run row11137Orientation.signs 12 0x9062608163a7924350a2a6713240a24353a143a140a1a031)) = box11137_13_gram25_run0 := by decide +kernel

private theorem box11137_13_gram25_run : box11137_13_gram24_left.bind (run row11137Orientation.signs 12 0x9062608163a7924350a2a6713240a24353a143a140a1a031) = box11137_13_gram25_run0 :=
  box11137_13_gram25_run0_eq

private def box11137_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram25_run0 0 0 0 10 (20289708913923) false).map Grid.toRows)
private def box11137_13_gram25_left : Option (Grid 12) := box11137_13_gram25_leftRows.map Grid.ofRows
private theorem box11137_13_gram25_left_eq : splitChild? row11137Orientation.signs box11137_13_gram25_run0 0 0 0 10 (20289708913923) false = box11137_13_gram25_left := by decide +kernel

private def box11137_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram25_run0 0 0 0 10 (20289708913923) true).map Grid.toRows)
private def box11137_13_gram25_right : Option (Grid 12) := box11137_13_gram25_rightRows.map Grid.ofRows
private theorem box11137_13_gram25_right_eq : splitChild? row11137Orientation.signs box11137_13_gram25_run0 0 0 0 10 (20289708913923) true = box11137_13_gram25_right := by decide +kernel

private def box11137_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram25_left.bind (run row11137Orientation.signs 32 0xb794976474a3b4837483b35243a1b28184a053a043a032a0b1a021a0b490b4805340a24082408130b0a8b3a7b087906560a4b184b084b25482a390a380a370a360a350a354a250a25362653240a1a03132a0a240a620))).map Grid.toRows)
private def box11137_13_gram26_run0 : Option (Grid 12) := box11137_13_gram26_run0Rows.map Grid.ofRows
private theorem box11137_13_gram26_run0_eq : (box11137_13_gram25_left.bind (run row11137Orientation.signs 32 0xb794976474a3b4837483b35243a1b28184a053a043a032a0b1a021a0b490b4805340a24082408130b0a8b3a7b087906560a4b184b084b25482a390a380a370a360a350a354a250a25362653240a1a03132a0a240a620)) = box11137_13_gram26_run0 := by decide +kernel

private def box11137_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram26_run0.bind (run row11137Orientation.signs 11 0xb794976474a3b4837483b35243a1b28184a053a043a0))).map Grid.toRows)
private def box11137_13_gram26_run32 : Option (Grid 12) := box11137_13_gram26_run32Rows.map Grid.ofRows
private theorem box11137_13_gram26_run32_eq : (box11137_13_gram26_run0.bind (run row11137Orientation.signs 11 0xb794976474a3b4837483b35243a1b28184a053a043a0)) = box11137_13_gram26_run32 := by decide +kernel

private theorem box11137_13_gram26_run : box11137_13_gram25_left.bind (run row11137Orientation.signs 43 0xb794976474a3b4837483b35243a1b28184a053a043a032a0b1a021a0b490b4805340a24082408130b0a8b3a7b087906560a4b184b084b25482a390a380a370a360a350a354a250a25362653240a1a03132a0a240a620) = box11137_13_gram26_run32 :=
  run_from_eq row11137Orientation.signs 32 11 0xb794976474a3b4837483b35243a1b28184a053a043a032a0b1a021a0b490b4805340a24082408130b0a8b3a7b087906560a4b184b084b25482a390a380a370a360a350a354a250a25362653240a1a03132a0a240a620 box11137_13_gram26_run0_eq (box11137_13_gram26_run32_eq)

def box11137_13_gram26 : Tree 12 := .close 43 0xb794976474a3b4837483b35243a1b28184a053a043a032a0b1a021a0b490b4805340a24082408130b0a8b3a7b087906560a4b184b084b25482a390a380a370a360a350a354a250a25362653240a1a03132a0a240a620
private theorem box11137_13_gram26_checked : box11137_13_gram26.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box11137_13_gram26_run (by decide +kernel)

private def box11137_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram25_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031))).map Grid.toRows)
private def box11137_13_gram27_run0 : Option (Grid 12) := box11137_13_gram27_run0Rows.map Grid.ofRows
private theorem box11137_13_gram27_run0_eq : (box11137_13_gram25_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031)) = box11137_13_gram27_run0 := by decide +kernel

private theorem box11137_13_gram27_run : box11137_13_gram25_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031) = box11137_13_gram27_run0 :=
  box11137_13_gram27_run0_eq

def box11137_13_gram27 : Tree 12 := .close 6 0xa05250a151a0a24040a1a031
private theorem box11137_13_gram27_checked : box11137_13_gram27.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box11137_13_gram27_run (by decide +kernel)

def box11137_13_gram25 : Tree 12 := .split 12 0x9062608163a7924350a2a6713240a24353a143a140a1a031 0 10 (20289708913923) box11137_13_gram26 box11137_13_gram27
private theorem box11137_13_gram25_checked : box11137_13_gram25.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box11137_13_gram25_run box11137_13_gram25_left_eq box11137_13_gram25_right_eq box11137_13_gram26_checked box11137_13_gram27_checked

private def box11137_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram24_right.bind (run row11137Orientation.signs 14 0x50a286a793a7ba97a964a67161a471a351a3a24343a140a1a671a031))).map Grid.toRows)
private def box11137_13_gram28_run0 : Option (Grid 12) := box11137_13_gram28_run0Rows.map Grid.ofRows
private theorem box11137_13_gram28_run0_eq : (box11137_13_gram24_right.bind (run row11137Orientation.signs 14 0x50a286a793a7ba97a964a67161a471a351a3a24343a140a1a671a031)) = box11137_13_gram28_run0 := by decide +kernel

private theorem box11137_13_gram28_run : box11137_13_gram24_right.bind (run row11137Orientation.signs 14 0x50a286a793a7ba97a964a67161a471a351a3a24343a140a1a671a031) = box11137_13_gram28_run0 :=
  box11137_13_gram28_run0_eq

private def box11137_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram28_run0 0 0 0 10 (21044524321261) false).map Grid.toRows)
private def box11137_13_gram28_left : Option (Grid 12) := box11137_13_gram28_leftRows.map Grid.ofRows
private theorem box11137_13_gram28_left_eq : splitChild? row11137Orientation.signs box11137_13_gram28_run0 0 0 0 10 (21044524321261) false = box11137_13_gram28_left := by decide +kernel

private def box11137_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram28_run0 0 0 0 10 (21044524321261) true).map Grid.toRows)
private def box11137_13_gram28_right : Option (Grid 12) := box11137_13_gram28_rightRows.map Grid.ofRows
private theorem box11137_13_gram28_right_eq : splitChild? row11137Orientation.signs box11137_13_gram28_run0 0 0 0 10 (21044524321261) true = box11137_13_gram28_right := by decide +kernel

private def box11137_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram28_left.bind (run row11137Orientation.signs 32 0xb094b4a3b0a3ba8390439062b35243a153a043a0b2a032a0ba40a2405320b3a8b0a8b398b087b29560a4b0846084986480a370a39243504354a250a2536240a1a03184a043a032a0a240))).map Grid.toRows)
private def box11137_13_gram29_run0 : Option (Grid 12) := box11137_13_gram29_run0Rows.map Grid.ofRows
private theorem box11137_13_gram29_run0_eq : (box11137_13_gram28_left.bind (run row11137Orientation.signs 32 0xb094b4a3b0a3ba8390439062b35243a153a043a0b2a032a0ba40a2405320b3a8b0a8b398b087b29560a4b0846084986480a370a39243504354a250a2536240a1a03184a043a032a0a240)) = box11137_13_gram29_run0 := by decide +kernel

private def box11137_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram29_run0.bind (run row11137Orientation.signs 5 0xb094b4a3b0a3ba839043))).map Grid.toRows)
private def box11137_13_gram29_run32 : Option (Grid 12) := box11137_13_gram29_run32Rows.map Grid.ofRows
private theorem box11137_13_gram29_run32_eq : (box11137_13_gram29_run0.bind (run row11137Orientation.signs 5 0xb094b4a3b0a3ba839043)) = box11137_13_gram29_run32 := by decide +kernel

private theorem box11137_13_gram29_run : box11137_13_gram28_left.bind (run row11137Orientation.signs 37 0xb094b4a3b0a3ba8390439062b35243a153a043a0b2a032a0ba40a2405320b3a8b0a8b398b087b29560a4b0846084986480a370a39243504354a250a2536240a1a03184a043a032a0a240) = box11137_13_gram29_run32 :=
  run_from_eq row11137Orientation.signs 32 5 0xb094b4a3b0a3ba8390439062b35243a153a043a0b2a032a0ba40a2405320b3a8b0a8b398b087b29560a4b0846084986480a370a39243504354a250a2536240a1a03184a043a032a0a240 box11137_13_gram29_run0_eq (box11137_13_gram29_run32_eq)

def box11137_13_gram29 : Tree 12 := .close 37 0xb094b4a3b0a3ba8390439062b35243a153a043a0b2a032a0ba40a2405320b3a8b0a8b398b087b29560a4b0846084986480a370a39243504354a250a2536240a1a03184a043a032a0a240
private theorem box11137_13_gram29_checked : box11137_13_gram29.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box11137_13_gram29_run (by decide +kernel)

private def box11137_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram28_right.bind (run row11137Orientation.signs 17 0x20a550a4a253a24350a2a052543253a143a150a151a0a2403240431050a140a1a031))).map Grid.toRows)
private def box11137_13_gram30_run0 : Option (Grid 12) := box11137_13_gram30_run0Rows.map Grid.ofRows
private theorem box11137_13_gram30_run0_eq : (box11137_13_gram28_right.bind (run row11137Orientation.signs 17 0x20a550a4a253a24350a2a052543253a143a150a151a0a2403240431050a140a1a031)) = box11137_13_gram30_run0 := by decide +kernel

private theorem box11137_13_gram30_run : box11137_13_gram28_right.bind (run row11137Orientation.signs 17 0x20a550a4a253a24350a2a052543253a143a150a151a0a2403240431050a140a1a031) = box11137_13_gram30_run0 :=
  box11137_13_gram30_run0_eq

def box11137_13_gram30 : Tree 12 := .close 17 0x20a550a4a253a24350a2a052543253a143a150a151a0a2403240431050a140a1a031
private theorem box11137_13_gram30_checked : box11137_13_gram30.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box11137_13_gram30_run (by decide +kernel)

def box11137_13_gram28 : Tree 12 := .split 14 0x50a286a793a7ba97a964a67161a471a351a3a24343a140a1a671a031 0 10 (21044524321261) box11137_13_gram29 box11137_13_gram30
private theorem box11137_13_gram28_checked : box11137_13_gram28.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box11137_13_gram28_run box11137_13_gram28_left_eq box11137_13_gram28_right_eq box11137_13_gram29_checked box11137_13_gram30_checked

def box11137_13_gram24 : Tree 12 := .split 1 0x51a3 1 10 (122556414601354) box11137_13_gram25 box11137_13_gram28
private theorem box11137_13_gram24_checked : box11137_13_gram24.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box11137_13_gram24_run box11137_13_gram24_left_eq box11137_13_gram24_right_eq box11137_13_gram25_checked box11137_13_gram28_checked

def box11137_13_gram16 : Tree 12 := .split 0 0x0 1 10 (120737632358154) box11137_13_gram17 box11137_13_gram24
private theorem box11137_13_gram16_checked : box11137_13_gram16.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box11137_13_gram16_run box11137_13_gram16_left_eq box11137_13_gram16_right_eq box11137_13_gram17_checked box11137_13_gram24_checked

private def box11137_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram15_right.bind (run row11137Orientation.signs 15 0x54968073653274818671324063a761a471a370a353a143a140a1a671a031))).map Grid.toRows)
private def box11137_13_gram31_run0 : Option (Grid 12) := box11137_13_gram31_run0Rows.map Grid.ofRows
private theorem box11137_13_gram31_run0_eq : (box11137_13_gram15_right.bind (run row11137Orientation.signs 15 0x54968073653274818671324063a761a471a370a353a143a140a1a671a031)) = box11137_13_gram31_run0 := by decide +kernel

private theorem box11137_13_gram31_run : box11137_13_gram15_right.bind (run row11137Orientation.signs 15 0x54968073653274818671324063a761a471a370a353a143a140a1a671a031) = box11137_13_gram31_run0 :=
  box11137_13_gram31_run0_eq

private def box11137_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram31_run0 0 0 1 10 (128012761330956) false).map Grid.toRows)
private def box11137_13_gram31_left : Option (Grid 12) := box11137_13_gram31_leftRows.map Grid.ofRows
private theorem box11137_13_gram31_left_eq : splitChild? row11137Orientation.signs box11137_13_gram31_run0 0 0 1 10 (128012761330956) false = box11137_13_gram31_left := by decide +kernel

private def box11137_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_13_gram31_run0 0 0 1 10 (128012761330956) true).map Grid.toRows)
private def box11137_13_gram31_right : Option (Grid 12) := box11137_13_gram31_rightRows.map Grid.ofRows
private theorem box11137_13_gram31_right_eq : splitChild? row11137Orientation.signs box11137_13_gram31_run0 0 0 1 10 (128012761330956) true = box11137_13_gram31_right := by decide +kernel

private def box11137_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram31_left.bind (run row11137Orientation.signs 32 0x64b9b681b480b180b073b062b342b681b1a0ba80b694b042b240b497b197b4969164b073b052b68160814081867161a4b1838073b24350a2a6713240b3a8b498b398ba97b08791a4b384b184a964986484a374a381a371a370a3a243504343a140a1a671a031))).map Grid.toRows)
private def box11137_13_gram32_run0 : Option (Grid 12) := box11137_13_gram32_run0Rows.map Grid.ofRows
private theorem box11137_13_gram32_run0_eq : (box11137_13_gram31_left.bind (run row11137Orientation.signs 32 0x64b9b681b480b180b073b062b342b681b1a0ba80b694b042b240b497b197b4969164b073b052b68160814081867161a4b1838073b24350a2a6713240b3a8b498b398ba97b08791a4b384b184a964986484a374a381a371a370a3a243504343a140a1a671a031)) = box11137_13_gram32_run0 := by decide +kernel

private def box11137_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram32_run0.bind (run row11137Orientation.signs 19 0x64b9b681b480b180b073b062b342b681b1a0ba80b694b042b240b497b197b4969164b073b052))).map Grid.toRows)
private def box11137_13_gram32_run32 : Option (Grid 12) := box11137_13_gram32_run32Rows.map Grid.ofRows
private theorem box11137_13_gram32_run32_eq : (box11137_13_gram32_run0.bind (run row11137Orientation.signs 19 0x64b9b681b480b180b073b062b342b681b1a0ba80b694b042b240b497b197b4969164b073b052)) = box11137_13_gram32_run32 := by decide +kernel

private theorem box11137_13_gram32_run : box11137_13_gram31_left.bind (run row11137Orientation.signs 51 0x64b9b681b480b180b073b062b342b681b1a0ba80b694b042b240b497b197b4969164b073b052b68160814081867161a4b1838073b24350a2a6713240b3a8b498b398ba97b08791a4b384b184a964986484a374a381a371a370a3a243504343a140a1a671a031) = box11137_13_gram32_run32 :=
  run_from_eq row11137Orientation.signs 32 19 0x64b9b681b480b180b073b062b342b681b1a0ba80b694b042b240b497b197b4969164b073b052b68160814081867161a4b1838073b24350a2a6713240b3a8b498b398ba97b08791a4b384b184a964986484a374a381a371a370a3a243504343a140a1a671a031 box11137_13_gram32_run0_eq (box11137_13_gram32_run32_eq)

def box11137_13_gram32 : Tree 12 := .close 51 0x64b9b681b480b180b073b062b342b681b1a0ba80b694b042b240b497b197b4969164b073b052b68160814081867161a4b1838073b24350a2a6713240b3a8b498b398ba97b08791a4b384b184a964986484a374a381a371a370a3a243504343a140a1a671a031
private theorem box11137_13_gram32_checked : box11137_13_gram32.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box11137_13_gram32_run (by decide +kernel)

private def box11137_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram31_right.bind (run row11137Orientation.signs 1 0xa031))).map Grid.toRows)
private def box11137_13_gram33_run0 : Option (Grid 12) := box11137_13_gram33_run0Rows.map Grid.ofRows
private theorem box11137_13_gram33_run0_eq : (box11137_13_gram31_right.bind (run row11137Orientation.signs 1 0xa031)) = box11137_13_gram33_run0 := by decide +kernel

private theorem box11137_13_gram33_run : box11137_13_gram31_right.bind (run row11137Orientation.signs 1 0xa031) = box11137_13_gram33_run0 :=
  box11137_13_gram33_run0_eq

def box11137_13_gram33 : Tree 12 := .close 1 0xa031
private theorem box11137_13_gram33_checked : box11137_13_gram33.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box11137_13_gram33_run (by decide +kernel)

def box11137_13_gram31 : Tree 12 := .split 15 0x54968073653274818671324063a761a471a370a353a143a140a1a671a031 1 10 (128012761330956) box11137_13_gram32 box11137_13_gram33
private theorem box11137_13_gram31_checked : box11137_13_gram31.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box11137_13_gram31_run box11137_13_gram31_left_eq box11137_13_gram31_right_eq box11137_13_gram32_checked box11137_13_gram33_checked

def box11137_13_gram15 : Tree 12 := .split 3 0x708181a351a3 1 10 (124375196844555) box11137_13_gram16 box11137_13_gram31
private theorem box11137_13_gram15_checked : box11137_13_gram15.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box11137_13_gram15_run box11137_13_gram15_left_eq box11137_13_gram15_right_eq box11137_13_gram16_checked box11137_13_gram31_checked

def box11137_13_gram5 : Tree 12 := .split 0 0x0 1 10 (117100067871754) box11137_13_gram6 box11137_13_gram15
private theorem box11137_13_gram5_checked : box11137_13_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11137_13_gram5_run box11137_13_gram5_left_eq box11137_13_gram5_right_eq box11137_13_gram6_checked box11137_13_gram15_checked

private def box11137_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_13_gram4_right.bind (run row11137Orientation.signs 1 0xa031))).map Grid.toRows)
private def box11137_13_gram34_run0 : Option (Grid 12) := box11137_13_gram34_run0Rows.map Grid.ofRows
private theorem box11137_13_gram34_run0_eq : (box11137_13_gram4_right.bind (run row11137Orientation.signs 1 0xa031)) = box11137_13_gram34_run0 := by decide +kernel

private theorem box11137_13_gram34_run : box11137_13_gram4_right.bind (run row11137Orientation.signs 1 0xa031) = box11137_13_gram34_run0 :=
  box11137_13_gram34_run0_eq

def box11137_13_gram34 : Tree 12 := .close 1 0xa031
private theorem box11137_13_gram34_checked : box11137_13_gram34.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box11137_13_gram34_run (by decide +kernel)

def box11137_13_gram4 : Tree 12 := .split 2 0x321051a3 1 10 (131650325817357) box11137_13_gram5 box11137_13_gram34
private theorem box11137_13_gram4_checked : box11137_13_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_13_gram4_run box11137_13_gram4_left_eq box11137_13_gram4_right_eq box11137_13_gram5_checked box11137_13_gram34_checked

def box11137_13_gram0 : Tree 12 := .split 9 0x95b795a793a753a7ba7593846384a083a142 1 10 (102549809926151) box11137_13_gram1 box11137_13_gram4
private theorem box11137_13_gram0_checked : box11137_13_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_13_start = true :=
  Tree.checkToFrom_split_eq box11137_13_gram0_run box11137_13_gram0_left_eq box11137_13_gram0_right_eq box11137_13_gram1_checked box11137_13_gram4_checked

def box11137_13 : CoherenceTree 12 := .box box11137_13_gram0

theorem box11137_13_checked : box11137_13.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11137_13_gram0)
    box11137_13_start_eq box11137_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
