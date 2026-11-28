module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11137_12_start : Option (Grid 12) := box11137_12_startRows.map Grid.ofRows
private theorem box11137_12_start_eq : (some (angleStart row11137Pattern row11137Cuts (208221114021707, 208590549928640))) = box11137_12_start := by decide +kernel

private def box11137_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_start.bind (run row11137Orientation.signs 11 0x95b795a793a753a7ba977486b3849384b184a083a142))).map Grid.toRows)
private def box11137_12_gram0_run0 : Option (Grid 12) := box11137_12_gram0_run0Rows.map Grid.ofRows
private theorem box11137_12_gram0_run0_eq : (box11137_12_start.bind (run row11137Orientation.signs 11 0x95b795a793a753a7ba977486b3849384b184a083a142)) = box11137_12_gram0_run0 := by decide +kernel

private theorem box11137_12_gram0_run : box11137_12_start.bind (run row11137Orientation.signs 11 0x95b795a793a753a7ba977486b3849384b184a083a142) = box11137_12_gram0_run0 :=
  box11137_12_gram0_run0_eq

private def box11137_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram0_run0 0 0 1 10 (102034820823685) false).map Grid.toRows)
private def box11137_12_gram0_left : Option (Grid 12) := box11137_12_gram0_leftRows.map Grid.ofRows
private theorem box11137_12_gram0_left_eq : splitChild? row11137Orientation.signs box11137_12_gram0_run0 0 0 1 10 (102034820823685) false = box11137_12_gram0_left := by decide +kernel

private def box11137_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram0_run0 0 0 1 10 (102034820823685) true).map Grid.toRows)
private def box11137_12_gram0_right : Option (Grid 12) := box11137_12_gram0_rightRows.map Grid.ofRows
private theorem box11137_12_gram0_right_eq : splitChild? row11137Orientation.signs box11137_12_gram0_run0 0 0 1 10 (102034820823685) true = box11137_12_gram0_right := by decide +kernel

private def box11137_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram0_left.bind (run row11137Orientation.signs 8 0x63a7a6719031402191a781a771a3a641))).map Grid.toRows)
private def box11137_12_gram1_run0 : Option (Grid 12) := box11137_12_gram1_run0Rows.map Grid.ofRows
private theorem box11137_12_gram1_run0_eq : (box11137_12_gram0_left.bind (run row11137Orientation.signs 8 0x63a7a6719031402191a781a771a3a641)) = box11137_12_gram1_run0 := by decide +kernel

private theorem box11137_12_gram1_run : box11137_12_gram0_left.bind (run row11137Orientation.signs 8 0x63a7a6719031402191a781a771a3a641) = box11137_12_gram1_run0 :=
  box11137_12_gram1_run0_eq

private def box11137_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram1_run0 0 0 1 10 (71981625868646) false).map Grid.toRows)
private def box11137_12_gram1_left : Option (Grid 12) := box11137_12_gram1_leftRows.map Grid.ofRows
private theorem box11137_12_gram1_left_eq : splitChild? row11137Orientation.signs box11137_12_gram1_run0 0 0 1 10 (71981625868646) false = box11137_12_gram1_left := by decide +kernel

private def box11137_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram1_run0 0 0 1 10 (71981625868646) true).map Grid.toRows)
private def box11137_12_gram1_right : Option (Grid 12) := box11137_12_gram1_rightRows.map Grid.ofRows
private theorem box11137_12_gram1_right_eq : splitChild? row11137Orientation.signs box11137_12_gram1_run0 0 0 1 10 (71981625868646) true = box11137_12_gram1_right := by decide +kernel

private def box11137_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram1_left.bind (run row11137Orientation.signs 5 0xa164a67363a1a671a641))).map Grid.toRows)
private def box11137_12_gram2_run0 : Option (Grid 12) := box11137_12_gram2_run0Rows.map Grid.ofRows
private theorem box11137_12_gram2_run0_eq : (box11137_12_gram1_left.bind (run row11137Orientation.signs 5 0xa164a67363a1a671a641)) = box11137_12_gram2_run0 := by decide +kernel

private theorem box11137_12_gram2_run : box11137_12_gram1_left.bind (run row11137Orientation.signs 5 0xa164a67363a1a671a641) = box11137_12_gram2_run0 :=
  box11137_12_gram2_run0_eq

def box11137_12_gram2 : Tree 12 := .close 5 0xa164a67363a1a671a641
private theorem box11137_12_gram2_checked : box11137_12_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box11137_12_gram2_run (by decide +kernel)

private def box11137_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram1_right.bind (run row11137Orientation.signs 32 0x32a732a6a2b5b2a5a684ba93ba52b342b271a2717261b1802130321084b9b398b09893a763a7b4964276a2b572b598b4b694ba84a9649864ba93b05232a1b671a671b271726180312130321084b9b3a893a7ba97b197b496a2b5b694b1949864976484a374a3ba937183ba43814343a132a190a1b671b271726121a050a9b3a886a793a7ba97b4964386a2b5b694b194a9649164ba93b493a64393a1b671b2712170b3a886a793a763a7ba97b197b17561a4b194a9649164a643a671726121a04310b4a7b3a763a7ba97519774a661a4a96490a37183a2437081a671402151a021404310509781a371a370a340a1a031))).map Grid.toRows)
private def box11137_12_gram3_run0 : Option (Grid 12) := box11137_12_gram3_run0Rows.map Grid.ofRows
private theorem box11137_12_gram3_run0_eq : (box11137_12_gram1_right.bind (run row11137Orientation.signs 32 0x32a732a6a2b5b2a5a684ba93ba52b342b271a2717261b1802130321084b9b398b09893a763a7b4964276a2b572b598b4b694ba84a9649864ba93b05232a1b671a671b271726180312130321084b9b3a893a7ba97b197b496a2b5b694b1949864976484a374a3ba937183ba43814343a132a190a1b671b271726121a050a9b3a886a793a7ba97b4964386a2b5b694b194a9649164ba93b493a64393a1b671b2712170b3a886a793a763a7ba97b197b17561a4b194a9649164a643a671726121a04310b4a7b3a763a7ba97519774a661a4a96490a37183a2437081a671402151a021404310509781a371a370a340a1a031)) = box11137_12_gram3_run0 := by decide +kernel

private def box11137_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram3_run0.bind (run row11137Orientation.signs 32 0x32a732a6a2b5b2a5a684ba93ba52b342b271a2717261b1802130321084b9b398b09893a763a7b4964276a2b572b598b4b694ba84a9649864ba93b05232a1b671a671b271726180312130321084b9b3a893a7ba97b197b496a2b5b694b1949864976484a374a3ba937183ba43814343a132a190a1b671b271726121a050a9b3a886a793a7ba97b4964386a2b5b694b194a9649164ba93b493a64393a1b671b2712170b3a886a793a763a7ba97b197b175))).map Grid.toRows)
private def box11137_12_gram3_run32 : Option (Grid 12) := box11137_12_gram3_run32Rows.map Grid.ofRows
private theorem box11137_12_gram3_run32_eq : (box11137_12_gram3_run0.bind (run row11137Orientation.signs 32 0x32a732a6a2b5b2a5a684ba93ba52b342b271a2717261b1802130321084b9b398b09893a763a7b4964276a2b572b598b4b694ba84a9649864ba93b05232a1b671a671b271726180312130321084b9b3a893a7ba97b197b496a2b5b694b1949864976484a374a3ba937183ba43814343a132a190a1b671b271726121a050a9b3a886a793a7ba97b4964386a2b5b694b194a9649164ba93b493a64393a1b671b2712170b3a886a793a763a7ba97b197b175)) = box11137_12_gram3_run32 := by decide +kernel

private def box11137_12_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram3_run32.bind (run row11137Orientation.signs 32 0x32a732a6a2b5b2a5a684ba93ba52b342b271a2717261b1802130321084b9b398b09893a763a7b4964276a2b572b598b4b694ba84a9649864ba93b05232a1b671a671b271726180312130321084b9b3a893a7ba97b197b496a2b5b694b1949864976484a374a3ba937183ba43814343a1))).map Grid.toRows)
private def box11137_12_gram3_run64 : Option (Grid 12) := box11137_12_gram3_run64Rows.map Grid.ofRows
private theorem box11137_12_gram3_run64_eq : (box11137_12_gram3_run32.bind (run row11137Orientation.signs 32 0x32a732a6a2b5b2a5a684ba93ba52b342b271a2717261b1802130321084b9b398b09893a763a7b4964276a2b572b598b4b694ba84a9649864ba93b05232a1b671a671b271726180312130321084b9b3a893a7ba97b197b496a2b5b694b1949864976484a374a3ba937183ba43814343a1)) = box11137_12_gram3_run64 := by decide +kernel

private def box11137_12_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram3_run64.bind (run row11137Orientation.signs 24 0x32a732a6a2b5b2a5a684ba93ba52b342b271a2717261b1802130321084b9b398b09893a763a7b4964276a2b572b598b4))).map Grid.toRows)
private def box11137_12_gram3_run96 : Option (Grid 12) := box11137_12_gram3_run96Rows.map Grid.ofRows
private theorem box11137_12_gram3_run96_eq : (box11137_12_gram3_run64.bind (run row11137Orientation.signs 24 0x32a732a6a2b5b2a5a684ba93ba52b342b271a2717261b1802130321084b9b398b09893a763a7b4964276a2b572b598b4)) = box11137_12_gram3_run96 := by decide +kernel

private theorem box11137_12_gram3_run : box11137_12_gram1_right.bind (run row11137Orientation.signs 120 0x32a732a6a2b5b2a5a684ba93ba52b342b271a2717261b1802130321084b9b398b09893a763a7b4964276a2b572b598b4b694ba84a9649864ba93b05232a1b671a671b271726180312130321084b9b3a893a7ba97b197b496a2b5b694b1949864976484a374a3ba937183ba43814343a132a190a1b671b271726121a050a9b3a886a793a7ba97b4964386a2b5b694b194a9649164ba93b493a64393a1b671b2712170b3a886a793a763a7ba97b197b17561a4b194a9649164a643a671726121a04310b4a7b3a763a7ba97519774a661a4a96490a37183a2437081a671402151a021404310509781a371a370a340a1a031) = box11137_12_gram3_run96 :=
  run_from_eq row11137Orientation.signs 32 88 0x32a732a6a2b5b2a5a684ba93ba52b342b271a2717261b1802130321084b9b398b09893a763a7b4964276a2b572b598b4b694ba84a9649864ba93b05232a1b671a671b271726180312130321084b9b3a893a7ba97b197b496a2b5b694b1949864976484a374a3ba937183ba43814343a132a190a1b671b271726121a050a9b3a886a793a7ba97b4964386a2b5b694b194a9649164ba93b493a64393a1b671b2712170b3a886a793a763a7ba97b197b17561a4b194a9649164a643a671726121a04310b4a7b3a763a7ba97519774a661a4a96490a37183a2437081a671402151a021404310509781a371a370a340a1a031 box11137_12_gram3_run0_eq (run_from_eq row11137Orientation.signs 32 56 0x32a732a6a2b5b2a5a684ba93ba52b342b271a2717261b1802130321084b9b398b09893a763a7b4964276a2b572b598b4b694ba84a9649864ba93b05232a1b671a671b271726180312130321084b9b3a893a7ba97b197b496a2b5b694b1949864976484a374a3ba937183ba43814343a132a190a1b671b271726121a050a9b3a886a793a7ba97b4964386a2b5b694b194a9649164ba93b493a64393a1b671b2712170b3a886a793a763a7ba97b197b175 box11137_12_gram3_run32_eq (run_from_eq row11137Orientation.signs 32 24 0x32a732a6a2b5b2a5a684ba93ba52b342b271a2717261b1802130321084b9b398b09893a763a7b4964276a2b572b598b4b694ba84a9649864ba93b05232a1b671a671b271726180312130321084b9b3a893a7ba97b197b496a2b5b694b1949864976484a374a3ba937183ba43814343a1 box11137_12_gram3_run64_eq (box11137_12_gram3_run96_eq)))

def box11137_12_gram3 : Tree 12 := .close 120 0x32a732a6a2b5b2a5a684ba93ba52b342b271a2717261b1802130321084b9b398b09893a763a7b4964276a2b572b598b4b694ba84a9649864ba93b05232a1b671a671b271726180312130321084b9b3a893a7ba97b197b496a2b5b694b1949864976484a374a3ba937183ba43814343a132a190a1b671b271726121a050a9b3a886a793a7ba97b4964386a2b5b694b194a9649164ba93b493a64393a1b671b2712170b3a886a793a763a7ba97b197b17561a4b194a9649164a643a671726121a04310b4a7b3a763a7ba97519774a661a4a96490a37183a2437081a671402151a021404310509781a371a370a340a1a031
private theorem box11137_12_gram3_checked : box11137_12_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box11137_12_gram3_run (by decide +kernel)

def box11137_12_gram1 : Tree 12 := .split 8 0x63a7a6719031402191a781a771a3a641 1 10 (71981625868646) box11137_12_gram2 box11137_12_gram3
private theorem box11137_12_gram1_checked : box11137_12_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11137_12_gram1_run box11137_12_gram1_left_eq box11137_12_gram1_right_eq box11137_12_gram2_checked box11137_12_gram3_checked

private def box11137_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram0_right.bind (run row11137Orientation.signs 1 0x81a3))).map Grid.toRows)
private def box11137_12_gram4_run0 : Option (Grid 12) := box11137_12_gram4_run0Rows.map Grid.ofRows
private theorem box11137_12_gram4_run0_eq : (box11137_12_gram0_right.bind (run row11137Orientation.signs 1 0x81a3)) = box11137_12_gram4_run0 := by decide +kernel

private theorem box11137_12_gram4_run : box11137_12_gram0_right.bind (run row11137Orientation.signs 1 0x81a3) = box11137_12_gram4_run0 :=
  box11137_12_gram4_run0_eq

private def box11137_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram4_run0 0 0 1 10 (132088015778723) false).map Grid.toRows)
private def box11137_12_gram4_left : Option (Grid 12) := box11137_12_gram4_leftRows.map Grid.ofRows
private theorem box11137_12_gram4_left_eq : splitChild? row11137Orientation.signs box11137_12_gram4_run0 0 0 1 10 (132088015778723) false = box11137_12_gram4_left := by decide +kernel

private def box11137_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram4_run0 0 0 1 10 (132088015778723) true).map Grid.toRows)
private def box11137_12_gram4_right : Option (Grid 12) := box11137_12_gram4_rightRows.map Grid.ofRows
private theorem box11137_12_gram4_right_eq : splitChild? row11137Orientation.signs box11137_12_gram4_run0 0 0 1 10 (132088015778723) true = box11137_12_gram4_right := by decide +kernel

private theorem box11137_12_gram5_run : box11137_12_gram4_left.bind (run row11137Orientation.signs 0 0x0) = box11137_12_gram4_left :=
  run_from_zero row11137Orientation.signs 0 box11137_12_gram4_left

private def box11137_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram4_left 0 0 1 10 (117061418301204) false).map Grid.toRows)
private def box11137_12_gram5_left : Option (Grid 12) := box11137_12_gram5_leftRows.map Grid.ofRows
private theorem box11137_12_gram5_left_eq : splitChild? row11137Orientation.signs box11137_12_gram4_left 0 0 1 10 (117061418301204) false = box11137_12_gram5_left := by decide +kernel

private def box11137_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram4_left 0 0 1 10 (117061418301204) true).map Grid.toRows)
private def box11137_12_gram5_right : Option (Grid 12) := box11137_12_gram5_rightRows.map Grid.ofRows
private theorem box11137_12_gram5_right_eq : splitChild? row11137Orientation.signs box11137_12_gram4_left 0 0 1 10 (117061418301204) true = box11137_12_gram5_right := by decide +kernel

private def box11137_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram5_left.bind (run row11137Orientation.signs 32 0x821082b992b892b792b6217672b5b2a5b27582b4b6949864a243b781b681b2718271726198b092a021a0b180b170324084b990b8b497b4964276a2b582b572b5b69498648073b0524081b671b271b071726121a084b9ba97b1975097a2b5a9649864976484a374a370a3b183b083b24343a190a140a17081a6718671a031903180313210b4a9b3a8b39893a743a791a7ba9761a4a9649864976474a381a3a07374a1748143817081a6718671214081a771a340a1a031))).map Grid.toRows)
private def box11137_12_gram6_run0 : Option (Grid 12) := box11137_12_gram6_run0Rows.map Grid.ofRows
private theorem box11137_12_gram6_run0_eq : (box11137_12_gram5_left.bind (run row11137Orientation.signs 32 0x821082b992b892b792b6217672b5b2a5b27582b4b6949864a243b781b681b2718271726198b092a021a0b180b170324084b990b8b497b4964276a2b582b572b5b69498648073b0524081b671b271b071726121a084b9ba97b1975097a2b5a9649864976484a374a370a3b183b083b24343a190a140a17081a6718671a031903180313210b4a9b3a8b39893a743a791a7ba9761a4a9649864976474a381a3a07374a1748143817081a6718671214081a771a340a1a031)) = box11137_12_gram6_run0 := by decide +kernel

private def box11137_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram6_run0.bind (run row11137Orientation.signs 32 0x821082b992b892b792b6217672b5b2a5b27582b4b6949864a243b781b681b2718271726198b092a021a0b180b170324084b990b8b497b4964276a2b582b572b5b69498648073b0524081b671b271b071726121a084b9ba97b1975097a2b5a9649864976484a374a370a3b183b083b24343a190a140a1))).map Grid.toRows)
private def box11137_12_gram6_run32 : Option (Grid 12) := box11137_12_gram6_run32Rows.map Grid.ofRows
private theorem box11137_12_gram6_run32_eq : (box11137_12_gram6_run0.bind (run row11137Orientation.signs 32 0x821082b992b892b792b6217672b5b2a5b27582b4b6949864a243b781b681b2718271726198b092a021a0b180b170324084b990b8b497b4964276a2b582b572b5b69498648073b0524081b671b271b071726121a084b9ba97b1975097a2b5a9649864976484a374a370a3b183b083b24343a190a140a1)) = box11137_12_gram6_run32 := by decide +kernel

private def box11137_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram6_run32.bind (run row11137Orientation.signs 27 0x821082b992b892b792b6217672b5b2a5b27582b4b6949864a243b781b681b2718271726198b092a021a0b180b170324084b990b8b497))).map Grid.toRows)
private def box11137_12_gram6_run64 : Option (Grid 12) := box11137_12_gram6_run64Rows.map Grid.ofRows
private theorem box11137_12_gram6_run64_eq : (box11137_12_gram6_run32.bind (run row11137Orientation.signs 27 0x821082b992b892b792b6217672b5b2a5b27582b4b6949864a243b781b681b2718271726198b092a021a0b180b170324084b990b8b497)) = box11137_12_gram6_run64 := by decide +kernel

private theorem box11137_12_gram6_run : box11137_12_gram5_left.bind (run row11137Orientation.signs 91 0x821082b992b892b792b6217672b5b2a5b27582b4b6949864a243b781b681b2718271726198b092a021a0b180b170324084b990b8b497b4964276a2b582b572b5b69498648073b0524081b671b271b071726121a084b9ba97b1975097a2b5a9649864976484a374a370a3b183b083b24343a190a140a17081a6718671a031903180313210b4a9b3a8b39893a743a791a7ba9761a4a9649864976474a381a3a07374a1748143817081a6718671214081a771a340a1a031) = box11137_12_gram6_run64 :=
  run_from_eq row11137Orientation.signs 32 59 0x821082b992b892b792b6217672b5b2a5b27582b4b6949864a243b781b681b2718271726198b092a021a0b180b170324084b990b8b497b4964276a2b582b572b5b69498648073b0524081b671b271b071726121a084b9ba97b1975097a2b5a9649864976484a374a370a3b183b083b24343a190a140a17081a6718671a031903180313210b4a9b3a8b39893a743a791a7ba9761a4a9649864976474a381a3a07374a1748143817081a6718671214081a771a340a1a031 box11137_12_gram6_run0_eq (run_from_eq row11137Orientation.signs 32 27 0x821082b992b892b792b6217672b5b2a5b27582b4b6949864a243b781b681b2718271726198b092a021a0b180b170324084b990b8b497b4964276a2b582b572b5b69498648073b0524081b671b271b071726121a084b9ba97b1975097a2b5a9649864976484a374a370a3b183b083b24343a190a140a1 box11137_12_gram6_run32_eq (box11137_12_gram6_run64_eq))

def box11137_12_gram6 : Tree 12 := .close 91 0x821082b992b892b792b6217672b5b2a5b27582b4b6949864a243b781b681b2718271726198b092a021a0b180b170324084b990b8b497b4964276a2b582b572b5b69498648073b0524081b671b271b071726121a084b9ba97b1975097a2b5a9649864976484a374a370a3b183b083b24343a190a140a17081a6718671a031903180313210b4a9b3a8b39893a743a791a7ba9761a4a9649864976474a381a3a07374a1748143817081a6718671214081a771a340a1a031
private theorem box11137_12_gram6_checked : box11137_12_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box11137_12_gram6_run (by decide +kernel)

private def box11137_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram5_right.bind (run row11137Orientation.signs 3 0x3210708151a3))).map Grid.toRows)
private def box11137_12_gram7_run0 : Option (Grid 12) := box11137_12_gram7_run0Rows.map Grid.ofRows
private theorem box11137_12_gram7_run0_eq : (box11137_12_gram5_right.bind (run row11137Orientation.signs 3 0x3210708151a3)) = box11137_12_gram7_run0 := by decide +kernel

private theorem box11137_12_gram7_run : box11137_12_gram5_right.bind (run row11137Orientation.signs 3 0x3210708151a3) = box11137_12_gram7_run0 :=
  box11137_12_gram7_run0_eq

private def box11137_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram7_run0 0 0 1 10 (124574717039963) false).map Grid.toRows)
private def box11137_12_gram7_left : Option (Grid 12) := box11137_12_gram7_leftRows.map Grid.ofRows
private theorem box11137_12_gram7_left_eq : splitChild? row11137Orientation.signs box11137_12_gram7_run0 0 0 1 10 (124574717039963) false = box11137_12_gram7_left := by decide +kernel

private def box11137_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram7_run0 0 0 1 10 (124574717039963) true).map Grid.toRows)
private def box11137_12_gram7_right : Option (Grid 12) := box11137_12_gram7_rightRows.map Grid.ofRows
private theorem box11137_12_gram7_right_eq : splitChild? row11137Orientation.signs box11137_12_gram7_run0 0 0 1 10 (124574717039963) true = box11137_12_gram7_right := by decide +kernel

private theorem box11137_12_gram8_run : box11137_12_gram7_left.bind (run row11137Orientation.signs 0 0x0) = box11137_12_gram7_left :=
  run_from_zero row11137Orientation.signs 0 box11137_12_gram7_left

private def box11137_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram7_left 0 0 1 10 (120818067670583) false).map Grid.toRows)
private def box11137_12_gram8_left : Option (Grid 12) := box11137_12_gram8_leftRows.map Grid.ofRows
private theorem box11137_12_gram8_left_eq : splitChild? row11137Orientation.signs box11137_12_gram7_left 0 0 1 10 (120818067670583) false = box11137_12_gram8_left := by decide +kernel

private def box11137_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram7_left 0 0 1 10 (120818067670583) true).map Grid.toRows)
private def box11137_12_gram8_right : Option (Grid 12) := box11137_12_gram8_rightRows.map Grid.ofRows
private theorem box11137_12_gram8_right_eq : splitChild? row11137Orientation.signs box11137_12_gram7_left 0 0 1 10 (120818067670583) true = box11137_12_gram8_right := by decide +kernel

private theorem box11137_12_gram9_run : box11137_12_gram8_left.bind (run row11137Orientation.signs 0 0x0) = box11137_12_gram8_left :=
  run_from_zero row11137Orientation.signs 0 box11137_12_gram8_left

private def box11137_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram8_left 0 0 1 10 (118939742985893) false).map Grid.toRows)
private def box11137_12_gram9_left : Option (Grid 12) := box11137_12_gram9_leftRows.map Grid.ofRows
private theorem box11137_12_gram9_left_eq : splitChild? row11137Orientation.signs box11137_12_gram8_left 0 0 1 10 (118939742985893) false = box11137_12_gram9_left := by decide +kernel

private def box11137_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram8_left 0 0 1 10 (118939742985893) true).map Grid.toRows)
private def box11137_12_gram9_right : Option (Grid 12) := box11137_12_gram9_rightRows.map Grid.ofRows
private theorem box11137_12_gram9_right_eq : splitChild? row11137Orientation.signs box11137_12_gram8_left 0 0 1 10 (118939742985893) true = box11137_12_gram9_right := by decide +kernel

private def box11137_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram9_left.bind (run row11137Orientation.signs 2 0x40a1a031))).map Grid.toRows)
private def box11137_12_gram10_run0 : Option (Grid 12) := box11137_12_gram10_run0Rows.map Grid.ofRows
private theorem box11137_12_gram10_run0_eq : (box11137_12_gram9_left.bind (run row11137Orientation.signs 2 0x40a1a031)) = box11137_12_gram10_run0 := by decide +kernel

private theorem box11137_12_gram10_run : box11137_12_gram9_left.bind (run row11137Orientation.signs 2 0x40a1a031) = box11137_12_gram10_run0 :=
  box11137_12_gram10_run0_eq

private def box11137_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram10_run0 0 0 0 10 (19175509600022) false).map Grid.toRows)
private def box11137_12_gram10_left : Option (Grid 12) := box11137_12_gram10_leftRows.map Grid.ofRows
private theorem box11137_12_gram10_left_eq : splitChild? row11137Orientation.signs box11137_12_gram10_run0 0 0 0 10 (19175509600022) false = box11137_12_gram10_left := by decide +kernel

private def box11137_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram10_run0 0 0 0 10 (19175509600022) true).map Grid.toRows)
private def box11137_12_gram10_right : Option (Grid 12) := box11137_12_gram10_rightRows.map Grid.ofRows
private theorem box11137_12_gram10_right_eq : splitChild? row11137Orientation.signs box11137_12_gram10_run0 0 0 0 10 (19175509600022) true = box11137_12_gram10_right := by decide +kernel

private def box11137_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram10_left.bind (run row11137Orientation.signs 26 0xb582b2818271726185a082a0b1a021a021708540a2408240723081307130b0a8b08782a372a380a370a350a240a1a03132a0a240))).map Grid.toRows)
private def box11137_12_gram11_run0 : Option (Grid 12) := box11137_12_gram11_run0Rows.map Grid.ofRows
private theorem box11137_12_gram11_run0_eq : (box11137_12_gram10_left.bind (run row11137Orientation.signs 26 0xb582b2818271726185a082a0b1a021a021708540a2408240723081307130b0a8b08782a372a380a370a350a240a1a03132a0a240)) = box11137_12_gram11_run0 := by decide +kernel

private theorem box11137_12_gram11_run : box11137_12_gram10_left.bind (run row11137Orientation.signs 26 0xb582b2818271726185a082a0b1a021a021708540a2408240723081307130b0a8b08782a372a380a370a350a240a1a03132a0a240) = box11137_12_gram11_run0 :=
  box11137_12_gram11_run0_eq

def box11137_12_gram11 : Tree 12 := .close 26 0xb582b2818271726185a082a0b1a021a021708540a2408240723081307130b0a8b08782a372a380a370a350a240a1a03132a0a240
private theorem box11137_12_gram11_checked : box11137_12_gram11.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box11137_12_gram11_run (by decide +kernel)

private def box11137_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram10_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031))).map Grid.toRows)
private def box11137_12_gram12_run0 : Option (Grid 12) := box11137_12_gram12_run0Rows.map Grid.ofRows
private theorem box11137_12_gram12_run0_eq : (box11137_12_gram10_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031)) = box11137_12_gram12_run0 := by decide +kernel

private theorem box11137_12_gram12_run : box11137_12_gram10_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031) = box11137_12_gram12_run0 :=
  box11137_12_gram12_run0_eq

def box11137_12_gram12 : Tree 12 := .close 6 0xa05250a151a0a24040a1a031
private theorem box11137_12_gram12_checked : box11137_12_gram12.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box11137_12_gram12_run (by decide +kernel)

def box11137_12_gram10 : Tree 12 := .split 2 0x40a1a031 0 10 (19175509600022) box11137_12_gram11 box11137_12_gram12
private theorem box11137_12_gram10_checked : box11137_12_gram10.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box11137_12_gram10_run box11137_12_gram10_left_eq box11137_12_gram10_right_eq box11137_12_gram11_checked box11137_12_gram12_checked

private def box11137_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram9_right.bind (run row11137Orientation.signs 3 0x43a140a1a031))).map Grid.toRows)
private def box11137_12_gram13_run0 : Option (Grid 12) := box11137_12_gram13_run0Rows.map Grid.ofRows
private theorem box11137_12_gram13_run0_eq : (box11137_12_gram9_right.bind (run row11137Orientation.signs 3 0x43a140a1a031)) = box11137_12_gram13_run0 := by decide +kernel

private theorem box11137_12_gram13_run : box11137_12_gram9_right.bind (run row11137Orientation.signs 3 0x43a140a1a031) = box11137_12_gram13_run0 :=
  box11137_12_gram13_run0_eq

private def box11137_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram13_run0 0 0 0 10 (19962619085301) false).map Grid.toRows)
private def box11137_12_gram13_left : Option (Grid 12) := box11137_12_gram13_leftRows.map Grid.ofRows
private theorem box11137_12_gram13_left_eq : splitChild? row11137Orientation.signs box11137_12_gram13_run0 0 0 0 10 (19962619085301) false = box11137_12_gram13_left := by decide +kernel

private def box11137_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram13_run0 0 0 0 10 (19962619085301) true).map Grid.toRows)
private def box11137_12_gram13_right : Option (Grid 12) := box11137_12_gram13_rightRows.map Grid.ofRows
private theorem box11137_12_gram13_right_eq : splitChild? row11137Orientation.signs box11137_12_gram13_run0 0 0 0 10 (19962619085301) true = box11137_12_gram13_right := by decide +kernel

private def box11137_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram13_left.bind (run row11137Orientation.signs 32 0xb094b0849074976474a3b4839062b35243a184a0b3a053a043a0b2a032a0ba405340a2405420b0a8b087b295b084608480a370a39243504354a250a2536240a1a03143a032a0a240))).map Grid.toRows)
private def box11137_12_gram14_run0 : Option (Grid 12) := box11137_12_gram14_run0Rows.map Grid.ofRows
private theorem box11137_12_gram14_run0_eq : (box11137_12_gram13_left.bind (run row11137Orientation.signs 32 0xb094b0849074976474a3b4839062b35243a184a0b3a053a043a0b2a032a0ba405340a2405420b0a8b087b295b084608480a370a39243504354a250a2536240a1a03143a032a0a240)) = box11137_12_gram14_run0 := by decide +kernel

private def box11137_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram14_run0.bind (run row11137Orientation.signs 4 0xb094b08490749764))).map Grid.toRows)
private def box11137_12_gram14_run32 : Option (Grid 12) := box11137_12_gram14_run32Rows.map Grid.ofRows
private theorem box11137_12_gram14_run32_eq : (box11137_12_gram14_run0.bind (run row11137Orientation.signs 4 0xb094b08490749764)) = box11137_12_gram14_run32 := by decide +kernel

private theorem box11137_12_gram14_run : box11137_12_gram13_left.bind (run row11137Orientation.signs 36 0xb094b0849074976474a3b4839062b35243a184a0b3a053a043a0b2a032a0ba405340a2405420b0a8b087b295b084608480a370a39243504354a250a2536240a1a03143a032a0a240) = box11137_12_gram14_run32 :=
  run_from_eq row11137Orientation.signs 32 4 0xb094b0849074976474a3b4839062b35243a184a0b3a053a043a0b2a032a0ba405340a2405420b0a8b087b295b084608480a370a39243504354a250a2536240a1a03143a032a0a240 box11137_12_gram14_run0_eq (box11137_12_gram14_run32_eq)

def box11137_12_gram14 : Tree 12 := .close 36 0xb094b0849074976474a3b4839062b35243a184a0b3a053a043a0b2a032a0ba405340a2405420b0a8b087b295b084608480a370a39243504354a250a2536240a1a03143a032a0a240
private theorem box11137_12_gram14_checked : box11137_12_gram14.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box11137_12_gram14_run (by decide +kernel)

private def box11137_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram13_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031))).map Grid.toRows)
private def box11137_12_gram15_run0 : Option (Grid 12) := box11137_12_gram15_run0Rows.map Grid.ofRows
private theorem box11137_12_gram15_run0_eq : (box11137_12_gram13_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031)) = box11137_12_gram15_run0 := by decide +kernel

private theorem box11137_12_gram15_run : box11137_12_gram13_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031) = box11137_12_gram15_run0 :=
  box11137_12_gram15_run0_eq

def box11137_12_gram15 : Tree 12 := .close 6 0xa05250a151a0a24040a1a031
private theorem box11137_12_gram15_checked : box11137_12_gram15.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box11137_12_gram15_run (by decide +kernel)

def box11137_12_gram13 : Tree 12 := .split 3 0x43a140a1a031 0 10 (19962619085301) box11137_12_gram14 box11137_12_gram15
private theorem box11137_12_gram13_checked : box11137_12_gram13.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box11137_12_gram13_run box11137_12_gram13_left_eq box11137_12_gram13_right_eq box11137_12_gram14_checked box11137_12_gram15_checked

def box11137_12_gram9 : Tree 12 := .split 0 0x0 1 10 (118939742985893) box11137_12_gram10 box11137_12_gram13
private theorem box11137_12_gram9_checked : box11137_12_gram9.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box11137_12_gram9_run box11137_12_gram9_left_eq box11137_12_gram9_right_eq box11137_12_gram10_checked box11137_12_gram13_checked

private theorem box11137_12_gram16_run : box11137_12_gram8_right.bind (run row11137Orientation.signs 0 0x0) = box11137_12_gram8_right :=
  run_from_zero row11137Orientation.signs 0 box11137_12_gram8_right

private def box11137_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram8_right 0 0 1 10 (122696392355273) false).map Grid.toRows)
private def box11137_12_gram16_left : Option (Grid 12) := box11137_12_gram16_leftRows.map Grid.ofRows
private theorem box11137_12_gram16_left_eq : splitChild? row11137Orientation.signs box11137_12_gram8_right 0 0 1 10 (122696392355273) false = box11137_12_gram16_left := by decide +kernel

private def box11137_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram8_right 0 0 1 10 (122696392355273) true).map Grid.toRows)
private def box11137_12_gram16_right : Option (Grid 12) := box11137_12_gram16_rightRows.map Grid.ofRows
private theorem box11137_12_gram16_right_eq : splitChild? row11137Orientation.signs box11137_12_gram8_right 0 0 1 10 (122696392355273) true = box11137_12_gram16_right := by decide +kernel

private def box11137_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram16_left.bind (run row11137Orientation.signs 5 0x50a2a24343a140a1a031))).map Grid.toRows)
private def box11137_12_gram17_run0 : Option (Grid 12) := box11137_12_gram17_run0Rows.map Grid.ofRows
private theorem box11137_12_gram17_run0_eq : (box11137_12_gram16_left.bind (run row11137Orientation.signs 5 0x50a2a24343a140a1a031)) = box11137_12_gram17_run0 := by decide +kernel

private theorem box11137_12_gram17_run : box11137_12_gram16_left.bind (run row11137Orientation.signs 5 0x50a2a24343a140a1a031) = box11137_12_gram17_run0 :=
  box11137_12_gram17_run0_eq

private def box11137_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram17_run0 0 0 0 10 (20747872554137) false).map Grid.toRows)
private def box11137_12_gram17_left : Option (Grid 12) := box11137_12_gram17_leftRows.map Grid.ofRows
private theorem box11137_12_gram17_left_eq : splitChild? row11137Orientation.signs box11137_12_gram17_run0 0 0 0 10 (20747872554137) false = box11137_12_gram17_left := by decide +kernel

private def box11137_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram17_run0 0 0 0 10 (20747872554137) true).map Grid.toRows)
private def box11137_12_gram17_right : Option (Grid 12) := box11137_12_gram17_rightRows.map Grid.ofRows
private theorem box11137_12_gram17_right_eq : splitChild? row11137Orientation.signs box11137_12_gram17_run0 0 0 0 10 (20747872554137) true = box11137_12_gram17_right := by decide +kernel

private def box11137_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram17_left.bind (run row11137Orientation.signs 32 0xb0949074976474a3b4839062b352b05243a1b27184a053a043a032a0b1a0b480b3805340a24021305420b0a8b087608472a380a370a39243504354a250a2536240a1a03132a0a240))).map Grid.toRows)
private def box11137_12_gram18_run0 : Option (Grid 12) := box11137_12_gram18_run0Rows.map Grid.ofRows
private theorem box11137_12_gram18_run0_eq : (box11137_12_gram17_left.bind (run row11137Orientation.signs 32 0xb0949074976474a3b4839062b352b05243a1b27184a053a043a032a0b1a0b480b3805340a24021305420b0a8b087608472a380a370a39243504354a250a2536240a1a03132a0a240)) = box11137_12_gram18_run0 := by decide +kernel

private def box11137_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram18_run0.bind (run row11137Orientation.signs 4 0xb0949074976474a3))).map Grid.toRows)
private def box11137_12_gram18_run32 : Option (Grid 12) := box11137_12_gram18_run32Rows.map Grid.ofRows
private theorem box11137_12_gram18_run32_eq : (box11137_12_gram18_run0.bind (run row11137Orientation.signs 4 0xb0949074976474a3)) = box11137_12_gram18_run32 := by decide +kernel

private theorem box11137_12_gram18_run : box11137_12_gram17_left.bind (run row11137Orientation.signs 36 0xb0949074976474a3b4839062b352b05243a1b27184a053a043a032a0b1a0b480b3805340a24021305420b0a8b087608472a380a370a39243504354a250a2536240a1a03132a0a240) = box11137_12_gram18_run32 :=
  run_from_eq row11137Orientation.signs 32 4 0xb0949074976474a3b4839062b352b05243a1b27184a053a043a032a0b1a0b480b3805340a24021305420b0a8b087608472a380a370a39243504354a250a2536240a1a03132a0a240 box11137_12_gram18_run0_eq (box11137_12_gram18_run32_eq)

def box11137_12_gram18 : Tree 12 := .close 36 0xb0949074976474a3b4839062b352b05243a1b27184a053a043a032a0b1a0b480b3805340a24021305420b0a8b087608472a380a370a39243504354a250a2536240a1a03132a0a240
private theorem box11137_12_gram18_checked : box11137_12_gram18.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box11137_12_gram18_run (by decide +kernel)

private def box11137_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram17_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031))).map Grid.toRows)
private def box11137_12_gram19_run0 : Option (Grid 12) := box11137_12_gram19_run0Rows.map Grid.ofRows
private theorem box11137_12_gram19_run0_eq : (box11137_12_gram17_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031)) = box11137_12_gram19_run0 := by decide +kernel

private theorem box11137_12_gram19_run : box11137_12_gram17_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031) = box11137_12_gram19_run0 :=
  box11137_12_gram19_run0_eq

def box11137_12_gram19 : Tree 12 := .close 6 0xa05250a151a0a24040a1a031
private theorem box11137_12_gram19_checked : box11137_12_gram19.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box11137_12_gram19_run (by decide +kernel)

def box11137_12_gram17 : Tree 12 := .split 5 0x50a2a24343a140a1a031 0 10 (20747872554137) box11137_12_gram18 box11137_12_gram19
private theorem box11137_12_gram17_checked : box11137_12_gram17.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box11137_12_gram17_run box11137_12_gram17_left_eq box11137_12_gram17_right_eq box11137_12_gram18_checked box11137_12_gram19_checked

private def box11137_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram16_right.bind (run row11137Orientation.signs 14 0x50a285a998649062608161a4a67181a371a351a3a24343a140a1a031))).map Grid.toRows)
private def box11137_12_gram20_run0 : Option (Grid 12) := box11137_12_gram20_run0Rows.map Grid.ofRows
private theorem box11137_12_gram20_run0_eq : (box11137_12_gram16_right.bind (run row11137Orientation.signs 14 0x50a285a998649062608161a4a67181a371a351a3a24343a140a1a031)) = box11137_12_gram20_run0 := by decide +kernel

private theorem box11137_12_gram20_run : box11137_12_gram16_right.bind (run row11137Orientation.signs 14 0x50a285a998649062608161a4a67181a371a351a3a24343a140a1a031) = box11137_12_gram20_run0 :=
  box11137_12_gram20_run0_eq

private def box11137_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram20_run0 0 0 0 10 (21530121410181) false).map Grid.toRows)
private def box11137_12_gram20_left : Option (Grid 12) := box11137_12_gram20_leftRows.map Grid.ofRows
private theorem box11137_12_gram20_left_eq : splitChild? row11137Orientation.signs box11137_12_gram20_run0 0 0 0 10 (21530121410181) false = box11137_12_gram20_left := by decide +kernel

private def box11137_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram20_run0 0 0 0 10 (21530121410181) true).map Grid.toRows)
private def box11137_12_gram20_right : Option (Grid 12) := box11137_12_gram20_rightRows.map Grid.ofRows
private theorem box11137_12_gram20_right_eq : splitChild? row11137Orientation.signs box11137_12_gram20_run0 0 0 0 10 (21530121410181) true = box11137_12_gram20_right := by decide +kernel

private def box11137_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram20_left.bind (run row11137Orientation.signs 32 0xb094b4839062b352b05243a1b2816081867184a053a043a092a032a0b1a021a0a240824081305320b0a850a8b3a7b087b29590a490a380a370a3924350a240a1a03182a032a0a240))).map Grid.toRows)
private def box11137_12_gram21_run0 : Option (Grid 12) := box11137_12_gram21_run0Rows.map Grid.ofRows
private theorem box11137_12_gram21_run0_eq : (box11137_12_gram20_left.bind (run row11137Orientation.signs 32 0xb094b4839062b352b05243a1b2816081867184a053a043a092a032a0b1a021a0a240824081305320b0a850a8b3a7b087b29590a490a380a370a3924350a240a1a03182a032a0a240)) = box11137_12_gram21_run0 := by decide +kernel

private def box11137_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram21_run0.bind (run row11137Orientation.signs 4 0xb094b4839062b352))).map Grid.toRows)
private def box11137_12_gram21_run32 : Option (Grid 12) := box11137_12_gram21_run32Rows.map Grid.ofRows
private theorem box11137_12_gram21_run32_eq : (box11137_12_gram21_run0.bind (run row11137Orientation.signs 4 0xb094b4839062b352)) = box11137_12_gram21_run32 := by decide +kernel

private theorem box11137_12_gram21_run : box11137_12_gram20_left.bind (run row11137Orientation.signs 36 0xb094b4839062b352b05243a1b2816081867184a053a043a092a032a0b1a021a0a240824081305320b0a850a8b3a7b087b29590a490a380a370a3924350a240a1a03182a032a0a240) = box11137_12_gram21_run32 :=
  run_from_eq row11137Orientation.signs 32 4 0xb094b4839062b352b05243a1b2816081867184a053a043a092a032a0b1a021a0a240824081305320b0a850a8b3a7b087b29590a490a380a370a3924350a240a1a03182a032a0a240 box11137_12_gram21_run0_eq (box11137_12_gram21_run32_eq)

def box11137_12_gram21 : Tree 12 := .close 36 0xb094b4839062b352b05243a1b2816081867184a053a043a092a032a0b1a021a0a240824081305320b0a850a8b3a7b087b29590a490a380a370a3924350a240a1a03182a032a0a240
private theorem box11137_12_gram21_checked : box11137_12_gram21.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box11137_12_gram21_run (by decide +kernel)

private def box11137_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram20_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031))).map Grid.toRows)
private def box11137_12_gram22_run0 : Option (Grid 12) := box11137_12_gram22_run0Rows.map Grid.ofRows
private theorem box11137_12_gram22_run0_eq : (box11137_12_gram20_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031)) = box11137_12_gram22_run0 := by decide +kernel

private theorem box11137_12_gram22_run : box11137_12_gram20_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031) = box11137_12_gram22_run0 :=
  box11137_12_gram22_run0_eq

def box11137_12_gram22 : Tree 12 := .close 6 0xa05250a151a0a24040a1a031
private theorem box11137_12_gram22_checked : box11137_12_gram22.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box11137_12_gram22_run (by decide +kernel)

def box11137_12_gram20 : Tree 12 := .split 14 0x50a285a998649062608161a4a67181a371a351a3a24343a140a1a031 0 10 (21530121410181) box11137_12_gram21 box11137_12_gram22
private theorem box11137_12_gram20_checked : box11137_12_gram20.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box11137_12_gram20_run box11137_12_gram20_left_eq box11137_12_gram20_right_eq box11137_12_gram21_checked box11137_12_gram22_checked

def box11137_12_gram16 : Tree 12 := .split 0 0x0 1 10 (122696392355273) box11137_12_gram17 box11137_12_gram20
private theorem box11137_12_gram16_checked : box11137_12_gram16.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box11137_12_gram16_run box11137_12_gram16_left_eq box11137_12_gram16_right_eq box11137_12_gram17_checked box11137_12_gram20_checked

def box11137_12_gram8 : Tree 12 := .split 0 0x0 1 10 (120818067670583) box11137_12_gram9 box11137_12_gram16
private theorem box11137_12_gram8_checked : box11137_12_gram8.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box11137_12_gram8_run box11137_12_gram8_left_eq box11137_12_gram8_right_eq box11137_12_gram9_checked box11137_12_gram16_checked

private def box11137_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram7_right.bind (run row11137Orientation.signs 12 0x3240a68774814081867161a4b08484a381a371a343a1a671))).map Grid.toRows)
private def box11137_12_gram23_run0 : Option (Grid 12) := box11137_12_gram23_run0Rows.map Grid.ofRows
private theorem box11137_12_gram23_run0_eq : (box11137_12_gram7_right.bind (run row11137Orientation.signs 12 0x3240a68774814081867161a4b08484a381a371a343a1a671)) = box11137_12_gram23_run0 := by decide +kernel

private theorem box11137_12_gram23_run : box11137_12_gram7_right.bind (run row11137Orientation.signs 12 0x3240a68774814081867161a4b08484a381a371a343a1a671) = box11137_12_gram23_run0 :=
  box11137_12_gram23_run0_eq

private def box11137_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram23_run0 0 0 1 10 (128331366409343) false).map Grid.toRows)
private def box11137_12_gram23_left : Option (Grid 12) := box11137_12_gram23_leftRows.map Grid.ofRows
private theorem box11137_12_gram23_left_eq : splitChild? row11137Orientation.signs box11137_12_gram23_run0 0 0 1 10 (128331366409343) false = box11137_12_gram23_left := by decide +kernel

private def box11137_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram23_run0 0 0 1 10 (128331366409343) true).map Grid.toRows)
private def box11137_12_gram23_right : Option (Grid 12) := box11137_12_gram23_rightRows.map Grid.ofRows
private theorem box11137_12_gram23_right_eq : splitChild? row11137Orientation.signs box11137_12_gram23_run0 0 0 1 10 (128331366409343) true = box11137_12_gram23_right := by decide +kernel

private def box11137_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram23_left.bind (run row11137Orientation.signs 16 0x53626532324053624081b49863a761a48073986484a371a370a343a1a671a031))).map Grid.toRows)
private def box11137_12_gram24_run0 : Option (Grid 12) := box11137_12_gram24_run0Rows.map Grid.ofRows
private theorem box11137_12_gram24_run0_eq : (box11137_12_gram23_left.bind (run row11137Orientation.signs 16 0x53626532324053624081b49863a761a48073986484a371a370a343a1a671a031)) = box11137_12_gram24_run0 := by decide +kernel

private theorem box11137_12_gram24_run : box11137_12_gram23_left.bind (run row11137Orientation.signs 16 0x53626532324053624081b49863a761a48073986484a371a370a343a1a671a031) = box11137_12_gram24_run0 :=
  box11137_12_gram24_run0_eq

private def box11137_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram24_run0 0 0 1 10 (126453041724653) false).map Grid.toRows)
private def box11137_12_gram24_left : Option (Grid 12) := box11137_12_gram24_leftRows.map Grid.ofRows
private theorem box11137_12_gram24_left_eq : splitChild? row11137Orientation.signs box11137_12_gram24_run0 0 0 1 10 (126453041724653) false = box11137_12_gram24_left := by decide +kernel

private def box11137_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram24_run0 0 0 1 10 (126453041724653) true).map Grid.toRows)
private def box11137_12_gram24_right : Option (Grid 12) := box11137_12_gram24_rightRows.map Grid.ofRows
private theorem box11137_12_gram24_right_eq : splitChild? row11137Orientation.signs box11137_12_gram24_run0 0 0 1 10 (126453041724653) true = box11137_12_gram24_right := by decide +kernel

private def box11137_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram24_left.bind (run row11137Orientation.signs 32 0x90b840b8b496b694b062b681b180b197b496b694b062b681b1a0ba80b7a8b496b694b0629062b681b1a0ba80b49692a3b062b681b1a0ba80b052b2a3504354a250a2a2b5b2a3ba80a2b5b694b243b042ba40b240b497b496b69490a3b0739062b0523240b3a893a7ba97b197b49691a4a9649164b24350435062b68160814081a6718671b3a8ba97b4965496b67561a4b694a964b183b08380736532a6713240b3a8b39893a763a7ba97b384b184a964986484a374a381a371a370a343a140a1a671a031))).map Grid.toRows)
private def box11137_12_gram25_run0 : Option (Grid 12) := box11137_12_gram25_run0Rows.map Grid.ofRows
private theorem box11137_12_gram25_run0_eq : (box11137_12_gram24_left.bind (run row11137Orientation.signs 32 0x90b840b8b496b694b062b681b180b197b496b694b062b681b1a0ba80b7a8b496b694b0629062b681b1a0ba80b49692a3b062b681b1a0ba80b052b2a3504354a250a2a2b5b2a3ba80a2b5b694b243b042ba40b240b497b496b69490a3b0739062b0523240b3a893a7ba97b197b49691a4a9649164b24350435062b68160814081a6718671b3a8ba97b4965496b67561a4b694a964b183b08380736532a6713240b3a8b39893a763a7ba97b384b184a964986484a374a381a371a370a343a140a1a671a031)) = box11137_12_gram25_run0 := by decide +kernel

private def box11137_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram25_run0.bind (run row11137Orientation.signs 32 0x90b840b8b496b694b062b681b180b197b496b694b062b681b1a0ba80b7a8b496b694b0629062b681b1a0ba80b49692a3b062b681b1a0ba80b052b2a3504354a250a2a2b5b2a3ba80a2b5b694b243b042ba40b240b497b496b69490a3b0739062b0523240b3a893a7ba97b197b49691a4a9649164b24350435062b68160814081a6718671))).map Grid.toRows)
private def box11137_12_gram25_run32 : Option (Grid 12) := box11137_12_gram25_run32Rows.map Grid.ofRows
private theorem box11137_12_gram25_run32_eq : (box11137_12_gram25_run0.bind (run row11137Orientation.signs 32 0x90b840b8b496b694b062b681b180b197b496b694b062b681b1a0ba80b7a8b496b694b0629062b681b1a0ba80b49692a3b062b681b1a0ba80b052b2a3504354a250a2a2b5b2a3ba80a2b5b694b243b042ba40b240b497b496b69490a3b0739062b0523240b3a893a7ba97b197b49691a4a9649164b24350435062b68160814081a6718671)) = box11137_12_gram25_run32 := by decide +kernel

private def box11137_12_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram25_run32.bind (run row11137Orientation.signs 32 0x90b840b8b496b694b062b681b180b197b496b694b062b681b1a0ba80b7a8b496b694b0629062b681b1a0ba80b49692a3b062b681b1a0ba80b052b2a3504354a250a2a2b5))).map Grid.toRows)
private def box11137_12_gram25_run64 : Option (Grid 12) := box11137_12_gram25_run64Rows.map Grid.ofRows
private theorem box11137_12_gram25_run64_eq : (box11137_12_gram25_run32.bind (run row11137Orientation.signs 32 0x90b840b8b496b694b062b681b180b197b496b694b062b681b1a0ba80b7a8b496b694b0629062b681b1a0ba80b49692a3b062b681b1a0ba80b052b2a3504354a250a2a2b5)) = box11137_12_gram25_run64 := by decide +kernel

private def box11137_12_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram25_run64.bind (run row11137Orientation.signs 2 0x90b840b8))).map Grid.toRows)
private def box11137_12_gram25_run96 : Option (Grid 12) := box11137_12_gram25_run96Rows.map Grid.ofRows
private theorem box11137_12_gram25_run96_eq : (box11137_12_gram25_run64.bind (run row11137Orientation.signs 2 0x90b840b8)) = box11137_12_gram25_run96 := by decide +kernel

private theorem box11137_12_gram25_run : box11137_12_gram24_left.bind (run row11137Orientation.signs 98 0x90b840b8b496b694b062b681b180b197b496b694b062b681b1a0ba80b7a8b496b694b0629062b681b1a0ba80b49692a3b062b681b1a0ba80b052b2a3504354a250a2a2b5b2a3ba80a2b5b694b243b042ba40b240b497b496b69490a3b0739062b0523240b3a893a7ba97b197b49691a4a9649164b24350435062b68160814081a6718671b3a8ba97b4965496b67561a4b694a964b183b08380736532a6713240b3a8b39893a763a7ba97b384b184a964986484a374a381a371a370a343a140a1a671a031) = box11137_12_gram25_run96 :=
  run_from_eq row11137Orientation.signs 32 66 0x90b840b8b496b694b062b681b180b197b496b694b062b681b1a0ba80b7a8b496b694b0629062b681b1a0ba80b49692a3b062b681b1a0ba80b052b2a3504354a250a2a2b5b2a3ba80a2b5b694b243b042ba40b240b497b496b69490a3b0739062b0523240b3a893a7ba97b197b49691a4a9649164b24350435062b68160814081a6718671b3a8ba97b4965496b67561a4b694a964b183b08380736532a6713240b3a8b39893a763a7ba97b384b184a964986484a374a381a371a370a343a140a1a671a031 box11137_12_gram25_run0_eq (run_from_eq row11137Orientation.signs 32 34 0x90b840b8b496b694b062b681b180b197b496b694b062b681b1a0ba80b7a8b496b694b0629062b681b1a0ba80b49692a3b062b681b1a0ba80b052b2a3504354a250a2a2b5b2a3ba80a2b5b694b243b042ba40b240b497b496b69490a3b0739062b0523240b3a893a7ba97b197b49691a4a9649164b24350435062b68160814081a6718671 box11137_12_gram25_run32_eq (run_from_eq row11137Orientation.signs 32 2 0x90b840b8b496b694b062b681b180b197b496b694b062b681b1a0ba80b7a8b496b694b0629062b681b1a0ba80b49692a3b062b681b1a0ba80b052b2a3504354a250a2a2b5 box11137_12_gram25_run64_eq (box11137_12_gram25_run96_eq)))

private def box11137_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram25_run96 0 0 0 10 (22305987162226) false).map Grid.toRows)
private def box11137_12_gram25_left : Option (Grid 12) := box11137_12_gram25_leftRows.map Grid.ofRows
private theorem box11137_12_gram25_left_eq : splitChild? row11137Orientation.signs box11137_12_gram25_run96 0 0 0 10 (22305987162226) false = box11137_12_gram25_left := by decide +kernel

private def box11137_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_12_gram25_run96 0 0 0 10 (22305987162226) true).map Grid.toRows)
private def box11137_12_gram25_right : Option (Grid 12) := box11137_12_gram25_rightRows.map Grid.ofRows
private theorem box11137_12_gram25_right_eq : splitChild? row11137Orientation.signs box11137_12_gram25_run96 0 0 0 10 (22305987162226) true = box11137_12_gram25_right := by decide +kernel

private def box11137_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram25_left.bind (run row11137Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box11137_12_gram26_run0 : Option (Grid 12) := box11137_12_gram26_run0Rows.map Grid.ofRows
private theorem box11137_12_gram26_run0_eq : (box11137_12_gram25_left.bind (run row11137Orientation.signs 2 0xa041a031)) = box11137_12_gram26_run0 := by decide +kernel

private theorem box11137_12_gram26_run : box11137_12_gram25_left.bind (run row11137Orientation.signs 2 0xa041a031) = box11137_12_gram26_run0 :=
  box11137_12_gram26_run0_eq

def box11137_12_gram26 : Tree 12 := .close 2 0xa041a031
private theorem box11137_12_gram26_checked : box11137_12_gram26.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box11137_12_gram26_run (by decide +kernel)

private def box11137_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram25_right.bind (run row11137Orientation.signs 5 0x908480a340a1a03198b0))).map Grid.toRows)
private def box11137_12_gram27_run0 : Option (Grid 12) := box11137_12_gram27_run0Rows.map Grid.ofRows
private theorem box11137_12_gram27_run0_eq : (box11137_12_gram25_right.bind (run row11137Orientation.signs 5 0x908480a340a1a03198b0)) = box11137_12_gram27_run0 := by decide +kernel

private theorem box11137_12_gram27_run : box11137_12_gram25_right.bind (run row11137Orientation.signs 5 0x908480a340a1a03198b0) = box11137_12_gram27_run0 :=
  box11137_12_gram27_run0_eq

def box11137_12_gram27 : Tree 12 := .close 5 0x908480a340a1a03198b0
private theorem box11137_12_gram27_checked : box11137_12_gram27.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box11137_12_gram27_run (by decide +kernel)

def box11137_12_gram25 : Tree 12 := .split 98 0x90b840b8b496b694b062b681b180b197b496b694b062b681b1a0ba80b7a8b496b694b0629062b681b1a0ba80b49692a3b062b681b1a0ba80b052b2a3504354a250a2a2b5b2a3ba80a2b5b694b243b042ba40b240b497b496b69490a3b0739062b0523240b3a893a7ba97b197b49691a4a9649164b24350435062b68160814081a6718671b3a8ba97b4965496b67561a4b694a964b183b08380736532a6713240b3a8b39893a763a7ba97b384b184a964986484a374a381a371a370a343a140a1a671a031 0 10 (22305987162226) box11137_12_gram26 box11137_12_gram27
private theorem box11137_12_gram25_checked : box11137_12_gram25.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box11137_12_gram25_run box11137_12_gram25_left_eq box11137_12_gram25_right_eq box11137_12_gram26_checked box11137_12_gram27_checked

private def box11137_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram24_right.bind (run row11137Orientation.signs 32 0xb043b062b342b6814081b490b480b18084b990b8b3a8b198ba97b19798b4b694a96498649164b2a390a3ba83b043b052b34260814081a6718671b3a8b2a850a893a7ba97b497b49682a591a461a460a4a96480738563a253b2435362906250626532b6816081a671867182403240b39863a7b17561a4976484a374a382a381a371a351a370a3a24343a140a1a671a031))).map Grid.toRows)
private def box11137_12_gram28_run0 : Option (Grid 12) := box11137_12_gram28_run0Rows.map Grid.ofRows
private theorem box11137_12_gram28_run0_eq : (box11137_12_gram24_right.bind (run row11137Orientation.signs 32 0xb043b062b342b6814081b490b480b18084b990b8b3a8b198ba97b19798b4b694a96498649164b2a390a3ba83b043b052b34260814081a6718671b3a8b2a850a893a7ba97b497b49682a591a461a460a4a96480738563a253b2435362906250626532b6816081a671867182403240b39863a7b17561a4976484a374a382a381a371a351a370a3a24343a140a1a671a031)) = box11137_12_gram28_run0 := by decide +kernel

private def box11137_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram28_run0.bind (run row11137Orientation.signs 32 0xb043b062b342b6814081b490b480b18084b990b8b3a8b198ba97b19798b4b694a96498649164b2a390a3ba83b043b052b34260814081a6718671b3a8b2a850a893a7ba97b497b49682a591a461a460a4))).map Grid.toRows)
private def box11137_12_gram28_run32 : Option (Grid 12) := box11137_12_gram28_run32Rows.map Grid.ofRows
private theorem box11137_12_gram28_run32_eq : (box11137_12_gram28_run0.bind (run row11137Orientation.signs 32 0xb043b062b342b6814081b490b480b18084b990b8b3a8b198ba97b19798b4b694a96498649164b2a390a3ba83b043b052b34260814081a6718671b3a8b2a850a893a7ba97b497b49682a591a461a460a4)) = box11137_12_gram28_run32 := by decide +kernel

private def box11137_12_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram28_run32.bind (run row11137Orientation.signs 8 0xb043b062b342b6814081b490b480b180))).map Grid.toRows)
private def box11137_12_gram28_run64 : Option (Grid 12) := box11137_12_gram28_run64Rows.map Grid.ofRows
private theorem box11137_12_gram28_run64_eq : (box11137_12_gram28_run32.bind (run row11137Orientation.signs 8 0xb043b062b342b6814081b490b480b180)) = box11137_12_gram28_run64 := by decide +kernel

private theorem box11137_12_gram28_run : box11137_12_gram24_right.bind (run row11137Orientation.signs 72 0xb043b062b342b6814081b490b480b18084b990b8b3a8b198ba97b19798b4b694a96498649164b2a390a3ba83b043b052b34260814081a6718671b3a8b2a850a893a7ba97b497b49682a591a461a460a4a96480738563a253b2435362906250626532b6816081a671867182403240b39863a7b17561a4976484a374a382a381a371a351a370a3a24343a140a1a671a031) = box11137_12_gram28_run64 :=
  run_from_eq row11137Orientation.signs 32 40 0xb043b062b342b6814081b490b480b18084b990b8b3a8b198ba97b19798b4b694a96498649164b2a390a3ba83b043b052b34260814081a6718671b3a8b2a850a893a7ba97b497b49682a591a461a460a4a96480738563a253b2435362906250626532b6816081a671867182403240b39863a7b17561a4976484a374a382a381a371a351a370a3a24343a140a1a671a031 box11137_12_gram28_run0_eq (run_from_eq row11137Orientation.signs 32 8 0xb043b062b342b6814081b490b480b18084b990b8b3a8b198ba97b19798b4b694a96498649164b2a390a3ba83b043b052b34260814081a6718671b3a8b2a850a893a7ba97b497b49682a591a461a460a4 box11137_12_gram28_run32_eq (box11137_12_gram28_run64_eq))

def box11137_12_gram28 : Tree 12 := .close 72 0xb043b062b342b6814081b490b480b18084b990b8b3a8b198ba97b19798b4b694a96498649164b2a390a3ba83b043b052b34260814081a6718671b3a8b2a850a893a7ba97b497b49682a591a461a460a4a96480738563a253b2435362906250626532b6816081a671867182403240b39863a7b17561a4976484a374a382a381a371a351a370a3a24343a140a1a671a031
private theorem box11137_12_gram28_checked : box11137_12_gram28.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box11137_12_gram28_run (by decide +kernel)

def box11137_12_gram24 : Tree 12 := .split 16 0x53626532324053624081b49863a761a48073986484a371a370a343a1a671a031 1 10 (126453041724653) box11137_12_gram25 box11137_12_gram28
private theorem box11137_12_gram24_checked : box11137_12_gram24.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box11137_12_gram24_run box11137_12_gram24_left_eq box11137_12_gram24_right_eq box11137_12_gram25_checked box11137_12_gram28_checked

private def box11137_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram23_right.bind (run row11137Orientation.signs 31 0xb17661a4b694b4a3b1a3ba83b783b342a671b2403240b3a8b0a8b3a7ba97b497b087b295b475a964976474a354a371a380a370a3924343a140a1a671a031))).map Grid.toRows)
private def box11137_12_gram29_run0 : Option (Grid 12) := box11137_12_gram29_run0Rows.map Grid.ofRows
private theorem box11137_12_gram29_run0_eq : (box11137_12_gram23_right.bind (run row11137Orientation.signs 31 0xb17661a4b694b4a3b1a3ba83b783b342a671b2403240b3a8b0a8b3a7ba97b497b087b295b475a964976474a354a371a380a370a3924343a140a1a671a031)) = box11137_12_gram29_run0 := by decide +kernel

private theorem box11137_12_gram29_run : box11137_12_gram23_right.bind (run row11137Orientation.signs 31 0xb17661a4b694b4a3b1a3ba83b783b342a671b2403240b3a8b0a8b3a7ba97b497b087b295b475a964976474a354a371a380a370a3924343a140a1a671a031) = box11137_12_gram29_run0 :=
  box11137_12_gram29_run0_eq

def box11137_12_gram29 : Tree 12 := .close 31 0xb17661a4b694b4a3b1a3ba83b783b342a671b2403240b3a8b0a8b3a7ba97b497b087b295b475a964976474a354a371a380a370a3924343a140a1a671a031
private theorem box11137_12_gram29_checked : box11137_12_gram29.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box11137_12_gram29_run (by decide +kernel)

def box11137_12_gram23 : Tree 12 := .split 12 0x3240a68774814081867161a4b08484a381a371a343a1a671 1 10 (128331366409343) box11137_12_gram24 box11137_12_gram29
private theorem box11137_12_gram23_checked : box11137_12_gram23.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box11137_12_gram23_run box11137_12_gram23_left_eq box11137_12_gram23_right_eq box11137_12_gram24_checked box11137_12_gram29_checked

def box11137_12_gram7 : Tree 12 := .split 3 0x3210708151a3 1 10 (124574717039963) box11137_12_gram8 box11137_12_gram23
private theorem box11137_12_gram7_checked : box11137_12_gram7.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box11137_12_gram7_run box11137_12_gram7_left_eq box11137_12_gram7_right_eq box11137_12_gram8_checked box11137_12_gram23_checked

def box11137_12_gram5 : Tree 12 := .split 0 0x0 1 10 (117061418301204) box11137_12_gram6 box11137_12_gram7
private theorem box11137_12_gram5_checked : box11137_12_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11137_12_gram5_run box11137_12_gram5_left_eq box11137_12_gram5_right_eq box11137_12_gram6_checked box11137_12_gram7_checked

private def box11137_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_12_gram4_right.bind (run row11137Orientation.signs 1 0xa031))).map Grid.toRows)
private def box11137_12_gram30_run0 : Option (Grid 12) := box11137_12_gram30_run0Rows.map Grid.ofRows
private theorem box11137_12_gram30_run0_eq : (box11137_12_gram4_right.bind (run row11137Orientation.signs 1 0xa031)) = box11137_12_gram30_run0 := by decide +kernel

private theorem box11137_12_gram30_run : box11137_12_gram4_right.bind (run row11137Orientation.signs 1 0xa031) = box11137_12_gram30_run0 :=
  box11137_12_gram30_run0_eq

def box11137_12_gram30 : Tree 12 := .close 1 0xa031
private theorem box11137_12_gram30_checked : box11137_12_gram30.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box11137_12_gram30_run (by decide +kernel)

def box11137_12_gram4 : Tree 12 := .split 1 0x81a3 1 10 (132088015778723) box11137_12_gram5 box11137_12_gram30
private theorem box11137_12_gram4_checked : box11137_12_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_12_gram4_run box11137_12_gram4_left_eq box11137_12_gram4_right_eq box11137_12_gram5_checked box11137_12_gram30_checked

def box11137_12_gram0 : Tree 12 := .split 11 0x95b795a793a753a7ba977486b3849384b184a083a142 1 10 (102034820823685) box11137_12_gram1 box11137_12_gram4
private theorem box11137_12_gram0_checked : box11137_12_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_12_start = true :=
  Tree.checkToFrom_split_eq box11137_12_gram0_run box11137_12_gram0_left_eq box11137_12_gram0_right_eq box11137_12_gram1_checked box11137_12_gram4_checked

def box11137_12 : CoherenceTree 12 := .box box11137_12_gram0

theorem box11137_12_checked : box11137_12.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11137_12_gram0)
    box11137_12_start_eq box11137_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
