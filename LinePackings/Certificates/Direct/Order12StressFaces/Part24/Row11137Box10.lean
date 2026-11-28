module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11137_10_start : Option (Grid 12) := box11137_10_startRows.map Grid.ofRows
private theorem box11137_10_start_eq : (some (angleStart row11137Pattern row11137Cuts (207482242207841, 207851678114774))) = box11137_10_start := by decide +kernel

private def box11137_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_start.bind (run row11137Orientation.signs 11 0x95b793a753a7ba97b38493846384a083a14251424021))).map Grid.toRows)
private def box11137_10_gram0_run0 : Option (Grid 12) := box11137_10_gram0_run0Rows.map Grid.ofRows
private theorem box11137_10_gram0_run0_eq : (box11137_10_start.bind (run row11137Orientation.signs 11 0x95b793a753a7ba97b38493846384a083a14251424021)) = box11137_10_gram0_run0 := by decide +kernel

private theorem box11137_10_gram0_run : box11137_10_start.bind (run row11137Orientation.signs 11 0x95b793a753a7ba97b38493846384a083a14251424021) = box11137_10_gram0_run0 :=
  box11137_10_gram0_run0_eq

private def box11137_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram0_run0 0 0 1 10 (101086315265072) false).map Grid.toRows)
private def box11137_10_gram0_left : Option (Grid 12) := box11137_10_gram0_leftRows.map Grid.ofRows
private theorem box11137_10_gram0_left_eq : splitChild? row11137Orientation.signs box11137_10_gram0_run0 0 0 1 10 (101086315265072) false = box11137_10_gram0_left := by decide +kernel

private def box11137_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram0_run0 0 0 1 10 (101086315265072) true).map Grid.toRows)
private def box11137_10_gram0_right : Option (Grid 12) := box11137_10_gram0_rightRows.map Grid.ofRows
private theorem box11137_10_gram0_right_eq : splitChild? row11137Orientation.signs box11137_10_gram0_run0 0 0 1 10 (101086315265072) true = box11137_10_gram0_right := by decide +kernel

private def box11137_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram0_left.bind (run row11137Orientation.signs 32 0xba65b694b6a365a3b4a3ba93ba52b342653243a132a1a671b271726121305320a210321053a9b3a895b793a763a7b1975097b496427632762176a2b572b5b694b1949764a164916474a370a3ba93b4937183a643b243814393a143a190a1b481b671a671a03121a03210b3a893a763a7ba97b19774a6a296b17561a4b194a964a164718381434381a671a641a03121a091a7519761a4a1837183a24381434381a6718431a031a16481a371a38143a671438661a4a16471a3a67186a7b3a763a781a7a16471a361a4a164a671904171a3a641))).map Grid.toRows)
private def box11137_10_gram1_run0 : Option (Grid 12) := box11137_10_gram1_run0Rows.map Grid.ofRows
private theorem box11137_10_gram1_run0_eq : (box11137_10_gram0_left.bind (run row11137Orientation.signs 32 0xba65b694b6a365a3b4a3ba93ba52b342653243a132a1a671b271726121305320a210321053a9b3a895b793a763a7b1975097b496427632762176a2b572b5b694b1949764a164916474a370a3ba93b4937183a643b243814393a143a190a1b481b671a671a03121a03210b3a893a763a7ba97b19774a6a296b17561a4b194a964a164718381434381a671a641a03121a091a7519761a4a1837183a24381434381a6718431a031a16481a371a38143a671438661a4a16471a3a67186a7b3a763a781a7a16471a361a4a164a671904171a3a641)) = box11137_10_gram1_run0 := by decide +kernel

private def box11137_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram1_run0.bind (run row11137Orientation.signs 32 0xba65b694b6a365a3b4a3ba93ba52b342653243a132a1a671b271726121305320a210321053a9b3a895b793a763a7b1975097b496427632762176a2b572b5b694b1949764a164916474a370a3ba93b4937183a643b243814393a143a190a1b481b671a671a03121a03210b3a893a763a7ba97b19774a6a296b17561a4b194a964a164718381434381a671a641a03121a091a7))).map Grid.toRows)
private def box11137_10_gram1_run32 : Option (Grid 12) := box11137_10_gram1_run32Rows.map Grid.ofRows
private theorem box11137_10_gram1_run32_eq : (box11137_10_gram1_run0.bind (run row11137Orientation.signs 32 0xba65b694b6a365a3b4a3ba93ba52b342653243a132a1a671b271726121305320a210321053a9b3a895b793a763a7b1975097b496427632762176a2b572b5b694b1949764a164916474a370a3ba93b4937183a643b243814393a143a190a1b481b671a671a03121a03210b3a893a763a7ba97b19774a6a296b17561a4b194a964a164718381434381a671a641a03121a091a7)) = box11137_10_gram1_run32 := by decide +kernel

private def box11137_10_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram1_run32.bind (run row11137Orientation.signs 32 0xba65b694b6a365a3b4a3ba93ba52b342653243a132a1a671b271726121305320a210321053a9b3a895b793a763a7b1975097b496427632762176a2b572b5b694b1949764a164916474a370a3ba93b4937183))).map Grid.toRows)
private def box11137_10_gram1_run64 : Option (Grid 12) := box11137_10_gram1_run64Rows.map Grid.ofRows
private theorem box11137_10_gram1_run64_eq : (box11137_10_gram1_run32.bind (run row11137Orientation.signs 32 0xba65b694b6a365a3b4a3ba93ba52b342653243a132a1a671b271726121305320a210321053a9b3a895b793a763a7b1975097b496427632762176a2b572b5b694b1949764a164916474a370a3ba93b4937183)) = box11137_10_gram1_run64 := by decide +kernel

private def box11137_10_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram1_run64.bind (run row11137Orientation.signs 9 0xba65b694b6a365a3b4a3ba93ba52b3426532))).map Grid.toRows)
private def box11137_10_gram1_run96 : Option (Grid 12) := box11137_10_gram1_run96Rows.map Grid.ofRows
private theorem box11137_10_gram1_run96_eq : (box11137_10_gram1_run64.bind (run row11137Orientation.signs 9 0xba65b694b6a365a3b4a3ba93ba52b3426532)) = box11137_10_gram1_run96 := by decide +kernel

private theorem box11137_10_gram1_run : box11137_10_gram0_left.bind (run row11137Orientation.signs 105 0xba65b694b6a365a3b4a3ba93ba52b342653243a132a1a671b271726121305320a210321053a9b3a895b793a763a7b1975097b496427632762176a2b572b5b694b1949764a164916474a370a3ba93b4937183a643b243814393a143a190a1b481b671a671a03121a03210b3a893a763a7ba97b19774a6a296b17561a4b194a964a164718381434381a671a641a03121a091a7519761a4a1837183a24381434381a6718431a031a16481a371a38143a671438661a4a16471a3a67186a7b3a763a781a7a16471a361a4a164a671904171a3a641) = box11137_10_gram1_run96 :=
  run_from_eq row11137Orientation.signs 32 73 0xba65b694b6a365a3b4a3ba93ba52b342653243a132a1a671b271726121305320a210321053a9b3a895b793a763a7b1975097b496427632762176a2b572b5b694b1949764a164916474a370a3ba93b4937183a643b243814393a143a190a1b481b671a671a03121a03210b3a893a763a7ba97b19774a6a296b17561a4b194a964a164718381434381a671a641a03121a091a7519761a4a1837183a24381434381a6718431a031a16481a371a38143a671438661a4a16471a3a67186a7b3a763a781a7a16471a361a4a164a671904171a3a641 box11137_10_gram1_run0_eq (run_from_eq row11137Orientation.signs 32 41 0xba65b694b6a365a3b4a3ba93ba52b342653243a132a1a671b271726121305320a210321053a9b3a895b793a763a7b1975097b496427632762176a2b572b5b694b1949764a164916474a370a3ba93b4937183a643b243814393a143a190a1b481b671a671a03121a03210b3a893a763a7ba97b19774a6a296b17561a4b194a964a164718381434381a671a641a03121a091a7 box11137_10_gram1_run32_eq (run_from_eq row11137Orientation.signs 32 9 0xba65b694b6a365a3b4a3ba93ba52b342653243a132a1a671b271726121305320a210321053a9b3a895b793a763a7b1975097b496427632762176a2b572b5b694b1949764a164916474a370a3ba93b4937183 box11137_10_gram1_run64_eq (box11137_10_gram1_run96_eq)))

def box11137_10_gram1 : Tree 12 := .close 105 0xba65b694b6a365a3b4a3ba93ba52b342653243a132a1a671b271726121305320a210321053a9b3a895b793a763a7b1975097b496427632762176a2b572b5b694b1949764a164916474a370a3ba93b4937183a643b243814393a143a190a1b481b671a671a03121a03210b3a893a763a7ba97b19774a6a296b17561a4b194a964a164718381434381a671a641a03121a091a7519761a4a1837183a24381434381a6718431a031a16481a371a38143a671438661a4a16471a3a67186a7b3a763a781a7a16471a361a4a164a671904171a3a641
private theorem box11137_10_gram1_checked : box11137_10_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box11137_10_gram1_run (by decide +kernel)

private def box11137_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram0_right.bind (run row11137Orientation.signs 2 0x904181a3))).map Grid.toRows)
private def box11137_10_gram2_run0 : Option (Grid 12) := box11137_10_gram2_run0Rows.map Grid.ofRows
private theorem box11137_10_gram2_run0_eq : (box11137_10_gram0_right.bind (run row11137Orientation.signs 2 0x904181a3)) = box11137_10_gram2_run0 := by decide +kernel

private theorem box11137_10_gram2_run : box11137_10_gram0_right.bind (run row11137Orientation.signs 2 0x904181a3) = box11137_10_gram2_run0 :=
  box11137_10_gram2_run0_eq

private def box11137_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram2_run0 0 0 1 10 (132992585733219) false).map Grid.toRows)
private def box11137_10_gram2_left : Option (Grid 12) := box11137_10_gram2_leftRows.map Grid.ofRows
private theorem box11137_10_gram2_left_eq : splitChild? row11137Orientation.signs box11137_10_gram2_run0 0 0 1 10 (132992585733219) false = box11137_10_gram2_left := by decide +kernel

private def box11137_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram2_run0 0 0 1 10 (132992585733219) true).map Grid.toRows)
private def box11137_10_gram2_right : Option (Grid 12) := box11137_10_gram2_rightRows.map Grid.ofRows
private theorem box11137_10_gram2_right_eq : splitChild? row11137Orientation.signs box11137_10_gram2_run0 0 0 1 10 (132992585733219) true = box11137_10_gram2_right := by decide +kernel

private theorem box11137_10_gram3_run : box11137_10_gram2_left.bind (run row11137Orientation.signs 0 0x0) = box11137_10_gram2_left :=
  run_from_zero row11137Orientation.signs 0 box11137_10_gram2_left

private def box11137_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram2_left 0 0 1 10 (117039450499145) false).map Grid.toRows)
private def box11137_10_gram3_left : Option (Grid 12) := box11137_10_gram3_leftRows.map Grid.ofRows
private theorem box11137_10_gram3_left_eq : splitChild? row11137Orientation.signs box11137_10_gram2_left 0 0 1 10 (117039450499145) false = box11137_10_gram3_left := by decide +kernel

private def box11137_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram2_left 0 0 1 10 (117039450499145) true).map Grid.toRows)
private def box11137_10_gram3_right : Option (Grid 12) := box11137_10_gram3_rightRows.map Grid.ofRows
private theorem box11137_10_gram3_right_eq : splitChild? row11137Orientation.signs box11137_10_gram2_left 0 0 1 10 (117039450499145) true = box11137_10_gram3_right := by decide +kernel

private def box11137_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram3_left.bind (run row11137Orientation.signs 32 0xa052a0424081a24121a084b950a942762176a2b572b590a5a095a9649864a6718671b271726121a084b995b7ba97b1975097b17561a4a9649864976484a374a381a3a24343a190a1a671867151a07480431091a781a7519771a370a340a1a031))).map Grid.toRows)
private def box11137_10_gram4_run0 : Option (Grid 12) := box11137_10_gram4_run0Rows.map Grid.ofRows
private theorem box11137_10_gram4_run0_eq : (box11137_10_gram3_left.bind (run row11137Orientation.signs 32 0xa052a0424081a24121a084b950a942762176a2b572b590a5a095a9649864a6718671b271726121a084b995b7ba97b1975097b17561a4a9649864976484a374a381a3a24343a190a1a671867151a07480431091a781a7519771a370a340a1a031)) = box11137_10_gram4_run0 := by decide +kernel

private def box11137_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram4_run0.bind (run row11137Orientation.signs 16 0xa052a0424081a24121a084b950a942762176a2b572b590a5a095a9649864a671))).map Grid.toRows)
private def box11137_10_gram4_run32 : Option (Grid 12) := box11137_10_gram4_run32Rows.map Grid.ofRows
private theorem box11137_10_gram4_run32_eq : (box11137_10_gram4_run0.bind (run row11137Orientation.signs 16 0xa052a0424081a24121a084b950a942762176a2b572b590a5a095a9649864a671)) = box11137_10_gram4_run32 := by decide +kernel

private theorem box11137_10_gram4_run : box11137_10_gram3_left.bind (run row11137Orientation.signs 48 0xa052a0424081a24121a084b950a942762176a2b572b590a5a095a9649864a6718671b271726121a084b995b7ba97b1975097b17561a4a9649864976484a374a381a3a24343a190a1a671867151a07480431091a781a7519771a370a340a1a031) = box11137_10_gram4_run32 :=
  run_from_eq row11137Orientation.signs 32 16 0xa052a0424081a24121a084b950a942762176a2b572b590a5a095a9649864a6718671b271726121a084b995b7ba97b1975097b17561a4a9649864976484a374a381a3a24343a190a1a671867151a07480431091a781a7519771a370a340a1a031 box11137_10_gram4_run0_eq (box11137_10_gram4_run32_eq)

def box11137_10_gram4 : Tree 12 := .close 48 0xa052a0424081a24121a084b950a942762176a2b572b590a5a095a9649864a6718671b271726121a084b995b7ba97b1975097b17561a4a9649864976484a374a381a3a24343a190a1a671867151a07480431091a781a7519771a370a340a1a031
private theorem box11137_10_gram4_checked : box11137_10_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box11137_10_gram4_run (by decide +kernel)

private def box11137_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram3_right.bind (run row11137Orientation.signs 4 0x3210a073708181a3))).map Grid.toRows)
private def box11137_10_gram5_run0 : Option (Grid 12) := box11137_10_gram5_run0Rows.map Grid.ofRows
private theorem box11137_10_gram5_run0_eq : (box11137_10_gram3_right.bind (run row11137Orientation.signs 4 0x3210a073708181a3)) = box11137_10_gram5_run0 := by decide +kernel

private theorem box11137_10_gram5_run : box11137_10_gram3_right.bind (run row11137Orientation.signs 4 0x3210a073708181a3) = box11137_10_gram5_run0 :=
  box11137_10_gram5_run0_eq

private def box11137_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram5_run0 0 0 1 10 (125016018116182) false).map Grid.toRows)
private def box11137_10_gram5_left : Option (Grid 12) := box11137_10_gram5_leftRows.map Grid.ofRows
private theorem box11137_10_gram5_left_eq : splitChild? row11137Orientation.signs box11137_10_gram5_run0 0 0 1 10 (125016018116182) false = box11137_10_gram5_left := by decide +kernel

private def box11137_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram5_run0 0 0 1 10 (125016018116182) true).map Grid.toRows)
private def box11137_10_gram5_right : Option (Grid 12) := box11137_10_gram5_rightRows.map Grid.ofRows
private theorem box11137_10_gram5_right_eq : splitChild? row11137Orientation.signs box11137_10_gram5_run0 0 0 1 10 (125016018116182) true = box11137_10_gram5_right := by decide +kernel

private theorem box11137_10_gram6_run : box11137_10_gram5_left.bind (run row11137Orientation.signs 0 0x0) = box11137_10_gram5_left :=
  run_from_zero row11137Orientation.signs 0 box11137_10_gram5_left

private def box11137_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram5_left 0 0 1 10 (121027734307663) false).map Grid.toRows)
private def box11137_10_gram6_left : Option (Grid 12) := box11137_10_gram6_leftRows.map Grid.ofRows
private theorem box11137_10_gram6_left_eq : splitChild? row11137Orientation.signs box11137_10_gram5_left 0 0 1 10 (121027734307663) false = box11137_10_gram6_left := by decide +kernel

private def box11137_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram5_left 0 0 1 10 (121027734307663) true).map Grid.toRows)
private def box11137_10_gram6_right : Option (Grid 12) := box11137_10_gram6_rightRows.map Grid.ofRows
private theorem box11137_10_gram6_right_eq : splitChild? row11137Orientation.signs box11137_10_gram5_left 0 0 1 10 (121027734307663) true = box11137_10_gram6_right := by decide +kernel

private def box11137_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram6_left.bind (run row11137Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box11137_10_gram7_run0 : Option (Grid 12) := box11137_10_gram7_run0Rows.map Grid.ofRows
private theorem box11137_10_gram7_run0_eq : (box11137_10_gram6_left.bind (run row11137Orientation.signs 1 0x91a4)) = box11137_10_gram7_run0 := by decide +kernel

private theorem box11137_10_gram7_run : box11137_10_gram6_left.bind (run row11137Orientation.signs 1 0x91a4) = box11137_10_gram7_run0 :=
  box11137_10_gram7_run0_eq

private def box11137_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram7_run0 0 0 1 10 (119033592403404) false).map Grid.toRows)
private def box11137_10_gram7_left : Option (Grid 12) := box11137_10_gram7_leftRows.map Grid.ofRows
private theorem box11137_10_gram7_left_eq : splitChild? row11137Orientation.signs box11137_10_gram7_run0 0 0 1 10 (119033592403404) false = box11137_10_gram7_left := by decide +kernel

private def box11137_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram7_run0 0 0 1 10 (119033592403404) true).map Grid.toRows)
private def box11137_10_gram7_right : Option (Grid 12) := box11137_10_gram7_rightRows.map Grid.ofRows
private theorem box11137_10_gram7_right_eq : splitChild? row11137Orientation.signs box11137_10_gram7_run0 0 0 1 10 (119033592403404) true = box11137_10_gram7_right := by decide +kernel

private def box11137_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram7_left.bind (run row11137Orientation.signs 13 0x605260a150a1a671657151a050a95197509771a390a170a1a031))).map Grid.toRows)
private def box11137_10_gram8_run0 : Option (Grid 12) := box11137_10_gram8_run0Rows.map Grid.ofRows
private theorem box11137_10_gram8_run0_eq : (box11137_10_gram7_left.bind (run row11137Orientation.signs 13 0x605260a150a1a671657151a050a95197509771a390a170a1a031)) = box11137_10_gram8_run0 := by decide +kernel

private theorem box11137_10_gram8_run : box11137_10_gram7_left.bind (run row11137Orientation.signs 13 0x605260a150a1a671657151a050a95197509771a390a170a1a031) = box11137_10_gram8_run0 :=
  box11137_10_gram8_run0_eq

def box11137_10_gram8 : Tree 12 := .close 13 0x605260a150a1a671657151a050a95197509771a390a170a1a031
private theorem box11137_10_gram8_checked : box11137_10_gram8.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box11137_10_gram8_run (by decide +kernel)

private theorem box11137_10_gram9_run : box11137_10_gram7_right.bind (run row11137Orientation.signs 0 0x0) = box11137_10_gram7_right :=
  run_from_zero row11137Orientation.signs 0 box11137_10_gram7_right

private def box11137_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram7_right 0 0 0 10 (20841510663423) false).map Grid.toRows)
private def box11137_10_gram9_left : Option (Grid 12) := box11137_10_gram9_leftRows.map Grid.ofRows
private theorem box11137_10_gram9_left_eq : splitChild? row11137Orientation.signs box11137_10_gram7_right 0 0 0 10 (20841510663423) false = box11137_10_gram9_left := by decide +kernel

private def box11137_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram7_right 0 0 0 10 (20841510663423) true).map Grid.toRows)
private def box11137_10_gram9_right : Option (Grid 12) := box11137_10_gram9_rightRows.map Grid.ofRows
private theorem box11137_10_gram9_right_eq : splitChild? row11137Orientation.signs box11137_10_gram7_right 0 0 0 10 (20841510663423) true = box11137_10_gram9_right := by decide +kernel

private def box11137_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram9_left.bind (run row11137Orientation.signs 3 0x30a1a07330a1))).map Grid.toRows)
private def box11137_10_gram10_run0 : Option (Grid 12) := box11137_10_gram10_run0Rows.map Grid.ofRows
private theorem box11137_10_gram10_run0_eq : (box11137_10_gram9_left.bind (run row11137Orientation.signs 3 0x30a1a07330a1)) = box11137_10_gram10_run0 := by decide +kernel

private theorem box11137_10_gram10_run : box11137_10_gram9_left.bind (run row11137Orientation.signs 3 0x30a1a07330a1) = box11137_10_gram10_run0 :=
  box11137_10_gram10_run0_eq

def box11137_10_gram10 : Tree 12 := .close 3 0x30a1a07330a1
private theorem box11137_10_gram10_checked : box11137_10_gram10.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box11137_10_gram10_run (by decide +kernel)

private def box11137_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram9_right.bind (run row11137Orientation.signs 8 0xa052a24050a9509790a170a140a1a031))).map Grid.toRows)
private def box11137_10_gram11_run0 : Option (Grid 12) := box11137_10_gram11_run0Rows.map Grid.ofRows
private theorem box11137_10_gram11_run0_eq : (box11137_10_gram9_right.bind (run row11137Orientation.signs 8 0xa052a24050a9509790a170a140a1a031)) = box11137_10_gram11_run0 := by decide +kernel

private theorem box11137_10_gram11_run : box11137_10_gram9_right.bind (run row11137Orientation.signs 8 0xa052a24050a9509790a170a140a1a031) = box11137_10_gram11_run0 :=
  box11137_10_gram11_run0_eq

def box11137_10_gram11 : Tree 12 := .close 8 0xa052a24050a9509790a170a140a1a031
private theorem box11137_10_gram11_checked : box11137_10_gram11.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box11137_10_gram11_run (by decide +kernel)

def box11137_10_gram9 : Tree 12 := .split 0 0x0 0 10 (20841510663423) box11137_10_gram10 box11137_10_gram11
private theorem box11137_10_gram9_checked : box11137_10_gram9.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box11137_10_gram9_run box11137_10_gram9_left_eq box11137_10_gram9_right_eq box11137_10_gram10_checked box11137_10_gram11_checked

def box11137_10_gram7 : Tree 12 := .split 1 0x91a4 1 10 (119033592403404) box11137_10_gram8 box11137_10_gram9
private theorem box11137_10_gram7_checked : box11137_10_gram7.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box11137_10_gram7_run box11137_10_gram7_left_eq box11137_10_gram7_right_eq box11137_10_gram8_checked box11137_10_gram9_checked

private theorem box11137_10_gram12_run : box11137_10_gram6_right.bind (run row11137Orientation.signs 0 0x0) = box11137_10_gram6_right :=
  run_from_zero row11137Orientation.signs 0 box11137_10_gram6_right

private def box11137_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram6_right 0 0 1 10 (123021876211922) false).map Grid.toRows)
private def box11137_10_gram12_left : Option (Grid 12) := box11137_10_gram12_leftRows.map Grid.ofRows
private theorem box11137_10_gram12_left_eq : splitChild? row11137Orientation.signs box11137_10_gram6_right 0 0 1 10 (123021876211922) false = box11137_10_gram12_left := by decide +kernel

private def box11137_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram6_right 0 0 1 10 (123021876211922) true).map Grid.toRows)
private def box11137_10_gram12_right : Option (Grid 12) := box11137_10_gram12_rightRows.map Grid.ofRows
private theorem box11137_10_gram12_right_eq : splitChild? row11137Orientation.signs box11137_10_gram6_right 0 0 1 10 (123021876211922) true = box11137_10_gram12_right := by decide +kernel

private def box11137_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram12_left.bind (run row11137Orientation.signs 3 0x91a440a1a031))).map Grid.toRows)
private def box11137_10_gram13_run0 : Option (Grid 12) := box11137_10_gram13_run0Rows.map Grid.ofRows
private theorem box11137_10_gram13_run0_eq : (box11137_10_gram12_left.bind (run row11137Orientation.signs 3 0x91a440a1a031)) = box11137_10_gram13_run0 := by decide +kernel

private theorem box11137_10_gram13_run : box11137_10_gram12_left.bind (run row11137Orientation.signs 3 0x91a440a1a031) = box11137_10_gram13_run0 :=
  box11137_10_gram13_run0_eq

private def box11137_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram13_run0 0 0 0 10 (21676047028648) false).map Grid.toRows)
private def box11137_10_gram13_left : Option (Grid 12) := box11137_10_gram13_leftRows.map Grid.ofRows
private theorem box11137_10_gram13_left_eq : splitChild? row11137Orientation.signs box11137_10_gram13_run0 0 0 0 10 (21676047028648) false = box11137_10_gram13_left := by decide +kernel

private def box11137_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram13_run0 0 0 0 10 (21676047028648) true).map Grid.toRows)
private def box11137_10_gram13_right : Option (Grid 12) := box11137_10_gram13_rightRows.map Grid.ofRows
private theorem box11137_10_gram13_right_eq : splitChild? row11137Orientation.signs box11137_10_gram13_run0 0 0 0 10 (21676047028648) true = box11137_10_gram13_right := by decide +kernel

private def box11137_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram13_left.bind (run row11137Orientation.signs 26 0x504350b250a2b05243a154a0b2a0ba50ba405340a2405320431050a9b0a8b0a590a5b295b09590a350a290a180a140a1a031a240))).map Grid.toRows)
private def box11137_10_gram14_run0 : Option (Grid 12) := box11137_10_gram14_run0Rows.map Grid.ofRows
private theorem box11137_10_gram14_run0_eq : (box11137_10_gram13_left.bind (run row11137Orientation.signs 26 0x504350b250a2b05243a154a0b2a0ba50ba405340a2405320431050a9b0a8b0a590a5b295b09590a350a290a180a140a1a031a240)) = box11137_10_gram14_run0 := by decide +kernel

private theorem box11137_10_gram14_run : box11137_10_gram13_left.bind (run row11137Orientation.signs 26 0x504350b250a2b05243a154a0b2a0ba50ba405340a2405320431050a9b0a8b0a590a5b295b09590a350a290a180a140a1a031a240) = box11137_10_gram14_run0 :=
  box11137_10_gram14_run0_eq

def box11137_10_gram14 : Tree 12 := .close 26 0x504350b250a2b05243a154a0b2a0ba50ba405340a2405320431050a9b0a8b0a590a5b295b09590a350a290a180a140a1a031a240
private theorem box11137_10_gram14_checked : box11137_10_gram14.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box11137_10_gram14_run (by decide +kernel)

private def box11137_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram13_right.bind (run row11137Orientation.signs 8 0xa052a24050a9509790a170a140a1a031))).map Grid.toRows)
private def box11137_10_gram15_run0 : Option (Grid 12) := box11137_10_gram15_run0Rows.map Grid.ofRows
private theorem box11137_10_gram15_run0_eq : (box11137_10_gram13_right.bind (run row11137Orientation.signs 8 0xa052a24050a9509790a170a140a1a031)) = box11137_10_gram15_run0 := by decide +kernel

private theorem box11137_10_gram15_run : box11137_10_gram13_right.bind (run row11137Orientation.signs 8 0xa052a24050a9509790a170a140a1a031) = box11137_10_gram15_run0 :=
  box11137_10_gram15_run0_eq

def box11137_10_gram15 : Tree 12 := .close 8 0xa052a24050a9509790a170a140a1a031
private theorem box11137_10_gram15_checked : box11137_10_gram15.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box11137_10_gram15_run (by decide +kernel)

def box11137_10_gram13 : Tree 12 := .split 3 0x91a440a1a031 0 10 (21676047028648) box11137_10_gram14 box11137_10_gram15
private theorem box11137_10_gram13_checked : box11137_10_gram13.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box11137_10_gram13_run box11137_10_gram13_left_eq box11137_10_gram13_right_eq box11137_10_gram14_checked box11137_10_gram15_checked

private def box11137_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram12_right.bind (run row11137Orientation.signs 4 0x51a340a1a041a031))).map Grid.toRows)
private def box11137_10_gram16_run0 : Option (Grid 12) := box11137_10_gram16_run0Rows.map Grid.ofRows
private theorem box11137_10_gram16_run0_eq : (box11137_10_gram12_right.bind (run row11137Orientation.signs 4 0x51a340a1a041a031)) = box11137_10_gram16_run0 := by decide +kernel

private theorem box11137_10_gram16_run : box11137_10_gram12_right.bind (run row11137Orientation.signs 4 0x51a340a1a041a031) = box11137_10_gram16_run0 :=
  box11137_10_gram16_run0_eq

private def box11137_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram16_run0 0 0 0 10 (22508744409996) false).map Grid.toRows)
private def box11137_10_gram16_left : Option (Grid 12) := box11137_10_gram16_leftRows.map Grid.ofRows
private theorem box11137_10_gram16_left_eq : splitChild? row11137Orientation.signs box11137_10_gram16_run0 0 0 0 10 (22508744409996) false = box11137_10_gram16_left := by decide +kernel

private def box11137_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram16_run0 0 0 0 10 (22508744409996) true).map Grid.toRows)
private def box11137_10_gram16_right : Option (Grid 12) := box11137_10_gram16_rightRows.map Grid.ofRows
private theorem box11137_10_gram16_right_eq : splitChild? row11137Orientation.signs box11137_10_gram16_run0 0 0 0 10 (22508744409996) true = box11137_10_gram16_right := by decide +kernel

private def box11137_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram16_left.bind (run row11137Orientation.signs 32 0xb974976474a3b783b483b35243a184a0b3a053a043a0b2a032a0b490b480ba50ba40a240532050a9b0a8b087b0a590a5b29590a490a380a370a350a240a17481a03132a0a240))).map Grid.toRows)
private def box11137_10_gram17_run0 : Option (Grid 12) := box11137_10_gram17_run0Rows.map Grid.ofRows
private theorem box11137_10_gram17_run0_eq : (box11137_10_gram16_left.bind (run row11137Orientation.signs 32 0xb974976474a3b783b483b35243a184a0b3a053a043a0b2a032a0b490b480ba50ba40a240532050a9b0a8b087b0a590a5b29590a490a380a370a350a240a17481a03132a0a240)) = box11137_10_gram17_run0 := by decide +kernel

private def box11137_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram17_run0.bind (run row11137Orientation.signs 3 0xb974976474a3))).map Grid.toRows)
private def box11137_10_gram17_run32 : Option (Grid 12) := box11137_10_gram17_run32Rows.map Grid.ofRows
private theorem box11137_10_gram17_run32_eq : (box11137_10_gram17_run0.bind (run row11137Orientation.signs 3 0xb974976474a3)) = box11137_10_gram17_run32 := by decide +kernel

private theorem box11137_10_gram17_run : box11137_10_gram16_left.bind (run row11137Orientation.signs 35 0xb974976474a3b783b483b35243a184a0b3a053a043a0b2a032a0b490b480ba50ba40a240532050a9b0a8b087b0a590a5b29590a490a380a370a350a240a17481a03132a0a240) = box11137_10_gram17_run32 :=
  run_from_eq row11137Orientation.signs 32 3 0xb974976474a3b783b483b35243a184a0b3a053a043a0b2a032a0b490b480ba50ba40a240532050a9b0a8b087b0a590a5b29590a490a380a370a350a240a17481a03132a0a240 box11137_10_gram17_run0_eq (box11137_10_gram17_run32_eq)

def box11137_10_gram17 : Tree 12 := .close 35 0xb974976474a3b783b483b35243a184a0b3a053a043a0b2a032a0b490b480ba50ba40a240532050a9b0a8b087b0a590a5b29590a490a380a370a350a240a17481a03132a0a240
private theorem box11137_10_gram17_checked : box11137_10_gram17.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box11137_10_gram17_run (by decide +kernel)

private def box11137_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram16_right.bind (run row11137Orientation.signs 5 0xa052a24050a140a1a031))).map Grid.toRows)
private def box11137_10_gram18_run0 : Option (Grid 12) := box11137_10_gram18_run0Rows.map Grid.ofRows
private theorem box11137_10_gram18_run0_eq : (box11137_10_gram16_right.bind (run row11137Orientation.signs 5 0xa052a24050a140a1a031)) = box11137_10_gram18_run0 := by decide +kernel

private theorem box11137_10_gram18_run : box11137_10_gram16_right.bind (run row11137Orientation.signs 5 0xa052a24050a140a1a031) = box11137_10_gram18_run0 :=
  box11137_10_gram18_run0_eq

def box11137_10_gram18 : Tree 12 := .close 5 0xa052a24050a140a1a031
private theorem box11137_10_gram18_checked : box11137_10_gram18.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box11137_10_gram18_run (by decide +kernel)

def box11137_10_gram16 : Tree 12 := .split 4 0x51a340a1a041a031 0 10 (22508744409996) box11137_10_gram17 box11137_10_gram18
private theorem box11137_10_gram16_checked : box11137_10_gram16.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box11137_10_gram16_run box11137_10_gram16_left_eq box11137_10_gram16_right_eq box11137_10_gram17_checked box11137_10_gram18_checked

def box11137_10_gram12 : Tree 12 := .split 0 0x0 1 10 (123021876211922) box11137_10_gram13 box11137_10_gram16
private theorem box11137_10_gram12_checked : box11137_10_gram12.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box11137_10_gram12_run box11137_10_gram12_left_eq box11137_10_gram12_right_eq box11137_10_gram13_checked box11137_10_gram16_checked

def box11137_10_gram6 : Tree 12 := .split 0 0x0 1 10 (121027734307663) box11137_10_gram7 box11137_10_gram12
private theorem box11137_10_gram6_checked : box11137_10_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box11137_10_gram6_run box11137_10_gram6_left_eq box11137_10_gram6_right_eq box11137_10_gram7_checked box11137_10_gram12_checked

private def box11137_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram5_right.bind (run row11137Orientation.signs 2 0x748181a3))).map Grid.toRows)
private def box11137_10_gram19_run0 : Option (Grid 12) := box11137_10_gram19_run0Rows.map Grid.ofRows
private theorem box11137_10_gram19_run0_eq : (box11137_10_gram5_right.bind (run row11137Orientation.signs 2 0x748181a3)) = box11137_10_gram19_run0 := by decide +kernel

private theorem box11137_10_gram19_run : box11137_10_gram5_right.bind (run row11137Orientation.signs 2 0x748181a3) = box11137_10_gram19_run0 :=
  box11137_10_gram19_run0_eq

private def box11137_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram19_run0 0 0 1 10 (129004301924700) false).map Grid.toRows)
private def box11137_10_gram19_left : Option (Grid 12) := box11137_10_gram19_leftRows.map Grid.ofRows
private theorem box11137_10_gram19_left_eq : splitChild? row11137Orientation.signs box11137_10_gram19_run0 0 0 1 10 (129004301924700) false = box11137_10_gram19_left := by decide +kernel

private def box11137_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram19_run0 0 0 1 10 (129004301924700) true).map Grid.toRows)
private def box11137_10_gram19_right : Option (Grid 12) := box11137_10_gram19_rightRows.map Grid.ofRows
private theorem box11137_10_gram19_right_eq : splitChild? row11137Orientation.signs box11137_10_gram19_run0 0 0 1 10 (129004301924700) true = box11137_10_gram19_right := by decide +kernel

private def box11137_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram19_left.bind (run row11137Orientation.signs 10 0x53623240a6874081867163a761a4a67171a343a1))).map Grid.toRows)
private def box11137_10_gram20_run0 : Option (Grid 12) := box11137_10_gram20_run0Rows.map Grid.ofRows
private theorem box11137_10_gram20_run0_eq : (box11137_10_gram19_left.bind (run row11137Orientation.signs 10 0x53623240a6874081867163a761a4a67171a343a1)) = box11137_10_gram20_run0 := by decide +kernel

private theorem box11137_10_gram20_run : box11137_10_gram19_left.bind (run row11137Orientation.signs 10 0x53623240a6874081867163a761a4a67171a343a1) = box11137_10_gram20_run0 :=
  box11137_10_gram20_run0_eq

private def box11137_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram20_run0 0 0 1 10 (127010160020441) false).map Grid.toRows)
private def box11137_10_gram20_left : Option (Grid 12) := box11137_10_gram20_leftRows.map Grid.ofRows
private theorem box11137_10_gram20_left_eq : splitChild? row11137Orientation.signs box11137_10_gram20_run0 0 0 1 10 (127010160020441) false = box11137_10_gram20_left := by decide +kernel

private def box11137_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram20_run0 0 0 1 10 (127010160020441) true).map Grid.toRows)
private def box11137_10_gram20_right : Option (Grid 12) := box11137_10_gram20_rightRows.map Grid.ofRows
private theorem box11137_10_gram20_right_eq : splitChild? row11137Orientation.signs box11137_10_gram20_run0 0 0 1 10 (127010160020441) true = box11137_10_gram20_right := by decide +kernel

private def box11137_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram20_left.bind (run row11137Orientation.signs 19 0x51a4549691649062506265326081867163a761a480739243a671324071a370a343a140a1a031))).map Grid.toRows)
private def box11137_10_gram21_run0 : Option (Grid 12) := box11137_10_gram21_run0Rows.map Grid.ofRows
private theorem box11137_10_gram21_run0_eq : (box11137_10_gram20_left.bind (run row11137Orientation.signs 19 0x51a4549691649062506265326081867163a761a480739243a671324071a370a343a140a1a031)) = box11137_10_gram21_run0 := by decide +kernel

private theorem box11137_10_gram21_run : box11137_10_gram20_left.bind (run row11137Orientation.signs 19 0x51a4549691649062506265326081867163a761a480739243a671324071a370a343a140a1a031) = box11137_10_gram21_run0 :=
  box11137_10_gram21_run0_eq

private def box11137_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram21_run0 0 0 0 10 (23338505025332) false).map Grid.toRows)
private def box11137_10_gram21_left : Option (Grid 12) := box11137_10_gram21_leftRows.map Grid.ofRows
private theorem box11137_10_gram21_left_eq : splitChild? row11137Orientation.signs box11137_10_gram21_run0 0 0 0 10 (23338505025332) false = box11137_10_gram21_left := by decide +kernel

private def box11137_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_10_gram21_run0 0 0 0 10 (23338505025332) true).map Grid.toRows)
private def box11137_10_gram21_right : Option (Grid 12) := box11137_10_gram21_rightRows.map Grid.ofRows
private theorem box11137_10_gram21_right_eq : splitChild? row11137Orientation.signs box11137_10_gram21_run0 0 0 0 10 (23338505025332) true = box11137_10_gram21_right := by decide +kernel

private def box11137_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram21_left.bind (run row11137Orientation.signs 32 0xb0949074976474a3b4839062b352b05243a184a053a043a032a0b240a2405320b0a8b496b0a5b295b675b07570a350a3924350a25362653280a140a1a03143a032a0a240))).map Grid.toRows)
private def box11137_10_gram22_run0 : Option (Grid 12) := box11137_10_gram22_run0Rows.map Grid.ofRows
private theorem box11137_10_gram22_run0_eq : (box11137_10_gram21_left.bind (run row11137Orientation.signs 32 0xb0949074976474a3b4839062b352b05243a184a053a043a032a0b240a2405320b0a8b496b0a5b295b675b07570a350a3924350a25362653280a140a1a03143a032a0a240)) = box11137_10_gram22_run0 := by decide +kernel

private def box11137_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram22_run0.bind (run row11137Orientation.signs 2 0xb0949074))).map Grid.toRows)
private def box11137_10_gram22_run32 : Option (Grid 12) := box11137_10_gram22_run32Rows.map Grid.ofRows
private theorem box11137_10_gram22_run32_eq : (box11137_10_gram22_run0.bind (run row11137Orientation.signs 2 0xb0949074)) = box11137_10_gram22_run32 := by decide +kernel

private theorem box11137_10_gram22_run : box11137_10_gram21_left.bind (run row11137Orientation.signs 34 0xb0949074976474a3b4839062b352b05243a184a053a043a032a0b240a2405320b0a8b496b0a5b295b675b07570a350a3924350a25362653280a140a1a03143a032a0a240) = box11137_10_gram22_run32 :=
  run_from_eq row11137Orientation.signs 32 2 0xb0949074976474a3b4839062b352b05243a184a053a043a032a0b240a2405320b0a8b496b0a5b295b675b07570a350a3924350a25362653280a140a1a03143a032a0a240 box11137_10_gram22_run0_eq (box11137_10_gram22_run32_eq)

def box11137_10_gram22 : Tree 12 := .close 34 0xb0949074976474a3b4839062b352b05243a184a053a043a032a0b240a2405320b0a8b496b0a5b295b675b07570a350a3924350a25362653280a140a1a03143a032a0a240
private theorem box11137_10_gram22_checked : box11137_10_gram22.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box11137_10_gram22_run (by decide +kernel)

private def box11137_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram21_right.bind (run row11137Orientation.signs 17 0x6052504254a150a160818671657181a051a0713050a990a380a370a390a140a1a031))).map Grid.toRows)
private def box11137_10_gram23_run0 : Option (Grid 12) := box11137_10_gram23_run0Rows.map Grid.ofRows
private theorem box11137_10_gram23_run0_eq : (box11137_10_gram21_right.bind (run row11137Orientation.signs 17 0x6052504254a150a160818671657181a051a0713050a990a380a370a390a140a1a031)) = box11137_10_gram23_run0 := by decide +kernel

private theorem box11137_10_gram23_run : box11137_10_gram21_right.bind (run row11137Orientation.signs 17 0x6052504254a150a160818671657181a051a0713050a990a380a370a390a140a1a031) = box11137_10_gram23_run0 :=
  box11137_10_gram23_run0_eq

def box11137_10_gram23 : Tree 12 := .close 17 0x6052504254a150a160818671657181a051a0713050a990a380a370a390a140a1a031
private theorem box11137_10_gram23_checked : box11137_10_gram23.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box11137_10_gram23_run (by decide +kernel)

def box11137_10_gram21 : Tree 12 := .split 19 0x51a4549691649062506265326081867163a761a480739243a671324071a370a343a140a1a031 0 10 (23338505025332) box11137_10_gram22 box11137_10_gram23
private theorem box11137_10_gram21_checked : box11137_10_gram21.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box11137_10_gram21_run box11137_10_gram21_left_eq box11137_10_gram21_right_eq box11137_10_gram22_checked box11137_10_gram23_checked

private def box11137_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram20_right.bind (run row11137Orientation.signs 32 0xb694b681b490b480b18090b8b062b681b1a0ba80b694b073b2439062b342b042b240b497b496b694b0739243b052b681b041b197b496b67591a4b6949864916490a3b183b243504350626532608140818671b3a8b39893a763a7ba97b4965496b67561a4a964807353626532a6713240b184986484a374a381a371a370a343a140a1a031))).map Grid.toRows)
private def box11137_10_gram24_run0 : Option (Grid 12) := box11137_10_gram24_run0Rows.map Grid.ofRows
private theorem box11137_10_gram24_run0_eq : (box11137_10_gram20_right.bind (run row11137Orientation.signs 32 0xb694b681b490b480b18090b8b062b681b1a0ba80b694b073b2439062b342b042b240b497b496b694b0739243b052b681b041b197b496b67591a4b6949864916490a3b183b243504350626532608140818671b3a8b39893a763a7ba97b4965496b67561a4a964807353626532a6713240b184986484a374a381a371a370a343a140a1a031)) = box11137_10_gram24_run0 := by decide +kernel

private def box11137_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram24_run0.bind (run row11137Orientation.signs 32 0xb694b681b490b480b18090b8b062b681b1a0ba80b694b073b2439062b342b042b240b497b496b694b0739243b052b681b041b197b496b67591a4b6949864916490a3b183))).map Grid.toRows)
private def box11137_10_gram24_run32 : Option (Grid 12) := box11137_10_gram24_run32Rows.map Grid.ofRows
private theorem box11137_10_gram24_run32_eq : (box11137_10_gram24_run0.bind (run row11137Orientation.signs 32 0xb694b681b490b480b18090b8b062b681b1a0ba80b694b073b2439062b342b042b240b497b496b694b0739243b052b681b041b197b496b67591a4b6949864916490a3b183)) = box11137_10_gram24_run32 := by decide +kernel

private def box11137_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram24_run32.bind (run row11137Orientation.signs 2 0xb694b681))).map Grid.toRows)
private def box11137_10_gram24_run64 : Option (Grid 12) := box11137_10_gram24_run64Rows.map Grid.ofRows
private theorem box11137_10_gram24_run64_eq : (box11137_10_gram24_run32.bind (run row11137Orientation.signs 2 0xb694b681)) = box11137_10_gram24_run64 := by decide +kernel

private theorem box11137_10_gram24_run : box11137_10_gram20_right.bind (run row11137Orientation.signs 66 0xb694b681b490b480b18090b8b062b681b1a0ba80b694b073b2439062b342b042b240b497b496b694b0739243b052b681b041b197b496b67591a4b6949864916490a3b183b243504350626532608140818671b3a8b39893a763a7ba97b4965496b67561a4a964807353626532a6713240b184986484a374a381a371a370a343a140a1a031) = box11137_10_gram24_run64 :=
  run_from_eq row11137Orientation.signs 32 34 0xb694b681b490b480b18090b8b062b681b1a0ba80b694b073b2439062b342b042b240b497b496b694b0739243b052b681b041b197b496b67591a4b6949864916490a3b183b243504350626532608140818671b3a8b39893a763a7ba97b4965496b67561a4a964807353626532a6713240b184986484a374a381a371a370a343a140a1a031 box11137_10_gram24_run0_eq (run_from_eq row11137Orientation.signs 32 2 0xb694b681b490b480b18090b8b062b681b1a0ba80b694b073b2439062b342b042b240b497b496b694b0739243b052b681b041b197b496b67591a4b6949864916490a3b183 box11137_10_gram24_run32_eq (box11137_10_gram24_run64_eq))

def box11137_10_gram24 : Tree 12 := .close 66 0xb694b681b490b480b18090b8b062b681b1a0ba80b694b073b2439062b342b042b240b497b496b694b0739243b052b681b041b197b496b67591a4b6949864916490a3b183b243504350626532608140818671b3a8b39893a763a7ba97b4965496b67561a4a964807353626532a6713240b184986484a374a381a371a370a343a140a1a031
private theorem box11137_10_gram24_checked : box11137_10_gram24.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box11137_10_gram24_run (by decide +kernel)

def box11137_10_gram20 : Tree 12 := .split 10 0x53623240a6874081867163a761a4a67171a343a1 1 10 (127010160020441) box11137_10_gram21 box11137_10_gram24
private theorem box11137_10_gram20_checked : box11137_10_gram20.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box11137_10_gram20_run box11137_10_gram20_left_eq box11137_10_gram20_right_eq box11137_10_gram21_checked box11137_10_gram24_checked

private def box11137_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram19_right.bind (run row11137Orientation.signs 32 0x40b3b062b342b6814081b490b480b18090b8b19791a4b69498649164b2a390a3ba83b073a25353629062b052b3426532b3a850a893a763a7ba97b497b49660a4b694a9648073b243924353625062b68160814081a671867185713240b3a8b498b398b17561a4b384b1849864976484a374a381a371a351a370a3a24343a140a1a671a031))).map Grid.toRows)
private def box11137_10_gram25_run0 : Option (Grid 12) := box11137_10_gram25_run0Rows.map Grid.ofRows
private theorem box11137_10_gram25_run0_eq : (box11137_10_gram19_right.bind (run row11137Orientation.signs 32 0x40b3b062b342b6814081b490b480b18090b8b19791a4b69498649164b2a390a3ba83b073a25353629062b052b3426532b3a850a893a763a7ba97b497b49660a4b694a9648073b243924353625062b68160814081a671867185713240b3a8b498b398b17561a4b384b1849864976484a374a381a371a351a370a3a24343a140a1a671a031)) = box11137_10_gram25_run0 := by decide +kernel

private def box11137_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram25_run0.bind (run row11137Orientation.signs 32 0x40b3b062b342b6814081b490b480b18090b8b19791a4b69498649164b2a390a3ba83b073a25353629062b052b3426532b3a850a893a763a7ba97b497b49660a4b694a964))).map Grid.toRows)
private def box11137_10_gram25_run32 : Option (Grid 12) := box11137_10_gram25_run32Rows.map Grid.ofRows
private theorem box11137_10_gram25_run32_eq : (box11137_10_gram25_run0.bind (run row11137Orientation.signs 32 0x40b3b062b342b6814081b490b480b18090b8b19791a4b69498649164b2a390a3ba83b073a25353629062b052b3426532b3a850a893a763a7ba97b497b49660a4b694a964)) = box11137_10_gram25_run32 := by decide +kernel

private def box11137_10_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram25_run32.bind (run row11137Orientation.signs 2 0x40b3b062))).map Grid.toRows)
private def box11137_10_gram25_run64 : Option (Grid 12) := box11137_10_gram25_run64Rows.map Grid.ofRows
private theorem box11137_10_gram25_run64_eq : (box11137_10_gram25_run32.bind (run row11137Orientation.signs 2 0x40b3b062)) = box11137_10_gram25_run64 := by decide +kernel

private theorem box11137_10_gram25_run : box11137_10_gram19_right.bind (run row11137Orientation.signs 66 0x40b3b062b342b6814081b490b480b18090b8b19791a4b69498649164b2a390a3ba83b073a25353629062b052b3426532b3a850a893a763a7ba97b497b49660a4b694a9648073b243924353625062b68160814081a671867185713240b3a8b498b398b17561a4b384b1849864976484a374a381a371a351a370a3a24343a140a1a671a031) = box11137_10_gram25_run64 :=
  run_from_eq row11137Orientation.signs 32 34 0x40b3b062b342b6814081b490b480b18090b8b19791a4b69498649164b2a390a3ba83b073a25353629062b052b3426532b3a850a893a763a7ba97b497b49660a4b694a9648073b243924353625062b68160814081a671867185713240b3a8b498b398b17561a4b384b1849864976484a374a381a371a351a370a3a24343a140a1a671a031 box11137_10_gram25_run0_eq (run_from_eq row11137Orientation.signs 32 2 0x40b3b062b342b6814081b490b480b18090b8b19791a4b69498649164b2a390a3ba83b073a25353629062b052b3426532b3a850a893a763a7ba97b497b49660a4b694a964 box11137_10_gram25_run32_eq (box11137_10_gram25_run64_eq))

def box11137_10_gram25 : Tree 12 := .close 66 0x40b3b062b342b6814081b490b480b18090b8b19791a4b69498649164b2a390a3ba83b073a25353629062b052b3426532b3a850a893a763a7ba97b497b49660a4b694a9648073b243924353625062b68160814081a671867185713240b3a8b498b398b17561a4b384b1849864976484a374a381a371a351a370a3a24343a140a1a671a031
private theorem box11137_10_gram25_checked : box11137_10_gram25.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box11137_10_gram25_run (by decide +kernel)

def box11137_10_gram19 : Tree 12 := .split 2 0x748181a3 1 10 (129004301924700) box11137_10_gram20 box11137_10_gram25
private theorem box11137_10_gram19_checked : box11137_10_gram19.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box11137_10_gram19_run box11137_10_gram19_left_eq box11137_10_gram19_right_eq box11137_10_gram20_checked box11137_10_gram25_checked

def box11137_10_gram5 : Tree 12 := .split 4 0x3210a073708181a3 1 10 (125016018116182) box11137_10_gram6 box11137_10_gram19
private theorem box11137_10_gram5_checked : box11137_10_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11137_10_gram5_run box11137_10_gram5_left_eq box11137_10_gram5_right_eq box11137_10_gram6_checked box11137_10_gram19_checked

def box11137_10_gram3 : Tree 12 := .split 0 0x0 1 10 (117039450499145) box11137_10_gram4 box11137_10_gram5
private theorem box11137_10_gram3_checked : box11137_10_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box11137_10_gram3_run box11137_10_gram3_left_eq box11137_10_gram3_right_eq box11137_10_gram4_checked box11137_10_gram5_checked

private def box11137_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_10_gram2_right.bind (run row11137Orientation.signs 1 0xa031))).map Grid.toRows)
private def box11137_10_gram26_run0 : Option (Grid 12) := box11137_10_gram26_run0Rows.map Grid.ofRows
private theorem box11137_10_gram26_run0_eq : (box11137_10_gram2_right.bind (run row11137Orientation.signs 1 0xa031)) = box11137_10_gram26_run0 := by decide +kernel

private theorem box11137_10_gram26_run : box11137_10_gram2_right.bind (run row11137Orientation.signs 1 0xa031) = box11137_10_gram26_run0 :=
  box11137_10_gram26_run0_eq

def box11137_10_gram26 : Tree 12 := .close 1 0xa031
private theorem box11137_10_gram26_checked : box11137_10_gram26.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box11137_10_gram26_run (by decide +kernel)

def box11137_10_gram2 : Tree 12 := .split 2 0x904181a3 1 10 (132992585733219) box11137_10_gram3 box11137_10_gram26
private theorem box11137_10_gram2_checked : box11137_10_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_10_gram2_run box11137_10_gram2_left_eq box11137_10_gram2_right_eq box11137_10_gram3_checked box11137_10_gram26_checked

def box11137_10_gram0 : Tree 12 := .split 11 0x95b793a753a7ba97b38493846384a083a14251424021 1 10 (101086315265072) box11137_10_gram1 box11137_10_gram2
private theorem box11137_10_gram0_checked : box11137_10_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_10_start = true :=
  Tree.checkToFrom_split_eq box11137_10_gram0_run box11137_10_gram0_left_eq box11137_10_gram0_right_eq box11137_10_gram1_checked box11137_10_gram2_checked

def box11137_10 : CoherenceTree 12 := .box box11137_10_gram0

theorem box11137_10_checked : box11137_10.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11137_10_gram0)
    box11137_10_start_eq box11137_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
