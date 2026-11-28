module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27759 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27759_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27759Pattern row27759Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27759_10_start : Option (Grid 12) := box27759_10_startRows.map Grid.ofRows
private theorem box27759_10_start_eq : (some (angleStart row27759Pattern row27759Cuts (207482242207841, 207851678114774))) = box27759_10_start := by decide +kernel

private def box27759_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_start.bind (run row27759Orientation.signs 7 0x76b2b276b384ba82a78182714390))).map Grid.toRows)
private def box27759_10_gram0_run0 : Option (Grid 12) := box27759_10_gram0_run0Rows.map Grid.ofRows
private theorem box27759_10_gram0_run0_eq : (box27759_10_start.bind (run row27759Orientation.signs 7 0x76b2b276b384ba82a78182714390)) = box27759_10_gram0_run0 := by decide +kernel

private theorem box27759_10_gram0_run : box27759_10_start.bind (run row27759Orientation.signs 7 0x76b2b276b384ba82a78182714390) = box27759_10_gram0_run0 :=
  box27759_10_gram0_run0_eq

private def box27759_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram0_run0 0 0 8 9 (118224929257558) false).map Grid.toRows)
private def box27759_10_gram0_left : Option (Grid 12) := box27759_10_gram0_leftRows.map Grid.ofRows
private theorem box27759_10_gram0_left_eq : splitChild? row27759Orientation.signs box27759_10_gram0_run0 0 0 8 9 (118224929257558) false = box27759_10_gram0_left := by decide +kernel

private def box27759_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram0_run0 0 0 8 9 (118224929257558) true).map Grid.toRows)
private def box27759_10_gram0_right : Option (Grid 12) := box27759_10_gram0_rightRows.map Grid.ofRows
private theorem box27759_10_gram0_right_eq : splitChild? row27759Orientation.signs box27759_10_gram0_run0 0 0 8 9 (118224929257558) true = box27759_10_gram0_right := by decide +kernel

private def box27759_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183))).map Grid.toRows)
private def box27759_10_gram1_run0 : Option (Grid 12) := box27759_10_gram1_run0Rows.map Grid.ofRows
private theorem box27759_10_gram1_run0_eq : (box27759_10_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183)) = box27759_10_gram1_run0 := by decide +kernel

private theorem box27759_10_gram1_run : box27759_10_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183) = box27759_10_gram1_run0 :=
  box27759_10_gram1_run0_eq

private def box27759_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram1_run0 0 0 1 9 (143267170511582) false).map Grid.toRows)
private def box27759_10_gram1_left : Option (Grid 12) := box27759_10_gram1_leftRows.map Grid.ofRows
private theorem box27759_10_gram1_left_eq : splitChild? row27759Orientation.signs box27759_10_gram1_run0 0 0 1 9 (143267170511582) false = box27759_10_gram1_left := by decide +kernel

private def box27759_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram1_run0 0 0 1 9 (143267170511582) true).map Grid.toRows)
private def box27759_10_gram1_right : Option (Grid 12) := box27759_10_gram1_rightRows.map Grid.ofRows
private theorem box27759_10_gram1_right_eq : splitChild? row27759Orientation.signs box27759_10_gram1_run0 0 0 1 9 (143267170511582) true = box27759_10_gram1_right := by decide +kernel

private def box27759_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram1_left.bind (run row27759Orientation.signs 8 0xb5318031b493b1938193439180915091))).map Grid.toRows)
private def box27759_10_gram2_run0 : Option (Grid 12) := box27759_10_gram2_run0Rows.map Grid.ofRows
private theorem box27759_10_gram2_run0_eq : (box27759_10_gram1_left.bind (run row27759Orientation.signs 8 0xb5318031b493b1938193439180915091)) = box27759_10_gram2_run0 := by decide +kernel

private theorem box27759_10_gram2_run : box27759_10_gram1_left.bind (run row27759Orientation.signs 8 0xb5318031b493b1938193439180915091) = box27759_10_gram2_run0 :=
  box27759_10_gram2_run0_eq

private def box27759_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram2_run0 0 0 8 9 (75014269153793) false).map Grid.toRows)
private def box27759_10_gram2_left : Option (Grid 12) := box27759_10_gram2_leftRows.map Grid.ofRows
private theorem box27759_10_gram2_left_eq : splitChild? row27759Orientation.signs box27759_10_gram2_run0 0 0 8 9 (75014269153793) false = box27759_10_gram2_left := by decide +kernel

private def box27759_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram2_run0 0 0 8 9 (75014269153793) true).map Grid.toRows)
private def box27759_10_gram2_right : Option (Grid 12) := box27759_10_gram2_rightRows.map Grid.ofRows
private theorem box27759_10_gram2_right_eq : splitChild? row27759Orientation.signs box27759_10_gram2_run0 0 0 8 9 (75014269153793) true = box27759_10_gram2_right := by decide +kernel

private def box27759_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183))).map Grid.toRows)
private def box27759_10_gram3_run0 : Option (Grid 12) := box27759_10_gram3_run0Rows.map Grid.ofRows
private theorem box27759_10_gram3_run0_eq : (box27759_10_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183)) = box27759_10_gram3_run0 := by decide +kernel

private theorem box27759_10_gram3_run : box27759_10_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183) = box27759_10_gram3_run0 :=
  box27759_10_gram3_run0_eq

def box27759_10_gram3 : Tree 12 := .close 7 0x41a5a495a195a9539541a9839183
private theorem box27759_10_gram3_checked : box27759_10_gram3.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27759_10_gram3_run (by decide +kernel)

private def box27759_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram2_right.bind (run row27759Orientation.signs 13 0xba8282717194b49097b49053b490b0835341403143b9a9b8b398))).map Grid.toRows)
private def box27759_10_gram4_run0 : Option (Grid 12) := box27759_10_gram4_run0Rows.map Grid.ofRows
private theorem box27759_10_gram4_run0_eq : (box27759_10_gram2_right.bind (run row27759Orientation.signs 13 0xba8282717194b49097b49053b490b0835341403143b9a9b8b398)) = box27759_10_gram4_run0 := by decide +kernel

private theorem box27759_10_gram4_run : box27759_10_gram2_right.bind (run row27759Orientation.signs 13 0xba8282717194b49097b49053b490b0835341403143b9a9b8b398) = box27759_10_gram4_run0 :=
  box27759_10_gram4_run0_eq

private def box27759_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram4_run0 0 0 1 9 (110974916709986) false).map Grid.toRows)
private def box27759_10_gram4_left : Option (Grid 12) := box27759_10_gram4_leftRows.map Grid.ofRows
private theorem box27759_10_gram4_left_eq : splitChild? row27759Orientation.signs box27759_10_gram4_run0 0 0 1 9 (110974916709986) false = box27759_10_gram4_left := by decide +kernel

private def box27759_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram4_run0 0 0 1 9 (110974916709986) true).map Grid.toRows)
private def box27759_10_gram4_right : Option (Grid 12) := box27759_10_gram4_rightRows.map Grid.ofRows
private theorem box27759_10_gram4_right_eq : splitChild? row27759Orientation.signs box27759_10_gram4_run0 0 0 1 9 (110974916709986) true = box27759_10_gram4_right := by decide +kernel

private def box27759_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram4_left.bind (run row27759Orientation.signs 16 0x531053b950b9b5a8b3948593b083ba7390538591739143918091509197419541))).map Grid.toRows)
private def box27759_10_gram5_run0 : Option (Grid 12) := box27759_10_gram5_run0Rows.map Grid.ofRows
private theorem box27759_10_gram5_run0_eq : (box27759_10_gram4_left.bind (run row27759Orientation.signs 16 0x531053b950b9b5a8b3948593b083ba7390538591739143918091509197419541)) = box27759_10_gram5_run0 := by decide +kernel

private theorem box27759_10_gram5_run : box27759_10_gram4_left.bind (run row27759Orientation.signs 16 0x531053b950b9b5a8b3948593b083ba7390538591739143918091509197419541) = box27759_10_gram5_run0 :=
  box27759_10_gram5_run0_eq

def box27759_10_gram5 : Tree 12 := .close 16 0x531053b950b9b5a8b3948593b083ba7390538591739143918091509197419541
private theorem box27759_10_gram5_checked : box27759_10_gram5.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27759_10_gram5_run (by decide +kernel)

private def box27759_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram4_right.bind (run row27759Orientation.signs 32 0xa094a084a954a05484a3a453905353415041403153b943b9b5a8b395a485b59385935341b49043b9b39584b153414031b490b5a8b59385934391509195419031))).map Grid.toRows)
private def box27759_10_gram6_run0 : Option (Grid 12) := box27759_10_gram6_run0Rows.map Grid.ofRows
private theorem box27759_10_gram6_run0_eq : (box27759_10_gram4_right.bind (run row27759Orientation.signs 32 0xa094a084a954a05484a3a453905353415041403153b943b9b5a8b395a485b59385935341b49043b9b39584b153414031b490b5a8b59385934391509195419031)) = box27759_10_gram6_run0 := by decide +kernel

private theorem box27759_10_gram6_run : box27759_10_gram4_right.bind (run row27759Orientation.signs 32 0xa094a084a954a05484a3a453905353415041403153b943b9b5a8b395a485b59385935341b49043b9b39584b153414031b490b5a8b59385934391509195419031) = box27759_10_gram6_run0 :=
  box27759_10_gram6_run0_eq

def box27759_10_gram6 : Tree 12 := .close 32 0xa094a084a954a05484a3a453905353415041403153b943b9b5a8b395a485b59385935341b49043b9b39584b153414031b490b5a8b59385934391509195419031
private theorem box27759_10_gram6_checked : box27759_10_gram6.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27759_10_gram6_run (by decide +kernel)

def box27759_10_gram4 : Tree 12 := .split 13 0xba8282717194b49097b49053b490b0835341403143b9a9b8b398 1 9 (110974916709986) box27759_10_gram5 box27759_10_gram6
private theorem box27759_10_gram4_checked : box27759_10_gram4.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27759_10_gram4_run box27759_10_gram4_left_eq box27759_10_gram4_right_eq box27759_10_gram5_checked box27759_10_gram6_checked

def box27759_10_gram2 : Tree 12 := .split 8 0xb5318031b493b1938193439180915091 8 9 (75014269153793) box27759_10_gram3 box27759_10_gram4
private theorem box27759_10_gram2_checked : box27759_10_gram2.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27759_10_gram2_run box27759_10_gram2_left_eq box27759_10_gram2_right_eq box27759_10_gram3_checked box27759_10_gram4_checked

private def box27759_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram1_right.bind (run row27759Orientation.signs 1 0xb193))).map Grid.toRows)
private def box27759_10_gram7_run0 : Option (Grid 12) := box27759_10_gram7_run0Rows.map Grid.ofRows
private theorem box27759_10_gram7_run0_eq : (box27759_10_gram1_right.bind (run row27759Orientation.signs 1 0xb193)) = box27759_10_gram7_run0 := by decide +kernel

private theorem box27759_10_gram7_run : box27759_10_gram1_right.bind (run row27759Orientation.signs 1 0xb193) = box27759_10_gram7_run0 :=
  box27759_10_gram7_run0_eq

private def box27759_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram7_run0 0 0 8 9 (73411554828950) false).map Grid.toRows)
private def box27759_10_gram7_left : Option (Grid 12) := box27759_10_gram7_leftRows.map Grid.ofRows
private theorem box27759_10_gram7_left_eq : splitChild? row27759Orientation.signs box27759_10_gram7_run0 0 0 8 9 (73411554828950) false = box27759_10_gram7_left := by decide +kernel

private def box27759_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram7_run0 0 0 8 9 (73411554828950) true).map Grid.toRows)
private def box27759_10_gram7_right : Option (Grid 12) := box27759_10_gram7_rightRows.map Grid.ofRows
private theorem box27759_10_gram7_right_eq : splitChild? row27759Orientation.signs box27759_10_gram7_run0 0 0 8 9 (73411554828950) true = box27759_10_gram7_right := by decide +kernel

private def box27759_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram7_left.bind (run row27759Orientation.signs 32 0xa094a974a453a45143b9a1b8ba71a154a4b0b490ba98a798a09571b498b3b193a093b083a953504340b19781a05153415041b490439043b9b39898b3b193b083504340b1b49043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193b083b3988093a983))).map Grid.toRows)
private def box27759_10_gram8_run0 : Option (Grid 12) := box27759_10_gram8_run0Rows.map Grid.ofRows
private theorem box27759_10_gram8_run0_eq : (box27759_10_gram7_left.bind (run row27759Orientation.signs 32 0xa094a974a453a45143b9a1b8ba71a154a4b0b490ba98a798a09571b498b3b193a093b083a953504340b19781a05153415041b490439043b9b39898b3b193b083504340b1b49043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193b083b3988093a983)) = box27759_10_gram8_run0 := by decide +kernel

private def box27759_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram8_run0.bind (run row27759Orientation.signs 23 0xa094a974a453a45143b9a1b8ba71a154a4b0b490ba98a798a09571b498b3b193a093b083a953504340b19781a051))).map Grid.toRows)
private def box27759_10_gram8_run32 : Option (Grid 12) := box27759_10_gram8_run32Rows.map Grid.ofRows
private theorem box27759_10_gram8_run32_eq : (box27759_10_gram8_run0.bind (run row27759Orientation.signs 23 0xa094a974a453a45143b9a1b8ba71a154a4b0b490ba98a798a09571b498b3b193a093b083a953504340b19781a051)) = box27759_10_gram8_run32 := by decide +kernel

private theorem box27759_10_gram8_run : box27759_10_gram7_left.bind (run row27759Orientation.signs 55 0xa094a974a453a45143b9a1b8ba71a154a4b0b490ba98a798a09571b498b3b193a093b083a953504340b19781a05153415041b490439043b9b39898b3b193b083504340b1b49043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193b083b3988093a983) = box27759_10_gram8_run32 :=
  run_from_eq row27759Orientation.signs 32 23 0xa094a974a453a45143b9a1b8ba71a154a4b0b490ba98a798a09571b498b3b193a093b083a953504340b19781a05153415041b490439043b9b39898b3b193b083504340b1b49043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193b083b3988093a983 box27759_10_gram8_run0_eq (box27759_10_gram8_run32_eq)

def box27759_10_gram8 : Tree 12 := .close 55 0xa094a974a453a45143b9a1b8ba71a154a4b0b490ba98a798a09571b498b3b193a093b083a953504340b19781a05153415041b490439043b9b39898b3b193b083504340b1b49043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193b083b3988093a983
private theorem box27759_10_gram8_checked : box27759_10_gram8.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box27759_10_gram8_run (by decide +kernel)

private def box27759_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram7_right.bind (run row27759Orientation.signs 2 0xb5818593))).map Grid.toRows)
private def box27759_10_gram9_run0 : Option (Grid 12) := box27759_10_gram9_run0Rows.map Grid.ofRows
private theorem box27759_10_gram9_run0_eq : (box27759_10_gram7_right.bind (run row27759Orientation.signs 2 0xb5818593)) = box27759_10_gram9_run0 := by decide +kernel

private theorem box27759_10_gram9_run : box27759_10_gram7_right.bind (run row27759Orientation.signs 2 0xb5818593) = box27759_10_gram9_run0 :=
  box27759_10_gram9_run0_eq

private def box27759_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram9_run0 0 0 1 9 (175559424313178) false).map Grid.toRows)
private def box27759_10_gram9_left : Option (Grid 12) := box27759_10_gram9_leftRows.map Grid.ofRows
private theorem box27759_10_gram9_left_eq : splitChild? row27759Orientation.signs box27759_10_gram9_run0 0 0 1 9 (175559424313178) false = box27759_10_gram9_left := by decide +kernel

private def box27759_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram9_run0 0 0 1 9 (175559424313178) true).map Grid.toRows)
private def box27759_10_gram9_right : Option (Grid 12) := box27759_10_gram9_rightRows.map Grid.ofRows
private theorem box27759_10_gram9_right_eq : splitChild? row27759Orientation.signs box27759_10_gram9_run0 0 0 1 9 (175559424313178) true = box27759_10_gram9_right := by decide +kernel

private def box27759_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram9_left.bind (run row27759Orientation.signs 5 0x53418093439195419031))).map Grid.toRows)
private def box27759_10_gram10_run0 : Option (Grid 12) := box27759_10_gram10_run0Rows.map Grid.ofRows
private theorem box27759_10_gram10_run0_eq : (box27759_10_gram9_left.bind (run row27759Orientation.signs 5 0x53418093439195419031)) = box27759_10_gram10_run0 := by decide +kernel

private theorem box27759_10_gram10_run : box27759_10_gram9_left.bind (run row27759Orientation.signs 5 0x53418093439195419031) = box27759_10_gram10_run0 :=
  box27759_10_gram10_run0_eq

private def box27759_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram10_run0 0 0 8 9 (95818242043254) false).map Grid.toRows)
private def box27759_10_gram10_left : Option (Grid 12) := box27759_10_gram10_leftRows.map Grid.ofRows
private theorem box27759_10_gram10_left_eq : splitChild? row27759Orientation.signs box27759_10_gram10_run0 0 0 8 9 (95818242043254) false = box27759_10_gram10_left := by decide +kernel

private def box27759_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram10_run0 0 0 8 9 (95818242043254) true).map Grid.toRows)
private def box27759_10_gram10_right : Option (Grid 12) := box27759_10_gram10_rightRows.map Grid.ofRows
private theorem box27759_10_gram10_right_eq : splitChild? row27759Orientation.signs box27759_10_gram10_run0 0 0 8 9 (95818242043254) true = box27759_10_gram10_right := by decide +kernel

private def box27759_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram10_left.bind (run row27759Orientation.signs 13 0x53b9b5a8ba71a1548593ba98a798a495b193a953b398a9839781))).map Grid.toRows)
private def box27759_10_gram11_run0 : Option (Grid 12) := box27759_10_gram11_run0Rows.map Grid.ofRows
private theorem box27759_10_gram11_run0_eq : (box27759_10_gram10_left.bind (run row27759Orientation.signs 13 0x53b9b5a8ba71a1548593ba98a798a495b193a953b398a9839781)) = box27759_10_gram11_run0 := by decide +kernel

private theorem box27759_10_gram11_run : box27759_10_gram10_left.bind (run row27759Orientation.signs 13 0x53b9b5a8ba71a1548593ba98a798a495b193a953b398a9839781) = box27759_10_gram11_run0 :=
  box27759_10_gram11_run0_eq

def box27759_10_gram11 : Tree 12 := .close 13 0x53b9b5a8ba71a1548593ba98a798a495b193a953b398a9839781
private theorem box27759_10_gram11_checked : box27759_10_gram11.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27759_10_gram11_run (by decide +kernel)

private def box27759_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram10_right.bind (run row27759Orientation.signs 16 0x543153b9b5a8ba43b490a485b08384b1b395b593b1938031b5a8b39885938193))).map Grid.toRows)
private def box27759_10_gram12_run0 : Option (Grid 12) := box27759_10_gram12_run0Rows.map Grid.ofRows
private theorem box27759_10_gram12_run0_eq : (box27759_10_gram10_right.bind (run row27759Orientation.signs 16 0x543153b9b5a8ba43b490a485b08384b1b395b593b1938031b5a8b39885938193)) = box27759_10_gram12_run0 := by decide +kernel

private theorem box27759_10_gram12_run : box27759_10_gram10_right.bind (run row27759Orientation.signs 16 0x543153b9b5a8ba43b490a485b08384b1b395b593b1938031b5a8b39885938193) = box27759_10_gram12_run0 :=
  box27759_10_gram12_run0_eq

def box27759_10_gram12 : Tree 12 := .close 16 0x543153b9b5a8ba43b490a485b08384b1b395b593b1938031b5a8b39885938193
private theorem box27759_10_gram12_checked : box27759_10_gram12.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27759_10_gram12_run (by decide +kernel)

def box27759_10_gram10 : Tree 12 := .split 5 0x53418093439195419031 8 9 (95818242043254) box27759_10_gram11 box27759_10_gram12
private theorem box27759_10_gram10_checked : box27759_10_gram10.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box27759_10_gram10_run box27759_10_gram10_left_eq box27759_10_gram10_right_eq box27759_10_gram11_checked box27759_10_gram12_checked

private def box27759_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram9_right.bind (run row27759Orientation.signs 2 0xb4819031))).map Grid.toRows)
private def box27759_10_gram13_run0 : Option (Grid 12) := box27759_10_gram13_run0Rows.map Grid.ofRows
private theorem box27759_10_gram13_run0_eq : (box27759_10_gram9_right.bind (run row27759Orientation.signs 2 0xb4819031)) = box27759_10_gram13_run0 := by decide +kernel

private theorem box27759_10_gram13_run : box27759_10_gram9_right.bind (run row27759Orientation.signs 2 0xb4819031) = box27759_10_gram13_run0 :=
  box27759_10_gram13_run0_eq

private def box27759_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram13_run0 0 0 8 9 (95818242043254) false).map Grid.toRows)
private def box27759_10_gram13_left : Option (Grid 12) := box27759_10_gram13_leftRows.map Grid.ofRows
private theorem box27759_10_gram13_left_eq : splitChild? row27759Orientation.signs box27759_10_gram13_run0 0 0 8 9 (95818242043254) false = box27759_10_gram13_left := by decide +kernel

private def box27759_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram13_run0 0 0 8 9 (95818242043254) true).map Grid.toRows)
private def box27759_10_gram13_right : Option (Grid 12) := box27759_10_gram13_rightRows.map Grid.ofRows
private theorem box27759_10_gram13_right_eq : splitChild? row27759Orientation.signs box27759_10_gram13_run0 0 0 8 9 (95818242043254) true = box27759_10_gram13_right := by decide +kernel

private def box27759_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram13_left.bind (run row27759Orientation.signs 1 0xa983))).map Grid.toRows)
private def box27759_10_gram14_run0 : Option (Grid 12) := box27759_10_gram14_run0Rows.map Grid.ofRows
private theorem box27759_10_gram14_run0_eq : (box27759_10_gram13_left.bind (run row27759Orientation.signs 1 0xa983)) = box27759_10_gram14_run0 := by decide +kernel

private theorem box27759_10_gram14_run : box27759_10_gram13_left.bind (run row27759Orientation.signs 1 0xa983) = box27759_10_gram14_run0 :=
  box27759_10_gram14_run0_eq

private def box27759_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram14_run0 0 0 1 9 (191705551213976) false).map Grid.toRows)
private def box27759_10_gram14_left : Option (Grid 12) := box27759_10_gram14_leftRows.map Grid.ofRows
private theorem box27759_10_gram14_left_eq : splitChild? row27759Orientation.signs box27759_10_gram14_run0 0 0 1 9 (191705551213976) false = box27759_10_gram14_left := by decide +kernel

private def box27759_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram14_run0 0 0 1 9 (191705551213976) true).map Grid.toRows)
private def box27759_10_gram14_right : Option (Grid 12) := box27759_10_gram14_rightRows.map Grid.ofRows
private theorem box27759_10_gram14_right_eq : splitChild? row27759Orientation.signs box27759_10_gram14_run0 0 0 1 9 (191705551213976) true = box27759_10_gram14_right := by decide +kernel

private def box27759_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram14_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a953534143919541))).map Grid.toRows)
private def box27759_10_gram15_run0 : Option (Grid 12) := box27759_10_gram15_run0Rows.map Grid.ofRows
private theorem box27759_10_gram15_run0_eq : (box27759_10_gram14_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a953534143919541)) = box27759_10_gram15_run0 := by decide +kernel

private theorem box27759_10_gram15_run : box27759_10_gram14_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a953534143919541) = box27759_10_gram15_run0 :=
  box27759_10_gram15_run0_eq

def box27759_10_gram15 : Tree 12 := .close 7 0x41a5a495a195a953534143919541
private theorem box27759_10_gram15_checked : box27759_10_gram15.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box27759_10_gram15_run (by decide +kernel)

private def box27759_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram14_right.bind (run row27759Orientation.signs 22 0xa09890a5a09580a4a094a954a453a0984395a48585935093a953a05153418490439580935093439195419031))).map Grid.toRows)
private def box27759_10_gram16_run0 : Option (Grid 12) := box27759_10_gram16_run0Rows.map Grid.ofRows
private theorem box27759_10_gram16_run0_eq : (box27759_10_gram14_right.bind (run row27759Orientation.signs 22 0xa09890a5a09580a4a094a954a453a0984395a48585935093a953a05153418490439580935093439195419031)) = box27759_10_gram16_run0 := by decide +kernel

private theorem box27759_10_gram16_run : box27759_10_gram14_right.bind (run row27759Orientation.signs 22 0xa09890a5a09580a4a094a954a453a0984395a48585935093a953a05153418490439580935093439195419031) = box27759_10_gram16_run0 :=
  box27759_10_gram16_run0_eq

def box27759_10_gram16 : Tree 12 := .close 22 0xa09890a5a09580a4a094a954a453a0984395a48585935093a953a05153418490439580935093439195419031
private theorem box27759_10_gram16_checked : box27759_10_gram16.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27759_10_gram16_run (by decide +kernel)

def box27759_10_gram14 : Tree 12 := .split 1 0xa983 1 9 (191705551213976) box27759_10_gram15 box27759_10_gram16
private theorem box27759_10_gram14_checked : box27759_10_gram14.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box27759_10_gram14_run box27759_10_gram14_left_eq box27759_10_gram14_right_eq box27759_10_gram15_checked box27759_10_gram16_checked

private def box27759_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram13_right.bind (run row27759Orientation.signs 5 0xb0838490b39881938093))).map Grid.toRows)
private def box27759_10_gram17_run0 : Option (Grid 12) := box27759_10_gram17_run0Rows.map Grid.ofRows
private theorem box27759_10_gram17_run0_eq : (box27759_10_gram13_right.bind (run row27759Orientation.signs 5 0xb0838490b39881938093)) = box27759_10_gram17_run0 := by decide +kernel

private theorem box27759_10_gram17_run : box27759_10_gram13_right.bind (run row27759Orientation.signs 5 0xb0838490b39881938093) = box27759_10_gram17_run0 :=
  box27759_10_gram17_run0_eq

private def box27759_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram17_run0 0 0 1 9 (191705551213976) false).map Grid.toRows)
private def box27759_10_gram17_left : Option (Grid 12) := box27759_10_gram17_leftRows.map Grid.ofRows
private theorem box27759_10_gram17_left_eq : splitChild? row27759Orientation.signs box27759_10_gram17_run0 0 0 1 9 (191705551213976) false = box27759_10_gram17_left := by decide +kernel

private def box27759_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram17_run0 0 0 1 9 (191705551213976) true).map Grid.toRows)
private def box27759_10_gram17_right : Option (Grid 12) := box27759_10_gram17_rightRows.map Grid.ofRows
private theorem box27759_10_gram17_right_eq : splitChild? row27759Orientation.signs box27759_10_gram17_run0 0 0 1 9 (191705551213976) true = box27759_10_gram17_right := by decide +kernel

private def box27759_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram17_left.bind (run row27759Orientation.signs 8 0x543153b9b5a8b5938593539143919541))).map Grid.toRows)
private def box27759_10_gram18_run0 : Option (Grid 12) := box27759_10_gram18_run0Rows.map Grid.ofRows
private theorem box27759_10_gram18_run0_eq : (box27759_10_gram17_left.bind (run row27759Orientation.signs 8 0x543153b9b5a8b5938593539143919541)) = box27759_10_gram18_run0 := by decide +kernel

private theorem box27759_10_gram18_run : box27759_10_gram17_left.bind (run row27759Orientation.signs 8 0x543153b9b5a8b5938593539143919541) = box27759_10_gram18_run0 :=
  box27759_10_gram18_run0_eq

def box27759_10_gram18 : Tree 12 := .close 8 0x543153b9b5a8b5938593539143919541
private theorem box27759_10_gram18_checked : box27759_10_gram18.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box27759_10_gram18_run (by decide +kernel)

private def box27759_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram17_right.bind (run row27759Orientation.signs 18 0x40a9a9b8a098a954a453ba43a05153414031b4904395a4858593b0938491439195419031))).map Grid.toRows)
private def box27759_10_gram19_run0 : Option (Grid 12) := box27759_10_gram19_run0Rows.map Grid.ofRows
private theorem box27759_10_gram19_run0_eq : (box27759_10_gram17_right.bind (run row27759Orientation.signs 18 0x40a9a9b8a098a954a453ba43a05153414031b4904395a4858593b0938491439195419031)) = box27759_10_gram19_run0 := by decide +kernel

private theorem box27759_10_gram19_run : box27759_10_gram17_right.bind (run row27759Orientation.signs 18 0x40a9a9b8a098a954a453ba43a05153414031b4904395a4858593b0938491439195419031) = box27759_10_gram19_run0 :=
  box27759_10_gram19_run0_eq

def box27759_10_gram19 : Tree 12 := .close 18 0x40a9a9b8a098a954a453ba43a05153414031b4904395a4858593b0938491439195419031
private theorem box27759_10_gram19_checked : box27759_10_gram19.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box27759_10_gram19_run (by decide +kernel)

def box27759_10_gram17 : Tree 12 := .split 5 0xb0838490b39881938093 1 9 (191705551213976) box27759_10_gram18 box27759_10_gram19
private theorem box27759_10_gram17_checked : box27759_10_gram17.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27759_10_gram17_run box27759_10_gram17_left_eq box27759_10_gram17_right_eq box27759_10_gram18_checked box27759_10_gram19_checked

def box27759_10_gram13 : Tree 12 := .split 2 0xb4819031 8 9 (95818242043254) box27759_10_gram14 box27759_10_gram17
private theorem box27759_10_gram13_checked : box27759_10_gram13.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box27759_10_gram13_run box27759_10_gram13_left_eq box27759_10_gram13_right_eq box27759_10_gram14_checked box27759_10_gram17_checked

def box27759_10_gram9 : Tree 12 := .split 2 0xb5818593 1 9 (175559424313178) box27759_10_gram10 box27759_10_gram13
private theorem box27759_10_gram9_checked : box27759_10_gram9.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box27759_10_gram9_run box27759_10_gram9_left_eq box27759_10_gram9_right_eq box27759_10_gram10_checked box27759_10_gram13_checked

def box27759_10_gram7 : Tree 12 := .split 1 0xb193 8 9 (73411554828950) box27759_10_gram8 box27759_10_gram9
private theorem box27759_10_gram7_checked : box27759_10_gram7.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27759_10_gram7_run box27759_10_gram7_left_eq box27759_10_gram7_right_eq box27759_10_gram8_checked box27759_10_gram9_checked

def box27759_10_gram1 : Tree 12 := .split 2 0xb3989183 1 9 (143267170511582) box27759_10_gram2 box27759_10_gram7
private theorem box27759_10_gram1_checked : box27759_10_gram1.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27759_10_gram1_run box27759_10_gram1_left_eq box27759_10_gram1_right_eq box27759_10_gram2_checked box27759_10_gram7_checked

private def box27759_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram0_right.bind (run row27759Orientation.signs 2 0x91848490))).map Grid.toRows)
private def box27759_10_gram20_run0 : Option (Grid 12) := box27759_10_gram20_run0Rows.map Grid.ofRows
private theorem box27759_10_gram20_run0_eq : (box27759_10_gram0_right.bind (run row27759Orientation.signs 2 0x91848490)) = box27759_10_gram20_run0 := by decide +kernel

private theorem box27759_10_gram20_run : box27759_10_gram0_right.bind (run row27759Orientation.signs 2 0x91848490) = box27759_10_gram20_run0 :=
  box27759_10_gram20_run0_eq

private def box27759_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram20_run0 0 0 1 9 (137819073261421) false).map Grid.toRows)
private def box27759_10_gram20_left : Option (Grid 12) := box27759_10_gram20_leftRows.map Grid.ofRows
private theorem box27759_10_gram20_left_eq : splitChild? row27759Orientation.signs box27759_10_gram20_run0 0 0 1 9 (137819073261421) false = box27759_10_gram20_left := by decide +kernel

private def box27759_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram20_run0 0 0 1 9 (137819073261421) true).map Grid.toRows)
private def box27759_10_gram20_right : Option (Grid 12) := box27759_10_gram20_rightRows.map Grid.ofRows
private theorem box27759_10_gram20_right_eq : splitChild? row27759Orientation.signs box27759_10_gram20_run0 0 0 1 9 (137819073261421) true = box27759_10_gram20_right := by decide +kernel

private def box27759_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram20_left.bind (run row27759Orientation.signs 11 0xb384b5934391b581b384918485938493b19343919841))).map Grid.toRows)
private def box27759_10_gram21_run0 : Option (Grid 12) := box27759_10_gram21_run0Rows.map Grid.ofRows
private theorem box27759_10_gram21_run0_eq : (box27759_10_gram20_left.bind (run row27759Orientation.signs 11 0xb384b5934391b581b384918485938493b19343919841)) = box27759_10_gram21_run0 := by decide +kernel

private theorem box27759_10_gram21_run : box27759_10_gram20_left.bind (run row27759Orientation.signs 11 0xb384b5934391b581b384918485938493b19343919841) = box27759_10_gram21_run0 :=
  box27759_10_gram21_run0_eq

private def box27759_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram21_run0 0 0 8 9 (151246908246332) false).map Grid.toRows)
private def box27759_10_gram21_left : Option (Grid 12) := box27759_10_gram21_leftRows.map Grid.ofRows
private theorem box27759_10_gram21_left_eq : splitChild? row27759Orientation.signs box27759_10_gram21_run0 0 0 8 9 (151246908246332) false = box27759_10_gram21_left := by decide +kernel

private def box27759_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram21_run0 0 0 8 9 (151246908246332) true).map Grid.toRows)
private def box27759_10_gram21_right : Option (Grid 12) := box27759_10_gram21_rightRows.map Grid.ofRows
private theorem box27759_10_gram21_right_eq : splitChild? row27759Orientation.signs box27759_10_gram21_run0 0 0 8 9 (151246908246332) true = box27759_10_gram21_right := by decide +kernel

private def box27759_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram21_left.bind (run row27759Orientation.signs 29 0xb5a8859395409053954090539540905353414031954043b89053ba825091b4818271719491848493b193439197b8b398918484938193b0838091))).map Grid.toRows)
private def box27759_10_gram22_run0 : Option (Grid 12) := box27759_10_gram22_run0Rows.map Grid.ofRows
private theorem box27759_10_gram22_run0_eq : (box27759_10_gram21_left.bind (run row27759Orientation.signs 29 0xb5a8859395409053954090539540905353414031954043b89053ba825091b4818271719491848493b193439197b8b398918484938193b0838091)) = box27759_10_gram22_run0 := by decide +kernel

private theorem box27759_10_gram22_run : box27759_10_gram21_left.bind (run row27759Orientation.signs 29 0xb5a8859395409053954090539540905353414031954043b89053ba825091b4818271719491848493b193439197b8b398918484938193b0838091) = box27759_10_gram22_run0 :=
  box27759_10_gram22_run0_eq

private def box27759_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram22_run0 0 0 1 9 (108803569568044) false).map Grid.toRows)
private def box27759_10_gram22_left : Option (Grid 12) := box27759_10_gram22_leftRows.map Grid.ofRows
private theorem box27759_10_gram22_left_eq : splitChild? row27759Orientation.signs box27759_10_gram22_run0 0 0 1 9 (108803569568044) false = box27759_10_gram22_left := by decide +kernel

private def box27759_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram22_run0 0 0 1 9 (108803569568044) true).map Grid.toRows)
private def box27759_10_gram22_right : Option (Grid 12) := box27759_10_gram22_rightRows.map Grid.ofRows
private theorem box27759_10_gram22_right_eq : splitChild? row27759Orientation.signs box27759_10_gram22_run0 0 0 1 9 (108803569568044) true = box27759_10_gram22_right := by decide +kernel

private def box27759_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram22_left.bind (run row27759Orientation.signs 10 0xb095b084b5938493b05390534391809150919541))).map Grid.toRows)
private def box27759_10_gram23_run0 : Option (Grid 12) := box27759_10_gram23_run0Rows.map Grid.ofRows
private theorem box27759_10_gram23_run0_eq : (box27759_10_gram22_left.bind (run row27759Orientation.signs 10 0xb095b084b5938493b05390534391809150919541)) = box27759_10_gram23_run0 := by decide +kernel

private theorem box27759_10_gram23_run : box27759_10_gram22_left.bind (run row27759Orientation.signs 10 0xb095b084b5938493b05390534391809150919541) = box27759_10_gram23_run0 :=
  box27759_10_gram23_run0_eq

def box27759_10_gram23 : Tree 12 := .close 10 0xb095b084b5938493b05390534391809150919541
private theorem box27759_10_gram23_checked : box27759_10_gram23.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box27759_10_gram23_run (by decide +kernel)

private def box27759_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram22_right.bind (run row27759Orientation.signs 3 0x93b8b3959541))).map Grid.toRows)
private def box27759_10_gram24_run0 : Option (Grid 12) := box27759_10_gram24_run0Rows.map Grid.ofRows
private theorem box27759_10_gram24_run0_eq : (box27759_10_gram22_right.bind (run row27759Orientation.signs 3 0x93b8b3959541)) = box27759_10_gram24_run0 := by decide +kernel

private theorem box27759_10_gram24_run : box27759_10_gram22_right.bind (run row27759Orientation.signs 3 0x93b8b3959541) = box27759_10_gram24_run0 :=
  box27759_10_gram24_run0_eq

def box27759_10_gram24 : Tree 12 := .close 3 0x93b8b3959541
private theorem box27759_10_gram24_checked : box27759_10_gram24.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box27759_10_gram24_run (by decide +kernel)

def box27759_10_gram22 : Tree 12 := .split 29 0xb5a8859395409053954090539540905353414031954043b89053ba825091b4818271719491848493b193439197b8b398918484938193b0838091 1 9 (108803569568044) box27759_10_gram23 box27759_10_gram24
private theorem box27759_10_gram22_checked : box27759_10_gram22.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box27759_10_gram22_run box27759_10_gram22_left_eq box27759_10_gram22_right_eq box27759_10_gram23_checked box27759_10_gram24_checked

private def box27759_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram21_right.bind (run row27759Orientation.signs 21 0xb5a3b593ba53ba43b481b5719541534143b8b5a8b398b597b197a485719497847584b184918485938493))).map Grid.toRows)
private def box27759_10_gram25_run0 : Option (Grid 12) := box27759_10_gram25_run0Rows.map Grid.ofRows
private theorem box27759_10_gram25_run0_eq : (box27759_10_gram21_right.bind (run row27759Orientation.signs 21 0xb5a3b593ba53ba43b481b5719541534143b8b5a8b398b597b197a485719497847584b184918485938493)) = box27759_10_gram25_run0 := by decide +kernel

private theorem box27759_10_gram25_run : box27759_10_gram21_right.bind (run row27759Orientation.signs 21 0xb5a3b593ba53ba43b481b5719541534143b8b5a8b398b597b197a485719497847584b184918485938493) = box27759_10_gram25_run0 :=
  box27759_10_gram25_run0_eq

def box27759_10_gram25 : Tree 12 := .close 21 0xb5a3b593ba53ba43b481b5719541534143b8b5a8b398b597b197a485719497847584b184918485938493
private theorem box27759_10_gram25_checked : box27759_10_gram25.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box27759_10_gram25_run (by decide +kernel)

def box27759_10_gram21 : Tree 12 := .split 11 0xb384b5934391b581b384918485938493b19343919841 8 9 (151246908246332) box27759_10_gram22 box27759_10_gram25
private theorem box27759_10_gram21_checked : box27759_10_gram21.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box27759_10_gram21_run box27759_10_gram21_left_eq box27759_10_gram21_right_eq box27759_10_gram22_checked box27759_10_gram25_checked

private theorem box27759_10_gram26_run : box27759_10_gram20_right.bind (run row27759Orientation.signs 0 0x0) = box27759_10_gram20_right :=
  run_from_zero row27759Orientation.signs 0 box27759_10_gram20_right

private def box27759_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram20_right 0 0 8 9 (163038303686166) false).map Grid.toRows)
private def box27759_10_gram26_left : Option (Grid 12) := box27759_10_gram26_leftRows.map Grid.ofRows
private theorem box27759_10_gram26_left_eq : splitChild? row27759Orientation.signs box27759_10_gram20_right 0 0 8 9 (163038303686166) false = box27759_10_gram26_left := by decide +kernel

private def box27759_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram20_right 0 0 8 9 (163038303686166) true).map Grid.toRows)
private def box27759_10_gram26_right : Option (Grid 12) := box27759_10_gram26_rightRows.map Grid.ofRows
private theorem box27759_10_gram26_right_eq : splitChild? row27759Orientation.signs box27759_10_gram20_right 0 0 8 9 (163038303686166) true = box27759_10_gram26_right := by decide +kernel

private def box27759_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram26_left.bind (run row27759Orientation.signs 8 0xa4858490b5838031a9b8b39885938193))).map Grid.toRows)
private def box27759_10_gram27_run0 : Option (Grid 12) := box27759_10_gram27_run0Rows.map Grid.ofRows
private theorem box27759_10_gram27_run0_eq : (box27759_10_gram26_left.bind (run row27759Orientation.signs 8 0xa4858490b5838031a9b8b39885938193)) = box27759_10_gram27_run0 := by decide +kernel

private theorem box27759_10_gram27_run : box27759_10_gram26_left.bind (run row27759Orientation.signs 8 0xa4858490b5838031a9b8b39885938193) = box27759_10_gram27_run0 :=
  box27759_10_gram27_run0_eq

private def box27759_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram27_run0 0 0 1 9 (172835375688097) false).map Grid.toRows)
private def box27759_10_gram27_left : Option (Grid 12) := box27759_10_gram27_leftRows.map Grid.ofRows
private theorem box27759_10_gram27_left_eq : splitChild? row27759Orientation.signs box27759_10_gram27_run0 0 0 1 9 (172835375688097) false = box27759_10_gram27_left := by decide +kernel

private def box27759_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram27_run0 0 0 1 9 (172835375688097) true).map Grid.toRows)
private def box27759_10_gram27_right : Option (Grid 12) := box27759_10_gram27_rightRows.map Grid.ofRows
private theorem box27759_10_gram27_right_eq : splitChild? row27759Orientation.signs box27759_10_gram27_run0 0 0 1 9 (172835375688097) true = box27759_10_gram27_right := by decide +kernel

private def box27759_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram27_left.bind (run row27759Orientation.signs 19 0xa95353b9a9b8b5a8ba71a941a954a154b593a4535341b198a48585938493b193819343919541))).map Grid.toRows)
private def box27759_10_gram28_run0 : Option (Grid 12) := box27759_10_gram28_run0Rows.map Grid.ofRows
private theorem box27759_10_gram28_run0_eq : (box27759_10_gram27_left.bind (run row27759Orientation.signs 19 0xa95353b9a9b8b5a8ba71a941a954a154b593a4535341b198a48585938493b193819343919541)) = box27759_10_gram28_run0 := by decide +kernel

private theorem box27759_10_gram28_run : box27759_10_gram27_left.bind (run row27759Orientation.signs 19 0xa95353b9a9b8b5a8ba71a941a954a154b593a4535341b198a48585938493b193819343919541) = box27759_10_gram28_run0 :=
  box27759_10_gram28_run0_eq

def box27759_10_gram28 : Tree 12 := .close 19 0xa95353b9a9b8b5a8ba71a941a954a154b593a4535341b198a48585938493b193819343919541
private theorem box27759_10_gram28_checked : box27759_10_gram28.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box27759_10_gram28_run (by decide +kernel)

private def box27759_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram27_right.bind (run row27759Orientation.signs 11 0xa043a051a1935043a941a954a154b193a45343919541))).map Grid.toRows)
private def box27759_10_gram29_run0 : Option (Grid 12) := box27759_10_gram29_run0Rows.map Grid.ofRows
private theorem box27759_10_gram29_run0_eq : (box27759_10_gram27_right.bind (run row27759Orientation.signs 11 0xa043a051a1935043a941a954a154b193a45343919541)) = box27759_10_gram29_run0 := by decide +kernel

private theorem box27759_10_gram29_run : box27759_10_gram27_right.bind (run row27759Orientation.signs 11 0xa043a051a1935043a941a954a154b193a45343919541) = box27759_10_gram29_run0 :=
  box27759_10_gram29_run0_eq

private def box27759_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram29_run0 0 0 8 9 (140631616471862) false).map Grid.toRows)
private def box27759_10_gram29_left : Option (Grid 12) := box27759_10_gram29_leftRows.map Grid.ofRows
private theorem box27759_10_gram29_left_eq : splitChild? row27759Orientation.signs box27759_10_gram29_run0 0 0 8 9 (140631616471862) false = box27759_10_gram29_left := by decide +kernel

private def box27759_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_10_gram29_run0 0 0 8 9 (140631616471862) true).map Grid.toRows)
private def box27759_10_gram29_right : Option (Grid 12) := box27759_10_gram29_rightRows.map Grid.ofRows
private theorem box27759_10_gram29_right_eq : splitChild? row27759Orientation.signs box27759_10_gram29_run0 0 0 8 9 (140631616471862) true = box27759_10_gram29_right := by decide +kernel

private def box27759_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram29_left.bind (run row27759Orientation.signs 6 0xa395a953a940a9b8a0988093))).map Grid.toRows)
private def box27759_10_gram30_run0 : Option (Grid 12) := box27759_10_gram30_run0Rows.map Grid.ofRows
private theorem box27759_10_gram30_run0_eq : (box27759_10_gram29_left.bind (run row27759Orientation.signs 6 0xa395a953a940a9b8a0988093)) = box27759_10_gram30_run0 := by decide +kernel

private theorem box27759_10_gram30_run : box27759_10_gram29_left.bind (run row27759Orientation.signs 6 0xa395a953a940a9b8a0988093) = box27759_10_gram30_run0 :=
  box27759_10_gram30_run0_eq

def box27759_10_gram30 : Tree 12 := .close 6 0xa395a953a940a9b8a0988093
private theorem box27759_10_gram30_checked : box27759_10_gram30.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box27759_10_gram30_run (by decide +kernel)

private def box27759_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram29_right.bind (run row27759Orientation.signs 11 0x53b953a9a9b8b5a8ba43b481a940b398b19885938193))).map Grid.toRows)
private def box27759_10_gram31_run0 : Option (Grid 12) := box27759_10_gram31_run0Rows.map Grid.ofRows
private theorem box27759_10_gram31_run0_eq : (box27759_10_gram29_right.bind (run row27759Orientation.signs 11 0x53b953a9a9b8b5a8ba43b481a940b398b19885938193)) = box27759_10_gram31_run0 := by decide +kernel

private theorem box27759_10_gram31_run : box27759_10_gram29_right.bind (run row27759Orientation.signs 11 0x53b953a9a9b8b5a8ba43b481a940b398b19885938193) = box27759_10_gram31_run0 :=
  box27759_10_gram31_run0_eq

def box27759_10_gram31 : Tree 12 := .close 11 0x53b953a9a9b8b5a8ba43b481a940b398b19885938193
private theorem box27759_10_gram31_checked : box27759_10_gram31.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box27759_10_gram31_run (by decide +kernel)

def box27759_10_gram29 : Tree 12 := .split 11 0xa043a051a1935043a941a954a154b193a45343919541 8 9 (140631616471862) box27759_10_gram30 box27759_10_gram31
private theorem box27759_10_gram29_checked : box27759_10_gram29.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box27759_10_gram29_run box27759_10_gram29_left_eq box27759_10_gram29_right_eq box27759_10_gram30_checked box27759_10_gram31_checked

def box27759_10_gram27 : Tree 12 := .split 8 0xa4858490b5838031a9b8b39885938193 1 9 (172835375688097) box27759_10_gram28 box27759_10_gram29
private theorem box27759_10_gram27_checked : box27759_10_gram27.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box27759_10_gram27_run box27759_10_gram27_left_eq box27759_10_gram27_right_eq box27759_10_gram28_checked box27759_10_gram29_checked

private def box27759_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram26_right.bind (run row27759Orientation.signs 32 0xa39595a3a953a9b8ba76a795a984a453a451a9b875a8ba76a795a154a193a451a9b8ba76a795a154a193a798a4858541a9b88497a9877594ba7397b873b843b8b3987398))).map Grid.toRows)
private def box27759_10_gram32_run0 : Option (Grid 12) := box27759_10_gram32_run0Rows.map Grid.ofRows
private theorem box27759_10_gram32_run0_eq : (box27759_10_gram26_right.bind (run row27759Orientation.signs 32 0xa39595a3a953a9b8ba76a795a984a453a451a9b875a8ba76a795a154a193a451a9b8ba76a795a154a193a798a4858541a9b88497a9877594ba7397b873b843b8b3987398)) = box27759_10_gram32_run0 := by decide +kernel

private def box27759_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_10_gram32_run0.bind (run row27759Orientation.signs 2 0xa39595a3))).map Grid.toRows)
private def box27759_10_gram32_run32 : Option (Grid 12) := box27759_10_gram32_run32Rows.map Grid.ofRows
private theorem box27759_10_gram32_run32_eq : (box27759_10_gram32_run0.bind (run row27759Orientation.signs 2 0xa39595a3)) = box27759_10_gram32_run32 := by decide +kernel

private theorem box27759_10_gram32_run : box27759_10_gram26_right.bind (run row27759Orientation.signs 34 0xa39595a3a953a9b8ba76a795a984a453a451a9b875a8ba76a795a154a193a451a9b8ba76a795a154a193a798a4858541a9b88497a9877594ba7397b873b843b8b3987398) = box27759_10_gram32_run32 :=
  run_from_eq row27759Orientation.signs 32 2 0xa39595a3a953a9b8ba76a795a984a453a451a9b875a8ba76a795a154a193a451a9b8ba76a795a154a193a798a4858541a9b88497a9877594ba7397b873b843b8b3987398 box27759_10_gram32_run0_eq (box27759_10_gram32_run32_eq)

def box27759_10_gram32 : Tree 12 := .close 34 0xa39595a3a953a9b8ba76a795a984a453a451a9b875a8ba76a795a154a193a451a9b8ba76a795a154a193a798a4858541a9b88497a9877594ba7397b873b843b8b3987398
private theorem box27759_10_gram32_checked : box27759_10_gram32.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box27759_10_gram32_run (by decide +kernel)

def box27759_10_gram26 : Tree 12 := .split 0 0x0 8 9 (163038303686166) box27759_10_gram27 box27759_10_gram32
private theorem box27759_10_gram26_checked : box27759_10_gram26.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box27759_10_gram26_run box27759_10_gram26_left_eq box27759_10_gram26_right_eq box27759_10_gram27_checked box27759_10_gram32_checked

def box27759_10_gram20 : Tree 12 := .split 2 0x91848490 1 9 (137819073261421) box27759_10_gram21 box27759_10_gram26
private theorem box27759_10_gram20_checked : box27759_10_gram20.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27759_10_gram20_run box27759_10_gram20_left_eq box27759_10_gram20_right_eq box27759_10_gram21_checked box27759_10_gram26_checked

def box27759_10_gram0 : Tree 12 := .split 7 0x76b2b276b384ba82a78182714390 8 9 (118224929257558) box27759_10_gram1 box27759_10_gram20
private theorem box27759_10_gram0_checked : box27759_10_gram0.checkToFrom row27759Orientation.signs (fun _ => false) box27759_10_start = true :=
  Tree.checkToFrom_split_eq box27759_10_gram0_run box27759_10_gram0_left_eq box27759_10_gram0_right_eq box27759_10_gram1_checked box27759_10_gram20_checked

def box27759_10 : CoherenceTree 12 := .box box27759_10_gram0

theorem box27759_10_checked : box27759_10.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27759Pattern) (s := row27759Orientation.signs) (cuts := row27759Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27759_10_gram0)
    box27759_10_start_eq box27759_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
