module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27759 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27759_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27759Pattern row27759Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27759_11_start : Option (Grid 12) := box27759_11_startRows.map Grid.ofRows
private theorem box27759_11_start_eq : (some (angleStart row27759Pattern row27759Cuts (207851678114774, 208221114021707))) = box27759_11_start := by decide +kernel

private def box27759_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_start.bind (run row27759Orientation.signs 4 0xb384ba82a7818271))).map Grid.toRows)
private def box27759_11_gram0_run0 : Option (Grid 12) := box27759_11_gram0_run0Rows.map Grid.ofRows
private theorem box27759_11_gram0_run0_eq : (box27759_11_start.bind (run row27759Orientation.signs 4 0xb384ba82a7818271)) = box27759_11_gram0_run0 := by decide +kernel

private theorem box27759_11_gram0_run : box27759_11_start.bind (run row27759Orientation.signs 4 0xb384ba82a7818271) = box27759_11_gram0_run0 :=
  box27759_11_gram0_run0_eq

private def box27759_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram0_run0 0 0 8 9 (118922601472234) false).map Grid.toRows)
private def box27759_11_gram0_left : Option (Grid 12) := box27759_11_gram0_leftRows.map Grid.ofRows
private theorem box27759_11_gram0_left_eq : splitChild? row27759Orientation.signs box27759_11_gram0_run0 0 0 8 9 (118922601472234) false = box27759_11_gram0_left := by decide +kernel

private def box27759_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram0_run0 0 0 8 9 (118922601472234) true).map Grid.toRows)
private def box27759_11_gram0_right : Option (Grid 12) := box27759_11_gram0_rightRows.map Grid.ofRows
private theorem box27759_11_gram0_right_eq : splitChild? row27759Orientation.signs box27759_11_gram0_run0 0 0 8 9 (118922601472234) true = box27759_11_gram0_right := by decide +kernel

private def box27759_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183))).map Grid.toRows)
private def box27759_11_gram1_run0 : Option (Grid 12) := box27759_11_gram1_run0Rows.map Grid.ofRows
private theorem box27759_11_gram1_run0_eq : (box27759_11_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183)) = box27759_11_gram1_run0 := by decide +kernel

private theorem box27759_11_gram1_run : box27759_11_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183) = box27759_11_gram1_run0 :=
  box27759_11_gram1_run0_eq

private def box27759_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram1_run0 0 0 1 9 (143826049574159) false).map Grid.toRows)
private def box27759_11_gram1_left : Option (Grid 12) := box27759_11_gram1_leftRows.map Grid.ofRows
private theorem box27759_11_gram1_left_eq : splitChild? row27759Orientation.signs box27759_11_gram1_run0 0 0 1 9 (143826049574159) false = box27759_11_gram1_left := by decide +kernel

private def box27759_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram1_run0 0 0 1 9 (143826049574159) true).map Grid.toRows)
private def box27759_11_gram1_right : Option (Grid 12) := box27759_11_gram1_rightRows.map Grid.ofRows
private theorem box27759_11_gram1_right_eq : splitChild? row27759Orientation.signs box27759_11_gram1_run0 0 0 1 9 (143826049574159) true = box27759_11_gram1_right := by decide +kernel

private def box27759_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram1_left.bind (run row27759Orientation.signs 8 0xb5318031b493b1938193439180915091))).map Grid.toRows)
private def box27759_11_gram2_run0 : Option (Grid 12) := box27759_11_gram2_run0Rows.map Grid.ofRows
private theorem box27759_11_gram2_run0_eq : (box27759_11_gram1_left.bind (run row27759Orientation.signs 8 0xb5318031b493b1938193439180915091)) = box27759_11_gram2_run0 := by decide +kernel

private theorem box27759_11_gram2_run : box27759_11_gram1_left.bind (run row27759Orientation.signs 8 0xb5318031b493b1938193439180915091) = box27759_11_gram2_run0 :=
  box27759_11_gram2_run0_eq

private def box27759_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram2_run0 0 0 8 9 (75665682965556) false).map Grid.toRows)
private def box27759_11_gram2_left : Option (Grid 12) := box27759_11_gram2_leftRows.map Grid.ofRows
private theorem box27759_11_gram2_left_eq : splitChild? row27759Orientation.signs box27759_11_gram2_run0 0 0 8 9 (75665682965556) false = box27759_11_gram2_left := by decide +kernel

private def box27759_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram2_run0 0 0 8 9 (75665682965556) true).map Grid.toRows)
private def box27759_11_gram2_right : Option (Grid 12) := box27759_11_gram2_rightRows.map Grid.ofRows
private theorem box27759_11_gram2_right_eq : splitChild? row27759Orientation.signs box27759_11_gram2_run0 0 0 8 9 (75665682965556) true = box27759_11_gram2_right := by decide +kernel

private def box27759_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183))).map Grid.toRows)
private def box27759_11_gram3_run0 : Option (Grid 12) := box27759_11_gram3_run0Rows.map Grid.ofRows
private theorem box27759_11_gram3_run0_eq : (box27759_11_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183)) = box27759_11_gram3_run0 := by decide +kernel

private theorem box27759_11_gram3_run : box27759_11_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183) = box27759_11_gram3_run0 :=
  box27759_11_gram3_run0_eq

def box27759_11_gram3 : Tree 12 := .close 7 0x41a5a495a195a9539541a9839183
private theorem box27759_11_gram3_checked : box27759_11_gram3.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27759_11_gram3_run (by decide +kernel)

private def box27759_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram2_right.bind (run row27759Orientation.signs 18 0xba828271b490a9b871949053ba82a781827197b47194b49097b4b0835341403143b9b398))).map Grid.toRows)
private def box27759_11_gram4_run0 : Option (Grid 12) := box27759_11_gram4_run0Rows.map Grid.ofRows
private theorem box27759_11_gram4_run0_eq : (box27759_11_gram2_right.bind (run row27759Orientation.signs 18 0xba828271b490a9b871949053ba82a781827197b47194b49097b4b0835341403143b9b398)) = box27759_11_gram4_run0 := by decide +kernel

private theorem box27759_11_gram4_run : box27759_11_gram2_right.bind (run row27759Orientation.signs 18 0xba828271b490a9b871949053ba82a781827197b47194b49097b4b0835341403143b9b398) = box27759_11_gram4_run0 :=
  box27759_11_gram4_run0_eq

private def box27759_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram4_run0 0 0 1 9 (111628517350385) false).map Grid.toRows)
private def box27759_11_gram4_left : Option (Grid 12) := box27759_11_gram4_leftRows.map Grid.ofRows
private theorem box27759_11_gram4_left_eq : splitChild? row27759Orientation.signs box27759_11_gram4_run0 0 0 1 9 (111628517350385) false = box27759_11_gram4_left := by decide +kernel

private def box27759_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram4_run0 0 0 1 9 (111628517350385) true).map Grid.toRows)
private def box27759_11_gram4_right : Option (Grid 12) := box27759_11_gram4_rightRows.map Grid.ofRows
private theorem box27759_11_gram4_right_eq : splitChild? row27759Orientation.signs box27759_11_gram4_run0 0 0 1 9 (111628517350385) true = box27759_11_gram4_right := by decide +kernel

private def box27759_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram4_left.bind (run row27759Orientation.signs 11 0x543153b9b5a8b3948593ba7385917391439197419541))).map Grid.toRows)
private def box27759_11_gram5_run0 : Option (Grid 12) := box27759_11_gram5_run0Rows.map Grid.ofRows
private theorem box27759_11_gram5_run0_eq : (box27759_11_gram4_left.bind (run row27759Orientation.signs 11 0x543153b9b5a8b3948593ba7385917391439197419541)) = box27759_11_gram5_run0 := by decide +kernel

private theorem box27759_11_gram5_run : box27759_11_gram4_left.bind (run row27759Orientation.signs 11 0x543153b9b5a8b3948593ba7385917391439197419541) = box27759_11_gram5_run0 :=
  box27759_11_gram5_run0_eq

def box27759_11_gram5 : Tree 12 := .close 11 0x543153b9b5a8b3948593ba7385917391439197419541
private theorem box27759_11_gram5_checked : box27759_11_gram5.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27759_11_gram5_run (by decide +kernel)

private def box27759_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram4_right.bind (run row27759Orientation.signs 28 0xa4535341a43043b9b395a095a05153415041403143b9b5a8a098b395a485b5938593a95384b15341b490b5a88593b1934391509195419031))).map Grid.toRows)
private def box27759_11_gram6_run0 : Option (Grid 12) := box27759_11_gram6_run0Rows.map Grid.ofRows
private theorem box27759_11_gram6_run0_eq : (box27759_11_gram4_right.bind (run row27759Orientation.signs 28 0xa4535341a43043b9b395a095a05153415041403143b9b5a8a098b395a485b5938593a95384b15341b490b5a88593b1934391509195419031)) = box27759_11_gram6_run0 := by decide +kernel

private theorem box27759_11_gram6_run : box27759_11_gram4_right.bind (run row27759Orientation.signs 28 0xa4535341a43043b9b395a095a05153415041403143b9b5a8a098b395a485b5938593a95384b15341b490b5a88593b1934391509195419031) = box27759_11_gram6_run0 :=
  box27759_11_gram6_run0_eq

def box27759_11_gram6 : Tree 12 := .close 28 0xa4535341a43043b9b395a095a05153415041403143b9b5a8a098b395a485b5938593a95384b15341b490b5a88593b1934391509195419031
private theorem box27759_11_gram6_checked : box27759_11_gram6.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27759_11_gram6_run (by decide +kernel)

def box27759_11_gram4 : Tree 12 := .split 18 0xba828271b490a9b871949053ba82a781827197b47194b49097b4b0835341403143b9b398 1 9 (111628517350385) box27759_11_gram5 box27759_11_gram6
private theorem box27759_11_gram4_checked : box27759_11_gram4.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27759_11_gram4_run box27759_11_gram4_left_eq box27759_11_gram4_right_eq box27759_11_gram5_checked box27759_11_gram6_checked

def box27759_11_gram2 : Tree 12 := .split 8 0xb5318031b493b1938193439180915091 8 9 (75665682965556) box27759_11_gram3 box27759_11_gram4
private theorem box27759_11_gram2_checked : box27759_11_gram2.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27759_11_gram2_run box27759_11_gram2_left_eq box27759_11_gram2_right_eq box27759_11_gram3_checked box27759_11_gram4_checked

private def box27759_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram1_right.bind (run row27759Orientation.signs 1 0xb193))).map Grid.toRows)
private def box27759_11_gram7_run0 : Option (Grid 12) := box27759_11_gram7_run0Rows.map Grid.ofRows
private theorem box27759_11_gram7_run0_eq : (box27759_11_gram1_right.bind (run row27759Orientation.signs 1 0xb193)) = box27759_11_gram7_run0 := by decide +kernel

private theorem box27759_11_gram7_run : box27759_11_gram1_right.bind (run row27759Orientation.signs 1 0xb193) = box27759_11_gram7_run0 :=
  box27759_11_gram7_run0_eq

private def box27759_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram7_run0 0 0 8 9 (74273345197498) false).map Grid.toRows)
private def box27759_11_gram7_left : Option (Grid 12) := box27759_11_gram7_leftRows.map Grid.ofRows
private theorem box27759_11_gram7_left_eq : splitChild? row27759Orientation.signs box27759_11_gram7_run0 0 0 8 9 (74273345197498) false = box27759_11_gram7_left := by decide +kernel

private def box27759_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram7_run0 0 0 8 9 (74273345197498) true).map Grid.toRows)
private def box27759_11_gram7_right : Option (Grid 12) := box27759_11_gram7_rightRows.map Grid.ofRows
private theorem box27759_11_gram7_right_eq : splitChild? row27759Orientation.signs box27759_11_gram7_run0 0 0 8 9 (74273345197498) true = box27759_11_gram7_right := by decide +kernel

private def box27759_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram7_left.bind (run row27759Orientation.signs 32 0xa094a974a453a451a1b8ba43ba71a451a154a451a4b0b490a798a09571b4a154a953b043504340b19781a451a05153415041a4b0b490439043b9ba98b398a09571b4a15498b3b193a953b043504340b1a451a05153415041a4b0b490439043b9ba98b398a095a15498b3b193b083a953b043504340b1a05153415041a4b0b490439043b9ba98b398a09598b3b193b083a953504340b1a05153415041b490439043b9b39898b3b193b083504340b1b490439043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193a093b083a953b3988093a983))).map Grid.toRows)
private def box27759_11_gram8_run0 : Option (Grid 12) := box27759_11_gram8_run0Rows.map Grid.ofRows
private theorem box27759_11_gram8_run0_eq : (box27759_11_gram7_left.bind (run row27759Orientation.signs 32 0xa094a974a453a451a1b8ba43ba71a451a154a451a4b0b490a798a09571b4a154a953b043504340b19781a451a05153415041a4b0b490439043b9ba98b398a09571b4a15498b3b193a953b043504340b1a451a05153415041a4b0b490439043b9ba98b398a095a15498b3b193b083a953b043504340b1a05153415041a4b0b490439043b9ba98b398a09598b3b193b083a953504340b1a05153415041b490439043b9b39898b3b193b083504340b1b490439043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193a093b083a953b3988093a983)) = box27759_11_gram8_run0 := by decide +kernel

private def box27759_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram8_run0.bind (run row27759Orientation.signs 32 0xa094a974a453a451a1b8ba43ba71a451a154a451a4b0b490a798a09571b4a154a953b043504340b19781a451a05153415041a4b0b490439043b9ba98b398a09571b4a15498b3b193a953b043504340b1a451a05153415041a4b0b490439043b9ba98b398a095a15498b3b193b083a953b043504340b1a05153415041a4b0b490439043b9ba98b398a09598b3b193b083a953504340b1a05153415041b490))).map Grid.toRows)
private def box27759_11_gram8_run32 : Option (Grid 12) := box27759_11_gram8_run32Rows.map Grid.ofRows
private theorem box27759_11_gram8_run32_eq : (box27759_11_gram8_run0.bind (run row27759Orientation.signs 32 0xa094a974a453a451a1b8ba43ba71a451a154a451a4b0b490a798a09571b4a154a953b043504340b19781a451a05153415041a4b0b490439043b9ba98b398a09571b4a15498b3b193a953b043504340b1a451a05153415041a4b0b490439043b9ba98b398a095a15498b3b193b083a953b043504340b1a05153415041a4b0b490439043b9ba98b398a09598b3b193b083a953504340b1a05153415041b490)) = box27759_11_gram8_run32 := by decide +kernel

private def box27759_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram8_run32.bind (run row27759Orientation.signs 32 0xa094a974a453a451a1b8ba43ba71a451a154a451a4b0b490a798a09571b4a154a953b043504340b19781a451a05153415041a4b0b490439043b9ba98b398a09571b4a15498b3b193a953b043504340b1a451a05153415041a4b0b4904390))).map Grid.toRows)
private def box27759_11_gram8_run64 : Option (Grid 12) := box27759_11_gram8_run64Rows.map Grid.ofRows
private theorem box27759_11_gram8_run64_eq : (box27759_11_gram8_run32.bind (run row27759Orientation.signs 32 0xa094a974a453a451a1b8ba43ba71a451a154a451a4b0b490a798a09571b4a154a953b043504340b19781a451a05153415041a4b0b490439043b9ba98b398a09571b4a15498b3b193a953b043504340b1a451a05153415041a4b0b4904390)) = box27759_11_gram8_run64 := by decide +kernel

private def box27759_11_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram8_run64.bind (run row27759Orientation.signs 15 0xa094a974a453a451a1b8ba43ba71a451a154a451a4b0b490a798a09571b4))).map Grid.toRows)
private def box27759_11_gram8_run96 : Option (Grid 12) := box27759_11_gram8_run96Rows.map Grid.ofRows
private theorem box27759_11_gram8_run96_eq : (box27759_11_gram8_run64.bind (run row27759Orientation.signs 15 0xa094a974a453a451a1b8ba43ba71a451a154a451a4b0b490a798a09571b4)) = box27759_11_gram8_run96 := by decide +kernel

private theorem box27759_11_gram8_run : box27759_11_gram7_left.bind (run row27759Orientation.signs 111 0xa094a974a453a451a1b8ba43ba71a451a154a451a4b0b490a798a09571b4a154a953b043504340b19781a451a05153415041a4b0b490439043b9ba98b398a09571b4a15498b3b193a953b043504340b1a451a05153415041a4b0b490439043b9ba98b398a095a15498b3b193b083a953b043504340b1a05153415041a4b0b490439043b9ba98b398a09598b3b193b083a953504340b1a05153415041b490439043b9b39898b3b193b083504340b1b490439043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193a093b083a953b3988093a983) = box27759_11_gram8_run96 :=
  run_from_eq row27759Orientation.signs 32 79 0xa094a974a453a451a1b8ba43ba71a451a154a451a4b0b490a798a09571b4a154a953b043504340b19781a451a05153415041a4b0b490439043b9ba98b398a09571b4a15498b3b193a953b043504340b1a451a05153415041a4b0b490439043b9ba98b398a095a15498b3b193b083a953b043504340b1a05153415041a4b0b490439043b9ba98b398a09598b3b193b083a953504340b1a05153415041b490439043b9b39898b3b193b083504340b1b490439043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193a093b083a953b3988093a983 box27759_11_gram8_run0_eq (run_from_eq row27759Orientation.signs 32 47 0xa094a974a453a451a1b8ba43ba71a451a154a451a4b0b490a798a09571b4a154a953b043504340b19781a451a05153415041a4b0b490439043b9ba98b398a09571b4a15498b3b193a953b043504340b1a451a05153415041a4b0b490439043b9ba98b398a095a15498b3b193b083a953b043504340b1a05153415041a4b0b490439043b9ba98b398a09598b3b193b083a953504340b1a05153415041b490 box27759_11_gram8_run32_eq (run_from_eq row27759Orientation.signs 32 15 0xa094a974a453a451a1b8ba43ba71a451a154a451a4b0b490a798a09571b4a154a953b043504340b19781a451a05153415041a4b0b490439043b9ba98b398a09571b4a15498b3b193a953b043504340b1a451a05153415041a4b0b4904390 box27759_11_gram8_run64_eq (box27759_11_gram8_run96_eq)))

def box27759_11_gram8 : Tree 12 := .close 111 0xa094a974a453a451a1b8ba43ba71a451a154a451a4b0b490a798a09571b4a154a953b043504340b19781a451a05153415041a4b0b490439043b9ba98b398a09571b4a15498b3b193a953b043504340b1a451a05153415041a4b0b490439043b9ba98b398a095a15498b3b193b083a953b043504340b1a05153415041a4b0b490439043b9ba98b398a09598b3b193b083a953504340b1a05153415041b490439043b9b39898b3b193b083504340b1b490439043b9b39898b3b193b08340b1b490b39898b3b193b08340b1b490b39898b3b193a093b083a953b3988093a983
private theorem box27759_11_gram8_checked : box27759_11_gram8.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box27759_11_gram8_run (by decide +kernel)

private def box27759_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram7_right.bind (run row27759Orientation.signs 2 0xb5818593))).map Grid.toRows)
private def box27759_11_gram9_run0 : Option (Grid 12) := box27759_11_gram9_run0Rows.map Grid.ofRows
private theorem box27759_11_gram9_run0_eq : (box27759_11_gram7_right.bind (run row27759Orientation.signs 2 0xb5818593)) = box27759_11_gram9_run0 := by decide +kernel

private theorem box27759_11_gram9_run : box27759_11_gram7_right.bind (run row27759Orientation.signs 2 0xb5818593) = box27759_11_gram9_run0 :=
  box27759_11_gram9_run0_eq

private def box27759_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram9_run0 0 0 1 9 (176023581797933) false).map Grid.toRows)
private def box27759_11_gram9_left : Option (Grid 12) := box27759_11_gram9_leftRows.map Grid.ofRows
private theorem box27759_11_gram9_left_eq : splitChild? row27759Orientation.signs box27759_11_gram9_run0 0 0 1 9 (176023581797933) false = box27759_11_gram9_left := by decide +kernel

private def box27759_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram9_run0 0 0 1 9 (176023581797933) true).map Grid.toRows)
private def box27759_11_gram9_right : Option (Grid 12) := box27759_11_gram9_rightRows.map Grid.ofRows
private theorem box27759_11_gram9_right_eq : splitChild? row27759Orientation.signs box27759_11_gram9_run0 0 0 1 9 (176023581797933) true = box27759_11_gram9_right := by decide +kernel

private def box27759_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram9_left.bind (run row27759Orientation.signs 5 0x53418093439195419031))).map Grid.toRows)
private def box27759_11_gram10_run0 : Option (Grid 12) := box27759_11_gram10_run0Rows.map Grid.ofRows
private theorem box27759_11_gram10_run0_eq : (box27759_11_gram9_left.bind (run row27759Orientation.signs 5 0x53418093439195419031)) = box27759_11_gram10_run0 := by decide +kernel

private theorem box27759_11_gram10_run : box27759_11_gram9_left.bind (run row27759Orientation.signs 5 0x53418093439195419031) = box27759_11_gram10_run0 :=
  box27759_11_gram10_run0_eq

private def box27759_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram10_run0 0 0 8 9 (96597973334866) false).map Grid.toRows)
private def box27759_11_gram10_left : Option (Grid 12) := box27759_11_gram10_leftRows.map Grid.ofRows
private theorem box27759_11_gram10_left_eq : splitChild? row27759Orientation.signs box27759_11_gram10_run0 0 0 8 9 (96597973334866) false = box27759_11_gram10_left := by decide +kernel

private def box27759_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram10_run0 0 0 8 9 (96597973334866) true).map Grid.toRows)
private def box27759_11_gram10_right : Option (Grid 12) := box27759_11_gram10_rightRows.map Grid.ofRows
private theorem box27759_11_gram10_right_eq : splitChild? row27759Orientation.signs box27759_11_gram10_run0 0 0 8 9 (96597973334866) true = box27759_11_gram10_right := by decide +kernel

private def box27759_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram10_left.bind (run row27759Orientation.signs 1 0xa983))).map Grid.toRows)
private def box27759_11_gram11_run0 : Option (Grid 12) := box27759_11_gram11_run0Rows.map Grid.ofRows
private theorem box27759_11_gram11_run0_eq : (box27759_11_gram10_left.bind (run row27759Orientation.signs 1 0xa983)) = box27759_11_gram11_run0 := by decide +kernel

private theorem box27759_11_gram11_run : box27759_11_gram10_left.bind (run row27759Orientation.signs 1 0xa983) = box27759_11_gram11_run0 :=
  box27759_11_gram11_run0_eq

private def box27759_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram11_run0 0 0 1 9 (159924815686046) false).map Grid.toRows)
private def box27759_11_gram11_left : Option (Grid 12) := box27759_11_gram11_leftRows.map Grid.ofRows
private theorem box27759_11_gram11_left_eq : splitChild? row27759Orientation.signs box27759_11_gram11_run0 0 0 1 9 (159924815686046) false = box27759_11_gram11_left := by decide +kernel

private def box27759_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram11_run0 0 0 1 9 (159924815686046) true).map Grid.toRows)
private def box27759_11_gram11_right : Option (Grid 12) := box27759_11_gram11_rightRows.map Grid.ofRows
private theorem box27759_11_gram11_right_eq : splitChild? row27759Orientation.signs box27759_11_gram11_run0 0 0 1 9 (159924815686046) true = box27759_11_gram11_right := by decide +kernel

private def box27759_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram11_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541))).map Grid.toRows)
private def box27759_11_gram12_run0 : Option (Grid 12) := box27759_11_gram12_run0Rows.map Grid.ofRows
private theorem box27759_11_gram12_run0_eq : (box27759_11_gram11_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541)) = box27759_11_gram12_run0 := by decide +kernel

private theorem box27759_11_gram12_run : box27759_11_gram11_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541) = box27759_11_gram12_run0 :=
  box27759_11_gram12_run0_eq

def box27759_11_gram12 : Tree 12 := .close 5 0x41a5a495a195a9539541
private theorem box27759_11_gram12_checked : box27759_11_gram12.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27759_11_gram12_run (by decide +kernel)

private def box27759_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram11_right.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541))).map Grid.toRows)
private def box27759_11_gram13_run0 : Option (Grid 12) := box27759_11_gram13_run0Rows.map Grid.ofRows
private theorem box27759_11_gram13_run0_eq : (box27759_11_gram11_right.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541)) = box27759_11_gram13_run0 := by decide +kernel

private theorem box27759_11_gram13_run : box27759_11_gram11_right.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541) = box27759_11_gram13_run0 :=
  box27759_11_gram13_run0_eq

def box27759_11_gram13 : Tree 12 := .close 5 0x41a5a495a195a9539541
private theorem box27759_11_gram13_checked : box27759_11_gram13.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box27759_11_gram13_run (by decide +kernel)

def box27759_11_gram11 : Tree 12 := .split 1 0xa983 1 9 (159924815686046) box27759_11_gram12 box27759_11_gram13
private theorem box27759_11_gram11_checked : box27759_11_gram11.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box27759_11_gram11_run box27759_11_gram11_left_eq box27759_11_gram11_right_eq box27759_11_gram12_checked box27759_11_gram13_checked

private def box27759_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram10_right.bind (run row27759Orientation.signs 18 0x953153b9b5a8ba43b490b395a485b593b08384b1b395b593b1938031b5a8b39885938193))).map Grid.toRows)
private def box27759_11_gram14_run0 : Option (Grid 12) := box27759_11_gram14_run0Rows.map Grid.ofRows
private theorem box27759_11_gram14_run0_eq : (box27759_11_gram10_right.bind (run row27759Orientation.signs 18 0x953153b9b5a8ba43b490b395a485b593b08384b1b395b593b1938031b5a8b39885938193)) = box27759_11_gram14_run0 := by decide +kernel

private theorem box27759_11_gram14_run : box27759_11_gram10_right.bind (run row27759Orientation.signs 18 0x953153b9b5a8ba43b490b395a485b593b08384b1b395b593b1938031b5a8b39885938193) = box27759_11_gram14_run0 :=
  box27759_11_gram14_run0_eq

def box27759_11_gram14 : Tree 12 := .close 18 0x953153b9b5a8ba43b490b395a485b593b08384b1b395b593b1938031b5a8b39885938193
private theorem box27759_11_gram14_checked : box27759_11_gram14.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box27759_11_gram14_run (by decide +kernel)

def box27759_11_gram10 : Tree 12 := .split 5 0x53418093439195419031 8 9 (96597973334866) box27759_11_gram11 box27759_11_gram14
private theorem box27759_11_gram10_checked : box27759_11_gram10.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box27759_11_gram10_run box27759_11_gram10_left_eq box27759_11_gram10_right_eq box27759_11_gram11_checked box27759_11_gram14_checked

private def box27759_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram9_right.bind (run row27759Orientation.signs 2 0xb4819031))).map Grid.toRows)
private def box27759_11_gram15_run0 : Option (Grid 12) := box27759_11_gram15_run0Rows.map Grid.ofRows
private theorem box27759_11_gram15_run0_eq : (box27759_11_gram9_right.bind (run row27759Orientation.signs 2 0xb4819031)) = box27759_11_gram15_run0 := by decide +kernel

private theorem box27759_11_gram15_run : box27759_11_gram9_right.bind (run row27759Orientation.signs 2 0xb4819031) = box27759_11_gram15_run0 :=
  box27759_11_gram15_run0_eq

private def box27759_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram15_run0 0 0 8 9 (96597973334866) false).map Grid.toRows)
private def box27759_11_gram15_left : Option (Grid 12) := box27759_11_gram15_leftRows.map Grid.ofRows
private theorem box27759_11_gram15_left_eq : splitChild? row27759Orientation.signs box27759_11_gram15_run0 0 0 8 9 (96597973334866) false = box27759_11_gram15_left := by decide +kernel

private def box27759_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram15_run0 0 0 8 9 (96597973334866) true).map Grid.toRows)
private def box27759_11_gram15_right : Option (Grid 12) := box27759_11_gram15_rightRows.map Grid.ofRows
private theorem box27759_11_gram15_right_eq : splitChild? row27759Orientation.signs box27759_11_gram15_run0 0 0 8 9 (96597973334866) true = box27759_11_gram15_right := by decide +kernel

private def box27759_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram15_left.bind (run row27759Orientation.signs 2 0xb398a983))).map Grid.toRows)
private def box27759_11_gram16_run0 : Option (Grid 12) := box27759_11_gram16_run0Rows.map Grid.ofRows
private theorem box27759_11_gram16_run0_eq : (box27759_11_gram15_left.bind (run row27759Orientation.signs 2 0xb398a983)) = box27759_11_gram16_run0 := by decide +kernel

private theorem box27759_11_gram16_run : box27759_11_gram15_left.bind (run row27759Orientation.signs 2 0xb398a983) = box27759_11_gram16_run0 :=
  box27759_11_gram16_run0_eq

private def box27759_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram16_run0 0 0 1 9 (192122347909820) false).map Grid.toRows)
private def box27759_11_gram16_left : Option (Grid 12) := box27759_11_gram16_leftRows.map Grid.ofRows
private theorem box27759_11_gram16_left_eq : splitChild? row27759Orientation.signs box27759_11_gram16_run0 0 0 1 9 (192122347909820) false = box27759_11_gram16_left := by decide +kernel

private def box27759_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram16_run0 0 0 1 9 (192122347909820) true).map Grid.toRows)
private def box27759_11_gram16_right : Option (Grid 12) := box27759_11_gram16_rightRows.map Grid.ofRows
private theorem box27759_11_gram16_right_eq : splitChild? row27759Orientation.signs box27759_11_gram16_run0 0 0 1 9 (192122347909820) true = box27759_11_gram16_right := by decide +kernel

private def box27759_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram16_left.bind (run row27759Orientation.signs 13 0x40a3a093a953a453a451a0515341a1b8b1938193439195419031))).map Grid.toRows)
private def box27759_11_gram17_run0 : Option (Grid 12) := box27759_11_gram17_run0Rows.map Grid.ofRows
private theorem box27759_11_gram17_run0_eq : (box27759_11_gram16_left.bind (run row27759Orientation.signs 13 0x40a3a093a953a453a451a0515341a1b8b1938193439195419031)) = box27759_11_gram17_run0 := by decide +kernel

private theorem box27759_11_gram17_run : box27759_11_gram16_left.bind (run row27759Orientation.signs 13 0x40a3a093a953a453a451a0515341a1b8b1938193439195419031) = box27759_11_gram17_run0 :=
  box27759_11_gram17_run0_eq

def box27759_11_gram17 : Tree 12 := .close 13 0x40a3a093a953a453a451a0515341a1b8b1938193439195419031
private theorem box27759_11_gram17_checked : box27759_11_gram17.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27759_11_gram17_run (by decide +kernel)

private def box27759_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram16_right.bind (run row27759Orientation.signs 15 0x10a8a094a954a453a4858593a05153418490439580935093439195419031))).map Grid.toRows)
private def box27759_11_gram18_run0 : Option (Grid 12) := box27759_11_gram18_run0Rows.map Grid.ofRows
private theorem box27759_11_gram18_run0_eq : (box27759_11_gram16_right.bind (run row27759Orientation.signs 15 0x10a8a094a954a453a4858593a05153418490439580935093439195419031)) = box27759_11_gram18_run0 := by decide +kernel

private theorem box27759_11_gram18_run : box27759_11_gram16_right.bind (run row27759Orientation.signs 15 0x10a8a094a954a453a4858593a05153418490439580935093439195419031) = box27759_11_gram18_run0 :=
  box27759_11_gram18_run0_eq

def box27759_11_gram18 : Tree 12 := .close 15 0x10a8a094a954a453a4858593a05153418490439580935093439195419031
private theorem box27759_11_gram18_checked : box27759_11_gram18.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27759_11_gram18_run (by decide +kernel)

def box27759_11_gram16 : Tree 12 := .split 2 0xb398a983 1 9 (192122347909820) box27759_11_gram17 box27759_11_gram18
private theorem box27759_11_gram16_checked : box27759_11_gram16.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box27759_11_gram16_run box27759_11_gram16_left_eq box27759_11_gram16_right_eq box27759_11_gram17_checked box27759_11_gram18_checked

private def box27759_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram15_right.bind (run row27759Orientation.signs 6 0xb0838490a9b8b39881938093))).map Grid.toRows)
private def box27759_11_gram19_run0 : Option (Grid 12) := box27759_11_gram19_run0Rows.map Grid.ofRows
private theorem box27759_11_gram19_run0_eq : (box27759_11_gram15_right.bind (run row27759Orientation.signs 6 0xb0838490a9b8b39881938093)) = box27759_11_gram19_run0 := by decide +kernel

private theorem box27759_11_gram19_run : box27759_11_gram15_right.bind (run row27759Orientation.signs 6 0xb0838490a9b8b39881938093) = box27759_11_gram19_run0 :=
  box27759_11_gram19_run0_eq

private def box27759_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram19_run0 0 0 1 9 (192122347909820) false).map Grid.toRows)
private def box27759_11_gram19_left : Option (Grid 12) := box27759_11_gram19_leftRows.map Grid.ofRows
private theorem box27759_11_gram19_left_eq : splitChild? row27759Orientation.signs box27759_11_gram19_run0 0 0 1 9 (192122347909820) false = box27759_11_gram19_left := by decide +kernel

private def box27759_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram19_run0 0 0 1 9 (192122347909820) true).map Grid.toRows)
private def box27759_11_gram19_right : Option (Grid 12) := box27759_11_gram19_rightRows.map Grid.ofRows
private theorem box27759_11_gram19_right_eq : splitChild? row27759Orientation.signs box27759_11_gram19_run0 0 0 1 9 (192122347909820) true = box27759_11_gram19_right := by decide +kernel

private def box27759_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram19_left.bind (run row27759Orientation.signs 7 0x543153b9b5a88593539143919541))).map Grid.toRows)
private def box27759_11_gram20_run0 : Option (Grid 12) := box27759_11_gram20_run0Rows.map Grid.ofRows
private theorem box27759_11_gram20_run0_eq : (box27759_11_gram19_left.bind (run row27759Orientation.signs 7 0x543153b9b5a88593539143919541)) = box27759_11_gram20_run0 := by decide +kernel

private theorem box27759_11_gram20_run : box27759_11_gram19_left.bind (run row27759Orientation.signs 7 0x543153b9b5a88593539143919541) = box27759_11_gram20_run0 :=
  box27759_11_gram20_run0_eq

def box27759_11_gram20 : Tree 12 := .close 7 0x543153b9b5a88593539143919541
private theorem box27759_11_gram20_checked : box27759_11_gram20.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27759_11_gram20_run (by decide +kernel)

private def box27759_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram19_right.bind (run row27759Orientation.signs 21 0x50a9a9b8a098a095a094a9545093a453ba43a0515341b4904395a4858593b09350438491439195419031))).map Grid.toRows)
private def box27759_11_gram21_run0 : Option (Grid 12) := box27759_11_gram21_run0Rows.map Grid.ofRows
private theorem box27759_11_gram21_run0_eq : (box27759_11_gram19_right.bind (run row27759Orientation.signs 21 0x50a9a9b8a098a095a094a9545093a453ba43a0515341b4904395a4858593b09350438491439195419031)) = box27759_11_gram21_run0 := by decide +kernel

private theorem box27759_11_gram21_run : box27759_11_gram19_right.bind (run row27759Orientation.signs 21 0x50a9a9b8a098a095a094a9545093a453ba43a0515341b4904395a4858593b09350438491439195419031) = box27759_11_gram21_run0 :=
  box27759_11_gram21_run0_eq

def box27759_11_gram21 : Tree 12 := .close 21 0x50a9a9b8a098a095a094a9545093a453ba43a0515341b4904395a4858593b09350438491439195419031
private theorem box27759_11_gram21_checked : box27759_11_gram21.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27759_11_gram21_run (by decide +kernel)

def box27759_11_gram19 : Tree 12 := .split 6 0xb0838490a9b8b39881938093 1 9 (192122347909820) box27759_11_gram20 box27759_11_gram21
private theorem box27759_11_gram19_checked : box27759_11_gram19.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box27759_11_gram19_run box27759_11_gram19_left_eq box27759_11_gram19_right_eq box27759_11_gram20_checked box27759_11_gram21_checked

def box27759_11_gram15 : Tree 12 := .split 2 0xb4819031 8 9 (96597973334866) box27759_11_gram16 box27759_11_gram19
private theorem box27759_11_gram15_checked : box27759_11_gram15.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box27759_11_gram15_run box27759_11_gram15_left_eq box27759_11_gram15_right_eq box27759_11_gram16_checked box27759_11_gram19_checked

def box27759_11_gram9 : Tree 12 := .split 2 0xb5818593 1 9 (176023581797933) box27759_11_gram10 box27759_11_gram15
private theorem box27759_11_gram9_checked : box27759_11_gram9.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box27759_11_gram9_run box27759_11_gram9_left_eq box27759_11_gram9_right_eq box27759_11_gram10_checked box27759_11_gram15_checked

def box27759_11_gram7 : Tree 12 := .split 1 0xb193 8 9 (74273345197498) box27759_11_gram8 box27759_11_gram9
private theorem box27759_11_gram7_checked : box27759_11_gram7.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27759_11_gram7_run box27759_11_gram7_left_eq box27759_11_gram7_right_eq box27759_11_gram8_checked box27759_11_gram9_checked

def box27759_11_gram1 : Tree 12 := .split 2 0xb3989183 1 9 (143826049574159) box27759_11_gram2 box27759_11_gram7
private theorem box27759_11_gram1_checked : box27759_11_gram1.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27759_11_gram1_run box27759_11_gram1_left_eq box27759_11_gram1_right_eq box27759_11_gram2_checked box27759_11_gram7_checked

private def box27759_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram0_right.bind (run row27759Orientation.signs 2 0x91848490))).map Grid.toRows)
private def box27759_11_gram22_run0 : Option (Grid 12) := box27759_11_gram22_run0Rows.map Grid.ofRows
private theorem box27759_11_gram22_run0_eq : (box27759_11_gram0_right.bind (run row27759Orientation.signs 2 0x91848490)) = box27759_11_gram22_run0 := by decide +kernel

private theorem box27759_11_gram22_run : box27759_11_gram0_right.bind (run row27759Orientation.signs 2 0x91848490) = box27759_11_gram22_run0 :=
  box27759_11_gram22_run0_eq

private def box27759_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram22_run0 0 0 1 9 (140381110446413) false).map Grid.toRows)
private def box27759_11_gram22_left : Option (Grid 12) := box27759_11_gram22_leftRows.map Grid.ofRows
private theorem box27759_11_gram22_left_eq : splitChild? row27759Orientation.signs box27759_11_gram22_run0 0 0 1 9 (140381110446413) false = box27759_11_gram22_left := by decide +kernel

private def box27759_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram22_run0 0 0 1 9 (140381110446413) true).map Grid.toRows)
private def box27759_11_gram22_right : Option (Grid 12) := box27759_11_gram22_rightRows.map Grid.ofRows
private theorem box27759_11_gram22_right_eq : splitChild? row27759Orientation.signs box27759_11_gram22_run0 0 0 1 9 (140381110446413) true = box27759_11_gram22_right := by decide +kernel

private def box27759_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram22_left.bind (run row27759Orientation.signs 7 0xb593b581b3848593b19343919841))).map Grid.toRows)
private def box27759_11_gram23_run0 : Option (Grid 12) := box27759_11_gram23_run0Rows.map Grid.ofRows
private theorem box27759_11_gram23_run0_eq : (box27759_11_gram22_left.bind (run row27759Orientation.signs 7 0xb593b581b3848593b19343919841)) = box27759_11_gram23_run0 := by decide +kernel

private theorem box27759_11_gram23_run : box27759_11_gram22_left.bind (run row27759Orientation.signs 7 0xb593b581b3848593b19343919841) = box27759_11_gram23_run0 :=
  box27759_11_gram23_run0_eq

private def box27759_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram23_run0 0 0 8 9 (151112196898989) false).map Grid.toRows)
private def box27759_11_gram23_left : Option (Grid 12) := box27759_11_gram23_leftRows.map Grid.ofRows
private theorem box27759_11_gram23_left_eq : splitChild? row27759Orientation.signs box27759_11_gram23_run0 0 0 8 9 (151112196898989) false = box27759_11_gram23_left := by decide +kernel

private def box27759_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram23_run0 0 0 8 9 (151112196898989) true).map Grid.toRows)
private def box27759_11_gram23_right : Option (Grid 12) := box27759_11_gram23_rightRows.map Grid.ofRows
private theorem box27759_11_gram23_right_eq : splitChild? row27759Orientation.signs box27759_11_gram23_run0 0 0 8 9 (151112196898989) true = box27759_11_gram23_right := by decide +kernel

private def box27759_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram23_left.bind (run row27759Orientation.signs 30 0x534143b8b5a89184859384938193ba824391b48182715341954043b8719491848493b193b0839053439180915091b48197b8b398b198918484938193))).map Grid.toRows)
private def box27759_11_gram24_run0 : Option (Grid 12) := box27759_11_gram24_run0Rows.map Grid.ofRows
private theorem box27759_11_gram24_run0_eq : (box27759_11_gram23_left.bind (run row27759Orientation.signs 30 0x534143b8b5a89184859384938193ba824391b48182715341954043b8719491848493b193b0839053439180915091b48197b8b398b198918484938193)) = box27759_11_gram24_run0 := by decide +kernel

private theorem box27759_11_gram24_run : box27759_11_gram23_left.bind (run row27759Orientation.signs 30 0x534143b8b5a89184859384938193ba824391b48182715341954043b8719491848493b193b0839053439180915091b48197b8b398b198918484938193) = box27759_11_gram24_run0 :=
  box27759_11_gram24_run0_eq

private def box27759_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram24_run0 0 0 1 9 (111968376148381) false).map Grid.toRows)
private def box27759_11_gram24_left : Option (Grid 12) := box27759_11_gram24_leftRows.map Grid.ofRows
private theorem box27759_11_gram24_left_eq : splitChild? row27759Orientation.signs box27759_11_gram24_run0 0 0 1 9 (111968376148381) false = box27759_11_gram24_left := by decide +kernel

private def box27759_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram24_run0 0 0 1 9 (111968376148381) true).map Grid.toRows)
private def box27759_11_gram24_right : Option (Grid 12) := box27759_11_gram24_rightRows.map Grid.ofRows
private theorem box27759_11_gram24_right_eq : splitChild? row27759Orientation.signs box27759_11_gram24_run0 0 0 1 9 (111968376148381) true = box27759_11_gram24_right := by decide +kernel

private def box27759_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram24_left.bind (run row27759Orientation.signs 10 0xb095b084b5938493b05390534391809150919541))).map Grid.toRows)
private def box27759_11_gram25_run0 : Option (Grid 12) := box27759_11_gram25_run0Rows.map Grid.ofRows
private theorem box27759_11_gram25_run0_eq : (box27759_11_gram24_left.bind (run row27759Orientation.signs 10 0xb095b084b5938493b05390534391809150919541)) = box27759_11_gram25_run0 := by decide +kernel

private theorem box27759_11_gram25_run : box27759_11_gram24_left.bind (run row27759Orientation.signs 10 0xb095b084b5938493b05390534391809150919541) = box27759_11_gram25_run0 :=
  box27759_11_gram25_run0_eq

def box27759_11_gram25 : Tree 12 := .close 10 0xb095b084b5938493b05390534391809150919541
private theorem box27759_11_gram25_checked : box27759_11_gram25.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27759_11_gram25_run (by decide +kernel)

private def box27759_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram24_right.bind (run row27759Orientation.signs 6 0xb39898b5b395b59385939541))).map Grid.toRows)
private def box27759_11_gram26_run0 : Option (Grid 12) := box27759_11_gram26_run0Rows.map Grid.ofRows
private theorem box27759_11_gram26_run0_eq : (box27759_11_gram24_right.bind (run row27759Orientation.signs 6 0xb39898b5b395b59385939541)) = box27759_11_gram26_run0 := by decide +kernel

private theorem box27759_11_gram26_run : box27759_11_gram24_right.bind (run row27759Orientation.signs 6 0xb39898b5b395b59385939541) = box27759_11_gram26_run0 :=
  box27759_11_gram26_run0_eq

def box27759_11_gram26 : Tree 12 := .close 6 0xb39898b5b395b59385939541
private theorem box27759_11_gram26_checked : box27759_11_gram26.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box27759_11_gram26_run (by decide +kernel)

def box27759_11_gram24 : Tree 12 := .split 30 0x534143b8b5a89184859384938193ba824391b48182715341954043b8719491848493b193b0839053439180915091b48197b8b398b198918484938193 1 9 (111968376148381) box27759_11_gram25 box27759_11_gram26
private theorem box27759_11_gram24_checked : box27759_11_gram24.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box27759_11_gram24_run box27759_11_gram24_left_eq box27759_11_gram24_right_eq box27759_11_gram25_checked box27759_11_gram26_checked

private def box27759_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram23_right.bind (run row27759Orientation.signs 32 0xa0b4b0a4a094ba84b084a084b054a054b5a3b4a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b184918485938493))).map Grid.toRows)
private def box27759_11_gram27_run0 : Option (Grid 12) := box27759_11_gram27_run0Rows.map Grid.ofRows
private theorem box27759_11_gram27_run0_eq : (box27759_11_gram23_right.bind (run row27759Orientation.signs 32 0xa0b4b0a4a094ba84b084a084b054a054b5a3b4a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b184918485938493)) = box27759_11_gram27_run0 := by decide +kernel

private def box27759_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram27_run0.bind (run row27759Orientation.signs 8 0xa0b4b0a4a094ba84b084a084b054a054))).map Grid.toRows)
private def box27759_11_gram27_run32 : Option (Grid 12) := box27759_11_gram27_run32Rows.map Grid.ofRows
private theorem box27759_11_gram27_run32_eq : (box27759_11_gram27_run0.bind (run row27759Orientation.signs 8 0xa0b4b0a4a094ba84b084a084b054a054)) = box27759_11_gram27_run32 := by decide +kernel

private theorem box27759_11_gram27_run : box27759_11_gram23_right.bind (run row27759Orientation.signs 40 0xa0b4b0a4a094ba84b084a084b054a054b5a3b4a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b184918485938493) = box27759_11_gram27_run32 :=
  run_from_eq row27759Orientation.signs 32 8 0xa0b4b0a4a094ba84b084a084b054a054b5a3b4a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b184918485938493 box27759_11_gram27_run0_eq (box27759_11_gram27_run32_eq)

def box27759_11_gram27 : Tree 12 := .close 40 0xa0b4b0a4a094ba84b084a084b054a054b5a3b4a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b184918485938493
private theorem box27759_11_gram27_checked : box27759_11_gram27.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box27759_11_gram27_run (by decide +kernel)

def box27759_11_gram23 : Tree 12 := .split 7 0xb593b581b3848593b19343919841 8 9 (151112196898989) box27759_11_gram24 box27759_11_gram27
private theorem box27759_11_gram23_checked : box27759_11_gram23.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box27759_11_gram23_run box27759_11_gram23_left_eq box27759_11_gram23_right_eq box27759_11_gram24_checked box27759_11_gram27_checked

private theorem box27759_11_gram28_run : box27759_11_gram22_right.bind (run row27759Orientation.signs 0 0x0) = box27759_11_gram22_right :=
  run_from_zero row27759Orientation.signs 0 box27759_11_gram22_right

private def box27759_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram22_right 0 0 8 9 (163571857746970) false).map Grid.toRows)
private def box27759_11_gram28_left : Option (Grid 12) := box27759_11_gram28_leftRows.map Grid.ofRows
private theorem box27759_11_gram28_left_eq : splitChild? row27759Orientation.signs box27759_11_gram22_right 0 0 8 9 (163571857746970) false = box27759_11_gram28_left := by decide +kernel

private def box27759_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram22_right 0 0 8 9 (163571857746970) true).map Grid.toRows)
private def box27759_11_gram28_right : Option (Grid 12) := box27759_11_gram28_rightRows.map Grid.ofRows
private theorem box27759_11_gram28_right_eq : splitChild? row27759Orientation.signs box27759_11_gram22_right 0 0 8 9 (163571857746970) true = box27759_11_gram28_right := by decide +kernel

private def box27759_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram28_left.bind (run row27759Orientation.signs 8 0xa485b5818490b1938031b39885938193))).map Grid.toRows)
private def box27759_11_gram29_run0 : Option (Grid 12) := box27759_11_gram29_run0Rows.map Grid.ofRows
private theorem box27759_11_gram29_run0_eq : (box27759_11_gram28_left.bind (run row27759Orientation.signs 8 0xa485b5818490b1938031b39885938193)) = box27759_11_gram29_run0 := by decide +kernel

private theorem box27759_11_gram29_run : box27759_11_gram28_left.bind (run row27759Orientation.signs 8 0xa485b5818490b1938031b39885938193) = box27759_11_gram29_run0 :=
  box27759_11_gram29_run0_eq

private def box27759_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram29_run0 0 0 1 9 (174301112234060) false).map Grid.toRows)
private def box27759_11_gram29_left : Option (Grid 12) := box27759_11_gram29_leftRows.map Grid.ofRows
private theorem box27759_11_gram29_left_eq : splitChild? row27759Orientation.signs box27759_11_gram29_run0 0 0 1 9 (174301112234060) false = box27759_11_gram29_left := by decide +kernel

private def box27759_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram29_run0 0 0 1 9 (174301112234060) true).map Grid.toRows)
private def box27759_11_gram29_right : Option (Grid 12) := box27759_11_gram29_rightRows.map Grid.ofRows
private theorem box27759_11_gram29_right_eq : splitChild? row27759Orientation.signs box27759_11_gram29_run0 0 0 1 9 (174301112234060) true = box27759_11_gram29_right := by decide +kernel

private def box27759_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram29_left.bind (run row27759Orientation.signs 21 0xa593a95353b9a9b8b5a8ba71a941a954a154b5938593a183a4535341b198a48585938493819343919541))).map Grid.toRows)
private def box27759_11_gram30_run0 : Option (Grid 12) := box27759_11_gram30_run0Rows.map Grid.ofRows
private theorem box27759_11_gram30_run0_eq : (box27759_11_gram29_left.bind (run row27759Orientation.signs 21 0xa593a95353b9a9b8b5a8ba71a941a954a154b5938593a183a4535341b198a48585938493819343919541)) = box27759_11_gram30_run0 := by decide +kernel

private theorem box27759_11_gram30_run : box27759_11_gram29_left.bind (run row27759Orientation.signs 21 0xa593a95353b9a9b8b5a8ba71a941a954a154b5938593a183a4535341b198a48585938493819343919541) = box27759_11_gram30_run0 :=
  box27759_11_gram30_run0_eq

def box27759_11_gram30 : Tree 12 := .close 21 0xa593a95353b9a9b8b5a8ba71a941a954a154b5938593a183a4535341b198a48585938493819343919541
private theorem box27759_11_gram30_checked : box27759_11_gram30.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box27759_11_gram30_run (by decide +kernel)

private def box27759_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram29_right.bind (run row27759Orientation.signs 4 0xa453439543919541))).map Grid.toRows)
private def box27759_11_gram31_run0 : Option (Grid 12) := box27759_11_gram31_run0Rows.map Grid.ofRows
private theorem box27759_11_gram31_run0_eq : (box27759_11_gram29_right.bind (run row27759Orientation.signs 4 0xa453439543919541)) = box27759_11_gram31_run0 := by decide +kernel

private theorem box27759_11_gram31_run : box27759_11_gram29_right.bind (run row27759Orientation.signs 4 0xa453439543919541) = box27759_11_gram31_run0 :=
  box27759_11_gram31_run0_eq

private def box27759_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram31_run0 0 0 8 9 (141247229609602) false).map Grid.toRows)
private def box27759_11_gram31_left : Option (Grid 12) := box27759_11_gram31_leftRows.map Grid.ofRows
private theorem box27759_11_gram31_left_eq : splitChild? row27759Orientation.signs box27759_11_gram31_run0 0 0 8 9 (141247229609602) false = box27759_11_gram31_left := by decide +kernel

private def box27759_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_11_gram31_run0 0 0 8 9 (141247229609602) true).map Grid.toRows)
private def box27759_11_gram31_right : Option (Grid 12) := box27759_11_gram31_rightRows.map Grid.ofRows
private theorem box27759_11_gram31_right_eq : splitChild? row27759Orientation.signs box27759_11_gram31_run0 0 0 8 9 (141247229609602) true = box27759_11_gram31_right := by decide +kernel

private def box27759_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram31_left.bind (run row27759Orientation.signs 7 0x53b9b5a8ba43b481b398b1988193))).map Grid.toRows)
private def box27759_11_gram32_run0 : Option (Grid 12) := box27759_11_gram32_run0Rows.map Grid.ofRows
private theorem box27759_11_gram32_run0_eq : (box27759_11_gram31_left.bind (run row27759Orientation.signs 7 0x53b9b5a8ba43b481b398b1988193)) = box27759_11_gram32_run0 := by decide +kernel

private theorem box27759_11_gram32_run : box27759_11_gram31_left.bind (run row27759Orientation.signs 7 0x53b9b5a8ba43b481b398b1988193) = box27759_11_gram32_run0 :=
  box27759_11_gram32_run0_eq

def box27759_11_gram32 : Tree 12 := .close 7 0x53b9b5a8ba43b481b398b1988193
private theorem box27759_11_gram32_checked : box27759_11_gram32.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box27759_11_gram32_run (by decide +kernel)

private def box27759_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram31_right.bind (run row27759Orientation.signs 10 0xa95353b9a9b8b5a8a984ba43b481b398b1988593))).map Grid.toRows)
private def box27759_11_gram33_run0 : Option (Grid 12) := box27759_11_gram33_run0Rows.map Grid.ofRows
private theorem box27759_11_gram33_run0_eq : (box27759_11_gram31_right.bind (run row27759Orientation.signs 10 0xa95353b9a9b8b5a8a984ba43b481b398b1988593)) = box27759_11_gram33_run0 := by decide +kernel

private theorem box27759_11_gram33_run : box27759_11_gram31_right.bind (run row27759Orientation.signs 10 0xa95353b9a9b8b5a8a984ba43b481b398b1988593) = box27759_11_gram33_run0 :=
  box27759_11_gram33_run0_eq

def box27759_11_gram33 : Tree 12 := .close 10 0xa95353b9a9b8b5a8a984ba43b481b398b1988593
private theorem box27759_11_gram33_checked : box27759_11_gram33.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box27759_11_gram33_run (by decide +kernel)

def box27759_11_gram31 : Tree 12 := .split 4 0xa453439543919541 8 9 (141247229609602) box27759_11_gram32 box27759_11_gram33
private theorem box27759_11_gram31_checked : box27759_11_gram31.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box27759_11_gram31_run box27759_11_gram31_left_eq box27759_11_gram31_right_eq box27759_11_gram32_checked box27759_11_gram33_checked

def box27759_11_gram29 : Tree 12 := .split 8 0xa485b5818490b1938031b39885938193 1 9 (174301112234060) box27759_11_gram30 box27759_11_gram31
private theorem box27759_11_gram29_checked : box27759_11_gram29.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box27759_11_gram29_run box27759_11_gram29_left_eq box27759_11_gram29_right_eq box27759_11_gram30_checked box27759_11_gram31_checked

private def box27759_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_11_gram28_right.bind (run row27759Orientation.signs 27 0x543153a9a9b843b8b4a84395ba93a953a453a451a15495a3a193a9b88497b397a987a485ba7397b873b843b8b3987398859485938490))).map Grid.toRows)
private def box27759_11_gram34_run0 : Option (Grid 12) := box27759_11_gram34_run0Rows.map Grid.ofRows
private theorem box27759_11_gram34_run0_eq : (box27759_11_gram28_right.bind (run row27759Orientation.signs 27 0x543153a9a9b843b8b4a84395ba93a953a453a451a15495a3a193a9b88497b397a987a485ba7397b873b843b8b3987398859485938490)) = box27759_11_gram34_run0 := by decide +kernel

private theorem box27759_11_gram34_run : box27759_11_gram28_right.bind (run row27759Orientation.signs 27 0x543153a9a9b843b8b4a84395ba93a953a453a451a15495a3a193a9b88497b397a987a485ba7397b873b843b8b3987398859485938490) = box27759_11_gram34_run0 :=
  box27759_11_gram34_run0_eq

def box27759_11_gram34 : Tree 12 := .close 27 0x543153a9a9b843b8b4a84395ba93a953a453a451a15495a3a193a9b88497b397a987a485ba7397b873b843b8b3987398859485938490
private theorem box27759_11_gram34_checked : box27759_11_gram34.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box27759_11_gram34_run (by decide +kernel)

def box27759_11_gram28 : Tree 12 := .split 0 0x0 8 9 (163571857746970) box27759_11_gram29 box27759_11_gram34
private theorem box27759_11_gram28_checked : box27759_11_gram28.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box27759_11_gram28_run box27759_11_gram28_left_eq box27759_11_gram28_right_eq box27759_11_gram29_checked box27759_11_gram34_checked

def box27759_11_gram22 : Tree 12 := .split 2 0x91848490 1 9 (140381110446413) box27759_11_gram23 box27759_11_gram28
private theorem box27759_11_gram22_checked : box27759_11_gram22.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27759_11_gram22_run box27759_11_gram22_left_eq box27759_11_gram22_right_eq box27759_11_gram23_checked box27759_11_gram28_checked

def box27759_11_gram0 : Tree 12 := .split 4 0xb384ba82a7818271 8 9 (118922601472234) box27759_11_gram1 box27759_11_gram22
private theorem box27759_11_gram0_checked : box27759_11_gram0.checkToFrom row27759Orientation.signs (fun _ => false) box27759_11_start = true :=
  Tree.checkToFrom_split_eq box27759_11_gram0_run box27759_11_gram0_left_eq box27759_11_gram0_right_eq box27759_11_gram1_checked box27759_11_gram22_checked

def box27759_11 : CoherenceTree 12 := .box box27759_11_gram0

theorem box27759_11_checked : box27759_11.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27759Pattern) (s := row27759Orientation.signs) (cuts := row27759Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27759_11_gram0)
    box27759_11_start_eq box27759_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
