module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27759 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27759_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27759Pattern row27759Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27759_12_start : Option (Grid 12) := box27759_12_startRows.map Grid.ofRows
private theorem box27759_12_start_eq : (some (angleStart row27759Pattern row27759Cuts (208221114021707, 208590549928640))) = box27759_12_start := by decide +kernel

private def box27759_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_start.bind (run row27759Orientation.signs 4 0xb384ba8282714390))).map Grid.toRows)
private def box27759_12_gram0_run0 : Option (Grid 12) := box27759_12_gram0_run0Rows.map Grid.ofRows
private theorem box27759_12_gram0_run0_eq : (box27759_12_start.bind (run row27759Orientation.signs 4 0xb384ba8282714390)) = box27759_12_gram0_run0 := by decide +kernel

private theorem box27759_12_gram0_run : box27759_12_start.bind (run row27759Orientation.signs 4 0xb384ba8282714390) = box27759_12_gram0_run0 :=
  box27759_12_gram0_run0_eq

private def box27759_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram0_run0 0 0 8 9 (119621583717204) false).map Grid.toRows)
private def box27759_12_gram0_left : Option (Grid 12) := box27759_12_gram0_leftRows.map Grid.ofRows
private theorem box27759_12_gram0_left_eq : splitChild? row27759Orientation.signs box27759_12_gram0_run0 0 0 8 9 (119621583717204) false = box27759_12_gram0_left := by decide +kernel

private def box27759_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram0_run0 0 0 8 9 (119621583717204) true).map Grid.toRows)
private def box27759_12_gram0_right : Option (Grid 12) := box27759_12_gram0_rightRows.map Grid.ofRows
private theorem box27759_12_gram0_right_eq : splitChild? row27759Orientation.signs box27759_12_gram0_run0 0 0 8 9 (119621583717204) true = box27759_12_gram0_right := by decide +kernel

private def box27759_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183))).map Grid.toRows)
private def box27759_12_gram1_run0 : Option (Grid 12) := box27759_12_gram1_run0Rows.map Grid.ofRows
private theorem box27759_12_gram1_run0_eq : (box27759_12_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183)) = box27759_12_gram1_run0 := by decide +kernel

private theorem box27759_12_gram1_run : box27759_12_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183) = box27759_12_gram1_run0 :=
  box27759_12_gram1_run0_eq

private def box27759_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram1_run0 0 0 1 9 (144386187415486) false).map Grid.toRows)
private def box27759_12_gram1_left : Option (Grid 12) := box27759_12_gram1_leftRows.map Grid.ofRows
private theorem box27759_12_gram1_left_eq : splitChild? row27759Orientation.signs box27759_12_gram1_run0 0 0 1 9 (144386187415486) false = box27759_12_gram1_left := by decide +kernel

private def box27759_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram1_run0 0 0 1 9 (144386187415486) true).map Grid.toRows)
private def box27759_12_gram1_right : Option (Grid 12) := box27759_12_gram1_rightRows.map Grid.ofRows
private theorem box27759_12_gram1_right_eq : splitChild? row27759Orientation.signs box27759_12_gram1_run0 0 0 1 9 (144386187415486) true = box27759_12_gram1_right := by decide +kernel

private def box27759_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram1_left.bind (run row27759Orientation.signs 8 0xb5318031b493b1938193439180915091))).map Grid.toRows)
private def box27759_12_gram2_run0 : Option (Grid 12) := box27759_12_gram2_run0Rows.map Grid.ofRows
private theorem box27759_12_gram2_run0_eq : (box27759_12_gram1_left.bind (run row27759Orientation.signs 8 0xb5318031b493b1938193439180915091)) = box27759_12_gram2_run0 := by decide +kernel

private theorem box27759_12_gram2_run : box27759_12_gram1_left.bind (run row27759Orientation.signs 8 0xb5318031b493b1938193439180915091) = box27759_12_gram2_run0 :=
  box27759_12_gram2_run0_eq

private def box27759_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram2_run0 0 0 8 9 (76319865648926) false).map Grid.toRows)
private def box27759_12_gram2_left : Option (Grid 12) := box27759_12_gram2_leftRows.map Grid.ofRows
private theorem box27759_12_gram2_left_eq : splitChild? row27759Orientation.signs box27759_12_gram2_run0 0 0 8 9 (76319865648926) false = box27759_12_gram2_left := by decide +kernel

private def box27759_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram2_run0 0 0 8 9 (76319865648926) true).map Grid.toRows)
private def box27759_12_gram2_right : Option (Grid 12) := box27759_12_gram2_rightRows.map Grid.ofRows
private theorem box27759_12_gram2_right_eq : splitChild? row27759Orientation.signs box27759_12_gram2_run0 0 0 8 9 (76319865648926) true = box27759_12_gram2_right := by decide +kernel

private def box27759_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram2_left.bind (run row27759Orientation.signs 9 0x41a5a495a195a9539541534143b9a9839183))).map Grid.toRows)
private def box27759_12_gram3_run0 : Option (Grid 12) := box27759_12_gram3_run0Rows.map Grid.ofRows
private theorem box27759_12_gram3_run0_eq : (box27759_12_gram2_left.bind (run row27759Orientation.signs 9 0x41a5a495a195a9539541534143b9a9839183)) = box27759_12_gram3_run0 := by decide +kernel

private theorem box27759_12_gram3_run : box27759_12_gram2_left.bind (run row27759Orientation.signs 9 0x41a5a495a195a9539541534143b9a9839183) = box27759_12_gram3_run0 :=
  box27759_12_gram3_run0_eq

def box27759_12_gram3 : Tree 12 := .close 9 0x41a5a495a195a9539541534143b9a9839183
private theorem box27759_12_gram3_checked : box27759_12_gram3.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27759_12_gram3_run (by decide +kernel)

private def box27759_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram2_right.bind (run row27759Orientation.signs 12 0xa9b8ba828271719497b4b490b08390535341403143b9b398))).map Grid.toRows)
private def box27759_12_gram4_run0 : Option (Grid 12) := box27759_12_gram4_run0Rows.map Grid.ofRows
private theorem box27759_12_gram4_run0_eq : (box27759_12_gram2_right.bind (run row27759Orientation.signs 12 0xa9b8ba828271719497b4b490b08390535341403143b9b398)) = box27759_12_gram4_run0 := by decide +kernel

private theorem box27759_12_gram4_run : box27759_12_gram2_right.bind (run row27759Orientation.signs 12 0xa9b8ba828271719497b4b490b08390535341403143b9b398) = box27759_12_gram4_run0 :=
  box27759_12_gram4_run0_eq

private def box27759_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram4_run0 0 0 1 9 (112284006158909) false).map Grid.toRows)
private def box27759_12_gram4_left : Option (Grid 12) := box27759_12_gram4_leftRows.map Grid.ofRows
private theorem box27759_12_gram4_left_eq : splitChild? row27759Orientation.signs box27759_12_gram4_run0 0 0 1 9 (112284006158909) false = box27759_12_gram4_left := by decide +kernel

private def box27759_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram4_run0 0 0 1 9 (112284006158909) true).map Grid.toRows)
private def box27759_12_gram4_right : Option (Grid 12) := box27759_12_gram4_rightRows.map Grid.ofRows
private theorem box27759_12_gram4_right_eq : splitChild? row27759Orientation.signs box27759_12_gram4_run0 0 0 1 9 (112284006158909) true = box27759_12_gram4_right := by decide +kernel

private def box27759_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram4_left.bind (run row27759Orientation.signs 12 0x7043435153b9b5a8b3948593ba7385917391439197419541))).map Grid.toRows)
private def box27759_12_gram5_run0 : Option (Grid 12) := box27759_12_gram5_run0Rows.map Grid.ofRows
private theorem box27759_12_gram5_run0_eq : (box27759_12_gram4_left.bind (run row27759Orientation.signs 12 0x7043435153b9b5a8b3948593ba7385917391439197419541)) = box27759_12_gram5_run0 := by decide +kernel

private theorem box27759_12_gram5_run : box27759_12_gram4_left.bind (run row27759Orientation.signs 12 0x7043435153b9b5a8b3948593ba7385917391439197419541) = box27759_12_gram5_run0 :=
  box27759_12_gram5_run0_eq

def box27759_12_gram5 : Tree 12 := .close 12 0x7043435153b9b5a8b3948593ba7385917391439197419541
private theorem box27759_12_gram5_checked : box27759_12_gram5.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27759_12_gram5_run (by decide +kernel)

private def box27759_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram4_right.bind (run row27759Orientation.signs 32 0xa0434351a0514031a43053b943b950b9b5a8b395b095a095a485b5938593b083a153a05153415041403143b9b5a8a098b395b5938593a95384b15341b490b5a88593b1934391509195419031))).map Grid.toRows)
private def box27759_12_gram6_run0 : Option (Grid 12) := box27759_12_gram6_run0Rows.map Grid.ofRows
private theorem box27759_12_gram6_run0_eq : (box27759_12_gram4_right.bind (run row27759Orientation.signs 32 0xa0434351a0514031a43053b943b950b9b5a8b395b095a095a485b5938593b083a153a05153415041403143b9b5a8a098b395b5938593a95384b15341b490b5a88593b1934391509195419031)) = box27759_12_gram6_run0 := by decide +kernel

private def box27759_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram6_run0.bind (run row27759Orientation.signs 6 0xa0434351a0514031a43053b9))).map Grid.toRows)
private def box27759_12_gram6_run32 : Option (Grid 12) := box27759_12_gram6_run32Rows.map Grid.ofRows
private theorem box27759_12_gram6_run32_eq : (box27759_12_gram6_run0.bind (run row27759Orientation.signs 6 0xa0434351a0514031a43053b9)) = box27759_12_gram6_run32 := by decide +kernel

private theorem box27759_12_gram6_run : box27759_12_gram4_right.bind (run row27759Orientation.signs 38 0xa0434351a0514031a43053b943b950b9b5a8b395b095a095a485b5938593b083a153a05153415041403143b9b5a8a098b395b5938593a95384b15341b490b5a88593b1934391509195419031) = box27759_12_gram6_run32 :=
  run_from_eq row27759Orientation.signs 32 6 0xa0434351a0514031a43053b943b950b9b5a8b395b095a095a485b5938593b083a153a05153415041403143b9b5a8a098b395b5938593a95384b15341b490b5a88593b1934391509195419031 box27759_12_gram6_run0_eq (box27759_12_gram6_run32_eq)

def box27759_12_gram6 : Tree 12 := .close 38 0xa0434351a0514031a43053b943b950b9b5a8b395b095a095a485b5938593b083a153a05153415041403143b9b5a8a098b395b5938593a95384b15341b490b5a88593b1934391509195419031
private theorem box27759_12_gram6_checked : box27759_12_gram6.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27759_12_gram6_run (by decide +kernel)

def box27759_12_gram4 : Tree 12 := .split 12 0xa9b8ba828271719497b4b490b08390535341403143b9b398 1 9 (112284006158909) box27759_12_gram5 box27759_12_gram6
private theorem box27759_12_gram4_checked : box27759_12_gram4.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27759_12_gram4_run box27759_12_gram4_left_eq box27759_12_gram4_right_eq box27759_12_gram5_checked box27759_12_gram6_checked

def box27759_12_gram2 : Tree 12 := .split 8 0xb5318031b493b1938193439180915091 8 9 (76319865648926) box27759_12_gram3 box27759_12_gram4
private theorem box27759_12_gram2_checked : box27759_12_gram2.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27759_12_gram2_run box27759_12_gram2_left_eq box27759_12_gram2_right_eq box27759_12_gram3_checked box27759_12_gram4_checked

private def box27759_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram1_right.bind (run row27759Orientation.signs 1 0xb193))).map Grid.toRows)
private def box27759_12_gram7_run0 : Option (Grid 12) := box27759_12_gram7_run0Rows.map Grid.ofRows
private theorem box27759_12_gram7_run0_eq : (box27759_12_gram1_right.bind (run row27759Orientation.signs 1 0xb193)) = box27759_12_gram7_run0 := by decide +kernel

private theorem box27759_12_gram7_run : box27759_12_gram1_right.bind (run row27759Orientation.signs 1 0xb193) = box27759_12_gram7_run0 :=
  box27759_12_gram7_run0_eq

private def box27759_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram7_run0 0 0 8 9 (75137100611486) false).map Grid.toRows)
private def box27759_12_gram7_left : Option (Grid 12) := box27759_12_gram7_leftRows.map Grid.ofRows
private theorem box27759_12_gram7_left_eq : splitChild? row27759Orientation.signs box27759_12_gram7_run0 0 0 8 9 (75137100611486) false = box27759_12_gram7_left := by decide +kernel

private def box27759_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram7_run0 0 0 8 9 (75137100611486) true).map Grid.toRows)
private def box27759_12_gram7_right : Option (Grid 12) := box27759_12_gram7_rightRows.map Grid.ofRows
private theorem box27759_12_gram7_right_eq : splitChild? row27759Orientation.signs box27759_12_gram7_run0 0 0 8 9 (75137100611486) true = box27759_12_gram7_right := by decide +kernel

private def box27759_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram7_left.bind (run row27759Orientation.signs 32 0x43b9ba98b398a09598b3b083a953b043504340b1a05153415041b490439043b9b39898b3b193b083504340b1b49040b1b49043b9b39898b3b193b08340b1b39898b3b193b083b4904390b39898b3b08340b1b490b39898b3b193a093b083a953b3988093a983))).map Grid.toRows)
private def box27759_12_gram8_run0 : Option (Grid 12) := box27759_12_gram8_run0Rows.map Grid.ofRows
private theorem box27759_12_gram8_run0_eq : (box27759_12_gram7_left.bind (run row27759Orientation.signs 32 0x43b9ba98b398a09598b3b083a953b043504340b1a05153415041b490439043b9b39898b3b193b083504340b1b49040b1b49043b9b39898b3b193b08340b1b39898b3b193b083b4904390b39898b3b08340b1b490b39898b3b193a093b083a953b3988093a983)) = box27759_12_gram8_run0 := by decide +kernel

private def box27759_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram8_run0.bind (run row27759Orientation.signs 19 0x43b9ba98b398a09598b3b083a953b043504340b1a05153415041b490439043b9b39898b3b193))).map Grid.toRows)
private def box27759_12_gram8_run32 : Option (Grid 12) := box27759_12_gram8_run32Rows.map Grid.ofRows
private theorem box27759_12_gram8_run32_eq : (box27759_12_gram8_run0.bind (run row27759Orientation.signs 19 0x43b9ba98b398a09598b3b083a953b043504340b1a05153415041b490439043b9b39898b3b193)) = box27759_12_gram8_run32 := by decide +kernel

private theorem box27759_12_gram8_run : box27759_12_gram7_left.bind (run row27759Orientation.signs 51 0x43b9ba98b398a09598b3b083a953b043504340b1a05153415041b490439043b9b39898b3b193b083504340b1b49040b1b49043b9b39898b3b193b08340b1b39898b3b193b083b4904390b39898b3b08340b1b490b39898b3b193a093b083a953b3988093a983) = box27759_12_gram8_run32 :=
  run_from_eq row27759Orientation.signs 32 19 0x43b9ba98b398a09598b3b083a953b043504340b1a05153415041b490439043b9b39898b3b193b083504340b1b49040b1b49043b9b39898b3b193b08340b1b39898b3b193b083b4904390b39898b3b08340b1b490b39898b3b193a093b083a953b3988093a983 box27759_12_gram8_run0_eq (box27759_12_gram8_run32_eq)

private def box27759_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram8_run32 0 0 1 9 (176488368672063) false).map Grid.toRows)
private def box27759_12_gram8_left : Option (Grid 12) := box27759_12_gram8_leftRows.map Grid.ofRows
private theorem box27759_12_gram8_left_eq : splitChild? row27759Orientation.signs box27759_12_gram8_run32 0 0 1 9 (176488368672063) false = box27759_12_gram8_left := by decide +kernel

private def box27759_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram8_run32 0 0 1 9 (176488368672063) true).map Grid.toRows)
private def box27759_12_gram8_right : Option (Grid 12) := box27759_12_gram8_rightRows.map Grid.ofRows
private theorem box27759_12_gram8_right_eq : splitChild? row27759Orientation.signs box27759_12_gram8_run32 0 0 1 9 (176488368672063) true = box27759_12_gram8_right := by decide +kernel

private def box27759_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram8_left.bind (run row27759Orientation.signs 14 0xa48585a48593a45384b15341a43084b9a095b193a953439150919541))).map Grid.toRows)
private def box27759_12_gram9_run0 : Option (Grid 12) := box27759_12_gram9_run0Rows.map Grid.ofRows
private theorem box27759_12_gram9_run0_eq : (box27759_12_gram8_left.bind (run row27759Orientation.signs 14 0xa48585a48593a45384b15341a43084b9a095b193a953439150919541)) = box27759_12_gram9_run0 := by decide +kernel

private theorem box27759_12_gram9_run : box27759_12_gram8_left.bind (run row27759Orientation.signs 14 0xa48585a48593a45384b15341a43084b9a095b193a953439150919541) = box27759_12_gram9_run0 :=
  box27759_12_gram9_run0_eq

def box27759_12_gram9 : Tree 12 := .close 14 0xa48585a48593a45384b15341a43084b9a095b193a953439150919541
private theorem box27759_12_gram9_checked : box27759_12_gram9.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27759_12_gram9_run (by decide +kernel)

private def box27759_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram8_right.bind (run row27759Orientation.signs 28 0xa974a4539781a4515341a4b0b490439043b9a1b8ba98a798a09597b471b4a15498b3b1938193a95340b19781954153419031a4b0b4904390))).map Grid.toRows)
private def box27759_12_gram10_run0 : Option (Grid 12) := box27759_12_gram10_run0Rows.map Grid.ofRows
private theorem box27759_12_gram10_run0_eq : (box27759_12_gram8_right.bind (run row27759Orientation.signs 28 0xa974a4539781a4515341a4b0b490439043b9a1b8ba98a798a09597b471b4a15498b3b1938193a95340b19781954153419031a4b0b4904390)) = box27759_12_gram10_run0 := by decide +kernel

private theorem box27759_12_gram10_run : box27759_12_gram8_right.bind (run row27759Orientation.signs 28 0xa974a4539781a4515341a4b0b490439043b9a1b8ba98a798a09597b471b4a15498b3b1938193a95340b19781954153419031a4b0b4904390) = box27759_12_gram10_run0 :=
  box27759_12_gram10_run0_eq

def box27759_12_gram10 : Tree 12 := .close 28 0xa974a4539781a4515341a4b0b490439043b9a1b8ba98a798a09597b471b4a15498b3b1938193a95340b19781954153419031a4b0b4904390
private theorem box27759_12_gram10_checked : box27759_12_gram10.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27759_12_gram10_run (by decide +kernel)

def box27759_12_gram8 : Tree 12 := .split 51 0x43b9ba98b398a09598b3b083a953b043504340b1a05153415041b490439043b9b39898b3b193b083504340b1b49040b1b49043b9b39898b3b193b08340b1b39898b3b193b083b4904390b39898b3b08340b1b490b39898b3b193a093b083a953b3988093a983 1 9 (176488368672063) box27759_12_gram9 box27759_12_gram10
private theorem box27759_12_gram8_checked : box27759_12_gram8.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box27759_12_gram8_run box27759_12_gram8_left_eq box27759_12_gram8_right_eq box27759_12_gram9_checked box27759_12_gram10_checked

private def box27759_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram7_right.bind (run row27759Orientation.signs 2 0xb5818593))).map Grid.toRows)
private def box27759_12_gram11_run0 : Option (Grid 12) := box27759_12_gram11_run0Rows.map Grid.ofRows
private theorem box27759_12_gram11_run0_eq : (box27759_12_gram7_right.bind (run row27759Orientation.signs 2 0xb5818593)) = box27759_12_gram11_run0 := by decide +kernel

private theorem box27759_12_gram11_run : box27759_12_gram7_right.bind (run row27759Orientation.signs 2 0xb5818593) = box27759_12_gram11_run0 :=
  box27759_12_gram11_run0_eq

private def box27759_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram11_run0 0 0 1 9 (176488368672063) false).map Grid.toRows)
private def box27759_12_gram11_left : Option (Grid 12) := box27759_12_gram11_leftRows.map Grid.ofRows
private theorem box27759_12_gram11_left_eq : splitChild? row27759Orientation.signs box27759_12_gram11_run0 0 0 1 9 (176488368672063) false = box27759_12_gram11_left := by decide +kernel

private def box27759_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram11_run0 0 0 1 9 (176488368672063) true).map Grid.toRows)
private def box27759_12_gram11_right : Option (Grid 12) := box27759_12_gram11_rightRows.map Grid.ofRows
private theorem box27759_12_gram11_right_eq : splitChild? row27759Orientation.signs box27759_12_gram11_run0 0 0 1 9 (176488368672063) true = box27759_12_gram11_right := by decide +kernel

private def box27759_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram11_left.bind (run row27759Orientation.signs 3 0x534143919541))).map Grid.toRows)
private def box27759_12_gram12_run0 : Option (Grid 12) := box27759_12_gram12_run0Rows.map Grid.ofRows
private theorem box27759_12_gram12_run0_eq : (box27759_12_gram11_left.bind (run row27759Orientation.signs 3 0x534143919541)) = box27759_12_gram12_run0 := by decide +kernel

private theorem box27759_12_gram12_run : box27759_12_gram11_left.bind (run row27759Orientation.signs 3 0x534143919541) = box27759_12_gram12_run0 :=
  box27759_12_gram12_run0_eq

private def box27759_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram12_run0 0 0 8 9 (97379342164345) false).map Grid.toRows)
private def box27759_12_gram12_left : Option (Grid 12) := box27759_12_gram12_leftRows.map Grid.ofRows
private theorem box27759_12_gram12_left_eq : splitChild? row27759Orientation.signs box27759_12_gram12_run0 0 0 8 9 (97379342164345) false = box27759_12_gram12_left := by decide +kernel

private def box27759_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram12_run0 0 0 8 9 (97379342164345) true).map Grid.toRows)
private def box27759_12_gram12_right : Option (Grid 12) := box27759_12_gram12_rightRows.map Grid.ofRows
private theorem box27759_12_gram12_right_eq : splitChild? row27759Orientation.signs box27759_12_gram12_run0 0 0 8 9 (97379342164345) true = box27759_12_gram12_right := by decide +kernel

private def box27759_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram12_left.bind (run row27759Orientation.signs 1 0xa983))).map Grid.toRows)
private def box27759_12_gram13_run0 : Option (Grid 12) := box27759_12_gram13_run0Rows.map Grid.ofRows
private theorem box27759_12_gram13_run0_eq : (box27759_12_gram12_left.bind (run row27759Orientation.signs 1 0xa983)) = box27759_12_gram13_run0 := by decide +kernel

private theorem box27759_12_gram13_run : box27759_12_gram12_left.bind (run row27759Orientation.signs 1 0xa983) = box27759_12_gram13_run0 :=
  box27759_12_gram13_run0_eq

private def box27759_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram13_run0 0 0 1 9 (160437278043774) false).map Grid.toRows)
private def box27759_12_gram13_left : Option (Grid 12) := box27759_12_gram13_leftRows.map Grid.ofRows
private theorem box27759_12_gram13_left_eq : splitChild? row27759Orientation.signs box27759_12_gram13_run0 0 0 1 9 (160437278043774) false = box27759_12_gram13_left := by decide +kernel

private def box27759_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram13_run0 0 0 1 9 (160437278043774) true).map Grid.toRows)
private def box27759_12_gram13_right : Option (Grid 12) := box27759_12_gram13_rightRows.map Grid.ofRows
private theorem box27759_12_gram13_right_eq : splitChild? row27759Orientation.signs box27759_12_gram13_run0 0 0 1 9 (160437278043774) true = box27759_12_gram13_right := by decide +kernel

private def box27759_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram13_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541))).map Grid.toRows)
private def box27759_12_gram14_run0 : Option (Grid 12) := box27759_12_gram14_run0Rows.map Grid.ofRows
private theorem box27759_12_gram14_run0_eq : (box27759_12_gram13_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541)) = box27759_12_gram14_run0 := by decide +kernel

private theorem box27759_12_gram14_run : box27759_12_gram13_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541) = box27759_12_gram14_run0 :=
  box27759_12_gram14_run0_eq

def box27759_12_gram14 : Tree 12 := .close 5 0x41a5a495a195a9539541
private theorem box27759_12_gram14_checked : box27759_12_gram14.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box27759_12_gram14_run (by decide +kernel)

private def box27759_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram13_right.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541))).map Grid.toRows)
private def box27759_12_gram15_run0 : Option (Grid 12) := box27759_12_gram15_run0Rows.map Grid.ofRows
private theorem box27759_12_gram15_run0_eq : (box27759_12_gram13_right.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541)) = box27759_12_gram15_run0 := by decide +kernel

private theorem box27759_12_gram15_run : box27759_12_gram13_right.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541) = box27759_12_gram15_run0 :=
  box27759_12_gram15_run0_eq

def box27759_12_gram15 : Tree 12 := .close 5 0x41a5a495a195a9539541
private theorem box27759_12_gram15_checked : box27759_12_gram15.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box27759_12_gram15_run (by decide +kernel)

def box27759_12_gram13 : Tree 12 := .split 1 0xa983 1 9 (160437278043774) box27759_12_gram14 box27759_12_gram15
private theorem box27759_12_gram13_checked : box27759_12_gram13.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box27759_12_gram13_run box27759_12_gram13_left_eq box27759_12_gram13_right_eq box27759_12_gram14_checked box27759_12_gram15_checked

private def box27759_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram12_right.bind (run row27759Orientation.signs 11 0x953153b9b5a8859353b9b5a8859353b9b5a8b3988593))).map Grid.toRows)
private def box27759_12_gram16_run0 : Option (Grid 12) := box27759_12_gram16_run0Rows.map Grid.ofRows
private theorem box27759_12_gram16_run0_eq : (box27759_12_gram12_right.bind (run row27759Orientation.signs 11 0x953153b9b5a8859353b9b5a8859353b9b5a8b3988593)) = box27759_12_gram16_run0 := by decide +kernel

private theorem box27759_12_gram16_run : box27759_12_gram12_right.bind (run row27759Orientation.signs 11 0x953153b9b5a8859353b9b5a8859353b9b5a8b3988593) = box27759_12_gram16_run0 :=
  box27759_12_gram16_run0_eq

def box27759_12_gram16 : Tree 12 := .close 11 0x953153b9b5a8859353b9b5a8859353b9b5a8b3988593
private theorem box27759_12_gram16_checked : box27759_12_gram16.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box27759_12_gram16_run (by decide +kernel)

def box27759_12_gram12 : Tree 12 := .split 3 0x534143919541 8 9 (97379342164345) box27759_12_gram13 box27759_12_gram16
private theorem box27759_12_gram12_checked : box27759_12_gram12.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box27759_12_gram12_run box27759_12_gram12_left_eq box27759_12_gram12_right_eq box27759_12_gram13_checked box27759_12_gram16_checked

private theorem box27759_12_gram17_run : box27759_12_gram11_right.bind (run row27759Orientation.signs 0 0x0) = box27759_12_gram11_right :=
  run_from_zero row27759Orientation.signs 0 box27759_12_gram11_right

private def box27759_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram11_right 0 0 8 9 (97379342164345) false).map Grid.toRows)
private def box27759_12_gram17_left : Option (Grid 12) := box27759_12_gram17_leftRows.map Grid.ofRows
private theorem box27759_12_gram17_left_eq : splitChild? row27759Orientation.signs box27759_12_gram11_right 0 0 8 9 (97379342164345) false = box27759_12_gram17_left := by decide +kernel

private def box27759_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram11_right 0 0 8 9 (97379342164345) true).map Grid.toRows)
private def box27759_12_gram17_right : Option (Grid 12) := box27759_12_gram17_rightRows.map Grid.ofRows
private theorem box27759_12_gram17_right_eq : splitChild? row27759Orientation.signs box27759_12_gram11_right 0 0 8 9 (97379342164345) true = box27759_12_gram17_right := by decide +kernel

private def box27759_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram17_left.bind (run row27759Orientation.signs 2 0xb398a983))).map Grid.toRows)
private def box27759_12_gram18_run0 : Option (Grid 12) := box27759_12_gram18_run0Rows.map Grid.ofRows
private theorem box27759_12_gram18_run0_eq : (box27759_12_gram17_left.bind (run row27759Orientation.signs 2 0xb398a983)) = box27759_12_gram18_run0 := by decide +kernel

private theorem box27759_12_gram18_run : box27759_12_gram17_left.bind (run row27759Orientation.signs 2 0xb398a983) = box27759_12_gram18_run0 :=
  box27759_12_gram18_run0_eq

private def box27759_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram18_run0 0 0 1 9 (192539459300351) false).map Grid.toRows)
private def box27759_12_gram18_left : Option (Grid 12) := box27759_12_gram18_leftRows.map Grid.ofRows
private theorem box27759_12_gram18_left_eq : splitChild? row27759Orientation.signs box27759_12_gram18_run0 0 0 1 9 (192539459300351) false = box27759_12_gram18_left := by decide +kernel

private def box27759_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram18_run0 0 0 1 9 (192539459300351) true).map Grid.toRows)
private def box27759_12_gram18_right : Option (Grid 12) := box27759_12_gram18_rightRows.map Grid.ofRows
private theorem box27759_12_gram18_right_eq : splitChild? row27759Orientation.signs box27759_12_gram18_run0 0 0 1 9 (192539459300351) true = box27759_12_gram18_right := by decide +kernel

private def box27759_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram18_left.bind (run row27759Orientation.signs 14 0x80a4a094a954a45384b1a451a0515341a1b8b1938193809343919031))).map Grid.toRows)
private def box27759_12_gram19_run0 : Option (Grid 12) := box27759_12_gram19_run0Rows.map Grid.ofRows
private theorem box27759_12_gram19_run0_eq : (box27759_12_gram18_left.bind (run row27759Orientation.signs 14 0x80a4a094a954a45384b1a451a0515341a1b8b1938193809343919031)) = box27759_12_gram19_run0 := by decide +kernel

private theorem box27759_12_gram19_run : box27759_12_gram18_left.bind (run row27759Orientation.signs 14 0x80a4a094a954a45384b1a451a0515341a1b8b1938193809343919031) = box27759_12_gram19_run0 :=
  box27759_12_gram19_run0_eq

def box27759_12_gram19 : Tree 12 := .close 14 0x80a4a094a954a45384b1a451a0515341a1b8b1938193809343919031
private theorem box27759_12_gram19_checked : box27759_12_gram19.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box27759_12_gram19_run (by decide +kernel)

private def box27759_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram18_right.bind (run row27759Orientation.signs 17 0x10a8a094a953a453a451a0515341a1b8439553414395b19381938093504343919541))).map Grid.toRows)
private def box27759_12_gram20_run0 : Option (Grid 12) := box27759_12_gram20_run0Rows.map Grid.ofRows
private theorem box27759_12_gram20_run0_eq : (box27759_12_gram18_right.bind (run row27759Orientation.signs 17 0x10a8a094a953a453a451a0515341a1b8439553414395b19381938093504343919541)) = box27759_12_gram20_run0 := by decide +kernel

private theorem box27759_12_gram20_run : box27759_12_gram18_right.bind (run row27759Orientation.signs 17 0x10a8a094a953a453a451a0515341a1b8439553414395b19381938093504343919541) = box27759_12_gram20_run0 :=
  box27759_12_gram20_run0_eq

def box27759_12_gram20 : Tree 12 := .close 17 0x10a8a094a953a453a451a0515341a1b8439553414395b19381938093504343919541
private theorem box27759_12_gram20_checked : box27759_12_gram20.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box27759_12_gram20_run (by decide +kernel)

def box27759_12_gram18 : Tree 12 := .split 2 0xb398a983 1 9 (192539459300351) box27759_12_gram19 box27759_12_gram20
private theorem box27759_12_gram18_checked : box27759_12_gram18.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box27759_12_gram18_run box27759_12_gram18_left_eq box27759_12_gram18_right_eq box27759_12_gram19_checked box27759_12_gram20_checked

private def box27759_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram17_right.bind (run row27759Orientation.signs 2 0xa9b8b398))).map Grid.toRows)
private def box27759_12_gram21_run0 : Option (Grid 12) := box27759_12_gram21_run0Rows.map Grid.ofRows
private theorem box27759_12_gram21_run0_eq : (box27759_12_gram17_right.bind (run row27759Orientation.signs 2 0xa9b8b398)) = box27759_12_gram21_run0 := by decide +kernel

private theorem box27759_12_gram21_run : box27759_12_gram17_right.bind (run row27759Orientation.signs 2 0xa9b8b398) = box27759_12_gram21_run0 :=
  box27759_12_gram21_run0_eq

private def box27759_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram21_run0 0 0 1 9 (192539459300351) false).map Grid.toRows)
private def box27759_12_gram21_left : Option (Grid 12) := box27759_12_gram21_leftRows.map Grid.ofRows
private theorem box27759_12_gram21_left_eq : splitChild? row27759Orientation.signs box27759_12_gram21_run0 0 0 1 9 (192539459300351) false = box27759_12_gram21_left := by decide +kernel

private def box27759_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram21_run0 0 0 1 9 (192539459300351) true).map Grid.toRows)
private def box27759_12_gram21_right : Option (Grid 12) := box27759_12_gram21_rightRows.map Grid.ofRows
private theorem box27759_12_gram21_right_eq : splitChild? row27759Orientation.signs box27759_12_gram21_run0 0 0 1 9 (192539459300351) true = box27759_12_gram21_right := by decide +kernel

private def box27759_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram21_left.bind (run row27759Orientation.signs 8 0x503153b9b5a885935391509195419031))).map Grid.toRows)
private def box27759_12_gram22_run0 : Option (Grid 12) := box27759_12_gram22_run0Rows.map Grid.ofRows
private theorem box27759_12_gram22_run0_eq : (box27759_12_gram21_left.bind (run row27759Orientation.signs 8 0x503153b9b5a885935391509195419031)) = box27759_12_gram22_run0 := by decide +kernel

private theorem box27759_12_gram22_run : box27759_12_gram21_left.bind (run row27759Orientation.signs 8 0x503153b9b5a885935391509195419031) = box27759_12_gram22_run0 :=
  box27759_12_gram22_run0_eq

def box27759_12_gram22 : Tree 12 := .close 8 0x503153b9b5a885935391509195419031
private theorem box27759_12_gram22_checked : box27759_12_gram22.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box27759_12_gram22_run (by decide +kernel)

private def box27759_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram21_right.bind (run row27759Orientation.signs 18 0x10a8a095a0945093a953a453a051534140314395a4858593809350938491439195419031))).map Grid.toRows)
private def box27759_12_gram23_run0 : Option (Grid 12) := box27759_12_gram23_run0Rows.map Grid.ofRows
private theorem box27759_12_gram23_run0_eq : (box27759_12_gram21_right.bind (run row27759Orientation.signs 18 0x10a8a095a0945093a953a453a051534140314395a4858593809350938491439195419031)) = box27759_12_gram23_run0 := by decide +kernel

private theorem box27759_12_gram23_run : box27759_12_gram21_right.bind (run row27759Orientation.signs 18 0x10a8a095a0945093a953a453a051534140314395a4858593809350938491439195419031) = box27759_12_gram23_run0 :=
  box27759_12_gram23_run0_eq

def box27759_12_gram23 : Tree 12 := .close 18 0x10a8a095a0945093a953a453a051534140314395a4858593809350938491439195419031
private theorem box27759_12_gram23_checked : box27759_12_gram23.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box27759_12_gram23_run (by decide +kernel)

def box27759_12_gram21 : Tree 12 := .split 2 0xa9b8b398 1 9 (192539459300351) box27759_12_gram22 box27759_12_gram23
private theorem box27759_12_gram21_checked : box27759_12_gram21.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box27759_12_gram21_run box27759_12_gram21_left_eq box27759_12_gram21_right_eq box27759_12_gram22_checked box27759_12_gram23_checked

def box27759_12_gram17 : Tree 12 := .split 0 0x0 8 9 (97379342164345) box27759_12_gram18 box27759_12_gram21
private theorem box27759_12_gram17_checked : box27759_12_gram17.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box27759_12_gram17_run box27759_12_gram17_left_eq box27759_12_gram17_right_eq box27759_12_gram18_checked box27759_12_gram21_checked

def box27759_12_gram11 : Tree 12 := .split 2 0xb5818593 1 9 (176488368672063) box27759_12_gram12 box27759_12_gram17
private theorem box27759_12_gram11_checked : box27759_12_gram11.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box27759_12_gram11_run box27759_12_gram11_left_eq box27759_12_gram11_right_eq box27759_12_gram12_checked box27759_12_gram17_checked

def box27759_12_gram7 : Tree 12 := .split 1 0xb193 8 9 (75137100611486) box27759_12_gram8 box27759_12_gram11
private theorem box27759_12_gram7_checked : box27759_12_gram7.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27759_12_gram7_run box27759_12_gram7_left_eq box27759_12_gram7_right_eq box27759_12_gram8_checked box27759_12_gram11_checked

def box27759_12_gram1 : Tree 12 := .split 2 0xb3989183 1 9 (144386187415486) box27759_12_gram2 box27759_12_gram7
private theorem box27759_12_gram1_checked : box27759_12_gram1.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27759_12_gram1_run box27759_12_gram1_left_eq box27759_12_gram1_right_eq box27759_12_gram2_checked box27759_12_gram7_checked

private def box27759_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram0_right.bind (run row27759Orientation.signs 3 0x97b891848490))).map Grid.toRows)
private def box27759_12_gram24_run0 : Option (Grid 12) := box27759_12_gram24_run0Rows.map Grid.ofRows
private theorem box27759_12_gram24_run0_eq : (box27759_12_gram0_right.bind (run row27759Orientation.signs 3 0x97b891848490)) = box27759_12_gram24_run0 := by decide +kernel

private theorem box27759_12_gram24_run : box27759_12_gram0_right.bind (run row27759Orientation.signs 3 0x97b891848490) = box27759_12_gram24_run0 :=
  box27759_12_gram24_run0_eq

private def box27759_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram24_run0 0 0 1 9 (142979152255154) false).map Grid.toRows)
private def box27759_12_gram24_left : Option (Grid 12) := box27759_12_gram24_leftRows.map Grid.ofRows
private theorem box27759_12_gram24_left_eq : splitChild? row27759Orientation.signs box27759_12_gram24_run0 0 0 1 9 (142979152255154) false = box27759_12_gram24_left := by decide +kernel

private def box27759_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram24_run0 0 0 1 9 (142979152255154) true).map Grid.toRows)
private def box27759_12_gram24_right : Option (Grid 12) := box27759_12_gram24_rightRows.map Grid.ofRows
private theorem box27759_12_gram24_right_eq : splitChild? row27759Orientation.signs box27759_12_gram24_run0 0 0 1 9 (142979152255154) true = box27759_12_gram24_right := by decide +kernel

private def box27759_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram24_left.bind (run row27759Orientation.signs 15 0x9841b5938193ba824391b58182717194b384918485938493b19343919841))).map Grid.toRows)
private def box27759_12_gram25_run0 : Option (Grid 12) := box27759_12_gram25_run0Rows.map Grid.ofRows
private theorem box27759_12_gram25_run0_eq : (box27759_12_gram24_left.bind (run row27759Orientation.signs 15 0x9841b5938193ba824391b58182717194b384918485938493b19343919841)) = box27759_12_gram25_run0 := by decide +kernel

private theorem box27759_12_gram25_run : box27759_12_gram24_left.bind (run row27759Orientation.signs 15 0x9841b5938193ba824391b58182717194b384918485938493b19343919841) = box27759_12_gram25_run0 :=
  box27759_12_gram25_run0_eq

private def box27759_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram25_run0 0 0 8 9 (150419371777121) false).map Grid.toRows)
private def box27759_12_gram25_left : Option (Grid 12) := box27759_12_gram25_leftRows.map Grid.ofRows
private theorem box27759_12_gram25_left_eq : splitChild? row27759Orientation.signs box27759_12_gram25_run0 0 0 8 9 (150419371777121) false = box27759_12_gram25_left := by decide +kernel

private def box27759_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram25_run0 0 0 8 9 (150419371777121) true).map Grid.toRows)
private def box27759_12_gram25_right : Option (Grid 12) := box27759_12_gram25_rightRows.map Grid.ofRows
private theorem box27759_12_gram25_right_eq : splitChild? row27759Orientation.signs box27759_12_gram25_run0 0 0 8 9 (150419371777121) true = box27759_12_gram25_right := by decide +kernel

private def box27759_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram25_left.bind (run row27759Orientation.signs 9 0xb5a88593534143b8b0838091b481b398b198))).map Grid.toRows)
private def box27759_12_gram26_run0 : Option (Grid 12) := box27759_12_gram26_run0Rows.map Grid.ofRows
private theorem box27759_12_gram26_run0_eq : (box27759_12_gram25_left.bind (run row27759Orientation.signs 9 0xb5a88593534143b8b0838091b481b398b198)) = box27759_12_gram26_run0 := by decide +kernel

private theorem box27759_12_gram26_run : box27759_12_gram25_left.bind (run row27759Orientation.signs 9 0xb5a88593534143b8b0838091b481b398b198) = box27759_12_gram26_run0 :=
  box27759_12_gram26_run0_eq

private def box27759_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram26_run0 0 0 1 9 (115222596609832) false).map Grid.toRows)
private def box27759_12_gram26_left : Option (Grid 12) := box27759_12_gram26_leftRows.map Grid.ofRows
private theorem box27759_12_gram26_left_eq : splitChild? row27759Orientation.signs box27759_12_gram26_run0 0 0 1 9 (115222596609832) false = box27759_12_gram26_left := by decide +kernel

private def box27759_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram26_run0 0 0 1 9 (115222596609832) true).map Grid.toRows)
private def box27759_12_gram26_right : Option (Grid 12) := box27759_12_gram26_rightRows.map Grid.ofRows
private theorem box27759_12_gram26_right_eq : splitChild? row27759Orientation.signs box27759_12_gram26_run0 0 0 1 9 (115222596609832) true = box27759_12_gram26_right := by decide +kernel

private def box27759_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram26_left.bind (run row27759Orientation.signs 10 0xb095b084b5938493b05390534391809150919541))).map Grid.toRows)
private def box27759_12_gram27_run0 : Option (Grid 12) := box27759_12_gram27_run0Rows.map Grid.ofRows
private theorem box27759_12_gram27_run0_eq : (box27759_12_gram26_left.bind (run row27759Orientation.signs 10 0xb095b084b5938493b05390534391809150919541)) = box27759_12_gram27_run0 := by decide +kernel

private theorem box27759_12_gram27_run : box27759_12_gram26_left.bind (run row27759Orientation.signs 10 0xb095b084b5938493b05390534391809150919541) = box27759_12_gram27_run0 :=
  box27759_12_gram27_run0_eq

def box27759_12_gram27 : Tree 12 := .close 10 0xb095b084b5938493b05390534391809150919541
private theorem box27759_12_gram27_checked : box27759_12_gram27.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27759_12_gram27_run (by decide +kernel)

private def box27759_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram26_right.bind (run row27759Orientation.signs 3 0xb395b5939541))).map Grid.toRows)
private def box27759_12_gram28_run0 : Option (Grid 12) := box27759_12_gram28_run0Rows.map Grid.ofRows
private theorem box27759_12_gram28_run0_eq : (box27759_12_gram26_right.bind (run row27759Orientation.signs 3 0xb395b5939541)) = box27759_12_gram28_run0 := by decide +kernel

private theorem box27759_12_gram28_run : box27759_12_gram26_right.bind (run row27759Orientation.signs 3 0xb395b5939541) = box27759_12_gram28_run0 :=
  box27759_12_gram28_run0_eq

def box27759_12_gram28 : Tree 12 := .close 3 0xb395b5939541
private theorem box27759_12_gram28_checked : box27759_12_gram28.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box27759_12_gram28_run (by decide +kernel)

def box27759_12_gram26 : Tree 12 := .split 9 0xb5a88593534143b8b0838091b481b398b198 1 9 (115222596609832) box27759_12_gram27 box27759_12_gram28
private theorem box27759_12_gram26_checked : box27759_12_gram26.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box27759_12_gram26_run box27759_12_gram26_left_eq box27759_12_gram26_right_eq box27759_12_gram27_checked box27759_12_gram28_checked

private def box27759_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram25_right.bind (run row27759Orientation.signs 32 0xb0a4a094ba84b084a084b054a054b5a3b4a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b18491848493))).map Grid.toRows)
private def box27759_12_gram29_run0 : Option (Grid 12) := box27759_12_gram29_run0Rows.map Grid.ofRows
private theorem box27759_12_gram29_run0_eq : (box27759_12_gram25_right.bind (run row27759Orientation.signs 32 0xb0a4a094ba84b084a084b054a054b5a3b4a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b18491848493)) = box27759_12_gram29_run0 := by decide +kernel

private def box27759_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram29_run0.bind (run row27759Orientation.signs 6 0xb0a4a094ba84b084a084b054))).map Grid.toRows)
private def box27759_12_gram29_run32 : Option (Grid 12) := box27759_12_gram29_run32Rows.map Grid.ofRows
private theorem box27759_12_gram29_run32_eq : (box27759_12_gram29_run0.bind (run row27759Orientation.signs 6 0xb0a4a094ba84b084a084b054)) = box27759_12_gram29_run32 := by decide +kernel

private theorem box27759_12_gram29_run : box27759_12_gram25_right.bind (run row27759Orientation.signs 38 0xb0a4a094ba84b084a084b054a054b5a3b4a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b18491848493) = box27759_12_gram29_run32 :=
  run_from_eq row27759Orientation.signs 32 6 0xb0a4a094ba84b084a084b054a054b5a3b4a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b18491848493 box27759_12_gram29_run0_eq (box27759_12_gram29_run32_eq)

def box27759_12_gram29 : Tree 12 := .close 38 0xb0a4a094ba84b084a084b054a054b5a3b4a38493ba53a453b053ba434391b09180915091b481b5719841534190314031a9b843b8b5a8b398b198b597a4858194719497847584b18491848493
private theorem box27759_12_gram29_checked : box27759_12_gram29.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box27759_12_gram29_run (by decide +kernel)

def box27759_12_gram25 : Tree 12 := .split 15 0x9841b5938193ba824391b58182717194b384918485938493b19343919841 8 9 (150419371777121) box27759_12_gram26 box27759_12_gram29
private theorem box27759_12_gram25_checked : box27759_12_gram25.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box27759_12_gram25_run box27759_12_gram25_left_eq box27759_12_gram25_right_eq box27759_12_gram26_checked box27759_12_gram29_checked

private theorem box27759_12_gram30_run : box27759_12_gram24_right.bind (run row27759Orientation.signs 0 0x0) = box27759_12_gram24_right :=
  run_from_zero row27759Orientation.signs 0 box27759_12_gram24_right

private def box27759_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram24_right 0 0 8 9 (164106066822922) false).map Grid.toRows)
private def box27759_12_gram30_left : Option (Grid 12) := box27759_12_gram30_leftRows.map Grid.ofRows
private theorem box27759_12_gram30_left_eq : splitChild? row27759Orientation.signs box27759_12_gram24_right 0 0 8 9 (164106066822922) false = box27759_12_gram30_left := by decide +kernel

private def box27759_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram24_right 0 0 8 9 (164106066822922) true).map Grid.toRows)
private def box27759_12_gram30_right : Option (Grid 12) := box27759_12_gram30_rightRows.map Grid.ofRows
private theorem box27759_12_gram30_right_eq : splitChild? row27759Orientation.signs box27759_12_gram24_right 0 0 8 9 (164106066822922) true = box27759_12_gram30_right := by decide +kernel

private def box27759_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram30_left.bind (run row27759Orientation.signs 6 0xb581b183a9b8b39885938193))).map Grid.toRows)
private def box27759_12_gram31_run0 : Option (Grid 12) := box27759_12_gram31_run0Rows.map Grid.ofRows
private theorem box27759_12_gram31_run0_eq : (box27759_12_gram30_left.bind (run row27759Orientation.signs 6 0xb581b183a9b8b39885938193)) = box27759_12_gram31_run0 := by decide +kernel

private theorem box27759_12_gram31_run : box27759_12_gram30_left.bind (run row27759Orientation.signs 6 0xb581b183a9b8b39885938193) = box27759_12_gram31_run0 :=
  box27759_12_gram31_run0_eq

private def box27759_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram31_run0 0 0 1 9 (175784851091897) false).map Grid.toRows)
private def box27759_12_gram31_left : Option (Grid 12) := box27759_12_gram31_leftRows.map Grid.ofRows
private theorem box27759_12_gram31_left_eq : splitChild? row27759Orientation.signs box27759_12_gram31_run0 0 0 1 9 (175784851091897) false = box27759_12_gram31_left := by decide +kernel

private def box27759_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram31_run0 0 0 1 9 (175784851091897) true).map Grid.toRows)
private def box27759_12_gram31_right : Option (Grid 12) := box27759_12_gram31_rightRows.map Grid.ofRows
private theorem box27759_12_gram31_right_eq : splitChild? row27759Orientation.signs box27759_12_gram31_run0 0 0 1 9 (175784851091897) true = box27759_12_gram31_right := by decide +kernel

private def box27759_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram31_left.bind (run row27759Orientation.signs 13 0xa395a953a941a193a954a154a4535341a4858593849343919541))).map Grid.toRows)
private def box27759_12_gram32_run0 : Option (Grid 12) := box27759_12_gram32_run0Rows.map Grid.ofRows
private theorem box27759_12_gram32_run0_eq : (box27759_12_gram31_left.bind (run row27759Orientation.signs 13 0xa395a953a941a193a954a154a4535341a4858593849343919541)) = box27759_12_gram32_run0 := by decide +kernel

private theorem box27759_12_gram32_run : box27759_12_gram31_left.bind (run row27759Orientation.signs 13 0xa395a953a941a193a954a154a4535341a4858593849343919541) = box27759_12_gram32_run0 :=
  box27759_12_gram32_run0_eq

def box27759_12_gram32 : Tree 12 := .close 13 0xa395a953a941a193a954a154a4535341a4858593849343919541
private theorem box27759_12_gram32_checked : box27759_12_gram32.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box27759_12_gram32_run (by decide +kernel)

private def box27759_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram31_right.bind (run row27759Orientation.signs 5 0xa453a485859343919541))).map Grid.toRows)
private def box27759_12_gram33_run0 : Option (Grid 12) := box27759_12_gram33_run0Rows.map Grid.ofRows
private theorem box27759_12_gram33_run0_eq : (box27759_12_gram31_right.bind (run row27759Orientation.signs 5 0xa453a485859343919541)) = box27759_12_gram33_run0 := by decide +kernel

private theorem box27759_12_gram33_run : box27759_12_gram31_right.bind (run row27759Orientation.signs 5 0xa453a485859343919541) = box27759_12_gram33_run0 :=
  box27759_12_gram33_run0_eq

private def box27759_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram33_run0 0 0 8 9 (141863825270063) false).map Grid.toRows)
private def box27759_12_gram33_left : Option (Grid 12) := box27759_12_gram33_leftRows.map Grid.ofRows
private theorem box27759_12_gram33_left_eq : splitChild? row27759Orientation.signs box27759_12_gram33_run0 0 0 8 9 (141863825270063) false = box27759_12_gram33_left := by decide +kernel

private def box27759_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_12_gram33_run0 0 0 8 9 (141863825270063) true).map Grid.toRows)
private def box27759_12_gram33_right : Option (Grid 12) := box27759_12_gram33_rightRows.map Grid.ofRows
private theorem box27759_12_gram33_right_eq : splitChild? row27759Orientation.signs box27759_12_gram33_run0 0 0 8 9 (141863825270063) true = box27759_12_gram33_right := by decide +kernel

private def box27759_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram33_left.bind (run row27759Orientation.signs 7 0x53b9b5a8ba43b481b398b1988193))).map Grid.toRows)
private def box27759_12_gram34_run0 : Option (Grid 12) := box27759_12_gram34_run0Rows.map Grid.ofRows
private theorem box27759_12_gram34_run0_eq : (box27759_12_gram33_left.bind (run row27759Orientation.signs 7 0x53b9b5a8ba43b481b398b1988193)) = box27759_12_gram34_run0 := by decide +kernel

private theorem box27759_12_gram34_run : box27759_12_gram33_left.bind (run row27759Orientation.signs 7 0x53b9b5a8ba43b481b398b1988193) = box27759_12_gram34_run0 :=
  box27759_12_gram34_run0_eq

def box27759_12_gram34 : Tree 12 := .close 7 0x53b9b5a8ba43b481b398b1988193
private theorem box27759_12_gram34_checked : box27759_12_gram34.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box27759_12_gram34_run (by decide +kernel)

private def box27759_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram33_right.bind (run row27759Orientation.signs 14 0xa95353b9a9b8b5a8a984b593ba43b481b398b198b197859381939781))).map Grid.toRows)
private def box27759_12_gram35_run0 : Option (Grid 12) := box27759_12_gram35_run0Rows.map Grid.ofRows
private theorem box27759_12_gram35_run0_eq : (box27759_12_gram33_right.bind (run row27759Orientation.signs 14 0xa95353b9a9b8b5a8a984b593ba43b481b398b198b197859381939781)) = box27759_12_gram35_run0 := by decide +kernel

private theorem box27759_12_gram35_run : box27759_12_gram33_right.bind (run row27759Orientation.signs 14 0xa95353b9a9b8b5a8a984b593ba43b481b398b198b197859381939781) = box27759_12_gram35_run0 :=
  box27759_12_gram35_run0_eq

def box27759_12_gram35 : Tree 12 := .close 14 0xa95353b9a9b8b5a8a984b593ba43b481b398b198b197859381939781
private theorem box27759_12_gram35_checked : box27759_12_gram35.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box27759_12_gram35_run (by decide +kernel)

def box27759_12_gram33 : Tree 12 := .split 5 0xa453a485859343919541 8 9 (141863825270063) box27759_12_gram34 box27759_12_gram35
private theorem box27759_12_gram33_checked : box27759_12_gram33.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box27759_12_gram33_run box27759_12_gram33_left_eq box27759_12_gram33_right_eq box27759_12_gram34_checked box27759_12_gram35_checked

def box27759_12_gram31 : Tree 12 := .split 6 0xb581b183a9b8b39885938193 1 9 (175784851091897) box27759_12_gram32 box27759_12_gram33
private theorem box27759_12_gram31_checked : box27759_12_gram31.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box27759_12_gram31_run box27759_12_gram31_left_eq box27759_12_gram31_right_eq box27759_12_gram32_checked box27759_12_gram33_checked

private def box27759_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_12_gram30_right.bind (run row27759Orientation.signs 12 0x435153a9a9b843b8ba73a95373b8b3987398a98797848490))).map Grid.toRows)
private def box27759_12_gram36_run0 : Option (Grid 12) := box27759_12_gram36_run0Rows.map Grid.ofRows
private theorem box27759_12_gram36_run0_eq : (box27759_12_gram30_right.bind (run row27759Orientation.signs 12 0x435153a9a9b843b8ba73a95373b8b3987398a98797848490)) = box27759_12_gram36_run0 := by decide +kernel

private theorem box27759_12_gram36_run : box27759_12_gram30_right.bind (run row27759Orientation.signs 12 0x435153a9a9b843b8ba73a95373b8b3987398a98797848490) = box27759_12_gram36_run0 :=
  box27759_12_gram36_run0_eq

def box27759_12_gram36 : Tree 12 := .close 12 0x435153a9a9b843b8ba73a95373b8b3987398a98797848490
private theorem box27759_12_gram36_checked : box27759_12_gram36.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box27759_12_gram36_run (by decide +kernel)

def box27759_12_gram30 : Tree 12 := .split 0 0x0 8 9 (164106066822922) box27759_12_gram31 box27759_12_gram36
private theorem box27759_12_gram30_checked : box27759_12_gram30.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box27759_12_gram30_run box27759_12_gram30_left_eq box27759_12_gram30_right_eq box27759_12_gram31_checked box27759_12_gram36_checked

def box27759_12_gram24 : Tree 12 := .split 3 0x97b891848490 1 9 (142979152255154) box27759_12_gram25 box27759_12_gram30
private theorem box27759_12_gram24_checked : box27759_12_gram24.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27759_12_gram24_run box27759_12_gram24_left_eq box27759_12_gram24_right_eq box27759_12_gram25_checked box27759_12_gram30_checked

def box27759_12_gram0 : Tree 12 := .split 4 0xb384ba8282714390 8 9 (119621583717204) box27759_12_gram1 box27759_12_gram24
private theorem box27759_12_gram0_checked : box27759_12_gram0.checkToFrom row27759Orientation.signs (fun _ => false) box27759_12_start = true :=
  Tree.checkToFrom_split_eq box27759_12_gram0_run box27759_12_gram0_left_eq box27759_12_gram0_right_eq box27759_12_gram1_checked box27759_12_gram24_checked

def box27759_12 : CoherenceTree 12 := .box box27759_12_gram0

theorem box27759_12_checked : box27759_12.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27759Pattern) (s := row27759Orientation.signs) (cuts := row27759Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27759_12_gram0)
    box27759_12_start_eq box27759_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
